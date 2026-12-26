/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.SpinorPadding
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.GrassmannianRetract
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Equivariant Spinor Perturbation and Multiplicity Stability for `Spin` Bordism

Combines `SpinorPadding`, smooth bump approximation (`GrassmannianRetract`), and Sard's theorem
(`SardTheorem`) to deform `Spin(k)`-lifts into lower spinor multiplicity and deduce multiplicity
stability of `Spin` tangential bordism groups:

1. **Chart-by-chart equivariant Sard perturbation (`exists_spinLift_avoid_zero`,
   `exists_spinLift_deform_to_sub`):** on any smooth boundaryless `p`-manifold `W` with
   `p < (m + 1) * 2 ^ k`, vertically homotopes any `b : C(W, (spinStructure k N m').B)` rel a
   closed clean region into `Set.range (spinMultHom k N hmm').toFun` over any compact `K ⊆ W`.
2. **Spinor multiplicity stability (`spinBordismMult_bijective`, `spinBordismMultEquiv`):**
   `ThetaBordismGroup.changeStructure (spinMultHom k N hmm')` is an isomorphism
   `Ω_d^{Spin(k, N, m)}(X) ≃+ Ω_d^{Spin(k, N, m')}(X)` for all `m ≤ m'` and `d + 1 < (m + 1) * 2 ^ k`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Chart-by-Chart Equivariant Sard Perturbation -/

section SardPerturbation

private lemma easy_sard_null {p D : ℕ} (hpD : p < D)
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin D)}
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) :
    volume (g '' V) = 0 := by
  have hall : criticalSetOn g V = V := by
    ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ hsurj; have hle := LinearMap.finrank_le_finrank_of_surjective hsurj; simp at hle; omega
  rw [← hall]; exact sard_criticalValues_measure_zero hV hg

private def spinSubCoordEquiv (k m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((m + 1) * 2 ^ k)) := by
  have hcard : Fintype.card (Fin (m + 1) × Finset (Fin k)) = (m + 1) * 2 ^ k := by
    simp [Fintype.card_prod, Fintype.card_finset]
  let e0 := (EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℝ).toLinearEquiv.trans
    ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (Fintype.equivFinOfCardEq hcard)).trans
      (EuclideanSpace.equiv (Fin ((m + 1) * 2 ^ k)) ℝ).symm.toLinearEquiv)
  exact
    { toLinearEquiv := e0
      norm_map' := fun v => by
        have hsq : ‖e0 v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp (Fintype.equivFinOfCardEq hcard).symm (fun x => ‖v x‖ ^ 2)
        nlinarith [norm_nonneg v, norm_nonneg (e0 v)] }

private structure SpinPatch (p k N m' : ℕ) (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] where
  c : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin p))
  y : EuclideanSpace ℝ (Fin p)
  r : ℝ
  r_pos : 0 < r
  ball_sub : Metric.closedBall y (2 * r) ⊆ c.target
  O : Set (spinStructure k N m').B
  O_open : IsOpen O
  sec : (spinStructure k N m').B → PrincipalTotal (SpinGroup k)
    ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m' + 1)) N
  sec_cont : ContinuousOn sec O
  sec_eq : ∀ b ∈ O, Quotient.mk _ (sec b) = b

private def SpinPatch.V {p k N m' : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] (P : SpinPatch p k N m' W) := P.c.symm '' Metric.ball P.y P.r
private def SpinPatch.D {p k N m' : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] (P : SpinPatch p k N m' W) := P.c.symm '' Metric.closedBall P.y P.r
private def SpinPatch.B {p k N m' : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] (P : SpinPatch p k N m' W) := P.c.symm '' Metric.ball P.y (2 * P.r)
private def SpinPatch.E {p k N m' : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] (P : SpinPatch p k N m' W) := P.c.symm '' Metric.closedBall P.y (2 * P.r)

private lemma SpinPatch.isOpen_image {p k N m' : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W]
    (P : SpinPatch p k N m' W) {S : Set (EuclideanSpace ℝ (Fin p))} (hS : IsOpen S) (hsub : S ⊆ P.c.target) : IsOpen (P.c.symm '' S) := by
  rw [show P.c.symm '' S = P.c.source ∩ P.c ⁻¹' S from Set.ext fun x =>
    ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ ⟨P.c.map_target (hsub hz), by simpa [P.c.right_inv (hsub hz)] using hz⟩,
      fun ⟨hx, hcx⟩ => ⟨P.c x, hcx, P.c.left_inv hx⟩⟩]
  exact P.c.continuousOn.isOpen_inter_preimage P.c.open_source hS

private lemma exists_perturb_radius_in_open {k N m' : ℕ} {W : Type} [TopologicalSpace W]
    {C : Set W} (hC : IsCompact C) {O_loc O_tgt : Set (spinStructure k N m').B} (hO_tgt : IsOpen O_tgt)
    {b : C(W, (spinStructure k N m').B)} (hb_loc : b '' C ⊆ O_loc) (hb_tgt : b '' C ⊆ O_tgt)
    {sec : (spinStructure k N m').B → PrincipalTotal (SpinGroup k)
      ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m' + 1)) N}
    (hsec_cont : ContinuousOn sec O_loc) (hsec_eq : ∀ y ∈ O_loc, Quotient.mk _ (sec y) = y) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ x ∈ C, ∀ v : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)),
      ‖v‖ < η → ∀ hv : (sec (b x)).fiber.1 + v ≠ 0,
        (Quotient.mk _ ⟨(sec (b x)).frame, normSpinor ((sec (b x)).fiber.1 + v) hv⟩ : (spinStructure k N m').B) ∈ O_tgt := by
  have hne : ∀ (x : C) (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) (1 / 4)),
      (sec (b x.1)).fiber.1 + v.1 ≠ 0 := fun x v h0 => by
    have h1 : ‖(sec (b x.1)).fiber.1‖ = 1 := mem_sphere_zero_iff_norm.mp (sec (b x.1)).fiber.2
    have h2 : ‖v.1‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using v.2
    have h3 : ‖(sec (b x.1)).fiber.1‖ ≤ ‖(sec (b x.1)).fiber.1 + v.1‖ + ‖v.1‖ := by simpa using norm_sub_le ((sec (b x.1)).fiber.1 + v.1) v.1
    rw [h0, norm_zero, zero_add] at h3; linarith
  let φ : C × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) (1 / 4) →
      (spinStructure k N m').B := fun q =>
    Quotient.mk _ ⟨(sec (b q.1.1)).frame, normSpinor ((sec (b q.1.1)).fiber.1 + q.2.1) (hne q.1 q.2)⟩
  have hsecb : Continuous (fun x : C => sec (b x.1)) :=
    hsec_cont.comp_continuous (b.continuous.comp continuous_subtype_val) fun x => hb_loc ⟨x.1, x.2, rfl⟩
  have hφ_cont : Continuous φ := continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    (continuous_fst.comp (principalTotalHomeoProd.continuous.comp (hsecb.comp continuous_fst))).prodMk <|
      Continuous.subtype_mk (by
        have hv : Continuous (fun q : C × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) (1 / 4) =>
            (sec (b q.1.1)).fiber.1 + q.2.1) :=
          (continuous_subtype_val.comp (continuous_snd.comp (principalTotalHomeoProd.continuous.comp
            (hsecb.comp continuous_fst)))).add (continuous_subtype_val.comp continuous_snd)
        exact (hv.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q.1 q.2)).smul hv) _
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) ∈ Metric.closedBall 0 (1 / 4) :=
    Metric.mem_closedBall_self (by norm_num)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨_, V, _, hV, hCU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (⟨0, h0_mem⟩ : Metric.closedBall _ (1 / 4)))) (hO_tgt.preimage hφ_cont)
    (fun q ⟨_, hv⟩ => by
      rcases q with ⟨x, v⟩
      obtain rfl : v = ⟨0, h0_mem⟩ := Set.mem_singleton_iff.mp hv
      have hEq : φ (x, ⟨0, h0_mem⟩) = b x.1 := by
        refine Eq.trans ?_ (hsec_eq (b x.1) (hb_loc ⟨x.1, x.2, rfl⟩))
        apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
        change ‖(sec (b x.1)).fiber.1 + 0‖⁻¹ • ((sec (b x.1)).fiber.1 + 0) = (sec (b x.1)).fiber.1
        simp [mem_sphere_zero_iff_norm.mp (sec (b x.1)).fiber.2]
      change φ (x, ⟨0, h0_mem⟩) ∈ O_tgt; rw [hEq]; exact hb_tgt ⟨x.1, x.2, rfl⟩)
  obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hV ⟨0, h0_mem⟩ (h0V rfl)
  refine ⟨min (1 / 4) r, lt_min (by norm_num) hr0, min_le_left _ _, fun x hx v hv_lt hv0 => ?_⟩
  have hv_cb : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) (1 / 4) :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_lt (lt_of_lt_of_le hv_lt (min_le_left _ _)))
  have hv_V : (⟨v, hv_cb⟩ : Metric.closedBall _ (1 / 4)) ∈ V := hrV (by
    change dist v 0 < r; rw [dist_zero_right]; exact lt_of_lt_of_le hv_lt (min_le_right _ _))
  exact hUV (Set.mk_mem_prod (hCU (Set.mem_univ (⟨x, hx⟩ : C))) hv_V)

private lemma single_patch_spin_perturb {p k N m m' : ℕ} (hmm' : m ≤ m') (hp : p < (m + 1) * 2 ^ k)
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin p)) W]
    (P : SpinPatch p k N m' W) (rest : List (SpinPatch p k N m' W))
    (b : C(W, (spinStructure k N m').B)) (hbP : b '' P.E ⊆ P.O) (hrest : ∀ Q ∈ rest, b '' Q.E ⊆ Q.O)
    {A : Set W} (hA_cl : IsClosed A) (hA_pos : ∀ x ∈ A, 0 < spinSubNorm hmm' (b x)) :
    ∃ H : C(unitInterval × W, (spinStructure k N m').B),
      (∀ x, H (0, x) = b x) ∧ (∀ t x, (spinStructure k N m').map (H (t, x)) = (spinStructure k N m').map (b x)) ∧
      (∀ t x, x ∉ P.B → H (t, x) = b x) ∧ (∀ Q ∈ rest, (fun x => H (1, x)) '' Q.E ⊆ Q.O) ∧
      (∀ x ∈ A ∪ P.D, 0 < spinSubNorm hmm' (H (1, x))) := by
  have hPE : IsCompact P.E := (isCompact_closedBall P.y (2 * P.r)).image_of_continuousOn (P.c.continuousOn_symm.mono P.ball_sub)
  have hη_rest : ∀ L : List (SpinPatch p k N m' W), (∀ Q ∈ L, b '' Q.E ⊆ Q.O) →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ Q ∈ L, ∀ x ∈ P.E ∩ Q.E,
        ∀ v : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)), ‖v‖ < η →
          ∀ hv : (P.sec (b x)).fiber.1 + v ≠ 0,
            (Quotient.mk _ ⟨(P.sec (b x)).frame, normSpinor ((P.sec (b x)).fiber.1 + v) hv⟩ : (spinStructure k N m').B) ∈ Q.O := by
    intro L; induction L with
    | nil => intro _; exact ⟨1 / 4, by norm_num, le_rfl, fun _ h => by simp at h⟩
    | cons Q L' ih =>
      intro hL; obtain ⟨η₁, hη₁0, hη₁le, h1⟩ := ih (fun Q' hQ' => hL Q' (List.mem_cons_of_mem Q hQ'))
      have hQE : IsCompact Q.E := (isCompact_closedBall Q.y (2 * Q.r)).image_of_continuousOn (Q.c.continuousOn_symm.mono Q.ball_sub)
      obtain ⟨η₂, hη₂0, _, h2⟩ := exists_perturb_radius_in_open (hPE.inter_right hQE.isClosed) Q.O_open
        ((image_mono inter_subset_left).trans hbP) ((image_mono inter_subset_right).trans (hL Q List.mem_cons_self)) P.sec_cont P.sec_eq
      refine ⟨min η₁ η₂, lt_min hη₁0 hη₂0, (min_le_left _ _).trans hη₁le, fun Q' hQ' x hx v hv hv0 => ?_⟩
      rcases List.mem_cons.mp hQ' with rfl | hmem
      · exact h2 x hx v (lt_of_lt_of_le hv (min_le_right _ _)) hv0
      · exact h1 Q' hmem x hx v (lt_of_lt_of_le hv (min_le_left _ _)) hv0
  obtain ⟨η, hη0, hηle, hη_ok⟩ := hη_rest rest hrest
  obtain ⟨δA, hδA0, hδA_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A ∩ P.E, δ ≤ spinSubNorm hmm' (b x) := by
    by_cases hne : (A ∩ P.E).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := (hPE.inter_left hA_cl).exists_isMinOn hne ((spinSubNorm hmm').continuous.comp b.continuous).continuousOn
      exact ⟨spinSubNorm hmm' (b x₀), hA_pos x₀ hx₀.1, fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let ε : ℝ := min η (δA / 2); have hε0 : 0 < ε := lt_min hη0 (half_pos hδA0)
  obtain ⟨χ, Wχ, hχ_cd, hχ_Icc, _, hD_Wχ, hχ_one, hsupp_sub, hsupp_comp⟩ :=
    exists_smooth_cutoff (isCompact_closedBall P.y P.r) Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith [P.r_pos] : P.r < 2 * P.r))
  let u : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin ((m + 1) * 2 ^ k)) := fun z =>
    spinSubCoordEquiv k m (spinSubProjCLM hmm' (P.sec (b (P.c.symm z))).fiber.1)
  have hu_cont : ContinuousOn u (Metric.ball P.y (2 * P.r)) :=
    (spinSubCoordEquiv k m).continuous.comp_continuousOn <| (spinSubProjCLM hmm').continuous.comp_continuousOn <|
      continuous_subtype_val.comp_continuousOn <| (continuous_snd.comp principalTotalHomeoProd.continuous).comp_continuousOn <|
        P.sec_cont.comp (b.continuous.comp_continuousOn (P.c.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans P.ball_sub)))
          fun z hz => hbP ⟨P.c.symm z, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, rfl⟩
  obtain ⟨Vg, g, hVg_open, hsupp_Vg, hVg_ball, hg_cd, hg_approx⟩ :=
    exists_contDiffOn_approx_of_isCompact Metric.isOpen_ball hsupp_comp hsupp_sub hu_cont (half_pos hε0)
  obtain ⟨v₀, hv₀_ball, hv₀_not⟩ := Set.not_subset.mp fun hsub =>
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (half_pos hε0)⟩).ne'
      (measure_mono_null hsub (easy_sard_null hp hVg_open hg_cd))
  have hv₀_norm : ‖v₀‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv₀_ball
  let w : W → EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)) := fun x =>
    if x ∈ P.c.symm '' Vg then χ (P.c x) • spinSubInclCLM hmm' ((spinSubCoordEquiv k m).symm (g (P.c x) - u (P.c x) - v₀)) else 0
  have hS_comp : IsCompact (P.c.symm '' tsupport χ) :=
    hsupp_comp.image_of_continuousOn (P.c.continuousOn_symm.mono ((hsupp_sub.trans Metric.ball_subset_closedBall).trans P.ball_sub))
  have hVg_img_open : IsOpen (P.c.symm '' Vg) := P.isOpen_image hVg_open ((hVg_ball.trans Metric.ball_subset_closedBall).trans P.ball_sub)
  have hw_zero_off_S : ∀ x, x ∉ P.c.symm '' tsupport χ → w x = 0 := fun x hx => by
    dsimp only [w]; split_ifs with hxV
    · rcases hxV with ⟨z, hz, rfl⟩
      rw [P.c.right_inv (P.ball_sub (Metric.ball_subset_closedBall (hVg_ball hz))),
        image_eq_zero_of_notMem_tsupport (fun h => hx ⟨z, h, rfl⟩), zero_smul]
    · rfl
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]; intro x₀; by_cases hx₀ : x₀ ∈ P.c.symm '' Vg
    · rcases hx₀ with ⟨z₀, hz₀, rfl⟩
      have hzt : z₀ ∈ P.c.target := P.ball_sub (Metric.ball_subset_closedBall (hVg_ball hz₀))
      have hc_at : ContinuousAt P.c (P.c.symm z₀) := P.c.continuousOn.continuousAt (P.c.open_source.mem_nhds (P.c.map_target hzt))
      have hcz₀ : P.c (P.c.symm z₀) = z₀ := P.c.right_inv hzt
      exact (((hχ_cd.continuous.continuousAt.comp hc_at).smul ((spinSubInclCLM hmm').continuous.continuousAt.comp
        ((spinSubCoordEquiv k m).symm.continuous.continuousAt.comp
          ((((hg_cd.continuousOn.continuousAt (hVg_open.mem_nhds (hcz₀.symm ▸ hz₀))).comp hc_at).sub
            ((hu_cont.continuousAt (Metric.isOpen_ball.mem_nhds (hcz₀.symm ▸ hVg_ball hz₀))).comp hc_at)).sub
            continuousAt_const))))).congr (Filter.Eventually.mono (hVg_img_open.mem_nhds ⟨z₀, hz₀, rfl⟩) fun x hx => (if_pos hx).symm)
    · exact continuousAt_const.congr (Filter.Eventually.mono (hS_comp.isClosed.isOpen_compl.mem_nhds
        fun h => hx₀ (image_mono hsupp_Vg h)) fun x hx => (hw_zero_off_S x hx).symm)
  have hw_norm : ∀ x, ‖w x‖ < ε := fun x => by
    dsimp only [w]; split_ifs with hxV
    · rcases hxV with ⟨z, hz, rfl⟩
      rw [P.c.right_inv (P.ball_sub (Metric.ball_subset_closedBall (hVg_ball hz))), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hχ_Icc z).1, norm_spinSubInclCLM, (spinSubCoordEquiv k m).symm.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc z).2).trans_lt
        ((norm_sub_le _ _).trans_lt ((add_lt_add (hg_approx z hz) hv₀_norm).trans_eq (add_halves ε)))
    · rw [norm_zero]; exact hε0
  have hne_s : ∀ (t : unitInterval) (x : W), x ∈ P.B → (P.sec (b x)).fiber.1 + (t : ℝ) • w x ≠ 0 := fun t x _ h0 => by
    have h1 : ‖(P.sec (b x)).fiber.1‖ = 1 := mem_sphere_zero_iff_norm.mp (P.sec (b x)).fiber.2
    have htw : ‖(t : ℝ) • w x‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt ((hw_norm x).trans_le ((min_le_left _ _).trans hηle))
    have h3 : ‖(P.sec (b x)).fiber.1‖ ≤ ‖(P.sec (b x)).fiber.1 + (t : ℝ) • w x‖ + ‖(t : ℝ) • w x‖ := by
      simpa using norm_sub_le ((P.sec (b x)).fiber.1 + (t : ℝ) • w x) ((t : ℝ) • w x)
    rw [h0, norm_zero, zero_add] at h3; linarith
  let Hfun : unitInterval × W → (spinStructure k N m').B := fun q =>
    if hB : q.2 ∈ P.B then
      (Quotient.mk _ ⟨(P.sec (b q.2)).frame, normSpinor ((P.sec (b q.2)).fiber.1 + (q.1 : ℝ) • w q.2) (hne_s q.1 q.2 hB)⟩ :
        (spinStructure k N m').B)
    else b q.2
  have hH_pos : ∀ (t : unitInterval) {x : W} (hB : x ∈ P.B), Hfun (t, x) = (Quotient.mk _ ⟨(P.sec (b x)).frame, normSpinor ((P.sec (b x)).fiber.1 + (t : ℝ) • w x) (hne_s t x hB)⟩ : (spinStructure k N m').B) := fun _ _ hB => dif_pos hB
  have hH_neg : ∀ (t : unitInterval) {x : W}, x ∉ P.B → Hfun (t, x) = b x := fun _ _ hB => dif_neg hB
  have hH_off_S : ∀ t x, x ∉ P.c.symm '' tsupport χ → Hfun (t, x) = b x := fun t x hx => by
    by_cases hB : x ∈ P.B
    · rw [hH_pos t hB]; have hE : x ∈ P.E := by rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      refine Eq.trans ?_ (P.sec_eq (b x) (hbP ⟨x, hE, rfl⟩))
      apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
      change ‖(P.sec (b x)).fiber.1 + (t : ℝ) • w x‖⁻¹ • ((P.sec (b x)).fiber.1 + (t : ℝ) • w x) = (P.sec (b x)).fiber.1
      rw [hw_zero_off_S x hx, smul_zero, add_zero, mem_sphere_zero_iff_norm.mp (P.sec (b x)).fiber.2, inv_one, one_smul]
    · exact hH_neg t hB
  have hH_cont : Continuous Hfun := by
    have hOnB : ContinuousOn Hfun (Set.univ ×ˢ P.B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hσB : Continuous (fun q : (Set.univ ×ˢ P.B : Set (unitInterval × W)) => P.sec (b q.1.2)) :=
        P.sec_cont.comp_continuous (b.continuous.comp (continuous_snd.comp continuous_subtype_val)) fun q =>
          hbP ⟨q.1.2, by rcases q.2.2 with ⟨z, hz, hzx⟩; exact ⟨z, Metric.ball_subset_closedBall hz, hzx⟩, rfl⟩
      have hvB : Continuous (fun q : (Set.univ ×ˢ P.B : Set (unitInterval × W)) => (P.sec (b q.1.2)).fiber.1 + (q.1.1 : ℝ) • w q.1.2) :=
        (continuous_subtype_val.comp (continuous_snd.comp (principalTotalHomeoProd.continuous.comp hσB))).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul (hw_cont.comp (continuous_snd.comp continuous_subtype_val)))
      let gB : (Set.univ ×ˢ P.B : Set (unitInterval × W)) → PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m' + 1)) N := fun q =>
        ⟨(P.sec (b q.1.2)).frame, normSpinor ((P.sec (b q.1.2)).fiber.1 + (q.1.1 : ℝ) • w q.1.2) (hne_s q.1.1 q.1.2 q.2.2)⟩
      have hgB : Continuous gB := principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        (continuous_fst.comp (principalTotalHomeoProd.continuous.comp hσB)).prodMk <|
          Continuous.subtype_mk ((hvB.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne_s q.1.1 q.1.2 q.2.2)).smul hvB) _
      exact (continuous_quotient_mk'.comp hgB).congr fun q => (hH_pos q.1.1 q.2.2).symm
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
    by_cases hx₀ : x₀ ∈ P.B
    · exact hOnB.continuousAt ((isOpen_univ.prod (P.isOpen_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans P.ball_sub))).mem_nhds ⟨Set.mem_univ _, hx₀⟩)
    · exact (b.continuous.comp continuous_snd).continuousAt.congr
        (Filter.Eventually.mono ((isOpen_univ.prod hS_comp.isClosed.isOpen_compl).mem_nhds
          ⟨Set.mem_univ _, fun h => hx₀ (image_mono hsupp_sub h)⟩) fun q hq => (hH_off_S q.1 q.2 hq.2).symm)
  refine ⟨⟨Hfun, hH_cont⟩, fun x => ?_, fun t x => ?_, fun t x hx => hH_neg t hx, fun Q hQ => ?_, fun x hx => ?_⟩
  · by_cases hB : x ∈ P.B
    · change Hfun (0, x) = b x; rw [hH_pos 0 hB]
      have hE : x ∈ P.E := by rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      refine Eq.trans ?_ (P.sec_eq (b x) (hbP ⟨x, hE, rfl⟩))
      apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
      change ‖(P.sec (b x)).fiber.1 + (0 : ℝ) • w x‖⁻¹ • _ = _; simp [mem_sphere_zero_iff_norm.mp (P.sec (b x)).fiber.2]; rfl
    · exact hH_neg 0 hB
  · by_cases hB : x ∈ P.B
    · change (spinStructure k N m').map (Hfun (t, x)) = _; rw [hH_pos t hB]
      have hE : x ∈ P.E := by rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      change stiefelToGr (P.sec (b x)).frame = (spinStructure k N m').map (b x)
      exact congrArg (spinStructure k N m').map (P.sec_eq (b x) (hbP ⟨x, hE, rfl⟩))
    · change (spinStructure k N m').map (Hfun (t, x)) = _; rw [hH_neg t hB]
  · rintro _ ⟨x, hxQ, rfl⟩; by_cases hB : x ∈ P.B
    · change Hfun (1, x) ∈ Q.O; rw [hH_pos 1 hB]; have hE : x ∈ P.E := by rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      exact hη_ok Q hQ x ⟨hE, hxQ⟩ ((1 : ℝ) • w x) (by rw [one_smul]; exact (hw_norm x).trans_le (min_le_left _ _)) (hne_s 1 x hB)
    · change Hfun (1, x) ∈ Q.O; rw [hH_neg 1 hB]; exact hrest Q hQ ⟨x, hxQ, rfl⟩
  · rcases hx with hxA | hxD
    · by_cases hB : x ∈ P.B
      · change 0 < spinSubNorm hmm' (Hfun (1, x)); rw [hH_pos 1 hB]
        have hE : x ∈ P.E := by rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
        have hsn_ge : δA ≤ ‖spinSubProjVec hmm' (P.sec (b x)).fiber.1‖ := by
          have h1 := hδA_le x ⟨hxA, hE⟩; rwa [← P.sec_eq (b x) (hbP ⟨x, hE, rfl⟩)] at h1
        have hw_lt : ‖w x‖ < δA / 2 := (hw_norm x).trans_le (min_le_right _ _)
        have hproj_pos : 0 < ‖spinSubProjVec hmm' ((P.sec (b x)).fiber.1 + (1 : ℝ) • w x)‖ := by
          rw [one_smul, map_add]
          have htri : ‖spinSubProjVec hmm' (P.sec (b x)).fiber.1‖ ≤
              ‖spinSubProjVec hmm' (P.sec (b x)).fiber.1 + spinSubProjVec hmm' (w x)‖ + ‖spinSubProjVec hmm' (w x)‖ := by
            simpa using norm_sub_le (spinSubProjVec hmm' (P.sec (b x)).fiber.1 + spinSubProjVec hmm' (w x)) (spinSubProjVec hmm' (w x))
          linarith [norm_spinSubProjVec_le hmm' (w x)]
        change 0 < ‖spinSubProjVec hmm' (‖_‖⁻¹ • _)‖
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne_s 1 x hB)))]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hne_s 1 x hB))) hproj_pos
      · change 0 < spinSubNorm hmm' (Hfun (1, x)); rw [hH_neg 1 hB]; exact hA_pos x hxA
    · rcases hxD with ⟨z, hzD, rfl⟩
      have hz_ball : z ∈ Metric.ball P.y (2 * P.r) := Metric.closedBall_subset_ball (by linarith [P.r_pos]) hzD
      have hxB : P.c.symm z ∈ P.B := ⟨z, hz_ball, rfl⟩
      have hzt : z ∈ P.c.target := P.ball_sub (Metric.ball_subset_closedBall hz_ball)
      have hχ1 : χ z = 1 := hχ_one z (hD_Wχ hzD)
      have hzVg : z ∈ Vg := hsupp_Vg (subset_closure (show χ z ≠ 0 by rw [hχ1]; norm_num))
      change 0 < spinSubNorm hmm' (Hfun (1, P.c.symm z)); rw [hH_pos 1 hxB]
      have hproj_ne : spinSubProjVec hmm' ((P.sec (b (P.c.symm z))).fiber.1 + (1 : ℝ) • w (P.c.symm z)) ≠ 0 := fun h0 => by
        have h1 := congrArg (fun v => spinSubCoordEquiv k m (spinSubProjCLM hmm' v)) h0
        have hw_eq : w (P.c.symm z) = spinSubInclCLM hmm' ((spinSubCoordEquiv k m).symm (g z - u z - v₀)) := by
          dsimp only [w]; rw [if_pos ⟨z, hzVg, rfl⟩, P.c.right_inv hzt, hχ1, one_smul]
        rw [one_smul, map_add, map_add, map_add, map_zero, map_zero, hw_eq] at h1
        change spinSubCoordEquiv k m (spinSubProjCLM hmm' (spinSubInclCLM hmm' (spinSubProjCLM hmm' _))) +
          spinSubCoordEquiv k m (spinSubProjCLM hmm' (spinSubInclCLM hmm' (spinSubProjCLM hmm' (spinSubInclCLM hmm' _)))) = 0 at h1
        rw [spinSubProj_comp_incl, spinSubProj_comp_incl, spinSubProj_comp_incl, LinearIsometryEquiv.apply_symm_apply] at h1
        exact hv₀_not ⟨z, hzVg, sub_eq_zero.mp (by rw [← h1]; dsimp only [u]; abel)⟩
      change 0 < ‖spinSubProjVec hmm' (‖_‖⁻¹ • _)‖
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne_s 1 (P.c.symm z) hxB)))]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hne_s 1 (P.c.symm z) hxB))) (norm_pos_iff.mpr hproj_ne)

private def concatHomotopy {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    (H₁ H₂ : C(unitInterval × W, Z)) (hmatch : ∀ x, H₁ (1, x) = H₂ (0, x)) : C(unitInterval × W, Z) where
  toFun q := if (q.1 : ℝ) ≤ 1 / 2 then H₁ (Set.projIcc 0 1 zero_le_one (2 * (q.1 : ℝ)), q.2)
    else H₂ (Set.projIcc 0 1 zero_le_one (2 * (q.1 : ℝ) - 1), q.2)
  continuous_toFun := Continuous.if_le
    (H₁.continuous.comp ((continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
    (H₂.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd))
    (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => by
      have ht : (q.1 : ℝ) = 1 / 2 := hq
      rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, Set.projIcc_right, Set.projIcc_left]
      exact hmatch q.2

/-- **Equivariant spinor non-vanishing perturbation** on a smooth boundaryless `p`-manifold `W`
(`p < (m + 1) * 2 ^ k`), fixing closed `K_clean` and achieving `0 < spinSubNorm` on compact `K`. -/
theorem exists_spinLift_avoid_zero {p k N m m' : ℕ} (hmm' : m ≤ m') (hp : p < (m + 1) * 2 ^ k)
    {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] [IsManifold (𝓡 p) ∞ W]
    (b : C(W, (spinStructure k N m').B)) {K K_clean : Set W}
    (hK : IsCompact K) (hK_clean : IsClosed K_clean)
    (hclean : ∀ x ∈ K_clean, 0 < spinSubNorm hmm' (b x)) :
    ∃ H : C(unitInterval × W, (spinStructure k N m').B),
      (∀ x, H (0, x) = b x) ∧ (∀ t x, (spinStructure k N m').map (H (t, x)) = (spinStructure k N m').map (b x)) ∧
      (∀ t x, x ∈ K_clean → H (t, x) = b x) ∧ (∀ x ∈ K, 0 < spinSubNorm hmm' (H (1, x))) := by
  let Kbad : Set W := K ∩ {x | spinSubNorm hmm' (b x) ≤ 0}
  have hKbad : IsCompact Kbad := hK.inter_right (isClosed_le ((spinSubNorm hmm').continuous.comp b.continuous) continuous_const)
  have hpatch : ∀ x₀ ∈ Kbad, ∃ P : SpinPatch p k N m' W, x₀ ∈ P.V ∧ b '' P.E ⊆ P.O ∧ Disjoint P.E K_clean := by
    intro x₀ hx₀; obtain ⟨p₀, hp₀⟩ := Quotient.mk_surjective (b x₀)
    obtain ⟨O, sec, hO_open, hbx₀_O, hsec_cont, _, hsec_eq⟩ := exists_local_section_spinPrincipal k N m' p₀
    rw [hp₀] at hbx₀_O; let c := chartAt (EuclideanSpace ℝ (Fin p)) x₀
    let U₀ : Set W := c.source ∩ (b ⁻¹' O) ∩ K_cleanᶜ
    have hV₀_open : IsOpen (c.target ∩ c.symm ⁻¹' U₀) := c.continuousOn_symm.isOpen_inter_preimage c.open_target
      ((c.open_source.inter (hO_open.preimage b.continuous)).inter hK_clean.isOpen_compl)
    have hcx₀_V₀ : c x₀ ∈ c.target ∩ c.symm ⁻¹' U₀ := ⟨c.map_source (mem_chart_source _ x₀), by
      change c.symm (c x₀) ∈ U₀; rw [c.left_inv (mem_chart_source _ x₀)]
      exact ⟨⟨mem_chart_source _ x₀, hbx₀_O⟩, fun h => not_lt_of_ge hx₀.2 (hclean x₀ h)⟩⟩
    obtain ⟨R, hR0, hR_sub⟩ := Metric.isOpen_iff.mp hV₀_open (c x₀) hcx₀_V₀
    have h2r : Metric.closedBall (c x₀) (2 * (R / 3)) ⊆ c.target ∩ c.symm ⁻¹' U₀ :=
      (Metric.closedBall_subset_ball (by linarith)).trans hR_sub
    let P : SpinPatch p k N m' W := ⟨c, c x₀, R / 3, by positivity, fun z hz => (h2r hz).1, O, hO_open, sec, hsec_cont, hsec_eq⟩
    refine ⟨P, ⟨c x₀, Metric.mem_ball_self (by positivity), c.left_inv (mem_chart_source _ x₀)⟩,
      by rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩; exact (h2r hz).2.1.2,
      Set.disjoint_left.mpr fun x ⟨z, hz, hzx⟩ => hzx ▸ (h2r hz).2.2⟩
  choose Pfn hPx hPO hPdisj using fun x : Kbad => hpatch x.1 x.2
  have hVopen : ∀ x : Kbad, IsOpen (Pfn x).V := fun x =>
    (Pfn x).isOpen_image Metric.isOpen_ball
      ((Metric.ball_subset_ball (by linarith [(Pfn x).r_pos])).trans (Metric.ball_subset_closedBall.trans (Pfn x).ball_sub))
  obtain ⟨s, hs⟩ := hKbad.elim_finite_subcover (fun x : Kbad => (Pfn x).V) hVopen
    (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, hPx ⟨w, hw⟩⟩)
  let Vcov : Set W := ⋃ x ∈ s, (Pfn x).V
  have hind : ∀ (L' : List (SpinPatch p k N m' W)) (b₀ : C(W, (spinStructure k N m').B)) (A : Set W),
      IsClosed A → (∀ x ∈ A, 0 < spinSubNorm hmm' (b₀ x)) →
      (∀ P ∈ L', b₀ '' P.E ⊆ P.O) → (∀ P ∈ L', Disjoint P.E K_clean) →
      ∃ H : C(unitInterval × W, (spinStructure k N m').B),
        (∀ x, H (0, x) = b₀ x) ∧ (∀ t x, (spinStructure k N m').map (H (t, x)) = (spinStructure k N m').map (b₀ x)) ∧
        (∀ t x, x ∈ K_clean → H (t, x) = b₀ x) ∧ (∀ x ∈ A ∪ ⋃ P ∈ L', P.D, 0 < spinSubNorm hmm' (H (1, x))) := by
    intro L'; induction L' with
    | nil => intro b₀ A _ hA _ _; exact ⟨⟨fun q => b₀ q.2, b₀.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun x hx => hx.elim (hA x) fun h => by simp at h⟩
    | cons P rest ih =>
      intro b₀ A hA_cl hA_pos hO hdisj
      obtain ⟨H₁, hH₁0, hH₁map, hH₁off, hH₁rest, hH₁pos⟩ := single_patch_spin_perturb hmm' hp P rest b₀
        (hO P List.mem_cons_self) (fun Q hQ => hO Q (List.mem_cons_of_mem P hQ)) hA_cl hA_pos
      have hPD : IsCompact P.D := (isCompact_closedBall P.y P.r).image_of_continuousOn
        (P.c.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [P.r_pos])).trans P.ball_sub))
      obtain ⟨H₂, hH₂0, hH₂map, hH₂clean, hH₂pos⟩ := ih ⟨fun x => H₁ (1, x), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (A ∪ P.D) (hA_cl.union hPD.isClosed) hH₁pos hH₁rest (fun Q hQ => hdisj Q (List.mem_cons_of_mem P hQ))
      refine ⟨concatHomotopy H₁ H₂ (fun x => (hH₂0 x).symm), fun x => ?_, fun t x => ?_, fun t x hx => ?_, fun x hx => ?_⟩
      · change (if (0 : ℝ) ≤ 1 / 2 then H₁ (Set.projIcc 0 1 zero_le_one (2 * 0), x) else _) = b₀ x
        rw [if_pos (by norm_num), mul_zero, Set.projIcc_left]; exact hH₁0 x
      · dsimp only [concatHomotopy, ContinuousMap.coe_mk]; split_ifs
        · exact hH₁map _ x
        · exact (hH₂map _ x).trans (hH₁map 1 x)
      · have hnotB : x ∉ P.B := fun ⟨z, hz, hzx⟩ => Set.disjoint_left.mp (hdisj P List.mem_cons_self) ⟨z, Metric.ball_subset_closedBall hz, hzx⟩ hx
        dsimp only [concatHomotopy, ContinuousMap.coe_mk]; split_ifs
        · exact hH₁off _ x hnotB
        · exact (hH₂clean _ x hx).trans (hH₁off 1 x hnotB)
      · have hval : concatHomotopy H₁ H₂ (fun x => (hH₂0 x).symm) (1, x) = H₂ (1, x) := by
          change (if (1 : ℝ) ≤ 1 / 2 then _ else H₂ (Set.projIcc 0 1 zero_le_one (2 * 1 - 1), x)) = H₂ (1, x)
          rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, Set.projIcc_right]; rfl
        rw [hval]; refine hH₂pos x ?_
        rcases hx with hxA | hxU
        · exact Or.inl (Or.inl hxA)
        · rcases mem_iUnion₂.mp hxU with ⟨Q, hQ, hxQ⟩
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact Or.inl (Or.inr hxQ)
          · exact Or.inr (mem_iUnion₂.mpr ⟨Q, hQr, hxQ⟩)
  obtain ⟨H, hH0, hHmap, hHclean, hHpos⟩ := hind (s.toList.map Pfn) b (K_clean ∪ (K \ Vcov))
    (hK_clean.union (hK.diff (isOpen_biUnion fun x _ => hVopen x)).isClosed)
    (fun x hx => hx.elim (hclean x) fun ⟨hxK, hxV⟩ => not_le.mp fun hle => hxV (hs ⟨hxK, hle⟩))
    (fun P hP => by rcases List.mem_map.mp hP with ⟨x, _, rfl⟩; exact hPO x)
    (fun P hP => by rcases List.mem_map.mp hP with ⟨x, _, rfl⟩; exact hPdisj x)
  refine ⟨H, hH0, hHmap, hHclean, fun x hxK => hHpos x ?_⟩
  by_cases hxV : x ∈ Vcov
  · rcases mem_iUnion₂.mp hxV with ⟨y, hys, ⟨z, hz, rfl⟩⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨Pfn y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hys, rfl⟩, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩⟩)
  · exact Or.inl (Or.inr ⟨hxK, hxV⟩)

/-- **Equivariant spinor deformation into `Set.range (spinMultHom k N hmm')`** over any compact
`K ⊆ W`, fixing closed `K_clean` where `b` already lies in the sub-sphere. -/
theorem exists_spinLift_deform_to_sub {p k N m m' : ℕ} (hmm' : m ≤ m') (hp : p < (m + 1) * 2 ^ k)
    {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) W] [IsManifold (𝓡 p) ∞ W]
    (b : C(W, (spinStructure k N m').B)) {K K_clean : Set W}
    (hK : IsCompact K) (hK_clean : IsClosed K_clean)
    (hclean : ∀ x ∈ K_clean, b x ∈ Set.range (spinMultHom k N hmm').toFun) :
    ∃ H : C(unitInterval × K, (spinStructure k N m').B),
      (∀ x : K, H (0, x) = b x.1) ∧
      (∀ t (x : K), (spinStructure k N m').map (H (t, x)) = (spinStructure k N m').map (b x.1)) ∧
      (∀ t (x : K), x.1 ∈ K_clean → H (t, x) = b x.1) ∧
      (∀ x : K, H (1, x) ∈ Set.range (spinMultHom k N hmm').toFun) := by
  obtain ⟨H₁, hH₁0, hH₁map, hH₁clean, hH₁pos⟩ := exists_spinLift_avoid_zero hmm' hp b hK hK_clean
    (fun x hx => by rw [spinSubNorm_mem_range hmm' (hclean x hx)]; norm_num)
  let b₁ : C(K, (spinStructure k N m').B) :=
    ⟨fun x => H₁ (1, x.1), H₁.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  obtain ⟨H₂, hH₂0, hH₂map, hH₂fix, hH₂rng⟩ := exists_spinRadial_homotopy hmm' b₁ (fun x => hH₁pos x.1 x.2)
  let H₁K : C(unitInterval × K, (spinStructure k N m').B) :=
    ⟨fun q => H₁ (q.1, q.2.1), H₁.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨concatHomotopy H₁K H₂ (fun x => (hH₂0 x).symm), fun x => ?_, fun t x => ?_, fun t x hx => ?_, fun x => ?_⟩
  · change (if (0 : ℝ) ≤ 1 / 2 then H₁ (Set.projIcc 0 1 zero_le_one (2 * 0), x.1) else _) = b x.1
    rw [if_pos (by norm_num), mul_zero, Set.projIcc_left]; exact hH₁0 x.1
  · dsimp only [concatHomotopy, ContinuousMap.coe_mk]; split_ifs
    · exact hH₁map _ x.1
    · exact (hH₂map _ x).trans (hH₁map 1 x.1)
  · dsimp only [concatHomotopy, ContinuousMap.coe_mk]; split_ifs
    · exact hH₁clean _ x.1 hx
    · have hb₁ : b₁ x = b x.1 := hH₁clean 1 x.1 hx
      exact (hH₂fix _ x (hb₁.symm ▸ hclean x.1 hx)).trans hb₁
  · have hval : concatHomotopy H₁K H₂ (fun x => (hH₂0 x).symm) (1, x) = H₂ (1, x) := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else H₂ (Set.projIcc 0 1 zero_le_one (2 * 1 - 1), x)) = H₂ (1, x)
      rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, Set.projIcc_right]; rfl
    rw [hval]; exact hH₂rng x

end SardPerturbation

/-! ### 2. Multiplicity Stability of `Spin` Bordism Groups -/

section MultiplicityStability

private def clamp01 (t : ℝ) : unitInterval := ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma continuous_clamp01 : Continuous clamp01 := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
private lemma clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := Subtype.ext (by simp [clamp01, min_eq_right (ht.trans zero_le_one), max_eq_left ht])
private lemma clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := Subtype.ext (by simp [clamp01, min_eq_left ht])

/-- **Spinor multiplicity stability:** for `m ≤ m'` and `d + 1 < (m + 1) * 2 ^ k`,
`ThetaBordismGroup.changeStructure (spinMultHom k N hmm')` is bijective over any space `X`. -/
theorem spinBordismMult_bijective {d k N m m' : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hmm' : m ≤ m') (hdim : d + 1 < (m + 1) * 2 ^ k) (X : Type*) [TopologicalSpace X] :
    Function.Bijective (ThetaBordismGroup.changeStructure (n := d) (k := k) (N := N) (h2 := h2) (hN2 := hN2)
      (X := X) (spinMultHom k N hmm')) := by
  let eM := (spinMultHom_isClosedEmbedding k N hmm').isEmbedding.toHomeomorph
  constructor
  · intro a b hab; refine Quotient.inductionOn₂ a b (fun s t hst => ?_) hab
    obtain ⟨B⟩ := ThetaBordismGroup.exact hst
    let δ' := B.δ / 2; have hδ'0 : 0 < δ' := half_pos B.δ_pos
    let K : Set B.U := {z | -δ' ≤ B.E z (Fin.last (d + k)) ∧ B.E z (Fin.last (d + k)) ≤ B.L + δ'}
    have hK_comp : IsCompact K := by
      let IL : Set (s.M × (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : Opens ℝ)) := Set.univ ×ˢ {r | -δ' ≤ r.1 ∧ r.1 ≤ 0}
      let IR : Set (t.M × (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : Opens ℝ)) := Set.univ ×ˢ {r | B.L ≤ r.1 ∧ r.1 ≤ B.L + δ'}
      have hIL : IsCompact IL := isCompact_univ.prod (Topology.IsInducing.subtypeVal.isCompact_iff.mpr <| by
        convert isCompact_Icc (a := -δ') (b := 0) using 1
        ext r; exact ⟨fun ⟨⟨_, _⟩, hr, h⟩ => h ▸ hr, fun hr => ⟨⟨r, by have : δ' = B.δ / 2 := rfl; linarith [hr.1, B.δ_pos], by linarith [hr.2, B.δ_pos]⟩, hr, rfl⟩⟩)
      have hIR : IsCompact IR := isCompact_univ.prod (Topology.IsInducing.subtypeVal.isCompact_iff.mpr <| by
        convert isCompact_Icc (a := B.L) (b := B.L + δ') using 1
        ext r; exact ⟨fun ⟨⟨_, _⟩, hr, h⟩ => h ▸ hr, fun hr => ⟨⟨r, by linarith [hr.1, B.δ_pos], by have : δ' = B.δ / 2 := rfl; linarith [hr.2, B.δ_pos]⟩, hr, rfl⟩⟩)
      have hKL : IsCompact ((fun p => (B.leftCollar p).1) '' IL) := hIL.image (continuous_subtype_val.comp B.leftCollar.continuous)
      have hKR : IsCompact ((fun p => (B.rightCollar p).1) '' IR) := hIR.image (continuous_subtype_val.comp B.rightCollar.continuous)
      refine ((hKL.union B.slab_compact).union hKR).of_isClosed_subset
        ((isClosed_le continuous_const B.continuous_tau).inter (isClosed_le B.continuous_tau continuous_const)) fun z ⟨h1, h2⟩ => ?_
      by_cases hz0 : B.E z (Fin.last (d + k)) ≤ 0
      · left; left; have hlt : B.E z (Fin.last (d + k)) < B.δ := lt_of_le_of_lt hz0 B.δ_pos
        set p := B.leftCollar.symm ⟨z, hlt⟩
        have hp_eq : (B.leftCollar p).1 = z := congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z, hlt⟩)
        have hp_r : p.2.1 = B.E z (Fin.last (d + k)) := by rw [← hp_eq, B.leftCollar_E, snocVec_last]
        exact ⟨p, ⟨Set.mem_univ _, by linarith, by linarith⟩, hp_eq⟩
      · by_cases hzL : B.L ≤ B.E z (Fin.last (d + k))
        · right; have hgt : B.L - B.δ < B.E z (Fin.last (d + k)) := by linarith [B.δ_pos]
          set p := B.rightCollar.symm ⟨z, hgt⟩
          have hp_eq : (B.rightCollar p).1 = z := congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z, hgt⟩)
          have hp_r : p.2.1 = B.E z (Fin.last (d + k)) := by rw [← hp_eq, B.rightCollar_E, snocVec_last]
          exact ⟨p, ⟨Set.mem_univ _, by linarith, by linarith⟩, hp_eq⟩
        · left; right; exact ⟨le_of_not_ge hz0, le_of_not_ge hzL⟩
    let Kclean : Set B.U := {z | B.E z (Fin.last (d + k)) ≤ δ' ∨ B.L - δ' ≤ B.E z (Fin.last (d + k))}
    have hKclean : IsClosed Kclean :=
      (isClosed_le B.continuous_tau continuous_const).union (isClosed_le continuous_const B.continuous_tau)
    have hclean : ∀ z ∈ Kclean, B.lift.lift z ∈ Set.range (spinMultHom k N hmm').toFun := fun z hz => by
      rcases hz with hL | hR
      · have hlt : B.E z (Fin.last (d + k)) < B.δ := by dsimp [δ'] at hL; linarith [B.δ_pos]
        set p := B.leftCollar.symm ⟨z, hlt⟩
        have hp_eq : (B.leftCollar p).1 = z := congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z, hlt⟩)
        exact ⟨s.lift.lift p.1, (B.leftCollar_lift p.1 p.2).symm.trans (congrArg B.lift.lift hp_eq)⟩
      · have hgt : B.L - B.δ < B.E z (Fin.last (d + k)) := by dsimp [δ'] at hR; linarith [B.δ_pos]
        set p := B.rightCollar.symm ⟨z, hgt⟩
        have hp_eq : (B.rightCollar p).1 = z := congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z, hgt⟩)
        exact ⟨t.lift.lift p.1, (B.rightCollar_lift p.1 p.2).symm.trans (congrArg B.lift.lift hp_eq)⟩
    obtain ⟨H, _, hHmap, hHclean, hHrng⟩ := exists_spinLift_deform_to_sub hmm' hdim B.lift.lift (K := K) (K_clean := Kclean) hK_comp hKclean hclean
    let B' := B.shrinkDelta δ' hδ'0 (half_le_self B.δ_pos.le)
    have hU'K : ∀ z : B'.U, z.1 ∈ K := fun z => ⟨le_of_lt z.2.1, le_of_lt z.2.2⟩
    let lift' : NormalThetaStructure (spinStructure k N m)
        ⟨bordismNormalGaussMap d B'.E B'.E_imm (by omega), continuous_bordismNormalGaussMap B'.E_smooth B'.E_imm (by omega)⟩ :=
      ⟨⟨fun z => eM.symm ⟨H (1, ⟨z.1, hU'K z⟩), hHrng ⟨z.1, hU'K z⟩⟩,
          eM.symm.continuous.comp (Continuous.subtype_mk (H.continuous.comp (continuous_const.prodMk
            (Continuous.subtype_mk continuous_subtype_val _))) _)⟩,
        fun z => by
          have heq : (spinMultHom k N hmm').toFun (eM.symm ⟨H (1, ⟨z.1, hU'K z⟩), hHrng ⟨z.1, hU'K z⟩⟩) =
              H (1, ⟨z.1, hU'K z⟩) := congrArg Subtype.val (eM.apply_symm_apply _)
          have hm := (spinMultHom k N hmm').map_comp (eM.symm ⟨H (1, ⟨z.1, hU'K z⟩), hHrng ⟨z.1, hU'K z⟩⟩)
          rw [heq, hHmap 1 ⟨z.1, hU'K z⟩] at hm; exact hm.symm.trans (B'.lift.map_lift z)⟩
    exact ThetaBordismGroup.sound ⟨{
      L := B'.L, L_pos := B'.L_pos, δ := B'.δ, δ_pos := B'.δ_pos, δ_lt := B'.δ_lt
      U := B'.U, E := B'.E, E_smooth := B'.E_smooth, E_inj := B'.E_inj, E_imm := B'.E_imm
      tau_bounds := B'.tau_bounds, slab_compact := B'.slab_compact
      leftCollar := B'.leftCollar, rightCollar := B'.rightCollar
      leftCollar_E := B'.leftCollar_E, rightCollar_E := B'.rightCollar_E
      F := B'.F, leftCollar_F := B'.leftCollar_F, rightCollar_F := B'.rightCollar_F, lift := lift'
      leftCollar_lift := fun x r => spinMultHom_injective k N hmm' <|
        (congrArg Subtype.val (eM.apply_symm_apply _)).trans <| (hHclean 1 _ (Or.inl <| by
          have h1 : B'.E (B'.leftCollar (x, r)).1 (Fin.last (d + k)) = r.1 := by rw [B'.leftCollar_E x r, snocVec_last]
          exact le_of_lt (h1 ▸ r.2.2))).trans (B'.leftCollar_lift x r)
      rightCollar_lift := fun y r => spinMultHom_injective k N hmm' <|
        (congrArg Subtype.val (eM.apply_symm_apply _)).trans <| (hHclean 1 _ (Or.inr <| by
          have h1 : B'.E (B'.rightCollar (y, r)).1 (Fin.last (d + k)) = r.1 := by rw [B'.rightCollar_E y r, snocVec_last]
          exact le_of_lt (h1 ▸ r.2.1))).trans (B'.rightCollar_lift y r) }⟩
  · intro b; refine Quotient.inductionOn b fun s => ?_
    obtain ⟨H, hH0, hHmap, _, hHrng⟩ := exists_spinLift_deform_to_sub hmm' (by omega : d < (m + 1) * 2 ^ k)
      s.lift.lift isCompact_univ isClosed_empty (fun _ h => h.elim)
    let lift0 : NormalThetaStructure (spinStructure k N m)
        ⟨normalGaussMap d s.e s.e_imm (by omega), continuous_normalGaussMap s.e_smooth s.e_imm (by omega)⟩ :=
      ⟨⟨fun x => eM.symm ⟨H (1, ⟨x, Set.mem_univ x⟩), hHrng ⟨x, Set.mem_univ x⟩⟩,
          eM.symm.continuous.comp (Continuous.subtype_mk (H.continuous.comp (continuous_const.prodMk
            (Continuous.subtype_mk continuous_id _))) _)⟩,
        fun x => by
          have heq : (spinMultHom k N hmm').toFun (eM.symm ⟨H (1, ⟨x, Set.mem_univ x⟩), hHrng ⟨x, Set.mem_univ x⟩⟩) =
              H (1, ⟨x, Set.mem_univ x⟩) := congrArg Subtype.val (eM.apply_symm_apply _)
          have hm := (spinMultHom k N hmm').map_comp (eM.symm ⟨H (1, ⟨x, Set.mem_univ x⟩), hHrng ⟨x, Set.mem_univ x⟩⟩)
          rw [heq, hHmap 1 ⟨x, Set.mem_univ x⟩, s.lift.map_lift x] at hm; exact hm.symm⟩
    let s0 : ThetaSingularManifold d k N (by omega) (spinStructure k N m) X :=
      { M := s.M, e := s.e, e_smooth := s.e_smooth, e_inj := s.e_inj, e_imm := s.e_imm, f := s.f, lift := lift0 }
    refine ⟨ThetaBordismGroup.mk s0, (ThetaBordismGroup.sound ?_).symm⟩
    let B₀ := ThetaBordism.refl (by omega : d + k + 1 ≤ N) s
    refine ⟨{ B₀ with
      lift := ⟨⟨fun z => H (clamp01 (2 * (B₀.E z (Fin.last (d + k))) - 1 / 2), ⟨z.1.1, Set.mem_univ _⟩),
          H.continuous.comp ((continuous_clamp01.comp ((continuous_const.mul B₀.continuous_tau).sub continuous_const)).prodMk
            (Continuous.subtype_mk (continuous_fst.comp ProdOpen.toProdHomeo.continuous) _))⟩,
        fun z => (hHmap _ ⟨z.1.1, Set.mem_univ _⟩).trans (B₀.lift.map_lift z)⟩
      leftCollar_lift := fun x r => by
        change H (clamp01 (2 * (B₀.E (B₀.leftCollar (x, r)).1 (Fin.last (d + k))) - 1 / 2), ⟨x, _⟩) = s.lift.lift x
        rw [B₀.leftCollar_E, snocVec_last, clamp01_of_le_zero (by have hr : r.1 < 1 / 4 := r.2.2; linarith), hH0]
      rightCollar_lift := fun x r => by
        change H (clamp01 (2 * (B₀.E (B₀.rightCollar (x, r)).1 (Fin.last (d + k))) - 1 / 2), ⟨x, _⟩) =
          (spinMultHom k N hmm').toFun (lift0.lift x)
        have hE : B₀.E (B₀.rightCollar (x, r)).1 = snocVec (d + k) (s.e x, r.1) := B₀.rightCollar_E x r
        have hr : 3 / 4 < r.1 := by have h := r.2.1; change (1 : ℝ) - 1 / 4 < r.1 at h; linarith
        rw [hE, snocVec_last, clamp01_of_one_le (by linarith)]
        exact (congrArg Subtype.val (eM.apply_symm_apply ⟨H (1, ⟨x, Set.mem_univ x⟩), hHrng ⟨x, Set.mem_univ x⟩⟩)).symm }⟩

/-- Additive equivalence `Ω_d^{Spin(k, N, m)}(X) ≃+ Ω_d^{Spin(k, N, m')}(X)` for `m ≤ m'` and
`d + 1 < (m + 1) * 2 ^ k`. -/
def spinBordismMultEquiv {d k N m m' : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hmm' : m ≤ m') (hdim : d + 1 < (m + 1) * 2 ^ k) (X : Type*) [TopologicalSpace X] :
    ThetaBordismGroup d k N h2 hN2 (spinStructure k N m) X ≃+
      ThetaBordismGroup d k N h2 hN2 (spinStructure k N m') X :=
  AddEquiv.ofBijective (ThetaBordismGroup.changeStructure (spinMultHom k N hmm'))
    (spinBordismMult_bijective h2 hN2 hmm' hdim X)

/-- Concrete non-vacuous sanity check: `spinBordismMultEquiv` is an isomorphism at
`(d = 0, k = 2, N = 4, m = 0, m' = 1)`. -/
theorem spinorPerturbation_sanity :
    Function.Bijective (spinBordismMultEquiv (d := 0) (k := 2) (N := 4) (m := 0) (m' := 1)
      (by omega) (by omega) (by omega) (by norm_num) PUnit.{1}) :=
  (spinBordismMultEquiv _ _ _ _ _).bijective

end MultiplicityStability

end SymmetryPhysics.Topology.GeometricBordism.Theta
