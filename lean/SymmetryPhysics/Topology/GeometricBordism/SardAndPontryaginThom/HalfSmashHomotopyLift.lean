/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.KatoGrassmannianLift
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlabBase
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ZeroSectionTransversality

/-!
# Universal Homotopy Lifting and Zero-Section Transversality in `HalfSmash X (Mθ θ)`

Combines Kato's `SO(N)` homotopy lifting (`KatoGrassmannianLift.lean`) with the relative smooth
approximation and transversality theorems in `MO(k, N)` (`SmoothApproxBundle.lean`,
`ZeroSectionTransversality.lean`) to prove:

1. `exists_halfSmash_homotopy_lift`: any compactly-supported homotopy `H : I × E → MO(k, N)`
   starting at `halfSmashToMO ∘ f` and staying inside `openDiskMO k N 1` on `I × K_supp` lifts
   to a continuous homotopy `H' : I × E → HalfSmash X (Mθ θ)` fixing `K_suppᶜ` and every point
   where `H` is constant.
2. `thetaBordism_of_vertical_lift_homotopy`: vertically homotopic `θ`-lifts on the same manifold
   are collared `θ`-bordant via a cylinder.
3. `exists_theta_transverse_approx` and `exists_theta_transverse_homotopy`: absolute and collared
   homotopy zero-section transversality lifted into `HalfSmash X (Mθ θ)` for every
   `[SOEquivariantStructure θ]` and every topological space `X`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Universal Compactly-Supported Homotopy Lift & Cylinder `θ`-Bordism -/

section HomotopyLiftAndCylinder

/-- **Universal compactly-supported homotopy lifting theorem into `HalfSmash X (Mθ θ)`:**
any homotopy `H : I × E → MO(k, N)` starting at `halfSmashToMO ∘ f`, constant outside compact
`K_supp`, and staying inside `openDiskMO k N 1` on `I × K_supp` lifts to `HalfSmash X (Mθ θ)`. -/
theorem exists_halfSmash_homotopy_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k N : ℕ} {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (f : C(E, HalfSmash X (Mθ θ) (mthetaBase θ)))
    (H : C(unitInterval × E, MO k N)) {K_supp : Set E}
    (hK_compact : IsCompact K_supp)
    (hH0 : ∀ x, H (0, x) = halfSmashToMO X θ (f x))
    (hHout : ∀ t x, x ∉ K_supp → H (t, x) = halfSmashToMO X θ (f x))
    (hHdisk : ∀ t x, x ∈ K_supp → H (t, x) ∈ openDiskMO k N 1) :
    ∃ H' : C(unitInterval × E, HalfSmash X (Mθ θ) (mthetaBase θ)),
      (∀ t x, halfSmashToMO X θ (H' (t, x)) = H (t, x)) ∧
      (∀ x, H' (0, x) = f x) ∧
      (∀ t x, x ∉ K_supp → H' (t, x) = f x) ∧
      (∀ x, (∀ t, H (t, x) = halfSmashToMO X θ (f x)) → ∀ t, H' (t, x) = f x) := by
  let U_H : Set E := {x : E | ∀ t : unitInterval, H (t, x) ∈ openDiskMO k N 1}
  have hUH_open : IsOpen U_H := by
    rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
    have hpre : IsOpen (H ⁻¹' openDiskMO k N 1) := (isOpen_openDiskMO le_rfl).preimage H.continuous
    obtain ⟨U', V', _, hV_open, hU'u, hxV, hsub⟩ :=
      generalized_tube_lemma isCompact_univ (isCompact_singleton (x := x₀)) hpre
        (by rintro ⟨t, x⟩ ⟨_, hx⟩; rcases mem_singleton_iff.mp hx with rfl; exact hx₀ t)
    exact mem_of_superset (hV_open.mem_nhds (hxV rfl)) fun x hx t => hsub ⟨hU'u (mem_univ t), hx⟩
  have hK_UH : K_supp ⊆ U_H := fun x hx t => hHdisk t x hx
  have hUH_f : ∀ x ∈ U_H, f x ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun x hx =>
    (halfSmashToMO_mem_openDiskMO_iff (f x)).mp (by rw [← hH0 x]; exact hx 0)
  obtain ⟨K₁, hK₁_compact, hK_int, hK₁_UH⟩ : ∃ K₁ : Set E, IsCompact K₁ ∧ K_supp ⊆ interior K₁ ∧ K₁ ⊆ U_H := by
    have hloc : ∀ x ∈ K_supp, ∃ r > 0, Metric.closedBall x r ⊆ U_H := fun x hx => by
      obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp hUH_open x (hK_UH hx)
      exact ⟨R / 2, half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hB⟩
    choose r hr hB using fun x : K_supp => hloc x.1 x.2
    obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover (fun x : K_supp => Metric.ball x.1 (r x))
      (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
    refine ⟨⋃ x ∈ s, Metric.closedBall x.1 (r x), s.isCompact_biUnion fun x _ => isCompact_closedBall _ _,
      hs.trans (interior_maximal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball)), iUnion₂_subset fun x _ => hB x⟩
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁_compact
  have hlH_cont : Continuous (fun p : unitInterval × K₁ => liftOpenDisk (hK₁_UH p.2.2 p.1)) :=
    (isOpenEmbedding_openDiskToMO k N).continuous_iff.mpr <| by
      have heq : openDiskToMO k N ∘ (fun p : unitInterval × K₁ => liftOpenDisk (hK₁_UH p.2.2 p.1)) =
          fun p => H (p.1, p.2.1) := funext fun p => openDiskToMO_liftOpenDisk _
      rw [heq]; exact H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hlf_cont : Continuous (fun x : K₁ => liftHalfSmashOpen (hUH_f x.1 (hK₁_UH x.2))) :=
    (isOpenEmbedding_openDiskToHalfSmash θ).continuous_iff.mpr <| by
      have heq : openDiskToHalfSmash X θ ∘ (fun x : K₁ => liftHalfSmashOpen (hUH_f x.1 (hK₁_UH x.2))) =
          fun x => f x.1 := funext fun x => openDiskToHalfSmash_liftHalfSmashOpen _
      rw [heq]; exact f.continuous.comp continuous_subtype_val
  let P_K : C(unitInterval × K₁, Grassmannian k N) :=
    ⟨fun p => (liftOpenDisk (hK₁_UH p.2.2 p.1)).1.1,
      continuous_fst.comp ((isInducing_tautEmbed k N).continuous.comp (continuous_subtype_val.comp hlH_cont))⟩
  let g_K : C(K₁, θ.B) :=
    ⟨fun x => (liftHalfSmashOpen (hUH_f x.1 (hK₁_UH x.2))).2.1.1,
      (Pullback.continuous_proj _ _ θ.map).comp (continuous_subtype_val.comp (continuous_snd.comp hlf_cont))⟩
  have hg_K : ∀ x : K₁, θ.map (g_K x) = P_K (0, x) := fun x => by
    have h1 := liftOpenDisk_halfSmashToMO (hUH_f x.1 (hK₁_UH x.2))
    have h2 : liftOpenDisk (hK₁_UH x.2 0) =
        liftOpenDisk ((halfSmashToMO_mem_openDiskMO_iff (f x.1)).mpr (hUH_f x.1 (hK₁_UH x.2))) := by
      apply (isOpenEmbedding_openDiskToMO k N).injective
      rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hH0 x.1]
    exact (congrArg (fun p : OpenDiskBundle k N => p.1.1) (h2.trans h1)).symm
  obtain ⟨G_K, hGK0, hGK_map, hGK_const⟩ := exists_thetaHomotopy_lift θ P_K g_K hg_K
  let Hfun : unitInterval × E → HalfSmash X (Mθ θ) (mthetaBase θ) := fun p =>
    if hx : p.2 ∈ K₁ then
      halfSmashMk (liftHalfSmashOpen (hUH_f p.2 (hK₁_UH hx))).1
        (mkMTheta (G_K (p.1, ⟨p.2, hx⟩)) (liftOpenDisk (hK₁_UH hx p.1)).1.2.1)
    else f p.2
  have hmk_eq_f : ∀ (t : unitInterval) (x : E) (hx : x ∈ K₁),
      G_K (t, ⟨x, hx⟩) = g_K ⟨x, hx⟩ → H (t, x) = halfSmashToMO X θ (f x) →
      halfSmashMk (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).1
        (mkMTheta (G_K (t, ⟨x, hx⟩)) (liftOpenDisk (hK₁_UH hx t)).1.2.1) = f x := fun t x hx hG hHt => by
    rw [hG]
    have hl_eq : liftOpenDisk (hK₁_UH hx t) =
        ⟨Bundle.Pullback.lift θ.map (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.1,
          (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.2⟩ := by
      rw [← liftOpenDisk_halfSmashToMO (hUH_f x (hK₁_UH hx))]
      apply (isOpenEmbedding_openDiskToMO k N).injective
      rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hHt]
    have hvec : (liftOpenDisk (hK₁_UH hx t)).1.2.1 =
        (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.1.2.1 :=
      congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) hl_eq
    have hgv : grProjVec (θ.map (g_K ⟨x, hx⟩)) (liftOpenDisk (hK₁_UH hx t)).1.2.1 =
        (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.1.2.1 := by
      rw [hvec]; exact grProjVec_eq_self (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.1.2.2
    have hle : ‖grProjVec (θ.map (g_K ⟨x, hx⟩)) (liftOpenDisk (hK₁_UH hx t)).1.2.1‖ ≤ 1 := by
      rw [hgv]; exact (liftHalfSmashOpen (hUH_f x (hK₁_UH hx))).2.2.le
    rw [mkMTheta_of_norm_le_one hle]
    conv_rhs => rw [← openDiskToHalfSmash_liftHalfSmashOpen (hUH_f x (hK₁_UH hx))]
    congr 1; exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hgv))))
  have hHfun_eq_f : ∀ (t : unitInterval) (x : E),
      (∀ s : unitInterval, H (s, x) = halfSmashToMO X θ (f x)) → Hfun (t, x) = f x := fun t x hconst => by
    dsimp only [Hfun]; split_ifs with hx
    · have hPc : ∀ s, P_K (s, ⟨x, hx⟩) = P_K (0, ⟨x, hx⟩) := fun s =>
        congrArg (fun q : OpenDiskBundle k N => q.1.1) ((isOpenEmbedding_openDiskToMO k N).injective (by
          rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hconst s, hH0 x]))
      exact hmk_eq_f t x hx (hGK_const ⟨x, hx⟩ hPc t) (hconst t)
    · rfl
  have hHfun_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
    by_cases hx₀ : x₀ ∈ interior K₁
    · have hc_int : ContinuousOn Hfun (Set.univ ×ˢ interior K₁) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let toK : ((Set.univ : Set unitInterval) ×ˢ interior K₁ : Set (unitInterval × E)) → K₁ :=
          fun q => ⟨q.1.2, interior_subset q.2.2⟩
        have htoK : Continuous toK := (continuous_snd.comp continuous_subtype_val).subtype_mk _
        have h1 : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ interior K₁ : Set (unitInterval × E)) =>
            (liftHalfSmashOpen (hUH_f q.1.2 (hK₁_UH (interior_subset q.2.2)))).1) :=
          continuous_fst.comp (hlf_cont.comp htoK)
        have h2 : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ interior K₁ : Set (unitInterval × E)) =>
            G_K (q.1.1, toK q)) :=
          G_K.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk htoK)
        have h3 : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ interior K₁ : Set (unitInterval × E)) =>
            (liftOpenDisk (hK₁_UH (interior_subset q.2.2) q.1.1)).1.2.1) :=
          continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
            (continuous_subtype_val.comp (hlH_cont.comp
              ((continuous_fst.comp continuous_subtype_val).prodMk htoK))))
        exact (continuous_halfSmashMk.comp (h1.prodMk ((continuous_mkMTheta θ).comp (h2.prodMk h3)))).congr
          fun q => by simp [Hfun, dif_pos (interior_subset q.2.2), toK]
      exact hc_int.continuousAt ((isOpen_univ.prod isOpen_interior).mem_nhds ⟨mem_univ _, hx₀⟩)
    · have hxK : x₀ ∉ K_supp := fun h => hx₀ (hK_int h)
      exact (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isOpen_univ.prod hK_compact.isClosed.isOpen_compl).mem_nhds
          ⟨mem_univ _, hxK⟩) fun p hp => hHfun_eq_f p.1 p.2 fun s => hHout s p.2 hp.2)
  refine ⟨⟨Hfun, hHfun_cont⟩, fun t x => ?_, fun x => ?_, fun t x hx => hHfun_eq_f t x fun s => hHout s x hx,
    fun x hc t => hHfun_eq_f t x hc⟩
  · change halfSmashToMO X θ (Hfun (t, x)) = H (t, x)
    dsimp only [Hfun]; split_ifs with hx
    · rw [halfSmashToMO_mk, thomMap_mkMTheta, hGK_map t ⟨x, hx⟩]
      exact mkMO_liftOpenDisk (hK₁_UH hx t)
    · exact (hHout t x fun h => hx (interior_subset (hK_int h))).symm
  · change Hfun (0, x) = f x
    dsimp only [Hfun]; split_ifs with hx
    · exact hmk_eq_f 0 x hx (hGK0 ⟨x, hx⟩) (hH0 x)
    · rfl

private def clampUnitI (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnitI : Continuous clampUnitI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampUnitI_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnitI t = 0 :=
  Subtype.ext (by simp [clampUnitI, min_eq_right (ht.trans zero_le_one), max_eq_left ht])

private lemma clampUnitI_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnitI t = 1 :=
  Subtype.ext (by simp [clampUnitI, min_eq_left ht])

/-- **Cylinder `θ`-bordism from a vertical lift homotopy:** if `s` and `{ s with lift := lift₁ }`
have vertically homotopic `θ`-lifts over `normalGaussMap`, they are collared `θ`-bordant. -/
def thetaBordism_of_vertical_lift_homotopy {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (lift₁ : NormalThetaStructure θ ⟨normalGaussMap n s.e s.e_imm hN, continuous_normalGaussMap s.e_smooth s.e_imm hN⟩)
    (H_B : C(unitInterval × s.M, θ.B))
    (hH0 : ∀ x, H_B (0, x) = s.lift.lift x) (hH1 : ∀ x, H_B (1, x) = lift₁.lift x)
    (hHmap : ∀ u x, θ.map (H_B (u, x)) = normalGaussMap n s.e s.e_imm hN x) :
    ThetaBordism hN1 s { s with lift := lift₁ } := by
  let B₀ := ThetaBordism.refl hN1 s
  let liftB : C(B₀.U, θ.B) :=
    ⟨fun z => H_B (clampUnitI (2 * (B₀.E z (Fin.last (n + k))) - 1 / 2), z.1.1),
      H_B.continuous.comp
        ((continuous_clampUnitI.comp
          ((continuous_const.mul ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp B₀.E_smooth.continuous)).sub
            continuous_const)).prodMk (continuous_fst.comp ProdOpen.toProdHomeo.continuous))⟩
  refine
    { L := B₀.L, L_pos := B₀.L_pos, δ := B₀.δ, δ_pos := B₀.δ_pos, δ_lt := B₀.δ_lt
      U := B₀.U, E := B₀.E, E_smooth := B₀.E_smooth, E_inj := B₀.E_inj, E_imm := B₀.E_imm
      tau_bounds := B₀.tau_bounds, slab_compact := B₀.slab_compact
      leftCollar := B₀.leftCollar, rightCollar := B₀.rightCollar
      leftCollar_E := B₀.leftCollar_E, rightCollar_E := B₀.rightCollar_E
      F := B₀.F, leftCollar_F := B₀.leftCollar_F, rightCollar_F := B₀.rightCollar_F
      lift := ⟨liftB, fun z => by
        change θ.map (H_B _) = bordismNormalGaussMap n B₀.E B₀.E_imm hN1 z
        rw [hHmap]; exact (s.lift.map_lift z.1.1).symm.trans (B₀.lift.map_lift z)⟩
      leftCollar_lift := fun x r => by
        change H_B (clampUnitI (2 * (B₀.E (B₀.leftCollar (x, r)).1 (Fin.last (n + k))) - 1 / 2),
          (B₀.leftCollar (x, r)).1.1.1) = s.lift.lift x
        rw [B₀.leftCollar_E, snocVec_last]
        have hr : r.1 < 1 / 4 := r.2.2
        rw [clampUnitI_le_zero (by linarith)]; exact hH0 x
      rightCollar_lift := fun x r => by
        change H_B (clampUnitI (2 * (B₀.E (B₀.rightCollar (x, r)).1 (Fin.last (n + k))) - 1 / 2),
          (B₀.rightCollar (x, r)).1.1.1) = lift₁.lift x
        rw [B₀.rightCollar_E, snocVec_last]
        have hr : 3 / 4 < r.1 := by have h := r.2.1; change (1 : ℝ) - 1 / 4 < r.1 at h; linarith
        rw [clampUnitI_one_le (by linarith)]; exact hH1 x }

end HomotopyLiftAndCylinder

/-! ### 2. Ball-Supported Maps & Lifted Zero-Section Transversality in `HalfSmash X (Mθ θ)` -/

section LiftedTransversality

private lemma moBase_notMem_zeroSection_hs {k N : ℕ} : moBase k N ∉ zeroSection k N := by
  rintro ⟨P, hP⟩
  have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm
  simp at h0

private lemma moBase_notMem_openDisk_hs {k N : ℕ} {r : ℝ} (hr : r ≤ 1) :
    moBase k N ∉ openDiskMO k N r := by
  rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]

/-- **Lifted Absolute Zero-Section Transversality in `HalfSmash X (Mθ θ)`:**
every `f : BallSupportedTheta m k N θ X` is ball-supportedly homotopic in `HalfSmash X (Mθ θ)` to
a map `h` whose `MO`-projection is smooth and transverse to `zeroSection k N`. -/
theorem exists_theta_transverse_approx {m k N : ℕ} {θ : TangentialStructure k N}
    [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (f : BallSupportedTheta m k N θ X) :
    ∃ h : BallSupportedTheta m k N θ X,
      h.homotopyClass = f.homotopyClass ∧
      Nonempty (TransverseZeroData h.toMO.toContinuousMap Set.univ) := by
  have hZ_sub : Set.univ ∩ f.toMO.toContinuousMap ⁻¹' zeroSection k N ⊆ Metric.closedBall 0 f.radius := by
    rintro x ⟨_, hxz⟩; by_contra hx
    have hb := f.toMO.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb)
    exact moBase_notMem_zeroSection_hs (by change f.toMO.toContinuousMap x ∈ zeroSection k N at hxz; rwa [hb] at hxz)
  obtain ⟨gO, H₁O, K₁, hK₁_c, hK₁_half, hH₁0, hH₁1, _, hH₁out, hH₁disk, ⟨Dg⟩⟩ :=
    exists_smooth_approx_mo_rel f.toMO.toContinuousMap isClosed_univ (isCompact_closedBall 0 f.radius)
      hZ_sub isOpen_empty isClosed_empty Subset.rfl (SmoothNearZeroData.empty f.toMO.toContinuousMap)
  obtain ⟨H₁, hH₁_proj, hH₁_0, hH₁_out, _⟩ :=
    exists_halfSmash_homotopy_lift f.toContinuousMap H₁O hK₁_c hH₁0 hH₁out hH₁disk
  have hH₁_ball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) f.radius →
      H₁ (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun t x hx => by
    have hxK : x ∉ K₁ := fun hk => by
      have hm : f.toMO.toContinuousMap x ∈ openDiskMO k N (1 / 2) := hK₁_half hk
      rw [f.toMO.support_ball x hx] at hm
      exact moBase_notMem_openDisk_hs (by norm_num) hm
    rw [hH₁_out t x hxK, f.support_ball x hx]
  let g : BallSupportedTheta m k N θ X :=
    ⟨⟨fun x => H₁ (1, x), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      f.radius, f.radius_pos, fun x hx => hH₁_ball 1 x hx⟩
  have hgO_eq : g.toMO.toContinuousMap = gO := by
    ext x; exact (hH₁_proj 1 x).trans (hH₁1 x)
  have hZ_g : Set.univ ∩ gO ⁻¹' zeroSection k N ⊆ Metric.closedBall 0 f.radius := by
    rintro x ⟨_, hxz⟩; by_contra hx
    have hb : gO x = moBase k N := by
      rw [← hgO_eq]; exact g.toMO.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb)
    exact moBase_notMem_zeroSection_hs (by change gO x ∈ zeroSection k N at hxz; rwa [hb] at hxz)
  obtain ⟨hO, H₂O, K₂, hK₂_c, hK₂_D, _, hH₂0, hH₂1, hH₂out, hH₂disk, hT⟩ :=
    exists_transverse_perturb_rel (U_tr := ∅) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))
      isClosed_univ (isCompact_closedBall 0 f.radius) hZ_g isClosed_univ isClosed_empty isClosed_empty
      (by simp) (by simp) (by simp) Dg (fun _ h => h.1.elim)
  obtain ⟨H₂, hH₂_proj, hH₂_0, hH₂_out, _⟩ :=
    exists_halfSmash_homotopy_lift g.toContinuousMap H₂O hK₂_c
      (fun x => (hH₂0 x).trans (congrArg (fun φ : C(_, _) => φ x) hgO_eq.symm))
      (fun t x hx => (hH₂out t x hx).trans (congrArg (fun φ : C(_, _) => φ x) hgO_eq.symm)) hH₂disk
  have hH₂_ball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) f.radius →
      H₂ (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun t x hx => by
    have hxK : x ∉ K₂ := fun hk => by
      have hm := Dg.mapsTo_openDisk (hK₂_D hk)
      rw [← hgO_eq, g.toMO.support_ball x hx] at hm
      exact moBase_notMem_openDisk_hs le_rfl hm
    rw [hH₂_out t x hxK, g.support_ball x hx]
  let h : BallSupportedTheta m k N θ X :=
    ⟨⟨fun x => H₂ (1, x), H₂.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      f.radius, f.radius_pos, fun x hx => hH₂_ball 1 x hx⟩
  have hhO_eq : h.toMO.toContinuousMap = hO := by
    ext x; exact (hH₂_proj 1 x).trans (hH₂1 x)
  have hgf : g.homotopyClass = f.homotopyClass :=
    (homotopyGroupClassOfBallSupport_eq_of_homotopy f.support_ball g.support_ball H₁ hH₁_0 (fun _ => rfl) hH₁_ball).symm
  have hhg : h.homotopyClass = g.homotopyClass :=
    (homotopyGroupClassOfBallSupport_eq_of_homotopy g.support_ball h.support_ball H₂ hH₂_0 (fun _ => rfl) hH₂_ball).symm
  exact ⟨h, hhg.trans hgf, hhO_eq ▸ hT⟩

/-- **Lifted Collared Homotopy Zero-Section Transversality in `HalfSmash X (Mθ θ)`:**
given a ball-supported homotopy in `HalfSmash X (Mθ θ)` between two already-transverse maps
`h₀, h₁`, produces a collared ball-supported homotopy `G : ℝ × ℝ^m → HalfSmash X (Mθ θ)` equal to
`h₀` for `t ≤ 1/16`, `h₁` for `t ≥ 15/16`, and whose `MO`-projection is transverse on `[0, 1] × ℝ^m`. -/
theorem exists_theta_transverse_homotopy {m k N : ℕ} {θ : TangentialStructure k N}
    [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {h₀ h₁ : BallSupportedTheta m k N θ X}
    (T₀ : TransverseZeroData h₀.toMO.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toMO.toContinuousMap Set.univ)
    {R : ℝ} (H : C(unitInterval × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)))
    (hH0 : ∀ x, H (0, x) = h₀.toContinuousMap x)
    (hH1 : ∀ x, H (1, x) = h₁.toContinuousMap x)
    (hHR : ∀ s x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R →
      H (s, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :
    ∃ G : C(ℝ × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)),
      (∀ t x, t ≤ 1 / 16 → G (t, x) = h₀.toContinuousMap x) ∧
      (∀ t x, 15 / 16 ≤ t → G (t, x) = h₁.toContinuousMap x) ∧
      (∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R →
        G (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) ∧
      Nonempty (TransverseZeroData ((halfSmashToMO X θ).comp G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) := by
  let τ : ℝ → unitInterval := fun t =>
    ⟨Real.smoothTransition (2 * t - 1 / 2), Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ_cont : Continuous τ := Continuous.subtype_mk
    (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)) _
  have hτ0 : ∀ t ≤ (1 / 4 : ℝ), τ t = 0 := fun t ht => Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hτ1 : ∀ t ≥ (3 / 4 : ℝ), τ t = 1 := fun t ht => Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  let F : C(ℝ × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => H (τ p.1, p.2), H.continuous.comp ((hτ_cont.comp continuous_fst).prodMk continuous_snd)⟩
  let FO : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N) := (halfSmashToMO X θ).comp F
  let D₀ := T₀.toSmoothNearZeroData; let D₁ := T₁.toSmoothNearZeroData
  let U_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 1 / 4 ∨ 3 / 4 < p.1}
  let K_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 1 / 8 ∨ 7 / 8 ≤ p.1}
  let W_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    ({p | p.1 < 1 / 4} ∩ Prod.snd ⁻¹' D₀.nbhd) ∪ ({p | 3 / 4 < p.1} ∩ Prod.snd ⁻¹' D₁.nbhd)
  have hmemL : ∀ {p : ℝ × EuclideanSpace ℝ (Fin m)}, p ∈ W_clean → p.1 < 1 / 2 → p.1 < 1 / 4 ∧ p.2 ∈ D₀.nbhd :=
    fun {p} hp hlt => hp.elim id fun ⟨hgt, _⟩ => by exfalso; change 3 / 4 < p.1 at hgt; linarith
  have hmemR : ∀ {p : ℝ × EuclideanSpace ℝ (Fin m)}, p ∈ W_clean → ¬ p.1 < 1 / 2 → 3 / 4 < p.1 ∧ p.2 ∈ D₁.nbhd :=
    fun {p} hp hge => hp.elim (fun ⟨hlt, _⟩ => by exfalso; change p.1 < 1 / 4 at hlt; linarith) id
  have hcd_piece : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {φ₀ φ₁ : EuclideanSpace ℝ (Fin m) → V}, ContDiffOn ℝ ∞ φ₀ D₀.nbhd → ContDiffOn ℝ ∞ φ₁ D₁.nbhd →
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => if p.1 < 1 / 2 then φ₀ p.2 else φ₁ p.2) W_clean :=
    fun h₀cd h₁cd p hp => by
      rcases hp with ⟨hlt, hD₀⟩ | ⟨hgt, hD₁⟩
      · exact (((h₀cd.contDiffAt (D₀.isOpen_nbhd.mem_nhds hD₀)).comp p contDiffAt_snd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds
            (by change p.1 < 1 / 2; change p.1 < 1 / 4 at hlt; linarith)) fun _ hq => if_pos hq)).contDiffWithinAt
      · exact (((h₁cd.contDiffAt (D₁.isOpen_nbhd.mem_nhds hD₁)).comp p contDiffAt_snd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (by change 1 / 2 < p.1; change 3 / 4 < p.1 at hgt; linarith)) fun _ hq => if_neg (not_lt.mpr (le_of_lt hq)))).contDiffWithinAt
  let D_clean : SmoothNearZeroData FO U_clean :=
    { nbhd := W_clean
      isOpen_nbhd := ((isOpen_lt continuous_fst continuous_const).inter (D₀.isOpen_nbhd.preimage continuous_snd)).union
        ((isOpen_lt continuous_const continuous_fst).inter (D₁.isOpen_nbhd.preimage continuous_snd))
      zero_subset := fun p ⟨hpU, hpz⟩ => by
        rcases hpU with hlt | hgt
        · left; refine ⟨hlt, D₀.zero_subset ⟨mem_univ _, ?_⟩⟩
          change halfSmashToMO X θ (H (τ p.1, p.2)) ∈ zeroSection k N at hpz
          rwa [hτ0 p.1 hlt.le, hH0] at hpz
        · right; refine ⟨hgt, D₁.zero_subset ⟨mem_univ _, ?_⟩⟩
          change halfSmashToMO X θ (H (τ p.1, p.2)) ∈ zeroSection k N at hpz
          rwa [hτ1 p.1 hgt.le, hH1] at hpz
      baseProj := fun p hp => if h : p.1 < 1 / 2 then D₀.baseProj p.2 (hmemL hp h).2 else D₁.baseProj p.2 (hmemR hp h).2
      baseEmb := fun p => if p.1 < 1 / 2 then D₀.baseEmb p.2 else D₁.baseEmb p.2
      fiberVec := fun p => if p.1 < 1 / 2 then D₀.fiberVec p.2 else D₁.fiberVec p.2
      baseEmb_eq := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [if_pos h, dif_pos h]; exact D₀.baseEmb_eq p.2 _
        · rw [if_neg h, dif_neg h]; exact D₁.baseEmb_eq p.2 _
      eq_mkMO := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [dif_pos h, if_pos h]; change halfSmashToMO X θ (H (τ p.1, p.2)) = _
          rw [hτ0 p.1 (hmemL hp h).1.le, hH0]; exact D₀.eq_mkMO p.2 _
        · rw [dif_neg h, if_neg h]; change halfSmashToMO X θ (H (τ p.1, p.2)) = _
          rw [hτ1 p.1 (hmemR hp h).1.le, hH1]; exact D₁.eq_mkMO p.2 _
      fiberVec_mem := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [dif_pos h, if_pos h]; exact D₀.fiberVec_mem p.2 _
        · rw [dif_neg h, if_neg h]; exact D₁.fiberVec_mem p.2 _
      fiberVec_norm_lt := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [if_pos h]; exact D₀.fiberVec_norm_lt p.2 (hmemL hp h).2
        · rw [if_neg h]; exact D₁.fiberVec_norm_lt p.2 (hmemR hp h).2
      contDiffOn_base := hcd_piece D₀.contDiffOn_base D₁.contDiffOn_base
      contDiffOn_fiber := hcd_piece D₀.contDiffOn_fiber D₁.contDiffOn_fiber }
  have hZ_F : (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∩ FO ⁻¹' zeroSection k N ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R := by
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hxz⟩; refine ⟨ht, ?_⟩; by_contra hx
    have hb : FO (t, x) = moBase k N := by
      change halfSmashToMO X θ (H (τ t, x)) = moBase k N
      rw [hHR (τ t) x fun hb => hx (Metric.ball_subset_closedBall hb), halfSmashToMO_basepoint]
    exact moBase_notMem_zeroSection_hs (by change FO (t, x) ∈ zeroSection k N at hxz; rwa [hb] at hxz)
  have hU_clean : IsOpen U_clean :=
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst)
  have hK_clean : IsClosed K_clean :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hKU : K_clean ⊆ U_clean := fun _ hp => hp.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
  obtain ⟨G₀O, H₁O, K₁, hK₁_c, hK₁_half, hH₁0, hH₁1, hH₁clean, hH₁out, hH₁disk, ⟨DG₀⟩⟩ :=
    exists_smooth_approx_mo_rel FO (isClosed_Icc.prod isClosed_univ)
      (isCompact_Icc.prod (isCompact_closedBall 0 R)) hZ_F hU_clean hK_clean hKU D_clean
  obtain ⟨H₁, hH₁_proj, _, hH₁_out, hH₁_const⟩ :=
    exists_halfSmash_homotopy_lift F H₁O hK₁_c hH₁0 hH₁out hH₁disk
  let G₀ : C(ℝ × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => H₁ (1, p), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG₀O_eq : (halfSmashToMO X θ).comp G₀ = G₀O := by ext p; exact (hH₁_proj 1 p).trans (hH₁1 p)
  have hG₀L : ∀ t x, t ≤ 1 / 8 → G₀ (t, x) = h₀.toContinuousMap x := fun t x ht => by
    change H₁ (1, (t, x)) = h₀.toContinuousMap x
    rw [hH₁_const (t, x) (fun s => hH₁clean s (t, x) (Or.inl ht)) 1]
    change H (τ t, x) = _; rw [hτ0 t (by linarith), hH0]
  have hG₀R : ∀ t x, 7 / 8 ≤ t → G₀ (t, x) = h₁.toContinuousMap x := fun t x ht => by
    change H₁ (1, (t, x)) = h₁.toContinuousMap x
    rw [hH₁_const (t, x) (fun s => hH₁clean s (t, x) (Or.inr ht)) 1]
    change H (τ t, x) = _; rw [hτ1 t (by linarith), hH1]
  have hG₀ball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R →
      G₀ (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun t x hx => by
    have hxK : (t, x) ∉ K₁ := fun hk => by
      have hm := hK₁_half hk
      change halfSmashToMO X θ (H (τ t, x)) ∈ openDiskMO k N (1 / 2) at hm
      rw [hHR (τ t) x hx, halfSmashToMO_basepoint] at hm
      exact moBase_notMem_openDisk_hs (by norm_num) hm
    change H₁ (1, (t, x)) = _; rw [hH₁_out 1 (t, x) hxK]; exact hHR (τ t) x hx
  let K_mid : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.Icc (3 / 32 : ℝ) (29 / 32) ×ˢ Set.univ
  let K_tr : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 3 / 32 ∨ 29 / 32 ≤ p.1}
  let U_tr : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 1 / 8 ∨ 7 / 8 < p.1}
  let K_fix : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 1 / 16 ∨ 15 / 16 ≤ p.1}
  have hZ_G₀ : (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∩ G₀O ⁻¹' zeroSection k N ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R := by
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hxz⟩; refine ⟨ht, ?_⟩; by_contra hx
    have hb : G₀O (t, x) = moBase k N := by
      rw [← hG₀O_eq]; change halfSmashToMO X θ (G₀ (t, x)) = moBase k N
      rw [hG₀ball t x fun hb => hx (Metric.ball_subset_closedBall hb), halfSmashToMO_basepoint]
    exact moBase_notMem_zeroSection_hs (by change G₀O (t, x) ∈ zeroSection k N at hxz; rwa [hb] at hxz)
  have hUtr_tr : ∀ p ∈ U_tr ∩ DG₀.nbhd, IsTransverseToZeroAt DG₀ p := by
    rintro ⟨t, x⟩ ⟨ht_tr, hpD⟩; refine ⟨hpD, fun hv0 e he w => ?_⟩
    have htr_side : ∀ {h_s : BallSupportedMO m k N} (T_s : TransverseZeroData h_s.toContinuousMap Set.univ)
        (U_s : Set (ℝ × EuclideanSpace ℝ (Fin m))), IsOpen U_s → (t, x) ∈ U_s →
        (∀ q ∈ U_s, G₀O q = h_s.toContinuousMap q.2) →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin m), fderiv ℝ (tautProjCLM e ∘ DG₀.fiberVec) (t, x) u = w :=
      fun {h_s} T_s U_s hUs htxU hEqG => by
        have hxz : h_s.toContinuousMap x ∈ zeroSection k N := by
          rw [← hEqG (t, x) htxU]; exact (DG₀.mem_zeroSection_iff hpD).mpr hv0
        have hxDs : x ∈ T_s.nbhd := T_s.zero_subset ⟨mem_univ _, hxz⟩
        have hlift_eq : ∀ q ∈ U_s ∩ DG₀.nbhd ∩ Prod.snd ⁻¹' T_s.nbhd,
            DG₀.fiberVec q = T_s.fiberVec q.2 ∧
            ∀ (hqD : q ∈ DG₀.nbhd) (hqT : q.2 ∈ T_s.nbhd), DG₀.baseProj q hqD = T_s.baseProj q.2 hqT := by
          rintro q ⟨⟨hqU, hqD⟩, hqT⟩
          have hl : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f' : E' → MO k N} {S' : Set E'}
              (D' : SmoothNearZeroData f' S') {z : E'} (hz : z ∈ D'.nbhd),
              liftOpenDisk (D'.mapsTo_openDisk hz) =
                ⟨Bundle.TotalSpace.mk (D'.baseProj z hz) ⟨D'.fiberVec z, D'.fiberVec_mem z hz⟩, D'.fiberVec_norm_lt z hz⟩ := by
            intro E' _ _ f' S' D' z hz
            apply (isOpenEmbedding_openDiskToMO k N).injective
            rw [openDiskToMO_liftOpenDisk, D'.eq_mkMO _ hz, openDiskToMO,
              mkMO_of_norm_le_one (by rw [grProjVec_eq_self (D'.fiberVec_mem _ hz)]; exact (D'.fiberVec_norm_lt _ hz).le)]
            exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (grProjVec_eq_self (D'.fiberVec_mem _ hz))))))
          have hmid : liftOpenDisk (DG₀.mapsTo_openDisk hqD) = liftOpenDisk (T_s.toSmoothNearZeroData.mapsTo_openDisk hqT) :=
            (isOpenEmbedding_openDiskToMO k N).injective (by rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hEqG q hqU])
          have htot := (hl DG₀ hqD).symm.trans (hmid.trans (hl T_s.toSmoothNearZeroData hqT))
          exact ⟨congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) htot,
            fun _ _ => congrArg (fun p : OpenDiskBundle k N => p.1.1) htot⟩
        have hP_eq := (hlift_eq (t, x) ⟨⟨htxU, hpD⟩, hxDs⟩).2 hpD hxDs
        have hv0_s : T_s.fiberVec x = 0 := by rw [← (hlift_eq (t, x) ⟨⟨htxU, hpD⟩, hxDs⟩).1, hv0]
        obtain ⟨u, hu⟩ := (T_s.transverse x (mem_univ _) hxz).2 hv0_s e (hP_eq ▸ he) w
        have hcomp_eq : (tautProjCLM e ∘ DG₀.fiberVec) =ᶠ[𝓝 (t, x)] ((tautProjCLM e ∘ T_s.fiberVec) ∘ Prod.snd) :=
          Filter.eventuallyEq_of_mem (((hUs.inter DG₀.isOpen_nbhd).inter (T_s.isOpen_nbhd.preimage continuous_snd)).mem_nhds
            ⟨⟨htxU, hpD⟩, hxDs⟩) fun q hq => congrArg (tautProjCLM e) (hlift_eq q hq).1
        have hd_s : DifferentiableAt ℝ (tautProjCLM e ∘ T_s.fiberVec) x :=
          (((tautProjCLM e).contDiff.comp_contDiffOn T_s.contDiffOn_fiber).contDiffAt
            (T_s.isOpen_nbhd.mem_nhds hxDs)).differentiableAt (by simp)
        refine ⟨(0, u), ?_⟩
        rw [hcomp_eq.fderiv_eq, (hd_s.hasFDerivAt.comp (t, x) hasFDerivAt_snd).fderiv]; simpa using hu
    rcases ht_tr with hlt | hgt
    · exact htr_side T₀ {q | q.1 < 1 / 8} (isOpen_lt continuous_fst continuous_const) hlt
        fun q hq => by rw [← hG₀O_eq]; change halfSmashToMO X θ (G₀ q) = _; rw [hG₀L q.1 q.2 hq.le]; rfl
    · exact htr_side T₁ {q | 7 / 8 < q.1} (isOpen_lt continuous_const continuous_fst) hgt
        fun q hq => by rw [← hG₀O_eq]; change halfSmashToMO X θ (G₀ q) = _; rw [hG₀R q.1 q.2 hq.le]; rfl
  have hK_mid_cl : IsClosed K_mid := isClosed_Icc.prod isClosed_univ
  have hK_tr_cl : IsClosed K_tr :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hK_fix_cl : IsClosed K_fix :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hK_cov : K_midᶜ ⊆ K_tr := fun p hp => by
      have hnot : ¬ (3 / 32 ≤ p.1 ∧ p.1 ≤ 29 / 32) := fun h => hp ⟨h, mem_univ _⟩
      rcases lt_or_ge p.1 (3 / 32) with h | h
      · exact Or.inl h.le
      · exact Or.inr (le_of_not_ge fun h2 => hnot ⟨h, h2⟩)
  have hK_tr_U : K_tr ⊆ U_tr := fun _ hp => hp.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
  have hK_fix_disj : Disjoint K_fix K_mid :=
    Set.disjoint_left.mpr fun _ hp1 hp2 => hp1.elim (fun h => by linarith [hp2.1.1]) (fun h => by linarith [hp2.1.2])
  obtain ⟨GO, H₂O, K₂, hK₂_c, hK₂_D, hK₂_disj, hH₂0, hH₂1, hH₂out, hH₂disk, hTG⟩ :=
    exists_transverse_perturb_rel (prodRealEquivEuclid m) (isClosed_Icc.prod isClosed_univ)
      (isCompact_Icc.prod (isCompact_closedBall 0 R)) hZ_G₀ hK_mid_cl hK_tr_cl hK_fix_cl
      hK_cov hK_tr_U hK_fix_disj DG₀ hUtr_tr
  obtain ⟨H₂, hH₂_proj, _, hH₂_out, _⟩ :=
    exists_halfSmash_homotopy_lift G₀ H₂O hK₂_c
      (fun p => (hH₂0 p).trans (congrArg (fun φ : C(_, _) => φ p) hG₀O_eq.symm))
      (fun s p hp => (hH₂out s p hp).trans (congrArg (fun φ : C(_, _) => φ p) hG₀O_eq.symm)) hH₂disk
  let G : C(ℝ × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => H₂ (1, p), H₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hGO_eq : (halfSmashToMO X θ).comp G = GO := by ext p; exact (hH₂_proj 1 p).trans (hH₂1 p)
  refine ⟨G, fun t x ht => ?_, fun t x ht => ?_, fun t x hx => ?_, hGO_eq.symm ▸ hTG⟩
  · change H₂ (1, (t, x)) = _
    rw [hH₂_out 1 (t, x) (Set.disjoint_left.mp hK₂_disj (Or.inl ht))]; exact hG₀L t x (by linarith)
  · change H₂ (1, (t, x)) = _
    rw [hH₂_out 1 (t, x) (Set.disjoint_left.mp hK₂_disj (Or.inr ht))]; exact hG₀R t x (by linarith)
  · have hxK : (t, x) ∉ K₂ := fun hk => by
      have hm := DG₀.mapsTo_openDisk (hK₂_D hk)
      rw [← hG₀O_eq] at hm; change halfSmashToMO X θ (G₀ (t, x)) ∈ openDiskMO k N 1 at hm
      rw [hG₀ball t x hx, halfSmashToMO_basepoint] at hm
      exact moBase_notMem_openDisk_hs le_rfl hm
    change H₂ (1, (t, x)) = _; rw [hH₂_out 1 (t, x) hxK]; exact hG₀ball t x hx

end LiftedTransversality

end SymmetryPhysics.Topology.GeometricBordism.Theta
