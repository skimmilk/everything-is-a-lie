/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomInverse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomTubeHomotopy

/-!
# Tube Expansion and Secant Linearization in `HalfSmash X (Mθ θ)`

Lifts the tubular-neighborhood radial scaling and secant linearization homotopies from `MO(k, N)`
to the half-smash space `X_+ ∧ Mθ(k, N)`:

1. `thetaLinearTubeFun`, `thetaLinearTubeFun_eq_base_outside_ball`, and
   `continuous_thetaLinearTubeFamily`: continuous 1-parameter families of linear tube maps
   `ℝ^{n+k} → X_+ ∧ Mθ`.
2. `homotopyClass_eq_zero_of_isEmpty_zeroPreimage_theta`: empty zero-preimage implies
   `h.homotopyClass = 0`.
3. `exists_theta_linearized_tube_homotopy`: homotopes a transverse ball-supported map `h` inside
   its pointed homotopy class to `thetaLinearTubeFun` with data
   `(zeroPreimageX h, zeroPreimageB h, c_scale • fderiv ℝ T_h.fiberVec)`.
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

/-! ### 1. Linear Tube Maps and Continuity in `HalfSmash X (Mθ θ)` -/

section ThetaLinearTube

/-- Linear tube map `ℝ^{n+k} → X_+ ∧ Mθ` supported inside the open `ε`-tube around `e : M → ℝ^{n+k}`. -/
def thetaLinearTubeFun {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {e : M → EuclideanSpace ℝ (Fin (n + k))}
    {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e} {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (ε : ℝ)
    (gX : M → X) (gB : M → θ.B)
    (A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin (n + k))) : HalfSmash X (Mθ θ) (mthetaBase θ) :=
  if hy : y ∈ T.nbhd then
    if ‖T.fiberVec ⟨y, hy⟩‖ < ε then
      halfSmashMk (gX (T.retract ⟨y, hy⟩))
        (mkMTheta (gB (T.retract ⟨y, hy⟩)) (A (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩)))
    else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)

lemma thetaLinearTubeFun_eq_base_outside_ball {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (ε : ℝ)
    (gX : M → X) (gB : M → θ.B)
    (A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T)) :
    thetaLinearTubeFun T ε gX gB A y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
  have hnot : y ∉ T.nbhd := fun hmem =>
    hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem)
  simp [thetaLinearTubeFun, hnot]

lemma continuous_thetaLinearTubeFamily {n k N : ℕ} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < T.radius)
    {gX : unitInterval × M → X} {gB : unitInterval × M → θ.B}
    {A : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hgX : Continuous gX) (hgB : Continuous gB) (hA : Continuous A)
    (hA_mem : ∀ s x, ∀ v ∈ normalSubspace n e x,
      (θ.map (gB (s, x))).1 *ᵥ (A (s, x) v) = (A (s, x) v : Fin N → ℝ))
    (hA_bdy : ∀ s x, ∀ v ∈ normalSubspace n e x, ε / 2 ≤ ‖v‖ → 1 ≤ ‖A (s, x) v‖) :
    Continuous (fun p : unitInterval × EuclideanSpace ℝ (Fin (n + k)) =>
      thetaLinearTubeFun T ε (fun x => gX (p.1, x)) (fun x => gB (p.1, x)) (fun x => A (p.1, x)) p.2) := by
  let H := fun p : unitInterval × EuclideanSpace ℝ (Fin (n + k)) =>
    thetaLinearTubeFun T ε (fun x => gX (p.1, x)) (fun x => gB (p.1, x)) (fun x => A (p.1, x)) p.2
  let tubeSub := {q : T.nbhd // ‖T.fiberVec q‖ < ε}
  let emb : unitInterval × tubeSub → unitInterval × EuclideanSpace ℝ (Fin (n + k)) := fun p => (p.1, p.2.1.1)
  have hemb : Topology.IsOpenEmbedding emb :=
    Topology.IsOpenEmbedding.id.prodMap (T.nbhd.isOpen.isOpenEmbedding_subtypeVal.comp
      (isOpen_lt (continuous_norm.comp T.contMDiff_fiberVec.continuous) continuous_const).isOpenEmbedding_subtypeVal)
  have hret_c : Continuous (fun p : unitInterval × tubeSub => (p.1, T.retract p.2.1)) :=
    continuous_fst.prodMk (T.contMDiff_retract.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hfv_c : Continuous (fun p : unitInterval × tubeSub => T.fiberVec p.2.1) :=
    T.contMDiff_fiberVec.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hraw_c : Continuous (H ∘ emb) := by
    refine (continuous_halfSmashMk.comp ((hgX.comp hret_c).prodMk
      ((continuous_mkMTheta θ).comp ((hgB.comp hret_c).prodMk ((hA.comp hret_c).clm_apply hfv_c))))).congr ?_
    rintro ⟨s, ⟨⟨y, hy⟩, hlt⟩⟩; symm; simp [H, emb, thetaLinearTubeFun, hy, hlt]
  have hK_closed : IsClosed (closedTubeSet n e (ε / 2)) := (isCompact_closedTubeSet T (ε / 2)).isClosed
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
  by_cases hmem : ∃ hy : y₀ ∈ T.nbhd, ‖T.fiberVec ⟨y₀, hy⟩‖ < ε
  · rcases hmem with ⟨hy₀, hlt₀⟩
    exact (hemb.continuousAt_iff (x := (s₀, ⟨⟨y₀, hy₀⟩, hlt₀⟩))).mp hraw_c.continuousAt
  · have hy₀K : y₀ ∉ closedTubeSet n e (ε / 2) := by
      rw [closedTubeSet_eq_nbhd_le T (by linarith)]; rintro ⟨hy, hle⟩; exact hmem ⟨hy, by linarith⟩
    refine (continuousAt_const (y := halfSmashBasepoint X (Mθ θ) (mthetaBase θ))).congr ?_
    filter_upwards [(isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨mem_univ _, hy₀K⟩]
      with ⟨s, y⟩ ⟨_, hyK⟩
    symm; change thetaLinearTubeFun T ε (fun x => gX (s, x)) (fun x => gB (s, x)) (fun x => A (s, x)) y = _
    unfold thetaLinearTubeFun; split_ifs with hy hlt
    · rw [mkMTheta_of_one_le_norm, halfSmashMk_base]
      rw [grProjVec_eq_self (hA_mem s (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩) (T.fiberVec_mem_normal ⟨y, hy⟩))]
      apply hA_bdy s (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩) (T.fiberVec_mem_normal ⟨y, hy⟩)
      by_contra hlt2; push Not at hlt2
      rw [closedTubeSet_eq_nbhd_le T (by linarith)] at hyK; exact hyK ⟨hy, hlt2.le⟩
    · rfl
    · rfl

/-- If `ZeroPreimage h.toMO` is empty (`1 ≤ m`), then `h.homotopyClass = 0`. -/
theorem homotopyClass_eq_zero_of_isEmpty_zeroPreimage_theta {m k N : ℕ} [Nonempty (Fin m)]
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta m k N θ X) (hEmpty : IsEmpty (ZeroPreimage h.toMO)) :
    h.homotopyClass = 0 := by
  obtain ⟨r, hr0, _, hr_miss⟩ := exists_min_disk_radius_outside
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) h.radius) fun x _ hxz => hEmpty.false ⟨x, hxz⟩
  let a : ℝ := max 1 (2 / r)
  have ha1 : 1 ≤ a := le_max_left _ _
  have har : 1 ≤ a * r := by
    have h1 : 2 / r ≤ a := le_max_right _ _
    have h2 : (2 / r) * r = 2 := div_mul_cancel₀ 2 hr0.ne'
    nlinarith
  let H : C(unitInterval × EuclideanSpace ℝ (Fin m), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => halfSmashThomScale X θ a ha1 (p.1, h.toContinuousMap p.2),
      (halfSmashThomScale X θ a ha1).continuous.comp
        (continuous_fst.prodMk (h.toContinuousMap.continuous.comp continuous_snd))⟩
  refine (homotopyGroupClassOfBallSupport_eq_of_homotopy h.support_ball (fun _ _ => rfl) H
    (fun _ => halfSmashThomScale_zero X θ a ha1 _) (fun x => ?_) (fun s x hx => by
      change halfSmashThomScale X θ a ha1 (s, h.toContinuousMap x) = _
      rw [h.support_ball x hx, halfSmashThomScale_base])).trans
    (homotopyGroupClassOfBallSupport_const_eq_zero m (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) h.radius)
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) h.radius
  · exact halfSmashThomScale_one_of_notMem_openDisk ha1 har (hr_miss x hx)
  · change halfSmashThomScale X θ a ha1 (1, h.toContinuousMap x) = _
    rw [h.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb), halfSmashThomScale_base]
    rfl

end ThetaLinearTube

/-! ### 2. Normal Tube Constants and Secant Linearization in `HalfSmash X (Mθ θ)` -/

section SecantLinearization

private lemma exists_normal_tube_constants_theta {n k N : ℕ}
    (h : BallSupportedMO (n + k) k N) (T_h : TransverseZeroData h.toContinuousMap Set.univ)
    (hNe : Nonempty (ZeroPreimage h)) :
    letI := chartedSpaceZeroPreimage h T_h
    haveI := isManifold_zeroPreimage h T_h
    ∀ T_M : TubularNeighborhood (Nat.le_add_right n k)
      (contMDiff_zeroPreimage_val h T_h) (mfderiv_zeroPreimage_val_injective h T_h),
    ∃ (c₀ ε : ℝ), 0 < c₀ ∧ 0 < ε ∧ ε < T_M.radius ∧
      (∀ (x : ZeroPreimage h), ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → _) x,
        c₀ * ‖v‖ ≤ ‖fderiv ℝ T_h.fiberVec x.1 v‖) ∧
      (∀ (x : ZeroPreimage h) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε → x.1 + w ∈ T_h.nbhd) ∧
      (∀ (x : ZeroPreimage h) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε →
        ‖fderiv ℝ T_h.fiberVec (x.1 + w) - fderiv ℝ T_h.fiberVec x.1‖ ≤ c₀ / 2) := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h; intro T_M
  let e : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k)) := Subtype.val
  have he := contMDiff_zeroPreimage_val h T_h; have himm := mfderiv_zeroPreimage_val_injective h T_h
  have hfd_cont : ContinuousOn (fun z => fderiv ℝ T_h.fiberVec z) T_h.nbhd :=
    (T_h.contDiffOn_fiber.fderiv_of_isOpen (m := ∞) T_h.isOpen_nbhd (by simp)).continuousOn
  have hfd_M_cont : Continuous (fun x : ZeroPreimage h => fderiv ℝ T_h.fiberVec x.1) :=
    hfd_cont.comp_continuous continuous_subtype_val fun x => T_h.zero_subset ⟨mem_univ _, x.2⟩
  let SN : Set (ZeroPreimage h × EuclideanSpace ℝ (Fin (n + k))) :=
    {q | q.2 ∈ normalSubspace n e q.1 ∧ ‖q.2‖ = 1}
  have hSN_compact : IsCompact SN := by
    have h1 : IsClosed {q : ZeroPreimage h × EuclideanSpace ℝ (Fin (n + k)) | q.2 ∈ normalSubspace n e q.1} := by
      simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n e _)).symm]
      exact isClosed_eq (((contMDiff_normalProj he himm).continuous.comp continuous_fst).clm_apply
        continuous_snd) continuous_snd
    exact (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) 1)).of_isClosed_subset
      (h1.inter (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const))
      fun q hq => ⟨mem_univ _, by simp [Metric.mem_closedBall, dist_zero_right, hq.2]⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ > 0, ∀ (x : ZeroPreimage h), ∀ v ∈ normalSubspace n e x,
      c₀ * ‖v‖ ≤ ‖fderiv ℝ T_h.fiberVec x.1 v‖ := by
    rcases SN.eq_empty_or_nonempty with hSN_emp | hSN_ne
    · refine ⟨1, zero_lt_one, fun x v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · exfalso; have hmem : (x, ‖v‖⁻¹ • v) ∈ SN := ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
        exact (hSN_emp ▸ hmem : _ ∈ (∅ : Set _))
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hSN_compact.exists_isMinOn hSN_ne
        (continuous_norm.comp ((hfd_M_cont.comp continuous_fst).clm_apply continuous_snd)).continuousOn
      have hc₀_pos : 0 < ‖fderiv ℝ T_h.fiberVec q₀.1.1 q₀.2‖ := norm_pos_iff.mpr fun h0 => by
        have hq0 := fderiv_fiberVec_injOn_normal q₀.1 q₀.2 hq₀_mem.1 h0
        have : (0 : ℝ) = 1 := by simpa [hq0] using hq₀_mem.2
        norm_num at this
      refine ⟨‖fderiv ℝ T_h.fiberVec q₀.1.1 q₀.2‖, hc₀_pos, fun x v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmin := hq₀_min (show (x, ‖v‖⁻¹ • v) ∈ SN from ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']⟩)
        change ‖fderiv ℝ T_h.fiberVec q₀.1.1 q₀.2‖ ≤ ‖fderiv ℝ T_h.fiberVec x.1 (‖v‖⁻¹ • v)‖ at hmin
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv)] at hmin
        have := mul_le_mul_of_nonneg_right hmin hnv.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnv.ne'] at this
  have hloc : ∀ x : ZeroPreimage h, ∃ r > 0, Metric.ball x.1 (2 * r) ⊆ T_h.nbhd ∧
      ∀ z ∈ Metric.ball x.1 (2 * r), ‖fderiv ℝ T_h.fiberVec z - fderiv ℝ T_h.fiberVec x.1‖ < c₀ / 4 := by
    intro x; have hxD := T_h.zero_subset ⟨mem_univ _, x.2⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp T_h.isOpen_nbhd x.1 hxD
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((hfd_cont.continuousAt (T_h.isOpen_nbhd.mem_nhds hxD)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0 < c₀ / 4))))
    refine ⟨min r₁ r₂ / 2, by positivity [lt_min hr₁ hr₂],
      fun z hz => hball₁ (Metric.ball_subset_ball (by linarith [min_le_left r₁ r₂]) hz),
      fun z hz => ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using
      hball₂ (Metric.ball_subset_ball (by linarith [min_le_right r₁ r₂]) hz)
  choose r_x hr_pos hr_nbhd hr_osc using hloc
  obtain ⟨s_cov, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ZeroPreimage h => Subtype.val ⁻¹' Metric.ball x.1 (r_x x))
    (fun x => Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  have hs_ne : s_cov.Nonempty := let ⟨x₀⟩ := hNe; let ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀)); ⟨x, hx⟩
  let r_min : ℝ := s_cov.inf' hs_ne r_x
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => hr_pos x
  let ε : ℝ := min (T_M.radius / 2) (r_min / 2)
  have hxw_ball : ∀ (x : ZeroPreimage h) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε →
      ∃ x₀ ∈ s_cov, x.1 ∈ Metric.ball x₀.1 (2 * r_x x₀) ∧ x.1 + w ∈ Metric.ball x₀.1 (2 * r_x x₀) :=
    fun x w hw => by
      obtain ⟨x₀, hx₀s, hxx₀⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
      have hrx₀ : r_min ≤ r_x x₀ := Finset.inf'_le r_x hx₀s
      refine ⟨x₀, hx₀s, Metric.ball_subset_ball (by linarith [hr_pos x₀]) hxx₀, ?_⟩
      rw [Metric.mem_ball]
      calc dist (x.1 + w) x₀.1 ≤ dist (x.1 + w) x.1 + dist x.1 x₀.1 := dist_triangle _ _ _
        _ = ‖w‖ + dist x.1 x₀.1 := by simp [dist_eq_norm]
        _ < r_x x₀ + r_x x₀ := add_lt_add
            (lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_right _ _) (by linarith))) (Metric.mem_ball.mp hxx₀)
        _ = 2 * r_x x₀ := by ring
  refine ⟨c₀, ε, hc₀_pos, lt_min (by linarith [T_M.radius_pos]) (by linarith),
    (min_le_left _ _).trans_lt (by linarith [T_M.radius_pos]), hc₀,
    fun x w hw => let ⟨x₀, _, _, hxw⟩ := hxw_ball x w hw; hr_nbhd x₀ hxw,
    fun x w hw => by
      obtain ⟨x₀, _, hx, hxw⟩ := hxw_ball x w hw
      have htri := norm_sub_le (fderiv ℝ T_h.fiberVec (x.1 + w) - fderiv ℝ T_h.fiberVec x₀.1)
        (fderiv ℝ T_h.fiberVec x.1 - fderiv ℝ T_h.fiberVec x₀.1)
      simp only [sub_sub_sub_cancel_right] at htri
      linarith [hr_osc x₀ (x.1 + w) hxw, hr_osc x₀ x.1 hx]⟩

/-- **Tube expansion and secant linearization in `HalfSmash X (Mθ θ)`:**
homotopes a transverse ball-supported map `h` to `thetaLinearTubeFun` with data
`(zeroPreimageX h, zeroPreimageB h, c_scale • fderiv ℝ T_h.fiberVec)` on a small `ε`-tube. -/
theorem exists_theta_linearized_tube_homotopy {n k N : ℕ}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (hNe : Nonempty (ZeroPreimage h.toMO)) :
    letI := chartedSpaceZeroPreimage h.toMO T_h
    haveI := isManifold_zeroPreimage h.toMO T_h
    ∀ T_M : TubularNeighborhood (Nat.le_add_right n k)
      (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h),
    ∃ (ε c_scale : ℝ) (_hε0 : 0 < ε) (_hε_lt : ε < T_M.radius) (_hc1 : 1 ≤ c_scale),
      (∀ (x : ZeroPreimage h.toMO),
        ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → _) x,
          ε / 2 ≤ ‖v‖ → 1 ≤ ‖(c_scale • fderiv ℝ T_h.fiberVec x.1) v‖) ∧
      ∃ (f_lin : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)))
        (hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
          f_lin y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)),
        (∀ y, f_lin y = thetaLinearTubeFun T_M ε (zeroPreimageX h) (zeroPreimageB h)
          (fun x : ZeroPreimage h.toMO => c_scale • fderiv ℝ T_h.fiberVec x.1) y) ∧
        h.homotopyClass = homotopyGroupClassOfBallSupport f_lin
          (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) (ptSupportRadius T_M) hf_supp := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h; have _ := isManifold_zeroPreimage h.toMO T_h; intro T_M
  obtain ⟨c₀, ε, hc₀_pos, hε0, hε_lt, hc₀, hball_nbhd, hball_osc⟩ :=
    exists_normal_tube_constants_theta h.toMO T_h hNe T_M
  let U_half : Set (EuclideanSpace ℝ (Fin (n + k))) :=
    Subtype.val '' {q : T_M.nbhd | ‖T_M.fiberVec q‖ < ε / 2}
  have hU_half_open : IsOpen U_half := T_M.nbhd.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt (continuous_norm.comp T_M.contMDiff_fiberVec.continuous) continuous_const)
  obtain ⟨r_out, hr_out0, _, hr_out_miss⟩ := exists_min_disk_radius_outside
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) h.radius).diff hU_half_open)
    fun y hy hxz => hy.2 ⟨⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h.toMO)⟩, by
      have h1 := T_M.val_eq_emb_add_fiberVec ⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h.toMO)⟩
      rw [T_M.retract_apply_emb (⟨y, hxz⟩ : ZeroPreimage h.toMO)] at h1
      have hfv0 : T_M.fiberVec ⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h.toMO)⟩ = 0 := by
        simpa using h1.symm
      change ‖T_M.fiberVec _‖ < ε / 2; rw [hfv0, norm_zero]; positivity, rfl⟩
  let c_scale : ℝ := max (max 1 (2 / r_out)) (2 / ((c₀ / 2) * (ε / 2)))
  have hc1 : 1 ≤ c_scale := (le_max_left _ _).trans (le_max_left _ _)
  have hcr : 1 ≤ c_scale * r_out := by
    have hle : 2 / r_out ≤ c_scale := (le_max_right _ _).trans (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hle hr_out0.le; rw [div_mul_cancel₀ 2 hr_out0.ne'] at this; linarith
  have hc_tube : 1 ≤ c_scale * ((c₀ / 2) * (ε / 2)) := by
    have hpos : 0 < (c₀ / 2) * (ε / 2) := by positivity
    have hle : 2 / ((c₀ / 2) * (ε / 2)) ≤ c_scale := le_max_right (max 1 (2 / r_out)) _
    have := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ 2 hpos.ne'] at this; linarith
  -- Open-disk lifts `hX_U : T_h.nbhd → X` and `hB_U : T_h.nbhd → θ.B`:
  have hne_U : ∀ z : T_h.nbhd, h.toContinuousMap z.1 ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
    fun z => (halfSmashToMO_mem_openDiskMO_iff _).mp (T_h.mapsTo_openDisk z.2)
  let hX_U : T_h.nbhd → X := fun z => (liftHalfSmashOpen (hne_U z)).1
  let hB_U : T_h.nbhd → θ.B := fun z => (liftHalfSmashOpen (hne_U z)).2.1.1
  have hlift_U_cont : Continuous (fun z : T_h.nbhd => liftHalfSmashOpen (hne_U z)) := by
    rw [(isOpenEmbedding_openDiskToHalfSmash θ).continuous_iff]
    exact (h.toContinuousMap.continuous.comp continuous_subtype_val).congr
      fun z => (openDiskToHalfSmash_liftHalfSmashOpen (hne_U z)).symm
  have hhX_U_cont : Continuous hX_U := continuous_fst.comp hlift_U_cont
  have hhB_U_cont : Continuous hB_U :=
    (Pullback.continuous_proj _ _ θ.map).comp (continuous_subtype_val.comp (continuous_snd.comp hlift_U_cont))
  have hlift_eq_snz : ∀ z : T_h.nbhd,
      (⟨Bundle.Pullback.lift θ.map (liftHalfSmashOpen (hne_U z)).2.1, (liftHalfSmashOpen (hne_U z)).2.2⟩ :
        OpenDiskBundle k N) =
      ⟨Bundle.TotalSpace.mk (T_h.baseProj z.1 z.2) ⟨T_h.fiberVec z.1, T_h.fiberVec_mem z.1 z.2⟩,
        T_h.fiberVec_norm_lt z.1 z.2⟩ := fun z => by
    have h1 := liftOpenDisk_halfSmashToMO (hne_U z)
    have h2 := liftOpenDisk_of_smoothNearZero T_h.toSmoothNearZeroData z.2
    have hmid : liftOpenDisk ((halfSmashToMO_mem_openDiskMO_iff (h.toContinuousMap z.1)).mpr (hne_U z)) =
        liftOpenDisk (T_h.mapsTo_openDisk z.2) :=
      (isOpenEmbedding_openDiskToMO k N).injective (by rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk]; rfl)
    exact h1.symm.trans (hmid.trans h2)
  have hhB_U_map : ∀ z : T_h.nbhd, θ.map (hB_U z) = T_h.baseProj z.1 z.2 := fun z =>
    congrArg (fun p : OpenDiskBundle k N => p.1.1) (hlift_eq_snz z)
  have hh_eq_mk : ∀ z : T_h.nbhd,
      h.toContinuousMap z.1 = halfSmashMk (hX_U z) (mkMTheta (hB_U z) (T_h.fiberVec z.1)) := fun z => by
    have hfib_eq : (liftHalfSmashOpen (hne_U z)).2.1.2.1 = T_h.fiberVec z.1 :=
      congrArg (fun p : OpenDiskBundle k N => p.1.2.1) (hlift_eq_snz z)
    have hgv : grProjVec (θ.map (hB_U z)) (T_h.fiberVec z.1) = T_h.fiberVec z.1 := by
      rw [hhB_U_map z]; exact grProjVec_eq_self (T_h.fiberVec_mem z.1 z.2)
    have hle : ‖grProjVec (θ.map (hB_U z)) (T_h.fiberVec z.1)‖ ≤ 1 := by
      rw [hgv]; exact (T_h.fiberVec_norm_lt z.1 z.2).le
    rw [← openDiskToHalfSmash_liftHalfSmashOpen (hne_U z), mkMTheta_of_norm_le_one hle]
    exact congrArg (halfSmashMk (hX_U z)) (congrArg thomMk (Subtype.ext
      (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (hfib_eq.trans hgv.symm))))))
  -- Step A: radial scaling via `halfSmashThomScale`
  let H₁ : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => halfSmashThomScale X θ c_scale hc1 (p.1, h.toContinuousMap p.2),
      (halfSmashThomScale X θ c_scale hc1).continuous.comp
        (continuous_fst.prodMk (h.toContinuousMap.continuous.comp continuous_snd))⟩
  let h₁ : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => H₁ (1, y), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hh₁_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) h.radius,
      h₁ y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun y hy => by
    change halfSmashThomScale X θ c_scale hc1 (1, h.toContinuousMap y) = _
    rw [h.support_ball y hy, halfSmashThomScale_base]
  have hh_eq_h₁ : h.homotopyClass = homotopyGroupClassOfBallSupport h₁
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) h.radius hh₁_supp :=
    homotopyGroupClassOfBallSupport_eq_of_homotopy h.support_ball hh₁_supp H₁
      (fun y => halfSmashThomScale_zero X θ c_scale hc1 _) (fun _ => rfl) (R := h.radius)
      (fun s y hy => by change halfSmashThomScale X θ c_scale hc1 (s, h.toContinuousMap y) = _; rw [h.support_ball y hy, halfSmashThomScale_base])
  -- Secant bounds along normal fibers:
  have hmem_sec : ∀ (t : unitInterval) (x : ZeroPreimage h.toMO)
      (v : EuclideanSpace ℝ (Fin (n + k))) (hv : ‖v‖ ≤ ε),
      (θ.map (hB_U ⟨x.1 + (t : ℝ) • v, hball_nbhd x _ (norm_smul_le_of_Icc t.2.1 t.2.2 hv)⟩)).1 *ᵥ
        secantVec T_h.fiberVec (t : ℝ) x.1 v = (secantVec T_h.fiberVec (t : ℝ) x.1 v : Fin N → ℝ) := fun t x v hv => by
    rw [hhB_U_map]
    by_cases ht0 : (t : ℝ) = 0
    · simp only [secantVec, ht0, ↓reduceIte, zero_smul, add_zero]
      exact fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData (T_h.zero_subset ⟨mem_univ _, x.2⟩)
        ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2) v
    · simp only [secantVec, ht0, ↓reduceIte]
      change _ *ᵥ ((t : ℝ)⁻¹ • (T_h.fiberVec (x.1 + (t : ℝ) • v) : Fin N → ℝ)) = _
      rw [Matrix.mulVec_smul, T_h.fiberVec_mem _ _]; rfl
  have hbdy_sec : ∀ (t : unitInterval) (x : ZeroPreimage h.toMO) (v : EuclideanSpace ℝ (Fin (n + k))),
      v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → _) x → ε / 2 ≤ ‖v‖ → ‖v‖ ≤ ε →
      1 ≤ c_scale * ‖secantVec T_h.fiberVec (t : ℝ) x.1 v‖ := fun t x v hv hge hle => by
    have hnorm_ge : (c₀ / 2) * ‖v‖ ≤ ‖secantVec T_h.fiberVec (t : ℝ) x.1 v‖ := by
      by_cases ht0 : (t : ℝ) = 0
      · simp only [secantVec, ht0, ↓reduceIte]; nlinarith [hc₀ x v hv, hc₀_pos, norm_nonneg v]
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hsec : ‖secantVec T_h.fiberVec (t : ℝ) x.1 v - fderiv ℝ T_h.fiberVec x.1 v‖ ≤ (c₀ / 2) * ‖v‖ := by
          simp only [secantVec, ht0, ↓reduceIte]
          exact mvi_secant_sub_bound T_h.isOpen_nbhd T_h.contDiffOn_fiber ht_pos
            (fderiv ℝ T_h.fiberVec x.1)
            (fun u hu => by
              rw [smul_smul]; exact hball_nbhd x _ (norm_smul_le_of_Icc (mul_nonneg hu.1 t.2.1)
                (mul_le_one₀ hu.2 t.2.1 t.2.2) hle))
            ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2)
            (fun u hu => by
              rw [smul_smul]; exact hball_osc x _ (norm_smul_le_of_Icc (mul_nonneg hu.1 t.2.1)
                (mul_le_one₀ hu.2 t.2.1 t.2.2) hle))
        have htri := norm_sub_norm_le (fderiv ℝ T_h.fiberVec x.1 v) (secantVec T_h.fiberVec (t : ℝ) x.1 v)
        rw [norm_sub_rev] at htri; linarith [hc₀ x v hv]
    have h1 : (c₀ / 2) * (ε / 2) ≤ ‖secantVec T_h.fiberVec (t : ℝ) x.1 v‖ :=
      le_trans (mul_le_mul_of_nonneg_left hge (by linarith)) hnorm_ge
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ c_scale)]
  have hA_bdy : ∀ (x : ZeroPreimage h.toMO), ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → _) x,
      ε / 2 ≤ ‖v‖ → 1 ≤ ‖(c_scale • fderiv ℝ T_h.fiberVec x.1) v‖ := fun x v hv hge => by
    change 1 ≤ ‖c_scale • fderiv ℝ T_h.fiberVec x.1 v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : (c₀ / 2) * (ε / 2) ≤ ‖fderiv ℝ T_h.fiberVec x.1 v‖ :=
      le_trans (mul_le_mul_of_nonneg_left hge (by linarith)) (by nlinarith [hc₀ x v hv, hc₀_pos, norm_nonneg v])
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ c_scale)]
  -- Step B: secant tube homotopy in `HalfSmash X (Mθ θ)`
  let H₂_fun : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → HalfSmash X (Mθ θ) (mthetaBase θ) :=
    fun p =>
      if hy : p.2 ∈ T_M.nbhd then
        if hlt : ‖T_M.fiberVec ⟨p.2, hy⟩‖ < ε then
          let z_pt : T_h.nbhd := ⟨(T_M.retract ⟨p.2, hy⟩).1 + (1 - (p.1 : ℝ)) • T_M.fiberVec ⟨p.2, hy⟩,
            hball_nbhd _ _ (norm_smul_le_of_Icc (sub_nonneg.mpr p.1.2.2) (by linarith [p.1.2.1]) hlt.le)⟩
          halfSmashMk (hX_U z_pt) (mkMTheta (hB_U z_pt)
            (c_scale • secantVec T_h.fiberVec (1 - (p.1 : ℝ)) (T_M.retract ⟨p.2, hy⟩).1 (T_M.fiberVec ⟨p.2, hy⟩)))
        else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
      else halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  have hH₂_cont : Continuous H₂_fun := by
    let tubeSub := {q : T_M.nbhd // ‖T_M.fiberVec q‖ < ε}
    let emb : unitInterval × tubeSub → unitInterval × EuclideanSpace ℝ (Fin (n + k)) := fun p => (p.1, p.2.1.1)
    have hemb : Topology.IsOpenEmbedding emb :=
      Topology.IsOpenEmbedding.id.prodMap (T_M.nbhd.isOpen.isOpenEmbedding_subtypeVal.comp
        (isOpen_lt (continuous_norm.comp T_M.contMDiff_fiberVec.continuous) continuous_const).isOpenEmbedding_subtypeVal)
    let rx : tubeSub → EuclideanSpace ℝ (Fin (n + k)) := fun q => (T_M.retract q.1).1
    let fv : tubeSub → EuclideanSpace ℝ (Fin (n + k)) := fun q => T_M.fiberVec q.1
    have hrx_c : Continuous rx := continuous_subtype_val.comp (T_M.contMDiff_retract.continuous.comp continuous_subtype_val)
    have hfv_c : Continuous fv := T_M.contMDiff_fiberVec.continuous.comp continuous_subtype_val
    have hseg : ∀ (q : tubeSub) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → rx q + s • fv q ∈ T_h.nbhd :=
      fun q s hs => hball_nbhd _ _ (norm_smul_le_of_Icc hs.1 hs.2 q.2.le)
    let zmap : unitInterval × tubeSub → T_h.nbhd := fun p =>
      ⟨rx p.2 + (1 - (p.1 : ℝ)) • fv p.2, hseg p.2 (1 - (p.1 : ℝ)) ⟨sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩⟩
    have hzmap_c : Continuous zmap :=
      ((hrx_c.comp continuous_snd).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hfv_c.comp continuous_snd))).subtype_mk _
    have hsec_c := continuous_secantVec_on_tube T_h.isOpen_nbhd T_h.contDiffOn_fiber hrx_c hfv_c hseg
      fun q => (T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, (T_M.retract q.1).2⟩)).mp (T_M.retract q.1).2
    have hraw_c : Continuous (H₂_fun ∘ emb) := by
      refine (continuous_halfSmashMk.comp ((hhX_U_cont.comp hzmap_c).prodMk
        ((continuous_mkMTheta θ).comp ((hhB_U_cont.comp hzmap_c).prodMk (hsec_c.const_smul c_scale))))).congr ?_
      rintro ⟨s, ⟨⟨y, hy⟩, hlt⟩⟩; symm; simp [H₂_fun, emb, zmap, rx, fv, hy, hlt]
    have hK_closed : IsClosed (closedTubeSet n (Subtype.val : ZeroPreimage h.toMO → _) (ε / 2)) :=
      (isCompact_closedTubeSet T_M (ε / 2)).isClosed
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
    by_cases hmem : ∃ hy : y₀ ∈ T_M.nbhd, ‖T_M.fiberVec ⟨y₀, hy⟩‖ < ε
    · rcases hmem with ⟨hy₀, hlt₀⟩
      exact (hemb.continuousAt_iff (x := (s₀, ⟨⟨y₀, hy₀⟩, hlt₀⟩))).mp hraw_c.continuousAt
    · have hy₀K : y₀ ∉ closedTubeSet n (Subtype.val : ZeroPreimage h.toMO → _) (ε / 2) := by
        rw [closedTubeSet_eq_nbhd_le T_M (by linarith)]; rintro ⟨hy, hle⟩; exact hmem ⟨hy, by linarith⟩
      refine (continuousAt_const (y := halfSmashBasepoint X (Mθ θ) (mthetaBase θ))).congr ?_
      filter_upwards [(isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨mem_univ _, hy₀K⟩]
        with ⟨s, y⟩ ⟨_, hyK⟩
      symm; dsimp only [H₂_fun]; split_ifs with hy hlt
      · rw [mkMTheta_of_one_le_norm, halfSmashMk_base]
        let t : unitInterval := ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2, by linarith [s.2.1]⟩
        rw [grProjVec_smul, grProjVec_eq_self (hmem_sec t _ _ hlt.le),
          norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        apply hbdy_sec t _ _ (T_M.fiberVec_mem_normal ⟨y, hy⟩) _ hlt.le
        by_contra hlt2; push Not at hlt2
        rw [closedTubeSet_eq_nbhd_le T_M (by linarith)] at hyK; exact hyK ⟨hy, hlt2.le⟩
      · rfl
      · rfl
  let H₂ : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨H₂_fun, hH₂_cont⟩
  let f_lin : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => H₂ (1, y), H₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf_eq : ∀ y, f_lin y = thetaLinearTubeFun T_M ε (zeroPreimageX h) (zeroPreimageB h)
      (fun x : ZeroPreimage h.toMO => c_scale • fderiv ℝ T_h.fiberVec x.1) y := fun y => by
    change H₂_fun (1, y) = _; unfold thetaLinearTubeFun; dsimp only [H₂_fun]; split_ifs with hy hlt
    · have hz_eq : ∀ hm, (⟨(T_M.retract ⟨y, hy⟩).1 + (1 - ((1 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩,
          hm⟩ : T_h.nbhd) =
          ⟨(T_M.retract ⟨y, hy⟩).1, T_h.zero_subset ⟨mem_univ _, (T_M.retract ⟨y, hy⟩).2⟩⟩ := fun _ => by
        apply Subtype.ext; simp
      have hXeq : ∀ hm, hX_U ⟨(T_M.retract ⟨y, hy⟩).1 + (1 - ((1 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩, hm⟩ =
          zeroPreimageX h (T_M.retract ⟨y, hy⟩) := fun hm => by rw [hz_eq hm]; rfl
      have hBeq : ∀ hm, hB_U ⟨(T_M.retract ⟨y, hy⟩).1 + (1 - ((1 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩, hm⟩ =
          zeroPreimageB h (T_M.retract ⟨y, hy⟩) := fun hm => by rw [hz_eq hm]; rfl
      rw [hXeq, hBeq]; simp [secantVec]
    · rfl
    · rfl
  have hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
      f_lin y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun y hy => by
    rw [hf_eq]; exact thetaLinearTubeFun_eq_base_outside_ball T_M ε _ _ _ hy
  have hout : ∀ y, (¬ ∃ hy : y ∈ T_M.nbhd, ‖T_M.fiberVec ⟨y, hy⟩‖ < ε / 2) →
      h₁ y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun y hy => by
    change halfSmashThomScale X θ c_scale hc1 (1, h.toContinuousMap y) = _
    by_cases hball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) h.radius
    · refine halfSmashThomScale_one_of_notMem_openDisk hc1 hcr (hr_out_miss y ⟨hball, ?_⟩)
      rintro ⟨⟨z, hz⟩, hlt_z, rfl⟩; exact hy ⟨hz, hlt_z⟩
    · rw [h.support_ball y fun hb => hball (Metric.ball_subset_closedBall hb), halfSmashThomScale_base]
  have hH₂_0 : ∀ y, H₂ (0, y) = h₁ y := fun y => by
    change H₂_fun (0, y) = h₁ y; dsimp only [H₂_fun]; split_ifs with hy hlt
    · have hy_eq : (T_M.retract ⟨y, hy⟩).1 + (1 - ((0 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩ = y := by
        simpa using (T_M.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm
      have hyU : y ∈ T_h.nbhd := by rw [← hy_eq]; exact hball_nbhd _ _ (by simp [hlt.le])
      have hz_eq : ∀ hm, (⟨(T_M.retract ⟨y, hy⟩).1 + (1 - ((0 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩,
          hm⟩ : T_h.nbhd) = ⟨y, hyU⟩ := fun _ => Subtype.ext hy_eq
      have hsec1 : secantVec T_h.fiberVec (1 - ((0 : unitInterval) : ℝ)) (T_M.retract ⟨y, hy⟩).1
          (T_M.fiberVec ⟨y, hy⟩) = T_h.fiberVec y := by
        simp only [secantVec, Set.Icc.coe_zero, sub_zero, one_ne_zero, ↓reduceIte, inv_one, one_smul]
        congr 1; exact (T_M.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm
      rw [hz_eq, hsec1]
      change _ = halfSmashThomScale X θ c_scale hc1 (1, h.toContinuousMap y)
      rw [hh_eq_mk ⟨y, hyU⟩, halfSmashThomScale_one_mkMTheta hc1 (hX_U ⟨y, hyU⟩)
        (by rw [hhB_U_map]; exact T_h.fiberVec_mem y hyU) (T_h.fiberVec_norm_lt y hyU)]
    · exact (hout y fun ⟨hy', hlt'⟩ => hlt (lt_trans hlt' (by linarith))).symm
    · exact (hout y fun ⟨hy', _⟩ => hy hy').symm
  have hH₂_R : ∀ (s : unitInterval) (y : EuclideanSpace ℝ (Fin (n + k))),
      y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (max h.radius (ptSupportRadius T_M)) →
      H₂ (s, y) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
    intro s y hy
    have hnot : y ∉ T_M.nbhd := fun hmem =>
      hy (Metric.ball_subset_ball (le_max_right _ _) ((Classical.choose_spec (exists_ball_bound_nbhd T_M)).2 y hmem))
    change H₂_fun (s, y) = _; dsimp only [H₂_fun]; rw [dif_neg hnot]
  refine ⟨ε, c_scale, hε0, hε_lt, hc1, hA_bdy, f_lin, hf_supp, hf_eq, ?_⟩
  exact hh_eq_h₁.trans
    (homotopyGroupClassOfBallSupport_eq_of_homotopy hh₁_supp hf_supp H₂ hH₂_0 (fun _ => rfl) hH₂_R)

end SecantLinearization

end SymmetryPhysics.Topology.GeometricBordism.Theta
