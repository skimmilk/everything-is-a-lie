/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomTubeScale
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ZeroPreimageManifold

/-!
# Tube Expansion and Linearization Homotopy for `ZeroPreimage h`

Specializes the radial scaling and secant linearization machinery of `PontryaginThomTubeScale.lean`
to a ball-supported map `h : ℝ^{n+k} → MO(k, N)` transverse to the zero section (witnessed by
`T_h : TransverseZeroData h.toContinuousMap Set.univ`):

1. `homotopyClass_eq_zero_of_isEmpty_zeroPreimage`: if `ZeroPreimage h` is empty, `h` is
   nullhomotopic in `π_{n+k}(MO(k, N))`.
2. Normal derivative properties along `ZeroPreimage h`: `fderiv_fiberVec_tangent_eq_zero`,
   `fderiv_fiberVec_injOn_normal`, and `fderiv_fiberVec_range_normal`.
3. `exists_linearized_tube_homotopy`: homotopes `h` inside its pointed homotopy class to the
   linear tube map `(g(x), c_scale • Dφ(x) v)` on a small `ε`-tube around `ZeroPreimage h`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Empty-Preimage Nullhomotopy -/

section EmptyPreimage

/-- If `h : BallSupportedMO m k N` never hits `zeroSection k N` (`1 ≤ m`), then `h.homotopyClass = 0`. -/
theorem homotopyClass_eq_zero_of_isEmpty_zeroPreimage {m k N : ℕ} [Nonempty (Fin m)]
    (h : BallSupportedMO m k N) (hEmpty : IsEmpty (ZeroPreimage h)) :
    h.homotopyClass = 0 := by
  obtain ⟨r, hr0, _, hr_miss⟩ := exists_min_disk_radius_outside
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) h.radius) fun x _ hxz => hEmpty.false ⟨x, hxz⟩
  let a : ℝ := max 1 (2 / r)
  have ha1 : 1 ≤ a := le_max_left _ _
  have har : 1 ≤ a * r := by
    have h1 : 2 / r ≤ a := le_max_right _ _
    have h2 : (2 / r) * r = 2 := div_mul_cancel₀ 2 hr0.ne'
    nlinarith
  let H : C(unitInterval × EuclideanSpace ℝ (Fin m), MO k N) :=
    ⟨fun p => thomScale k N a ha1 (p.1, h.toContinuousMap p.2),
      (thomScale k N a ha1).continuous.comp
        (continuous_fst.prodMk (h.toContinuousMap.continuous.comp continuous_snd))⟩
  refine (homotopyGroupClassOfBallSupport_eq_of_homotopy h.support_ball (fun _ _ => rfl) H
    (fun _ => thomScale_zero k N a ha1 _) (fun x => ?_) (fun s x hx => by
      change thomScale k N a ha1 (s, h.toContinuousMap x) = moBase k N
      rw [h.support_ball x hx, thomScale_base])).trans
    (homotopyGroupClassOfBallSupport_const_eq_zero m (moBase k N) h.radius)
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) h.radius
  · exact thomScale_one_of_notMem_openDisk ha1 har (hr_miss x hx)
  · change thomScale k N a ha1 (1, h.toContinuousMap x) = moBase k N
    rw [h.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb), thomScale_base]

end EmptyPreimage

/-! ### 2. Normal Derivative Properties along `ZeroPreimage h` -/

section NormalDerivative

variable {n k N : ℕ} {h : BallSupportedMO (n + k) k N}
  {T_h : TransverseZeroData h.toContinuousMap Set.univ}

/-- At any zero `x : ZeroPreimage h`, `fderiv ℝ T_h.fiberVec x.1` vanishes on `tangentSubspace`. -/
lemma fderiv_fiberVec_tangent_eq_zero (x : ZeroPreimage h)
    {u : EuclideanSpace ℝ (Fin (n + k))}
    (hu : letI := chartedSpaceZeroPreimage h T_h
      u ∈ tangentSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x) :
    fderiv ℝ T_h.fiberVec x.1 u = 0 := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h
  rcases hu with ⟨v, rfl⟩
  let c := Classical.choice (exists_zeroPreimageChartData h T_h x)
  have hxD : x.1 ∈ T_h.nbhd := T_h.zero_subset ⟨mem_univ _, x.2⟩
  have hval_md : MDifferentiableAt (𝓡 n) (𝓡 (n + k))
      (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x :=
    (contMDiff_zeroPreimage_val h T_h x).mdifferentiableAt (by simp)
  let Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    mfderiv (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x
  have hfd_val : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ((zeroPreimageChart x c).symm w).1)
      Df (zeroPreimageChart x c x) :=
    hval_md.hasMFDerivAt.2.hasFDerivAt
      (by simp [modelWithCornersSelf_coe] : range (𝓡 n) ∈ 𝓝 (extChartAt (𝓡 n) x x))
  have hdv : DifferentiableAt ℝ T_h.fiberVec x.1 :=
    (T_h.contDiffOn_fiber.contDiffAt (T_h.isOpen_nbhd.mem_nhds hxD)).differentiableAt (by simp)
  have hleft : ((zeroPreimageChart x c).symm (zeroPreimageChart x c x)).1 = x.1 :=
    congrArg Subtype.val ((zeroPreimageChart x c).left_inv c.d.mem_source)
  have hdv_at : HasFDerivAt T_h.fiberVec (fderiv ℝ T_h.fiberVec x.1)
      ((zeroPreimageChart x c).symm (zeroPreimageChart x c x)).1 := by
    rw [hleft]; exact hdv.hasFDerivAt
  have hcomp_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) =>
      T_h.fiberVec ((zeroPreimageChart x c).symm w).1)
      ((fderiv ℝ T_h.fiberVec x.1).comp Df) (zeroPreimageChart x c x) :=
    hdv_at.comp (zeroPreimageChart x c x) hfd_val
  have hnhds : {w | ((zeroPreimageChart x c).symm w).1 ∈ T_h.nbhd} ∈ 𝓝 (zeroPreimageChart x c x) :=
    hfd_val.continuousAt.preimage_mem_nhds (by rw [hleft]; exact T_h.isOpen_nbhd.mem_nhds hxD)
  have hzero : (fun w : EuclideanSpace ℝ (Fin n) => T_h.fiberVec ((zeroPreimageChart x c).symm w).1) =ᶠ[𝓝 (zeroPreimageChart x c x)]
      fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
    filter_upwards [hnhds] with w hw
    exact (T_h.mem_zeroSection_iff hw).mp ((zeroPreimageChart x c).symm w).2
  have h0 := (hcomp_fd.congr_of_eventuallyEq hzero.symm).unique
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) (zeroPreimageChart x c x))
  exact DFunLike.congr_fun h0 v

/-- At any zero `x : ZeroPreimage h`, `fderiv ℝ T_h.fiberVec x.1` is injective on `normalSubspace`. -/
lemma fderiv_fiberVec_injOn_normal (x : ZeroPreimage h) :
    letI := chartedSpaceZeroPreimage h T_h
    ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x,
      fderiv ℝ T_h.fiberVec x.1 v = 0 → v = 0 := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h
  have hxD : x.1 ∈ T_h.nbhd := T_h.zero_subset ⟨mem_univ _, x.2⟩
  have hv0 : T_h.fiberVec x.1 = 0 := (T_h.mem_zeroSection_iff hxD).mp x.2
  obtain ⟨e₀, he₀⟩ := grChart_exists_mem (T_h.baseProj x.1 hxD)
  have hsurj : Surjective (fderiv ℝ (tautProjCLM e₀ ∘ T_h.fiberVec) x.1) :=
    (T_h.transverse x.1 (mem_univ _) x.2).2 hv0 e₀ he₀
  have hdv : DifferentiableAt ℝ T_h.fiberVec x.1 :=
    (T_h.contDiffOn_fiber.contDiffAt (T_h.isOpen_nbhd.mem_nhds hxD)).differentiableAt (by simp)
  have hfd_comp : fderiv ℝ (tautProjCLM e₀ ∘ T_h.fiberVec) x.1 =
      (tautProjCLM e₀).comp (fderiv ℝ T_h.fiberVec x.1) :=
    ((tautProjCLM e₀).hasFDerivAt.comp x.1 hdv.hasFDerivAt).fderiv
  let N_x := normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x
  let L : N_x →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((tautProjCLM e₀).comp (fderiv ℝ T_h.fiberVec x.1)).toLinearMap.comp N_x.subtype
  have hL_surj : Surjective L := fun y => by
    obtain ⟨w, hw⟩ := hsurj y; rw [hfd_comp] at hw
    let T_x := tangentSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x
    refine ⟨⟨T_xᗮ.starProjection w, Submodule.starProjection_apply_mem T_xᗮ w⟩, ?_⟩
    change tautProjCLM e₀ (fderiv ℝ T_h.fiberVec x.1 (T_xᗮ.starProjection w)) = y
    rw [← hw]; change tautProjCLM e₀ (fderiv ℝ T_h.fiberVec x.1 (T_xᗮ.starProjection w)) =
      tautProjCLM e₀ (fderiv ℝ T_h.fiberVec x.1 w)
    conv_rhs => rw [← T_x.starProjection_add_starProjection_orthogonal w, map_add,
      fderiv_fiberVec_tangent_eq_zero x (Submodule.starProjection_apply_mem T_x w), zero_add]
  have hdim : Module.finrank ℝ N_x = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_normalSubspace (mfderiv_zeroPreimage_val_injective h T_h x),
      finrank_euclideanSpace_fin, Nat.add_sub_cancel_left]
  have hL_inj : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hL_surj
  intro v hv hfv0
  have h0 : L ⟨v, hv⟩ = L 0 := by
    rw [map_zero]; change tautProjCLM e₀ (fderiv ℝ T_h.fiberVec x.1 v) = 0; rw [hfv0, map_zero]
  exact congrArg Subtype.val (hL_inj h0)

/-- At any zero `x : ZeroPreimage h`, the image of `normalSubspace` under `fderiv ℝ T_h.fiberVec x.1`
is the entire tautological fiber `range (T_h.baseProj x.1 _)`. -/
lemma fderiv_fiberVec_range_normal (x : ZeroPreimage h) (hxD : x.1 ∈ T_h.nbhd) :
    letI := chartedSpaceZeroPreimage h T_h
    ∀ w : EuclideanSpace ℝ (Fin N),
      (∃ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x,
        fderiv ℝ T_h.fiberVec x.1 v = w) ↔
      (T_h.baseProj x.1 hxD).1 *ᵥ w = (w : Fin N → ℝ) := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h
  have hv0 : T_h.fiberVec x.1 = 0 := (T_h.mem_zeroSection_iff hxD).mp x.2
  intro w; constructor
  · rintro ⟨v, _, rfl⟩; exact fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData hxD hv0 v
  · intro hw
    obtain ⟨e₀, he₀⟩ := grChart_exists_mem (T_h.baseProj x.1 hxD)
    have hsurj : Surjective (fderiv ℝ (tautProjCLM e₀ ∘ T_h.fiberVec) x.1) :=
      (T_h.transverse x.1 (mem_univ _) x.2).2 hv0 e₀ he₀
    have hdv : DifferentiableAt ℝ T_h.fiberVec x.1 :=
      (T_h.contDiffOn_fiber.contDiffAt (T_h.isOpen_nbhd.mem_nhds hxD)).differentiableAt (by simp)
    have hfd_comp : fderiv ℝ (tautProjCLM e₀ ∘ T_h.fiberVec) x.1 =
        (tautProjCLM e₀).comp (fderiv ℝ T_h.fiberVec x.1) :=
      ((tautProjCLM e₀).hasFDerivAt.comp x.1 hdv.hasFDerivAt).fderiv
    obtain ⟨u, hu⟩ := hsurj (tautProjCLM e₀ w); rw [hfd_comp] at hu
    let T_x := tangentSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x
    let v := T_xᗮ.starProjection u
    have hfv_eq : fderiv ℝ T_h.fiberVec x.1 v = fderiv ℝ T_h.fiberVec x.1 u := by
      conv_rhs => rw [← T_x.starProjection_add_starProjection_orthogonal u, map_add,
        fderiv_fiberVec_tangent_eq_zero x (Submodule.starProjection_apply_mem T_x u), zero_add]
    refine ⟨v, Submodule.starProjection_apply_mem T_xᗮ u, ?_⟩
    let fv_fib : TautFiber k N (T_h.baseProj x.1 hxD) :=
      ⟨fderiv ℝ T_h.fiberVec x.1 v, fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData hxD hv0 v⟩
    let w_fib : TautFiber k N (T_h.baseProj x.1 hxD) := ⟨w, hw⟩
    have heq : fv_fib = w_fib := by
      rw [← tautLift_tautProj e₀ he₀ fv_fib, ← tautLift_tautProj e₀ he₀ w_fib]
      exact congrArg (tautLift e₀ (T_h.baseProj x.1 hxD)) (by
        change tautProjCLM e₀ (fderiv ℝ T_h.fiberVec x.1 v) = tautProjCLM e₀ w; rw [hfv_eq]; exact hu)
    exact congrArg Subtype.val heq

end NormalDerivative

/-! ### 3. Tube Expansion and Linearization Homotopy -/

section Linearization

private lemma exists_normal_tube_constants {n k N : ℕ}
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
      fun z hz => by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hball₂ (Metric.ball_subset_ball (by linarith [min_le_right r₁ r₂]) hz)⟩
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

private lemma secantTube_homotopy_eq {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T_M : TubularNeighborhood (Nat.le_add_right n k) he himm)
    {ε c_scale R₁ : ℝ} (hε0 : 0 < ε) (hε_lt : ε < T_M.radius) (hc1 : 1 ≤ c_scale)
    {h_map : C(EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (h_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R₁, h_map y = moBase k N)
    {U : Set (EuclideanSpace ℝ (Fin (n + k)))} (hU : IsOpen U)
    {baseProj : ∀ z, z ∈ U → Grassmannian k N}
    {φ : EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin N)}
    (hbase_cont : Continuous (fun z : U => baseProj z.1 z.2))
    (hφ_cd : ContDiffOn ℝ ∞ φ U)
    (heq_mkMO : ∀ z (hz : z ∈ U), h_map z = mkMO (baseProj z hz) (φ z))
    (hφ_mem : ∀ z (hz : z ∈ U), (baseProj z hz).1 *ᵥ (φ z) = (φ z : Fin N → ℝ))
    (hφ_lt : ∀ z, z ∈ U → ‖φ z‖ < 1)
    (he_mem : ∀ x : M, e x ∈ U)
    (hball : ∀ (x : M) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε → e x + w ∈ U)
    (hφ0 : ∀ x : M, φ (e x) = 0)
    (hmem0 : ∀ (x : M) (v : EuclideanSpace ℝ (Fin (n + k))),
      (baseProj (e x) (he_mem x)).1 *ᵥ (fderiv ℝ φ (e x) v) = (fderiv ℝ φ (e x) v : Fin N → ℝ))
    (hmem : ∀ (t : unitInterval) (x : M) (v : EuclideanSpace ℝ (Fin (n + k))) (hv : ‖v‖ ≤ ε),
      (baseProj (e x + (t : ℝ) • v) (hball x ((t : ℝ) • v) (norm_smul_le_of_Icc t.2.1 t.2.2 hv))).1 *ᵥ
          secantVec φ t (e x) v = (secantVec φ t (e x) v : Fin N → ℝ))
    (hbdy : ∀ (t : unitInterval) (x : M) (v : EuclideanSpace ℝ (Fin (n + k))),
      v ∈ normalSubspace n e x → ε / 2 ≤ ‖v‖ → ‖v‖ ≤ ε → 1 ≤ c_scale * ‖secantVec φ t (e x) v‖)
    (hout : ∀ y, (¬ ∃ hy : y ∈ T_M.nbhd, ‖T_M.fiberVec ⟨y, hy⟩‖ < ε / 2) →
      thomScale k N c_scale hc1 (1, h_map y) = moBase k N)
    (hA_bdy : ∀ (x : M), ∀ v ∈ normalSubspace n e x, ε / 2 ≤ ‖v‖ → 1 ≤ ‖(c_scale • fderiv ℝ φ (e x)) v‖) :
    ∃ (f_lin : C(EuclideanSpace ℝ (Fin (n + k)), MO k N))
      (hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
        f_lin y = moBase k N),
      (∀ y, f_lin y = linearTubeFun T_M ε
        (fun x : M => baseProj (e x) (he_mem x))
        (fun x : M => c_scale • fderiv ℝ φ (e x)) y) ∧
      homotopyGroupClassOfBallSupport h_map (moBase k N) R₁ h_supp =
        homotopyGroupClassOfBallSupport f_lin (moBase k N) (ptSupportRadius T_M) hf_supp := by
  obtain ⟨H₁, hH₁_eq⟩ : ∃ H : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ p, H p = thomScale k N c_scale hc1 (p.1, h_map p.2) :=
    ⟨⟨fun p => thomScale k N c_scale hc1 (p.1, h_map p.2),
      (thomScale k N c_scale hc1).continuous.comp
        (continuous_fst.prodMk (h_map.continuous.comp continuous_snd))⟩, fun _ => rfl⟩
  obtain ⟨h₁, hh₁_eq⟩ : ∃ g : C(EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ y, g y = thomScale k N c_scale hc1 (1, h_map y) :=
    ⟨⟨fun y => H₁ (1, y), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun y => hH₁_eq (1, y)⟩
  have hh₁_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R₁, h₁ y = moBase k N :=
    fun y hy => by rw [hh₁_eq, h_supp y hy, thomScale_base]
  have hh_eq_h₁ : homotopyGroupClassOfBallSupport h_map (moBase k N) R₁ h_supp =
      homotopyGroupClassOfBallSupport h₁ (moBase k N) R₁ hh₁_supp :=
    homotopyGroupClassOfBallSupport_eq_of_homotopy h_supp hh₁_supp H₁
      (fun y => by rw [hH₁_eq, thomScale_zero])
      (fun y => by rw [hH₁_eq, hh₁_eq]) (R := R₁)
      (fun s y hy => by rw [hH₁_eq, h_supp y hy, thomScale_base])
  have hP_cont : Continuous (fun p : unitInterval × M => baseProj (e p.2) (he_mem p.2)) :=
    hbase_cont.comp ((he.continuous.comp continuous_snd).subtype_mk fun p => he_mem p.2)
  have hfd_M_cont : Continuous (fun p : unitInterval × M => fderiv ℝ φ (e p.2)) :=
    (hφ_cd.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn.comp_continuous
      (he.continuous.comp continuous_snd) fun p => he_mem p.2
  have hA_cont : Continuous (fun p : unitInterval × M => c_scale • fderiv ℝ φ (e p.2)) :=
    hfd_M_cont.const_smul c_scale
  have hf_lin_cont : Continuous (linearTubeFun T_M ε (fun x : M => baseProj (e x) (he_mem x))
      (fun x : M => c_scale • fderiv ℝ φ (e x))) :=
    (continuous_linearTubeFamily T_M hε0 hε_lt hP_cont hA_cont
      (fun _ x v _ => by
        change (baseProj (e x) (he_mem x)).1 *ᵥ (c_scale • (fderiv ℝ φ (e x) v : Fin N → ℝ)) = _
        rw [Matrix.mulVec_smul, hmem0 x v]; rfl)
      (fun _ x v hv hge => hA_bdy x v hv hge)).comp
      ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)
  obtain ⟨f_lin, hflin_eq⟩ : ∃ g : C(EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ y, g y = linearTubeFun T_M ε (fun x : M => baseProj (e x) (he_mem x))
        (fun x : M => c_scale • fderiv ℝ φ (e x)) y :=
    ⟨⟨_, hf_lin_cont⟩, fun _ => rfl⟩
  have hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
      f_lin y = moBase k N := fun y hy => by
    rw [hflin_eq]; exact linearTubeFun_eq_base_outside_ball T_M ε _ _ hy
  obtain ⟨H₂, hH₂_eq⟩ : ∃ H : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ p, H p = secantTubeFun T_M ε c_scale baseProj φ hball p :=
    ⟨⟨secantTubeFun T_M ε c_scale baseProj φ hball,
      continuous_secantTubeHomotopy T_M hε0 hε_lt (by linarith) hU hbase_cont hφ_cd hball hφ0 hmem hbdy⟩,
      fun _ => rfl⟩
  have hH₂_0 : ∀ y, H₂ (0, y) = h₁ y := fun y => by
    rw [hH₂_eq, hh₁_eq]; unfold secantTubeFun; split_ifs with hy hlt
    · have hy_eq : e (T_M.retract ⟨y, hy⟩) + (1 - ((0 : unitInterval) : ℝ)) • T_M.fiberVec ⟨y, hy⟩ = y := by
        simpa using (T_M.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm
      have hyU : y ∈ U := by rw [← hy_eq]; exact hball _ _ (by simp [hlt.le])
      have hψ1 : secantVec φ (1 - ((0 : unitInterval) : ℝ)) (e (T_M.retract ⟨y, hy⟩))
          (T_M.fiberVec ⟨y, hy⟩) = φ y := by
        simp only [secantVec, Set.Icc.coe_zero, sub_zero, one_ne_zero, ↓reduceIte, inv_one, one_smul]
        congr 1; exact (T_M.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm
      have hPeq : ∀ hm, baseProj (e (T_M.retract ⟨y, hy⟩) + (1 - ((0 : unitInterval) : ℝ)) •
          T_M.fiberVec ⟨y, hy⟩) hm = baseProj y hyU := fun _ => by congr 1
      dsimp only
      rw [hψ1, hPeq, heq_mkMO y hyU, thomScale_one_mkMO hc1 (hφ_mem y hyU) (hφ_lt y hyU)]
    · exact (hout y fun ⟨hy', hlt'⟩ => hlt (lt_trans hlt' (by linarith))).symm
    · exact (hout y fun ⟨hy', _⟩ => hy hy').symm
  have hH₂_1 : ∀ y, H₂ (1, y) = f_lin y := fun y => by
    rw [hH₂_eq, hflin_eq]; unfold secantTubeFun linearTubeFun; split_ifs with hy hlt
    · have hPeq : ∀ hm, baseProj (e (T_M.retract ⟨y, hy⟩) + (1 - ((1 : unitInterval) : ℝ)) •
          T_M.fiberVec ⟨y, hy⟩) hm = baseProj (e (T_M.retract ⟨y, hy⟩)) (he_mem _) := fun _ => by
        congr 1; simp
      have hVeq : c_scale • secantVec φ (1 - ((1 : unitInterval) : ℝ)) (e (T_M.retract ⟨y, hy⟩))
          (T_M.fiberVec ⟨y, hy⟩) = (c_scale • fderiv ℝ φ (e (T_M.retract ⟨y, hy⟩))) (T_M.fiberVec ⟨y, hy⟩) := by
        simp [secantVec]
      dsimp only
      rw [hPeq, hVeq]
    · rfl
    · rfl
  have hH₂_R : ∀ (s : unitInterval) (y : EuclideanSpace ℝ (Fin (n + k))),
      y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (max R₁ (ptSupportRadius T_M)) →
      H₂ (s, y) = moBase k N := fun s y hy => by
    have hnot : y ∉ T_M.nbhd := fun hmem =>
      hy (Metric.ball_subset_ball (le_max_right _ _) ((Classical.choose_spec (exists_ball_bound_nbhd T_M)).2 y hmem))
    rw [hH₂_eq]; simp [secantTubeFun, hnot]
  exact ⟨f_lin, hf_supp, hflin_eq,
    hh_eq_h₁.trans (homotopyGroupClassOfBallSupport_eq_of_homotopy hh₁_supp hf_supp H₂ hH₂_0 hH₂_1 hH₂_R)⟩

/-- **Tube expansion and linearization homotopy:**
For a transverse ball-supported map `h` with nonempty `M := ZeroPreimage h` and tubular
neighbourhood `T_M`, there exist `ε ∈ (0, T_M.radius)` and `c_scale ≥ 1` such that `h` is
homotopic (with bounded ball support) to the linear tube map `(g(x), c_scale • Dφ(x) v)` on the
open `ε`-tube around `M`, with fiber norm `≥ 1` whenever `ε / 2 ≤ ‖v‖`. -/
theorem exists_linearized_tube_homotopy {n k N : ℕ}
    (h : BallSupportedMO (n + k) k N)
    (T_h : TransverseZeroData h.toContinuousMap Set.univ)
    (hNe : Nonempty (ZeroPreimage h)) :
    letI := chartedSpaceZeroPreimage h T_h
    haveI := isManifold_zeroPreimage h T_h
    ∀ T_M : TubularNeighborhood (Nat.le_add_right n k)
      (contMDiff_zeroPreimage_val h T_h) (mfderiv_zeroPreimage_val_injective h T_h),
    ∃ (ε c_scale : ℝ) (_hε0 : 0 < ε) (_hε_lt : ε < T_M.radius) (_hc1 : 1 ≤ c_scale),
      (∀ (x : ZeroPreimage h),
        ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x,
          ε / 2 ≤ ‖v‖ → 1 ≤ ‖(c_scale • fderiv ℝ T_h.fiberVec x.1) v‖) ∧
      ∃ (f_lin : C(EuclideanSpace ℝ (Fin (n + k)), MO k N))
        (hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
          f_lin y = moBase k N),
        (∀ y, f_lin y = linearTubeFun T_M ε
          (fun x : ZeroPreimage h => T_h.baseProj x.1 (T_h.zero_subset ⟨mem_univ _, x.2⟩))
          (fun x : ZeroPreimage h => c_scale • fderiv ℝ T_h.fiberVec x.1) y) ∧
        h.homotopyClass = homotopyGroupClassOfBallSupport f_lin (moBase k N) (ptSupportRadius T_M) hf_supp := by
  let _ := chartedSpaceZeroPreimage h T_h; have _ := isManifold_zeroPreimage h T_h; intro T_M
  obtain ⟨c₀, ε, hc₀_pos, hε0, hε_lt, hc₀, hball_nbhd, hball_osc⟩ :=
    exists_normal_tube_constants h T_h hNe T_M
  let U_half : Set (EuclideanSpace ℝ (Fin (n + k))) :=
    Subtype.val '' {q : T_M.nbhd | ‖T_M.fiberVec q‖ < ε / 2}
  have hU_half_open : IsOpen U_half := T_M.nbhd.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt (continuous_norm.comp T_M.contMDiff_fiberVec.continuous) continuous_const)
  obtain ⟨r_out, hr_out0, _, hr_out_miss⟩ := exists_min_disk_radius_outside
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) h.radius).diff hU_half_open)
    fun y hy hxz => hy.2 ⟨⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h)⟩, by
      have h1 := T_M.val_eq_emb_add_fiberVec ⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h)⟩
      rw [T_M.retract_apply_emb (⟨y, hxz⟩ : ZeroPreimage h)] at h1
      have hfv0 : T_M.fiberVec ⟨y, T_M.mem_nbhd_of_mem_range (⟨y, hxz⟩ : ZeroPreimage h)⟩ = 0 := by
        simpa using h1.symm
      change ‖T_M.fiberVec _‖ < ε / 2; rw [hfv0, norm_zero]; positivity, rfl⟩
  let c_scale : ℝ := max (max 1 (2 / r_out)) (2 / ((c₀ / 2) * (ε / 2)))
  have hc1 : 1 ≤ c_scale := (le_max_left _ _).trans (le_max_left _ _)
  have hcr : 1 ≤ c_scale * r_out := by
    have hle : 2 / r_out ≤ c_scale := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : (2 / r_out) * r_out = 2 := div_mul_cancel₀ 2 hr_out0.ne'
    nlinarith
  have hcε : 1 ≤ c_scale * ((c₀ / 2) * (ε / 2)) := by
    have hpos : 0 < (c₀ / 2) * (ε / 2) := by positivity
    have hle : 2 / ((c₀ / 2) * (ε / 2)) ≤ c_scale := le_max_right _ _
    have h2 : (2 / ((c₀ / 2) * (ε / 2))) * ((c₀ / 2) * (ε / 2)) = 2 := div_mul_cancel₀ 2 hpos.ne'
    nlinarith
  have hψ_mem : ∀ (t : unitInterval) (x : ZeroPreimage h) (v : EuclideanSpace ℝ (Fin (n + k)))
      (hv : ‖v‖ ≤ ε),
      (T_h.baseProj (x.1 + (t : ℝ) • v) (hball_nbhd x ((t : ℝ) • v) (norm_smul_le_of_Icc t.2.1 t.2.2 hv))).1 *ᵥ
          secantVec T_h.fiberVec t x.1 v = (secantVec T_h.fiberVec t x.1 v : Fin N → ℝ) := fun t x v hv => by
    have htv_mem : x.1 + (t : ℝ) • v ∈ T_h.nbhd := hball_nbhd x ((t : ℝ) • v) (norm_smul_le_of_Icc t.2.1 t.2.2 hv)
    by_cases ht : (t : ℝ) = 0
    · simp only [secantVec, if_pos ht]
      have hPeq : T_h.baseProj (x.1 + (t : ℝ) • v) htv_mem =
          T_h.baseProj x.1 (T_h.zero_subset ⟨mem_univ _, x.2⟩) := by congr 1; simp [ht]
      rw [hPeq]; exact fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData _
        ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2) v
    · simp only [secantVec, if_neg ht]
      change _ *ᵥ ((t : ℝ)⁻¹ • (T_h.fiberVec (x.1 + (t : ℝ) • v) : Fin N → ℝ)) = _
      rw [Matrix.mulVec_smul, T_h.fiberVec_mem _ _]; rfl
  have hψ_lower : ∀ (t : unitInterval) (x : ZeroPreimage h) (v : EuclideanSpace ℝ (Fin (n + k))),
      v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → _) x → ‖v‖ ≤ ε →
      (c₀ / 2) * ‖v‖ ≤ ‖secantVec T_h.fiberVec t x.1 v‖ := fun t x v hv_norm hv_le => by
    by_cases ht : (t : ℝ) = 0
    · simp only [secantVec, if_pos ht]; nlinarith [hc₀ x v hv_norm, hc₀_pos, norm_nonneg v]
    · simp only [secantVec, if_neg ht]
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have hut_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖u • ((t : ℝ) • v)‖ ≤ ε := fun u hu => by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hu.1, abs_of_nonneg t.2.1]
        have hut : u * (t : ℝ) ≤ 1 := by nlinarith [hu.1, hu.2, t.2.1, t.2.2]
        nlinarith [hv_le, norm_nonneg v]
      have hmvi := mvi_secant_sub_bound T_h.isOpen_nbhd T_h.contDiffOn_fiber ht_pos
        (fderiv ℝ T_h.fiberVec x.1) (fun u hu => hball_nbhd x _ (hut_le u hu))
        ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2)
        (fun u hu => hball_osc x _ (hut_le u hu))
      have htri := norm_sub_norm_le (fderiv ℝ T_h.fiberVec x.1 v)
        ((t : ℝ)⁻¹ • T_h.fiberVec (x.1 + (t : ℝ) • v))
      rw [norm_sub_rev] at htri; linarith [hc₀ x v hv_norm]
  have hbase_cont : Continuous (fun z : T_h.nbhd => T_h.baseProj z.1 z.2) :=
    ((contMDiff_grEmbed k N).continuous.isClosedEmbedding (grEmbed_injective k N)).continuous_iff.mpr
      ((T_h.contDiffOn_base.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).congr
        fun z => T_h.baseEmb_eq z.1 z.2)
  have hA_bdy : ∀ (x : ZeroPreimage h), ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → _) x,
      ε / 2 ≤ ‖v‖ → 1 ≤ ‖(c_scale • fderiv ℝ T_h.fiberVec x.1) v‖ := fun x v hv hge => by
    rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h1 : (c₀ / 2) * (ε / 2) ≤ ‖fderiv ℝ T_h.fiberVec x.1 v‖ := by have := hc₀ x v hv; nlinarith [norm_nonneg v]
    nlinarith
  obtain ⟨f_lin, hf_supp, hflin_eq, heq⟩ := secantTube_homotopy_eq T_M hε0 hε_lt hc1 h.support_ball
    T_h.isOpen_nbhd hbase_cont T_h.contDiffOn_fiber T_h.eq_mkMO T_h.fiberVec_mem T_h.fiberVec_norm_lt
    (fun x : ZeroPreimage h => T_h.zero_subset ⟨mem_univ _, x.2⟩)
    hball_nbhd (fun x => (T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2)
    (fun x v => fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData
      (T_h.zero_subset ⟨mem_univ _, x.2⟩)
      ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, x.2⟩)).mp x.2) v)
    hψ_mem (fun t x v hv hge hle => by
      have hlow := hψ_lower t x v hv hle
      have h1 : (c₀ / 2) * (ε / 2) ≤ ‖secantVec T_h.fiberVec t x.1 v‖ :=
        (mul_le_mul_of_nonneg_left hge (by positivity)).trans hlow
      nlinarith)
    (fun y hy => by
      by_cases hball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) h.radius
      · exact thomScale_one_of_notMem_openDisk hc1 hcr (hr_out_miss y ⟨hball, fun ⟨⟨y', hy'⟩, hlt', heq⟩ => by
          cases heq; exact hy ⟨hy', hlt'⟩⟩)
      · rw [h.support_ball y fun hb => hball (Metric.ball_subset_closedBall hb), thomScale_base])
    hA_bdy
  exact ⟨ε, c_scale, hε0, hε_lt, hc1, hA_bdy, f_lin, hf_supp, hflin_eq, heq⟩

end Linearization

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
