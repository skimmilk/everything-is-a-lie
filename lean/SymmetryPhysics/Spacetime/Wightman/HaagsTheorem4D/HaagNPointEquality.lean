/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.HaagVacuumCoincidence
import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.HaagOrbitGeometry
import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.GeneralSpinorDistributionalCPT
import SymmetryPhysics.Spacetime.Wightman.RealKallenLehmann2Pt

/-!
# Haag's Theorem Part 2: Hall–Wightman Continuation to All of Minkowski Space (`n = 1, 2, 3, 4`)

Combines equal-time coincidence (`HaagVacuumCoincidence`), Haag's `SO⁺(1, 3)`-orbit geometry
(`HaagOrbitGeometry`), and the Bargmann–Hall–Wightman extended-tube analytic continuation
(`wightmanExt_bhw_package`) to prove full Minkowski `n`-point Wightman distribution equality for
`n = 1, 2, 3, 4` (`m = n - 1 ≤ 3`) for theories admitting sharp-time (`t = 0`) scalar fields:

1. **Equal-Time Jost Pointwise Coincidence (`wightmanExt_eq_on_equalTime_jost`):**
   Transfers equality of `equalTimeWightman E₁ (m + 1) = equalTimeWightman E₂ (m + 1)` to pointwise
   equality `wightmanExt F₁ = wightmanExt F₂` at every real equal-time Jost point (`ξ k 0 = 0`).
2. **Extended-Tube Holomorphic Coincidence (`haag_wightmanExt_eq_of_le_three`):**
   Uses Lorentz covariance of both scalar theories + `exists_open_jost_orbit_t0` to extend
   equality from `t = 0` to a nonempty open real subset `U ⊆ ExtendedTube m` (`m ≤ 3`), then
   applies real-open holomorphic uniqueness (`eqOn_zero_of_differentiableOn_real_open`) on the
   connected `ExtendedTube m`.
3. **Full Minkowski `n = 1, 2, 3, 4` Wightman Distribution Equality
   (`haag_wightmanDiffDist_eq_of_le_three`, `haag_wightmanDist_eq_of_le_three`,
   `haag_freeScalar_wightmanDist_eq_le_four`):**
   Takes forward-tube boundary values (`tendsto_tubeLaplace_schwartz_e0`) to deduce equality of
   `wightmanDiffDist` and `wightmanDist` on ALL of `SchwartzConfig n` for `n = 1, 2, 3, 4`.
   Equal times + Lorentz covariance directly cover `n ≤ 4` because `n - 1` differences in general
   position lie in a common spacelike hyperplane only for `n - 1 ≤ 3` (cf.
   `exists_jost_four_not_coplanar` in `HaagOrbitGeometry.lean`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: 3D Smooth Bump & Equal-Time Jost Pointwise Coincidence -/

private def rawBump3D (r : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / r ^ 2)

private lemma contDiff_rawBump3D (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rawBump3D r) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (((((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)).div_const (r ^ 2)))

private lemma rawBump3D_eq_zero_of_norm_ge {r : ℝ} (hr : 0 < r) {y : Fin 3 → ℝ} (hy : r ≤ ‖y‖) :
    rawBump3D r y = 0 := by
  have hex : ∃ i : Fin 3, r ≤ |y i| := by
    by_contra hall; push Not at hall
    exact (not_le_of_gt ((pi_norm_lt_iff hr).mpr fun i => by simpa [Real.norm_eq_abs] using hall i)) hy
  rcases hex with ⟨i, hi⟩
  have h1 : r ^ 2 ≤ y i ^ 2 := by rw [← sq_abs (y i)]; nlinarith [abs_nonneg (y i)]
  have h2 : y i ^ 2 ≤ ∑ j : Fin 3, y j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at h2
  have hdiv : 1 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / r ^ 2 := (one_le_div (pow_pos hr 2)).mpr (by linarith)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma hasCompactSupport_rawBump3D {r : ℝ} (hr : 0 < r) : HasCompactSupport (rawBump3D r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 3 → ℝ) r) fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hy (rawBump3D_eq_zero_of_norm_ge hr hgt.le)

private lemma integral_rawBump3D_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ y : Fin 3 → ℝ, rawBump3D r y :=
  (contDiff_rawBump3D r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_rawBump3D hr) (fun _ => Real.smoothTransition.nonneg _) (x := 0)
    (by simp [rawBump3D, Real.smoothTransition.one_of_one_le le_rfl])

private def unitBump3D {r : ℝ} (hr : 0 < r) : TestFn3D :=
  let c : ℝ := (∫ y : Fin 3 → ℝ, rawBump3D r y)⁻¹
  { toFun := fun y => ((c * rawBump3D r y : ℝ) : ℂ)
    smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_rawBump3D r))
    decay' := fun k n => by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ => ((c * rawBump3D r z : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := c)).mul (contDiff_rawBump3D r))
      have hcont : Continuous fun y : Fin 3 → ℝ =>
          ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : Fin 3 → ℝ => ((c * rawBump3D r z : ℝ) : ℂ)) y‖ :=
        (continuous_norm.pow k).mul ((hcd.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) (r + 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun y => ?_⟩
      by_cases hy : ‖y‖ ≤ r + 1
      · have hbd := hC y (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · push Not at hy
        have hev : (fun z : Fin 3 → ℝ => ((c * rawBump3D r z : ℝ) : ℂ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖y‖ by linarith))
            fun z hz => by simp [rawBump3D_eq_zero_of_norm_ge hr hz.le]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

private def centeredBump3D (c : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) : TestFn3D :=
  (unitBump3D hr).compSubConstCLM ℂ c

private lemma centeredBump3D_zero (c : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) {y : Fin 3 → ℝ}
    (hy : r ≤ ‖y - c‖) : centeredBump3D c hr y = 0 := by
  change (((∫ z : Fin 3 → ℝ, rawBump3D r z)⁻¹ * rawBump3D r (y - c) : ℝ) : ℂ) = 0
  rw [rawBump3D_eq_zero_of_norm_ge hr hy, mul_zero, Complex.ofReal_zero]

private lemma centeredBump3D_real_nonneg (c : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (y : Fin 3 → ℝ) :
    0 ≤ (centeredBump3D c hr y).re ∧ centeredBump3D c hr y = ((centeredBump3D c hr y).re : ℂ) :=
  ⟨mul_nonneg (inv_nonneg.mpr (integral_rawBump3D_pos hr).le) (Real.smoothTransition.nonneg _), rfl⟩

private lemma centeredBump3D_integral (c : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ y : Fin 3 → ℝ, centeredBump3D c hr y = 1 := by
  change ∫ y : Fin 3 → ℝ, unitBump3D hr (y - c) = 1
  rw [MeasureTheory.integral_sub_right_eq_self (fun y => unitBump3D hr y) c]
  have hintR : Integrable (fun y : Fin 3 → ℝ => (∫ z : Fin 3 → ℝ, rawBump3D r z)⁻¹ * rawBump3D r y) volume :=
    ((contDiff_rawBump3D r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_rawBump3D hr)).const_mul _
  change ∫ y : Fin 3 → ℝ, Complex.ofRealCLM ((∫ z : Fin 3 → ℝ, rawBump3D r z)⁻¹ * rawBump3D r y) = 1
  rw [Complex.ofRealCLM.integral_comp_comm hintR, integral_const_mul,
    inv_mul_cancel₀ (integral_rawBump3D_pos hr).ne']
  rfl

private lemma integral_timeSpaceProd (χ : TestFn1D) (f : TestFn3D) :
    ∫ x : Momentum, timeSpaceProd χ f x = (∫ t : ℝ, χ t) * (∫ y : Fin 3 → ℝ, f y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (0 : Fin 4)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) (0 : Fin 4)).symm
  rw [volume_pi, ← hmp.integral_comp' (g := fun x : Momentum => timeSpaceProd χ f x)]
  have hfun : (fun p : ℝ × (Fin 3 → ℝ) => timeSpaceProd χ f (e.symm p)) = fun p => χ p.1 * f p.2 := by
    funext ⟨t, y⟩
    have h0 : e.symm (t, y) 0 = t := congr_arg Prod.fst (e.apply_symm_apply (t, y))
    have hs : spatialPart (e.symm (t, y)) = y := congr_arg Prod.snd (e.apply_symm_apply (t, y))
    simp [timeSpaceProd_apply, h0, hs]
  change ∫ p : ℝ × (Fin 3 → ℝ), timeSpaceProd χ f (e.symm p)
      ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) = _
  rw [hfun, ← volume_pi]
  exact integral_prod_mul (f := fun t => χ t) (g := fun y => f y)

private lemma diffCoordEquiv_symm_time_zero {m : ℕ} {ξ : Fin m → Momentum}
    (hξ0 : ∀ k : Fin m, ξ k 0 = 0) :
    ∀ k : Fin (m + 1), (diffCoordEquiv m).symm (0, ξ) k 0 = 0 := by
  let x : Fin (m + 1) → Momentum := (diffCoordEquiv m).symm (0, ξ)
  have hx0 : x 0 = 0 := congr_arg Prod.fst ((diffCoordEquiv m).apply_symm_apply (0, ξ))
  have hxd : ∀ j : Fin m, x j.succ - x j.castSucc = ξ j :=
    congr_fun (congr_arg Prod.snd ((diffCoordEquiv m).apply_symm_apply (0, ξ)))
  intro k
  obtain ⟨i, hi⟩ := k
  induction i with
  | zero => exact congr_fun hx0 0
  | succ j ih =>
    have hj : j < m := Nat.lt_of_succ_lt_succ hi
    have hstep := congr_fun (hxd ⟨j, hj⟩) 0
    change (diffCoordEquiv m).symm (0, ξ) ⟨j + 1, hi⟩ 0 -
      (diffCoordEquiv m).symm (0, ξ) ⟨j, by omega⟩ 0 = ξ ⟨j, hj⟩ 0 at hstep
    rw [ih (by omega), hξ0 ⟨j, hj⟩, sub_zero] at hstep
    exact hstep

/-- **Equal-Time Jost Pointwise Coincidence (All `m : ℕ`):**
If `equalTimeWightman E₁ (m + 1) = equalTimeWightman E₂ (m + 1)`, then the Bargmann–Hall–Wightman
holomorphic extensions `wightmanExt F₁` and `wightmanExt F₂` agree pointwise at every real
equal-time Jost configuration `ξ` (`IsJostPoint m ξ ∧ ∀ k, ξ k 0 = 0`). -/
theorem wightmanExt_eq_on_equalTime_jost {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    {m : ℕ} (heq : ∀ f : Fin (m + 1) → TestFn3D,
      equalTimeWightman E₁ (m + 1) f = equalTimeWightman E₂ (m + 1) f)
    (ξ₀ : Fin m → Momentum) (hξ₀_jost : IsJostPoint m ξ₀) (hξ₀_t0 : ∀ k : Fin m, ξ₀ k 0 = 0) :
    wightmanExt F₁ (fun _ => false) (fun _ => 0) (ofRealConfig ξ₀) =
      wightmanExt F₂ (fun _ => false) (fun _ => 0) (ofRealConfig ξ₀) := by
  let x₀ : Fin (m + 1) → Momentum := (diffCoordEquiv m).symm (0, ξ₀)
  have hx₀_diff : (fun j : Fin m => x₀ j.succ - x₀ j.castSucc) = ξ₀ :=
    congr_arg Prod.snd ((diffCoordEquiv m).apply_symm_apply (0, ξ₀))
  have hx₀_t0 : ∀ k : Fin (m + 1), x₀ k 0 = 0 := diffCoordEquiv_symm_time_zero hξ₀_t0
  let π₂ : (Fin (m + 1) → Momentum) → (Fin m → Momentum) := fun x j => x j.succ - x j.castSucc
  have hπ₂_cont : Continuous π₂ := continuous_snd.comp (diffCoordEquiv m).continuous
  let U_jost : Set (Fin (m + 1) → Momentum) :=
    π₂ ⁻¹' { ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m }
  have hx₀_jost : x₀ ∈ U_jost := by
    change ofRealConfig (π₂ x₀) ∈ Spacetime.WightmanTube.ExtendedTube m
    rw [show π₂ x₀ = ξ₀ from hx₀_diff]; exact (mem_extendedTube_iff_isJostPoint ξ₀).mpr hξ₀_jost
  obtain ⟨R, hR_pos, hball_jost⟩ := Metric.isOpen_iff.mp
    ((isOpen_realPoints_extendedTube m).preimage hπ₂_cont) x₀ hx₀_jost
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F₁ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  obtain ⟨hdh2, _, _, _⟩ := wightmanExt_bhw_package F₂ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  let G : (Fin (m + 1) → Momentum) → ℂ := fun x =>
    wightmanExt F₁ (fun _ => false) (fun _ => 0) (ofRealConfig (π₂ x)) -
    wightmanExt F₂ (fun _ => false) (fun _ => 0) (ofRealConfig (π₂ x))
  have hG_contOn : ContinuousOn G (Metric.ball x₀ R) :=
    ((hdh1 (fun _ => 0)).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn
      fun x hx => hball_jost hx).sub
    ((hdh2 (fun _ => 0)).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn
      fun x hx => hball_jost hx)
  suffices hG0 : G x₀ = 0 by
    have hπx₀ : π₂ x₀ = ξ₀ := hx₀_diff
    simpa only [G, hπx₀] using sub_eq_zero.mp hG0
  by_contra hne
  set η : ℝ := ‖G x₀‖ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hG_near⟩ := Metric.continuousAt_iff.mp
    (hG_contOn.continuousAt (Metric.ball_mem_nhds x₀ hR_pos)) η hη_pos
  let r : ℝ := min (R / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  let f : Fin (m + 1) → TestFn3D := fun k => centeredBump3D (spatialPart (x₀ k)) hr_pos
  let D : ℝ → ℂ := fun ε =>
    if hε : 0 < ε then
      wightmanDist F₁ (fun _ => false) (fun _ => 0)
        (prodSchwartz fun k => timeSpaceProd (timeBump1D hε) (f k)) -
      wightmanDist F₂ (fun _ => false) (fun _ => 0)
        (prodSchwartz fun k => timeSpaceProd (timeBump1D hε) (f k))
    else 0
  have hD_tend : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub := (E₁.sharp_time_tendsto (m + 1) f).sub (E₂.sharp_time_tendsto (m + 1) f)
    have heq_f : equalTimeWightmanOf E₁.φ₀ F₁.Ω F₁.Ω_mem_domain (m + 1) f -
        equalTimeWightmanOf E₂.φ₀ F₂.Ω F₂.Ω_mem_domain (m + 1) f = 0 := sub_eq_zero.mpr (heq f)
    rw [heq_f] at hsub
    refine hsub.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
    simp [D, dif_pos hε]
  have hD_ge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), η ≤ ‖D ε‖ := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε_pos, hε_lt⟩
    let Φ : SchwartzConfig (m + 1) := prodSchwartz fun k => timeSpaceProd (timeBump1D hε_pos) (f k)
    have hΦ_zero : ∀ x : Fin (m + 1) → Momentum, r ≤ ‖x - x₀‖ → Φ x = 0 := fun x hx => by
      have hex : ∃ k : Fin (m + 1), r ≤ ‖x k - x₀ k‖ := by
        by_contra hall; push Not at hall
        exact (not_le_of_gt ((pi_norm_lt_iff hr_pos).mpr fun k => by simpa [Pi.sub_apply] using hall k)) hx
      rcases hex with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      change timeBump1D hε_pos (x k 0) * f k (spatialPart (x k)) = 0
      by_cases ht : ε ≤ |x k 0|
      · rw [timeBump1D_eq_zero_of_abs_ge hε_pos ht, zero_mul]
      · push Not at ht
        have hs_ge : r ≤ ‖spatialPart (x k) - spatialPart (x₀ k)‖ := by
          by_contra hs_lt; push Not at hs_lt
          have hlt : ‖x k - x₀ k‖ < r := (pi_norm_lt_iff hr_pos).mpr fun μ => by
            refine Fin.cases ?_ (fun i => ?_) μ
            · simpa [hx₀_t0 k, Real.norm_eq_abs] using ht.trans hε_lt
            · simpa [spatialPart, Pi.sub_apply] using (norm_le_pi_norm (spatialPart (x k) - spatialPart (x₀ k)) i).trans_lt hs_lt
          linarith
        rw [centeredBump3D_zero (spatialPart (x₀ k)) hr_pos hs_ge, mul_zero]
    have htsupp : tsupport (Φ : (Fin (m + 1) → Momentum) → ℂ) ⊆ Metric.closedBall x₀ r :=
      closure_minimal (fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt; exact hx (hΦ_zero x hgt.le))
        isClosed_closedBall
    have htsupp_jost : tsupport (Φ : (Fin (m + 1) → Momentum) → ℂ) ⊆ { x | IsJostPoint m (π₂ x) } :=
      fun x hx => (mem_extendedTube_iff_isJostPoint _).mp
        (hball_jost (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) (htsupp hx)))
    have hcomp : HasCompactSupport (Φ : (Fin (m + 1) → Momentum) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) (subset_closure.trans htsupp)
    have hD_int : D ε = ∫ x : Fin (m + 1) → Momentum, Φ x * G x := by
      simp only [D, dif_pos hε_pos]
      rw [wightmanDist_eq_integral_wightmanExt_of_jost_support F₁ isHolomorphicSpinorRep_scalar _ _ hcomp htsupp_jost,
        wightmanDist_eq_integral_wightmanExt_of_jost_support F₂ isHolomorphicSpinorRep_scalar _ _ hcomp htsupp_jost]
      have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : Φ x = 0 := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hΦ_zero x hx.le
      have hint1 : Integrable (fun x => Φ x * wightmanExt F₁ (fun _ => false) (fun _ => 0) (ofRealConfig (π₂ x))) volume :=
        integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
          (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))) Φ.continuous hzero_out
          ((hdh1 (fun _ => 0)).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn fun x hx => hball_jost hx)
      have hint2 : Integrable (fun x => Φ x * wightmanExt F₂ (fun _ => false) (fun _ => 0) (ofRealConfig (π₂ x))) volume :=
        integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
          (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))) Φ.continuous hzero_out
          ((hdh2 (fun _ => 0)).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn fun x hx => hball_jost hx)
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [G]; ring)
    have hint_Φ : ∫ x : Fin (m + 1) → Momentum, Φ x = 1 := by
      change ∫ x : Fin (m + 1) → Momentum, ∏ k : Fin (m + 1), timeSpaceProd (timeBump1D hε_pos) (f k) (x k) = 1
      rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [integral_timeSpaceProd, integral_timeBump1D hε_pos, centeredBump3D_integral, mul_one]
    have hΦ_re (x : Fin (m + 1) → Momentum) : 0 ≤ (Φ x).re ∧ ‖Φ x‖ = (Φ x).re := by
      have hreal : Φ x = ((∏ k : Fin (m + 1), (timeBump1D hε_pos (x k 0)).re * (f k (spatialPart (x k))).re : ℝ) : ℂ) := by
        change (∏ k : Fin (m + 1), timeBump1D hε_pos (x k 0) * f k (spatialPart (x k))) = _
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul]
        exact congr_arg₂ (· * ·) (timeBump1D_real hε_pos (x k 0)) (centeredBump3D_real_nonneg _ hr_pos _).2
      have hnn : 0 ≤ ∏ k : Fin (m + 1), (timeBump1D hε_pos (x k 0)).re * (f k (spatialPart (x k))).re :=
        Finset.prod_nonneg fun k _ => mul_nonneg (timeBump1D_re_nonneg hε_pos _) (centeredBump3D_real_nonneg _ hr_pos _).1
      rw [hreal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact ⟨hnn, rfl⟩
    have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : Φ x = 0 := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hΦ_zero x hx.le
    have hint_ΦG : Integrable (fun x => Φ x * G x) volume :=
      integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
        (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))) Φ.continuous hzero_out hG_contOn
    have hdiff_eq : D ε - G x₀ = ∫ x : Fin (m + 1) → Momentum, Φ x * (G x - G x₀) := by
      have hsub := integral_sub hint_ΦG ((schwartz_config_integrable Φ).mul_const (G x₀))
      simp_rw [← mul_sub] at hsub
      rw [hsub, ← hD_int, integral_mul_const, hint_Φ, one_mul]
    have hdist_le : ‖D ε - G x₀‖ ≤ η := by
      rw [hdiff_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hre_int : Integrable (fun x : Fin (m + 1) → Momentum => (Φ x).re * η) volume :=
        (Complex.reCLM.integrable_comp (schwartz_config_integrable Φ)).mul_const η
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hre_int (ae_of_all _ fun x => ?_)).trans_eq ?_
      · dsimp only; rw [norm_mul, (hΦ_re x).2]
        by_cases hx : r ≤ ‖x - x₀‖
        · rw [hΦ_zero x hx]; simp
        · push Not at hx
          have hnear : ‖G x - G x₀‖ < η := by
            simpa [dist_eq_norm] using
              hG_near (by rw [dist_eq_norm]; exact hx.trans ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
          exact mul_le_mul_of_nonneg_left hnear.le (hΦ_re x).1
      · rw [integral_mul_const]
        have hre1 : ∫ x : Fin (m + 1) → Momentum, (Φ x).re = 1 := by
          have := congrArg Complex.re hint_Φ
          rw [Complex.one_re, ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (schwartz_config_integrable Φ)] at this
          exact this
        rw [hre1, one_mul]
    have htri : ‖G x₀‖ - ‖D ε‖ ≤ ‖D ε - G x₀‖ :=
      (norm_sub_norm_le (G x₀) (D ε)).trans_eq (norm_sub_rev (G x₀) (D ε))
    dsimp only [η] at hdist_le ⊢
    linarith
  have hnorm_tend : Tendsto (fun ε => ‖D ε‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero] using hD_tend.norm
  have hle0 : η ≤ 0 := ge_of_tendsto hnorm_tend hD_ge
  linarith

/-! ### Section 2: Full Minkowski Equality for `n = 1, 2, 3, 4` (`m ≤ 3`) -/

/-- **Extended-Tube Holomorphic Coincidence for `m ≤ 3`:**
Under equal-time `(m + 1)`-point coincidence (`m ≤ 3`), Lorentz covariance of both scalar theories
extends coincidence to all of `ExtendedTube m`. -/
theorem haag_wightmanExt_eq_of_le_three {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    {m : ℕ} (hm : m ≤ 3)
    (heq : ∀ f : Fin (m + 1) → TestFn3D,
      equalTimeWightman E₁ (m + 1) f = equalTimeWightman E₂ (m + 1) f) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
      wightmanExt F₁ (fun _ => false) (fun _ => 0) z =
        wightmanExt F₂ (fun _ => false) (fun _ => 0) z := by
  obtain ⟨hdh1, _, hcov1, _⟩ := wightmanExt_bhw_package F₁ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  obtain ⟨hdh2, _, hcov2, _⟩ := wightmanExt_bhw_package F₂ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  obtain ⟨U, hU_open, hU_ne, hU_sub, hU_orb⟩ := exists_open_jost_orbit_t0 hm
  intro z hz
  refine sub_eq_zero.mp (eqOn_zero_of_differentiableOn_real_open (isOpen_extendedTube m)
    (isConnected_extendedTube m).isPreconnected ((hdh1 (fun _ => 0)).sub (hdh2 (fun _ => 0)))
    hU_open hU_ne (by rintro _ ⟨ξ, hξ, rfl⟩; exact hU_sub ξ hξ) (fun ξ hξ => ?_) z hz)
  obtain ⟨A, hA_jost, hA_t0⟩ := hU_orb ξ hξ
  have hact_eq : sl2cPairActConfig (realSL2CEmbed A) (ofRealConfig ξ) =
      ofRealConfig (fun k => sl2Act A (ξ k)) := by
    rw [sl2cPairActConfig_real, ← sl2cPairToComplexLorentz_real, complexLorentzActConfig_ofReal_sl2Act]
  have hs : slotHoloRep scalarSpinorRep false (realSL2CEmbed A) 0 0 = 1 := rfl
  have h1 : wightmanExt F₁ (fun _ => false) (fun _ => 0) (ofRealConfig (fun k => sl2Act A (ξ k))) =
      wightmanExt F₁ (fun _ => false) (fun _ => 0) (ofRealConfig ξ) := by
    rw [← hact_eq, hcov1 (realSL2CEmbed A) (ofRealConfig ξ) (hU_sub ξ hξ) (fun _ => 0)]
    simp only [mixedSpinorProdAction, Fintype.sum_unique,
      show (default : Fin (m + 1) → Fin 1) = fun _ => 0 from Subsingleton.elim _ _,
      hs, Finset.prod_const_one, one_mul]
  have h2 : wightmanExt F₂ (fun _ => false) (fun _ => 0) (ofRealConfig (fun k => sl2Act A (ξ k))) =
      wightmanExt F₂ (fun _ => false) (fun _ => 0) (ofRealConfig ξ) := by
    rw [← hact_eq, hcov2 (realSL2CEmbed A) (ofRealConfig ξ) (hU_sub ξ hξ) (fun _ => 0)]
    simp only [mixedSpinorProdAction, Fintype.sum_unique,
      show (default : Fin (m + 1) → Fin 1) = fun _ => 0 from Subsingleton.elim _ _,
      hs, Finset.prod_const_one, one_mul]
  exact sub_eq_zero.mpr (by
    rw [← h1, ← h2]
    exact wightmanExt_eq_on_equalTime_jost heq (fun k => sl2Act A (ξ k)) hA_jost hA_t0)

/-- **Haag's Theorem Part 2 — Difference-Distribution Equality on All of `SchwartzConfig m` (`m ≤ 3`):**
Under equal-time `(m + 1)`-point coincidence (`m ≤ 3`), the full Minkowski difference distributions
`wightmanDiffDist F₁` and `wightmanDiffDist F₂` coincide on all of `SchwartzConfig m`. -/
theorem haag_wightmanDiffDist_eq_of_le_three {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    {m : ℕ} (hm : m ≤ 3)
    (heq : ∀ f : Fin (m + 1) → TestFn3D,
      equalTimeWightman E₁ (m + 1) f = equalTimeWightman E₂ (m + 1) f) :
    wightmanDiffDist F₁ (fun _ : Fin (m + 1) => false) (fun _ => 0) =
      wightmanDiffDist F₂ (fun _ : Fin (m + 1) => false) (fun _ => 0) := by
  have hext := haag_wightmanExt_eq_of_le_three hm heq
  obtain ⟨_, hft1, _, _⟩ := wightmanExt_bhw_package F₁ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  obtain ⟨_, hft2, _, _⟩ := wightmanExt_bhw_package F₂ isHolomorphicSpinorRep_scalar (fun _ : Fin (m + 1) => false)
  ext φ
  have ht1 := tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F₁ (fun _ => false) (fun _ => 0)) φ
  have ht2 := tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F₂ (fun _ => false) (fun _ => 0)) φ
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hz_ft := ofReal_add_imag_mem_forwardTube ξ (timeUnitConfig_mem_forwardCone m) hε
  have hz_et := Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz_ft
  dsimp only
  rw [← hft1 (fun _ => 0) _ hz_ft, ← hft2 (fun _ => 0) _ hz_ft, hext _ hz_et]

/-- **Haag's Theorem Part 2 — Full Minkowski `n`-Point Wightman Distribution Equality (`n = 1, 2, 3, 4`):**
Under `EqualTimeUnitaryEquiv E₁ E₂` and `HasUniqueSpatialTranslationVacuum F₂`, the full Minkowski
Wightman distributions `wightmanDist F₁` and `wightmanDist F₂` coincide identically on ALL of
`SchwartzConfig (m + 1)` for every `m ≤ 3` (i.e., `n = 1, 2, 3, 4`). -/
theorem haag_wightmanDist_eq_of_le_three {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    (huniq₂ : HasUniqueSpatialTranslationVacuum F₂)
    (eqv : EqualTimeUnitaryEquiv E₁ E₂) {m : ℕ} (hm : m ≤ 3) :
    wightmanDist F₁ (fun _ : Fin (m + 1) => false) (fun _ => 0) =
      wightmanDist F₂ (fun _ : Fin (m + 1) => false) (fun _ => 0) := by
  have hdiff := haag_wightmanDiffDist_eq_of_le_three hm
    (fun f => haag_equalTime_wightman_eq huniq₂ eqv (m + 1) f)
  ext Φ
  rw [wightmanDiffDist_marginal, wightmanDiffDist_marginal, hdiff]

/-- Free-scalar specialization of Part 2 (`m > 0`): equal-time unitary equivalence to
`freeScalarEqualTimeField hm` forces identical full Minkowski Wightman distributions
`W_1, W_2, W_3, W_4` on all of `SchwartzConfig n`. -/
theorem haag_freeScalar_wightmanDist_eq_le_four {m : ℝ} (hm : 0 < m) {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {E₁ : EqualTimeScalarField4D F₁}
    (eqv : EqualTimeUnitaryEquiv E₁ (freeScalarEqualTimeField hm))
    {k : ℕ} (hk : k ≤ 3) :
    wightmanDist F₁ (fun _ : Fin (k + 1) => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin (k + 1) => false) (fun _ => 0) :=
  haag_wightmanDist_eq_of_le_three (freeScalar_unique_spatial_translation_vacuum hm) eqv hk

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
