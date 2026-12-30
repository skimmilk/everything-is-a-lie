/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.SpectralGapCommutator4D
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth 4D Radial Cutoff with Arbitrary Polynomial Schwartz Rate

Defines `cutoffTestFn4D hr f` supported in `closedBall 0 r` and proves `O(r⁻¹ ^ M)` Schwartz
seminorm approximation (`seminorm_sub_cutoffTestFn4D_le`), uniform boundedness
(`seminorm_cutoffTestFn4D_le`), and conjugation equivariance (`conjTestFn_cutoffTestFn4D`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 4D Smooth Radial Cutoff with Arbitrary Polynomial Seminorm Rate -/

private def eucSq4' (x : Momentum) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma contDiff_eucSq4' : ContDiff ℝ (⊤ : ℕ∞) eucSq4' := by
  unfold eucSq4'
  have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => x μ ^ 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

private lemma norm_sq_le_eucSq4' (x : Momentum) : ‖x‖ ^ 2 ≤ eucSq4' x := by
  have hcoord : ∀ μ : Fin 4, ‖x μ‖ ^ 2 ≤ eucSq4' x := fun μ => by
    unfold eucSq4'
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hle : ‖x‖ ≤ Real.sqrt (eucSq4' x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => Real.le_sqrt_of_sq_le (hcoord μ)
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (eucSq4' x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    _ = eucSq4' x := Real.sq_sqrt (by unfold eucSq4'; positivity)

private lemma eucSq4'_le_four_norm_sq (x : Momentum) : eucSq4' x ≤ 4 * ‖x‖ ^ 2 := by
  have hμ (μ : Fin 4) : x μ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ) 2
  unfold eucSq4'; linarith [hμ 0, hμ 1, hμ 2, hμ 3]

private def smoothCutoff4D' (x : Momentum) : ℝ := Real.smoothTransition (2 - eucSq4' x / 4)

private lemma contDiff_smoothCutoff4D' : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff4D' :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_eucSq4'.div_const 4))

private lemma smoothCutoff4D'_eq_one {x : Momentum} (hx : ‖x‖ ≤ 1) : smoothCutoff4D' x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h1 : eucSq4' x ≤ 4 := (eucSq4'_le_four_norm_sq x).trans (by nlinarith [norm_nonneg x])
    linarith)

private lemma smoothCutoff4D'_eq_zero {x : Momentum} (hx : 3 ≤ ‖x‖) : smoothCutoff4D' x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have h1 : 9 ≤ eucSq4' x := (by nlinarith [norm_nonneg x] : 9 ≤ ‖x‖ ^ 2).trans (norm_sq_le_eucSq4' x)
    linarith)

private def smoothCutoff4DC' (x : Momentum) : ℂ := (smoothCutoff4D' x : ℂ)

private lemma contDiff_smoothCutoff4DC' : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff4DC' :=
  Complex.ofRealCLM.contDiff.comp contDiff_smoothCutoff4D'

private lemma hasCompactSupport_smoothCutoff4DC' : HasCompactSupport smoothCutoff4DC' :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 3) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
    exact hx (by simp [smoothCutoff4DC', smoothCutoff4D'_eq_zero hlt.le])

private def scaledCutoff4DC (r : ℝ) (x : Momentum) : ℂ := smoothCutoff4DC' ((r / 3)⁻¹ • x)

private lemma contDiff_scaledCutoff4DC (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledCutoff4DC r) :=
  contDiff_smoothCutoff4DC'.comp ((contDiff_const (c := (r / 3)⁻¹)).smul contDiff_id)

/-- Smooth radial cutoff of `f : TestFn4D` supported strictly in `closedBall 0 r`. -/
def cutoffTestFn4D {r : ℝ} (hr : 0 < r) (f : TestFn4D) : TestFn4D :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : Momentum => scaledCutoff4DC r x * f x)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) r) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
      have hsc : 3 ≤ ‖(r / 3)⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]; linarith
      exact hx (by dsimp only; rw [scaledCutoff4DC, smoothCutoff4DC', smoothCutoff4D'_eq_zero hsc]; simp))
    ((contDiff_scaledCutoff4DC r).mul (f.smooth ⊤))

lemma cutoffTestFn4D_apply {r : ℝ} (hr : 0 < r) (f : TestFn4D) (x : Momentum) :
    cutoffTestFn4D hr f x = scaledCutoff4DC r x * f x := rfl

lemma cutoffTestFn4D_support {r : ℝ} (hr : 0 < r) (f : TestFn4D) {x : Momentum}
    (hx : cutoffTestFn4D hr f x ≠ 0) : ‖x‖ ≤ r := by
  by_contra hlt; push Not at hlt
  have hsc : 3 ≤ ‖(r / 3)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]; linarith
  exact hx (by rw [cutoffTestFn4D_apply, scaledCutoff4DC, smoothCutoff4DC', smoothCutoff4D'_eq_zero hsc]; simp)

private lemma norm_iteratedFDeriv_one_sub_scaledCutoff4DC_le (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ), 3 ≤ r → ∀ x : Momentum,
      ‖iteratedFDeriv ℝ j (fun y : Momentum => (1 : ℂ) - scaledCutoff4DC r y) x‖ ≤ B := by
  have hcont_j : Continuous fun y : Momentum => ‖iteratedFDeriv ℝ j smoothCutoff4DC' y‖ :=
    (contDiff_smoothCutoff4DC'.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨xM, hM⟩ := hcont_j.exists_forall_ge_of_hasCompactSupport
    ((hasCompactSupport_smoothCutoff4DC'.iteratedFDeriv j).norm)
  refine ⟨1 + ‖iteratedFDeriv ℝ j smoothCutoff4DC' xM‖, by positivity, fun r hr x => ?_⟩
  have hR1 : 1 ≤ r / 3 := by linarith
  have hR0 : 0 < r / 3 := by linarith
  cases j with
  | zero =>
    have hle1 : smoothCutoff4D' ((r / 3)⁻¹ • x) ≤ 1 := Real.smoothTransition.le_one _
    have hnn : 0 ≤ smoothCutoff4D' ((r / 3)⁻¹ • x) := Real.smoothTransition.nonneg _
    rw [norm_iteratedFDeriv_zero, show (1 : ℂ) - scaledCutoff4DC r x =
      ((1 - smoothCutoff4D' ((r / 3)⁻¹ • x) : ℝ) : ℂ) by simp [scaledCutoff4DC, smoothCutoff4DC'],
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [norm_nonneg (iteratedFDeriv ℝ 0 smoothCutoff4DC' xM)]
  | succ j' =>
    have hsub : iteratedFDeriv ℝ (j' + 1) (fun y : Momentum => (1 : ℂ) - scaledCutoff4DC r y) x =
        -iteratedFDeriv ℝ (j' + 1) (scaledCutoff4DC r) x := by
      have hfun : (fun y : Momentum => (1 : ℂ) - scaledCutoff4DC r y) =
          (fun _ : Momentum => (1 : ℂ)) - scaledCutoff4DC r := rfl
      rw [hfun, iteratedFDeriv_sub_apply contDiffAt_const
          ((contDiff_scaledCutoff4DC r).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, zero_sub]
    rw [hsub, norm_neg]
    let L : Momentum →L[ℝ] Momentum := (r / 3)⁻¹ • ContinuousLinearMap.id ℝ Momentum
    have hcomp : scaledCutoff4DC r = smoothCutoff4DC' ∘ L := funext fun _ => rfl
    rw [hcomp, L.iteratedFDeriv_comp_right (contDiff_smoothCutoff4DC'.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
    have hLop : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖(r / 3)⁻¹ • v‖ ≤ 1 * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hR1)
    exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun _ _ => hLop)))).trans ((hM (L x)).trans (by linarith))

/-- Arbitrary polynomial-rate Schwartz approximation `O(r⁻¹ ^ M)` of `f` by `cutoffTestFn4D hr f`. -/
theorem seminorm_sub_cutoffTestFn4D_le (k n M : ℕ) (f : TestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
      SchwartzMap.seminorm ℂ k n (f - cutoffTestFn4D hr f) ≤ C * r⁻¹ ^ M := by
  choose B hB_nn hB_bd using norm_iteratedFDeriv_one_sub_scaledCutoff4DC_le
  let K : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B i * SchwartzMap.seminorm ℂ (k + M) (n - i) f
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (apply_nonneg _ _)
  refine ⟨3 ^ M * K, by positivity, fun {r} hr hr3 => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have hfun : (⇑(f - cutoffTestFn4D hr f) : Momentum → ℂ) =
      fun y => ((1 : ℂ) - scaledCutoff4DC r y) * f y := by
    ext y; change f y - scaledCutoff4DC r y * f y = _; ring
  rw [hfun]
  by_cases hx : ‖x‖ < r / 3
  · have hev : (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hyn : ‖(r / 3)⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div,
          div_le_one (by positivity)]; exact hy.le
      rw [scaledCutoff4DC, smoothCutoff4DC', smoothCutoff4D'_eq_one hyn]; simp
    have h0 : iteratedFDeriv ℝ n (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) x = 0 := by
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]; simp
    rw [h0, norm_zero, mul_zero]; positivity
  push Not at hx
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := n)
    (f := fun y : Momentum => (1 : ℂ) - scaledCutoff4DC r y) (g := ⇑f)
    ((contDiff_const.sub (contDiff_scaledCutoff4DC r)).of_le (WithTop.coe_le_coe.mpr le_top))
    ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (le_refl (n : WithTop ℕ∞))
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hxM : (r / 3) ^ M ≤ ‖x‖ ^ M := pow_le_pow_left₀ (by positivity) hx M
  have hmul : ‖x‖ ^ (k + M) * ‖iteratedFDeriv ℝ n (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) x‖ ≤ K := by
    calc ‖x‖ ^ (k + M) * ‖iteratedFDeriv ℝ n (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) x‖
        ≤ ‖x‖ ^ (k + M) * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - scaledCutoff4DC r y) x‖ *
              ‖iteratedFDeriv ℝ (n - i) (⇑f) x‖ := mul_le_mul_of_nonneg_left hleib (by positivity)
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - scaledCutoff4DC r y) x‖ *
            (‖x‖ ^ (k + M) * ‖iteratedFDeriv ℝ (n - i) (⇑f) x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ K := Finset.sum_le_sum fun i _ =>
          mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd i r hr3 x) (Nat.cast_nonneg _))
            (SchwartzMap.le_seminorm ℂ (k + M) (n - i) f x) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) x‖
      = (‖x‖ ^ M)⁻¹ * (‖x‖ ^ (k + M) *
          ‖iteratedFDeriv ℝ n (fun y : Momentum => ((1 : ℂ) - scaledCutoff4DC r y) * f y) x‖) := by
        rw [pow_add]; field_simp [pow_ne_zero M hx_pos.ne']
    _ ≤ ((r / 3) ^ M)⁻¹ * K := mul_le_mul (inv_anti₀ (by positivity) hxM) hmul (by positivity) (by positivity)
    _ = 3 ^ M * K * r⁻¹ ^ M := by rw [div_pow, inv_div, div_eq_mul_inv, inv_pow]; ring

lemma seminorm_cutoffTestFn4D_le (k n : ℕ) (f : TestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
      SchwartzMap.seminorm ℂ k n (cutoffTestFn4D hr f) ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := seminorm_sub_cutoffTestFn4D_le k n 0 f
  refine ⟨SchwartzMap.seminorm ℂ k n f + C₀, by positivity, fun {r} hr hr3 => ?_⟩
  have htri : cutoffTestFn4D hr f = f - (f - cutoffTestFn4D hr f) := by abel
  rw [htri]
  have h1 := map_sub_le_add (SchwartzMap.seminorm ℂ k n) f (f - cutoffTestFn4D hr f)
  have h2 := hbd hr hr3; simp only [pow_zero, mul_one] at h2; linarith


lemma conjTestFn_cutoffTestFn4D {r : ℝ} (hr : 0 < r) (f : TestFn4D) :
    conjTestFn (cutoffTestFn4D hr f) = cutoffTestFn4D hr (conjTestFn f) := by
  ext z; simp [conjTestFn_apply, cutoffTestFn4D_apply, scaledCutoff4DC, smoothCutoff4DC']

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
