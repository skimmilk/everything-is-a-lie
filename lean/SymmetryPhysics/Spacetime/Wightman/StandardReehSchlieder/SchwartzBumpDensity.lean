/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzFrechet
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Density of Translated Small-Ball Smooth Bumps in `TestFn4D`

Proves that for any nonempty open region `𝒪 ⊆ ℝ⁴`, every 4D Schwartz test function `f : TestFn4D`
can be approximated in the Schwartz topology by finite linear combinations of spacetime translates
of smooth functions supported strictly inside a ball `Metric.ball x₀ (R / 2) ⊂ Metric.ball x₀ R ⊆ 𝒪`:

1. **Compactly Supported Smooth Approximation (`dense_hasCompactSupport_testFn4D`):**
   Rescaled smooth radial cutoffs `x ↦ χ(R⁻¹ • x) * f x` approximate any `f : TestFn4D` in every
   Schwartz seminorm at rate `O(1 / R)`.
2. **Finite 4D Lattice Smooth Partition of Unity (`compactSupport_eq_finset_sum_smallBall`):**
   Every compactly supported `g : TestFn4D` decomposes exactly as a finite sum of `g_k : TestFn4D`,
   each supported in an open ball `Metric.ball y_k r` of prescribed radius `r > 0`.
3. **Translated Local-Bump Density (`dense_span_smallBall_translates_testFn4D`):**
   Combines (1) and (2) to prove density of the span of translates of functions supported inside
   `Metric.ball x₀ (R / 2)` inside `TestFn4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric

noncomputable section

/-! ### Section 1: Compactly Supported Smooth Approximation in `TestFn4D` -/

private def eucSq4 (x : Momentum) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma contDiff_eucSq4 : ContDiff ℝ (⊤ : ℕ∞) eucSq4 := by
  unfold eucSq4
  have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => x μ ^ 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

private lemma norm_sq_le_eucSq4 (x : Momentum) : ‖x‖ ^ 2 ≤ eucSq4 x := by
  have hcoord : ∀ μ : Fin 4, ‖x μ‖ ^ 2 ≤ eucSq4 x := fun μ => by
    unfold eucSq4
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hle : ‖x‖ ≤ Real.sqrt (eucSq4 x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro μ
    exact Real.le_sqrt_of_sq_le (hcoord μ)
  have heuc_nn : 0 ≤ eucSq4 x := by
    unfold eucSq4; positivity
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (eucSq4 x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    _ = eucSq4 x := Real.sq_sqrt heuc_nn

private lemma eucSq4_le_four_norm_sq (x : Momentum) : eucSq4 x ≤ 4 * ‖x‖ ^ 2 := by
  have hμ (μ : Fin 4) : x μ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h : |x μ| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ
    rw [← sq_abs (x μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold eucSq4
  linarith [hμ 0, hμ 1, hμ 2, hμ 3]

private def smoothCutoff4D (x : Momentum) : ℝ :=
  Real.smoothTransition (2 - eucSq4 x / 4)

private lemma contDiff_smoothCutoff4D : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff4D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_eucSq4.div_const 4))

private lemma smoothCutoff4D_eq_one {x : Momentum} (hx : ‖x‖ ≤ 1) : smoothCutoff4D x = 1 := by
  unfold smoothCutoff4D
  have h1 : eucSq4 x ≤ 4 := by
    have := eucSq4_le_four_norm_sq x
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma smoothCutoff4D_eq_zero {x : Momentum} (hx : 3 ≤ ‖x‖) : smoothCutoff4D x = 0 := by
  unfold smoothCutoff4D
  have h1 : 9 ≤ eucSq4 x := by
    have := norm_sq_le_eucSq4 x
    nlinarith [norm_nonneg x]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma hasCompactSupport_smoothCutoff4D : HasCompactSupport smoothCutoff4D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 3) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hx (smoothCutoff4D_eq_zero hlt.le)

private def smoothCutoff4DC (x : Momentum) : ℂ := (smoothCutoff4D x : ℂ)

private lemma contDiff_smoothCutoff4DC : ContDiff ℝ (⊤ : ℕ∞) smoothCutoff4DC :=
  Complex.ofRealCLM.contDiff.comp contDiff_smoothCutoff4D

private lemma hasCompactSupport_smoothCutoff4DC : HasCompactSupport smoothCutoff4DC :=
  hasCompactSupport_smoothCutoff4D.comp_left Complex.ofReal_zero

private def scaledCutoffC (R : ℝ) (x : Momentum) : ℂ := smoothCutoff4DC (R⁻¹ • x)

private lemma contDiff_scaledCutoffC (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledCutoffC R) :=
  contDiff_smoothCutoff4DC.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)

private def cutoffMulTestFn {R : ℝ} (hR : 0 < R) (f : TestFn4D) : TestFn4D :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : Momentum => scaledCutoffC R x * f x)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (3 * R))
      fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        push Not at hlt
        have hscaled : 3 ≤ ‖R⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, le_div_iff₀ hR]
          linarith
        have h0 : scaledCutoffC R x = 0 := by
          simp [scaledCutoffC, smoothCutoff4DC, smoothCutoff4D_eq_zero hscaled]
        exact hx (by simp [h0]))
    ((contDiff_scaledCutoffC R).mul (f.smooth ⊤))

private lemma hasCompactSupport_cutoffMulTestFn {R : ℝ} (hR : 0 < R) (f : TestFn4D) :
    HasCompactSupport (⇑(cutoffMulTestFn hR f)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (3 * R)) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hscaled : 3 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, le_div_iff₀ hR]
      linarith
    have h0 : scaledCutoffC R x = 0 := by
      simp [scaledCutoffC, smoothCutoff4DC, smoothCutoff4D_eq_zero hscaled]
    exact hx (show scaledCutoffC R x * f x = 0 by simp [h0])

private lemma norm_iteratedFDeriv_one_sub_scaledCutoffC_le (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : Momentum,
      ‖iteratedFDeriv ℝ j (fun y : Momentum => (1 : ℂ) - scaledCutoffC R y) x‖ ≤ B := by
  have hcont_j : Continuous fun y : Momentum => ‖iteratedFDeriv ℝ j smoothCutoff4DC y‖ :=
    (contDiff_smoothCutoff4DC.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨xM, hM⟩ := hcont_j.exists_forall_ge_of_hasCompactSupport
    ((hasCompactSupport_smoothCutoff4DC.iteratedFDeriv j).norm)
  set M : ℝ := ‖iteratedFDeriv ℝ j smoothCutoff4DC xM‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  refine ⟨1 + M, by linarith, fun R hR x => ?_⟩
  have hR_pos : 0 < R := by linarith
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h0 : 0 ≤ smoothCutoff4D (R⁻¹ • x) := Real.smoothTransition.nonneg _
    have h1 : smoothCutoff4D (R⁻¹ • x) ≤ 1 := Real.smoothTransition.le_one _
    rw [show (1 : ℂ) - scaledCutoffC R x = ((1 - smoothCutoff4D (R⁻¹ • x) : ℝ) : ℂ) by
      simp [scaledCutoffC, smoothCutoff4DC]]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  | succ j' =>
    have hsub : iteratedFDeriv ℝ (j' + 1) (fun y : Momentum => (1 : ℂ) - scaledCutoffC R y) x =
        -iteratedFDeriv ℝ (j' + 1) (scaledCutoffC R) x := by
      have hfun : (fun y : Momentum => (1 : ℂ) - scaledCutoffC R y) =
          (fun _ : Momentum => (1 : ℂ)) - scaledCutoffC R := rfl
      rw [hfun, iteratedFDeriv_sub_apply contDiffAt_const
          ((contDiff_scaledCutoffC R).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, zero_sub]
    rw [hsub, norm_neg]
    let L : Momentum →L[ℝ] Momentum := R⁻¹ • ContinuousLinearMap.id ℝ Momentum
    have hcomp : scaledCutoffC R = smoothCutoff4DC ∘ L := funext fun y => rfl
    rw [hcomp, L.iteratedFDeriv_comp_right (contDiff_smoothCutoff4DC.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
    have hLop : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖R⁻¹ • v‖ ≤ 1 * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hR)
    have hmult : ‖(iteratedFDeriv ℝ (j' + 1) smoothCutoff4DC (L x)).compContinuousLinearMap (fun _ => L)‖ ≤
        ‖iteratedFDeriv ℝ (j' + 1) smoothCutoff4DC (L x)‖ :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
          (fun _ _ => hLop)))
    exact hmult.trans ((hM (L x)).trans (by linarith))

private lemma tendsto_cutoffMulTestFn (f : TestFn4D) :
    Tendsto (fun n : ℕ => cutoffMulTestFn (show (0 : ℝ) < (n : ℝ) + 1 by positivity) f)
      atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds_atTop _ f]
  intro ⟨k, m⟩ ε hε
  choose B hB_nn hB_bd using norm_iteratedFDeriv_one_sub_scaledCutoffC_le
  let K : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * B i * SchwartzMap.seminorm ℂ (k + 1) (m - i) f
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (apply_nonneg _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N, fun n hn => ?_⟩
  set R : ℝ := (n : ℝ) + 1
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_pos : 0 < R := by linarith
  have hsem : SchwartzMap.seminorm ℂ k m (cutoffMulTestFn hR_pos f - f) ≤ K / R := by
    have hneg : SchwartzMap.seminorm ℂ k m (cutoffMulTestFn hR_pos f - f) =
        SchwartzMap.seminorm ℂ k m (f - cutoffMulTestFn hR_pos f) := by
      rw [← map_neg_eq_map, neg_sub]
    rw [hneg]
    refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg hK_nn hR_pos.le) fun x => ?_
    have hfun : (⇑(f - cutoffMulTestFn hR_pos f) : Momentum → ℂ) =
        fun y => ((1 : ℂ) - scaledCutoffC R y) * f y := by
      ext y; change f y - scaledCutoffC R y * f y = _; ring
    rw [hfun]
    by_cases hx : ‖x‖ < R
    · have hev : (fun y : Momentum => ((1 : ℂ) - scaledCutoffC R y) * f y) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have hyn : ‖R⁻¹ • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div, div_le_one hR_pos]
          exact hy.le
        simp [scaledCutoffC, smoothCutoff4DC, smoothCutoff4D_eq_one hyn]
      rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact div_nonneg hK_nn hR_pos.le
    · push Not at hx
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m) (N := (⊤ : ℕ∞))
        ((contDiff_const (c := (1 : ℂ))).sub (contDiff_scaledCutoffC R)) (f.smooth ⊤) x
        (WithTop.coe_le_coe.mpr le_top)
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hx
      have hpow_div : ‖x‖ ^ k ≤ ‖x‖ ^ (k + 1) / R := by
        rw [le_div_iff₀ hR_pos, pow_succ]
        exact mul_le_mul_of_nonneg_left hx (pow_nonneg (norm_nonneg x) k)
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => ((1 : ℂ) - scaledCutoffC R y) * f y) x‖
          ≤ (‖x‖ ^ (k + 1) / R) *
              ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - scaledCutoffC R y) x‖ *
                  ‖iteratedFDeriv ℝ (m - i) (⇑f) x‖ :=
            mul_le_mul hpow_div hleib (norm_nonneg _) (div_nonneg (pow_nonneg (norm_nonneg x) _) hR_pos.le)
        _ = (∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - scaledCutoffC R y) x‖ *
                (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - i) (⇑f) x‖)) / R := by
            rw [div_mul_eq_mul_div, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ K / R := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd i R hR_ge1 x) (Nat.cast_nonneg _))
              (SchwartzMap.le_seminorm ℂ (k + 1) (m - i) f x)
              (mul_nonneg (pow_nonneg (norm_nonneg x) _) (norm_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))) hR_pos.le
  refine hsem.trans_lt ?_
  rw [div_lt_iff₀ hR_pos]
  have hNR : (N : ℝ) < R := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp only [R]; linarith
  have h1 : K / ε < R := hN.trans hNR
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

/-- Compactly supported Schwartz functions are dense in `TestFn4D`. -/
theorem dense_hasCompactSupport_testFn4D :
    Dense { g : TestFn4D | HasCompactSupport (⇑g) } := by
  intro f
  exact mem_closure_of_tendsto (tendsto_cutoffMulTestFn f)
    (Filter.Eventually.of_forall fun n => hasCompactSupport_cutoffMulTestFn (by positivity) f)

/-! ### Section 2: Finite 4D Lattice Smooth Partition of Unity -/

private def bump1D (u : ℝ) : ℝ := Real.smoothTransition (2 - 4 * u ^ 2)

private lemma contDiff_bump1D : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private lemma bump1D_nonneg (u : ℝ) : 0 ≤ bump1D u := Real.smoothTransition.nonneg _

private lemma bump1D_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : bump1D u = 1 := by
  unfold bump1D
  have hsq : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma bump1D_eq_zero {u : ℝ} (hu : 3 / 4 ≤ |u|) : bump1D u = 0 := by
  unfold bump1D
  have hsq : 9 / 16 ≤ u ^ 2 := by
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Every compactly supported `g : TestFn4D` decomposes as a finite sum of `TestFn4D` functions
each supported in an open ball of prescribed radius `r > 0`. -/
theorem compactSupport_eq_finset_sum_smallBall {g : TestFn4D} (hg : HasCompactSupport (⇑g))
    {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Finset (Fin 4 → ℤ)) (y : (Fin 4 → ℤ) → Momentum) (h : (Fin 4 → ℤ) → TestFn4D),
      (∀ k ∈ ι, Function.support (h k) ⊆ Metric.ball (y k) r) ∧
      g = ∑ k ∈ ι, h k := by
  obtain ⟨K₀, hK₀⟩ := hg.isBounded.subset_closedBall (0 : Momentum)
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hg_ball : Function.support (⇑g) ⊆ Metric.closedBall (0 : Momentum) K :=
    fun x hx => Metric.closedBall_subset_closedBall (le_max_left K₀ 1) (hK₀ (subset_tsupport _ hx))
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let N : ℕ := Nat.ceil ((K + 2) / δ) + 2
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let φ : ℤ → ℝ → ℝ := fun j t => bump1D (t / δ - (j : ℝ))
  let S : ℝ → ℝ := fun t => ∑ j ∈ I, φ j t
  let D : ℝ → ℝ := fun t => S t + Real.smoothTransition (t ^ 2 - (K + 1) ^ 2)
  have hφ_cd (j : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (φ j) :=
    contDiff_bump1D.comp ((contDiff_id.div_const δ).sub contDiff_const)
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
    ContDiff.sum fun j _ => hφ_cd j
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D :=
    hS_cd.add ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_id.pow 2).sub contDiff_const))
  have hS_ge_one : ∀ t : ℝ, |t| ≤ K + 2 → 1 ≤ S t := fun t ht => by
    let j₀ : ℤ := ⌊t / δ + 1 / 2⌋
    have hj₀_le : (j₀ : ℝ) ≤ t / δ + 1 / 2 := Int.floor_le _
    have hj₀_lt : t / δ + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : |t / δ - (j₀ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hj₀_mem : j₀ ∈ I := by
      rw [Finset.mem_Icc]
      have habs_div : |t / δ| ≤ (K + 2) / δ := by
        rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right ht hδ.le
      have hceil : (K + 2) / δ ≤ (Nat.ceil ((K + 2) / δ) : ℝ) := Nat.le_ceil _
      have hN_real : (K + 2) / δ + 2 ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
      constructor
      · have hlow : -(N : ℝ) ≤ (j₀ : ℝ) := by
          have := (abs_le.mp habs_div).1; linarith
        exact_mod_cast hlow
      · have hhi : (j₀ : ℝ) ≤ (N : ℝ) := by
          have := (abs_le.mp habs_div).2; linarith
        exact_mod_cast hhi
    have h1 : φ j₀ t = 1 := bump1D_eq_one hdiff
    calc (1 : ℝ) = φ j₀ t := h1.symm
      _ ≤ ∑ j ∈ I, φ j t := Finset.single_le_sum (f := fun j => φ j t) (fun j _ => bump1D_nonneg _) hj₀_mem
  have hD_ge_one : ∀ t : ℝ, 1 ≤ D t := fun t => by
    by_cases ht : |t| ≤ K + 2
    · exact (hS_ge_one t ht).trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))
    · push Not at ht
      have hsq : (K + 2) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (by linarith) ht.le 2
      have htr : Real.smoothTransition (t ^ 2 - (K + 1) ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith)
      have hS_nn : 0 ≤ S t := Finset.sum_nonneg fun j _ => bump1D_nonneg _
      dsimp only [D]; linarith
  have hD_eq_S : ∀ t : ℝ, |t| ≤ K → D t = S t := fun t ht => by
    have hsq : t ^ 2 ≤ (K + 1) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
    have htr : Real.smoothTransition (t ^ 2 - (K + 1) ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [D]; rw [htr, add_zero]
  let w : ℤ → ℝ → ℝ := fun j t => φ j t / D t
  have hw_cd (j : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (w j) :=
    (hφ_cd j).div hD_cd fun t => (lt_of_lt_of_le zero_lt_one (hD_ge_one t)).ne'
  let ι : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => I
  let y : (Fin 4 → ℤ) → Momentum := fun k μ => δ * (k μ : ℝ)
  let rawH : (Fin 4 → ℤ) → Momentum → ℂ := fun k x =>
    ((∏ μ : Fin 4, w (k μ) (x μ) : ℝ) : ℂ) * g x
  have hsupp_raw (k : Fin 4 → ℤ) : Function.support (rawH k) ⊆ Metric.ball (y k) r := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro μ
    have hprod_ne : (∏ ν : Fin 4, w (k ν) (x ν)) ≠ 0 := by
      intro h0
      exact hx (show ((∏ ν : Fin 4, w (k ν) (x ν) : ℝ) : ℂ) * g x = 0 by
        rw [h0, Complex.ofReal_zero, zero_mul])
    have hw_ne : w (k μ) (x μ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne μ (Finset.mem_univ μ)
    have hφ_ne : bump1D (x μ / δ - (k μ : ℝ)) ≠ 0 := fun h0 => hw_ne (by simp [w, φ, h0])
    have hlt : |x μ / δ - (k μ : ℝ)| < 3 / 4 := by
      by_contra hge; push Not at hge; exact hφ_ne (bump1D_eq_zero hge)
    have hmul : |x μ - y k μ| < (3 / 4) * δ := by
      have heq : x μ - y k μ = δ * (x μ / δ - (k μ : ℝ)) := by
        dsimp only [y]; field_simp [hδ.ne']
      rw [heq, abs_mul, abs_of_pos hδ]
      exact (mul_lt_mul_of_pos_left hlt hδ).trans_eq (by ring)
    change |x μ - y k μ| < r
    dsimp only [δ] at hmul
    linarith
  have hraw_cd (k : Fin 4 → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (rawH k) := by
    have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => ∏ μ : Fin 4, w (k μ) (x μ)) := by
      have hcoord (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => w (k μ) (x μ)) :=
        (hw_cd (k μ)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
      have heq : (fun x : Momentum => ∏ μ : Fin 4, w (k μ) (x μ)) =
          fun x => w (k 0) (x 0) * w (k 1) (x 1) * w (k 2) (x 2) * w (k 3) (x 3) := by
        funext x; rw [Fin.prod_univ_four]
      rw [heq]
      exact (((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).mul (hcoord 3)
    exact (Complex.ofRealCLM.contDiff.comp hprod_cd).mul (g.smooth ⊤)
  let h : (Fin 4 → ℤ) → TestFn4D := fun k =>
    HasCompactSupport.toSchwartzMap
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (y k) r)
        ((hsupp_raw k).trans Metric.ball_subset_closedBall))
      (hraw_cd k)
  refine ⟨ι, y, h, fun k _ => hsupp_raw k, ?_⟩
  ext x
  rw [sum_apply]
  change g x = ∑ k ∈ ι, ((∏ μ : Fin 4, w (k μ) (x μ) : ℝ) : ℂ) * g x
  rw [← Finset.sum_mul]
  by_cases hgx : g x = 0
  · simp [hgx]
  · have hxK : ‖x‖ ≤ K := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball hgx
    have hsum_real : ∑ k ∈ ι, ∏ μ : Fin 4, w (k μ) (x μ) = 1 := by
      have hfp : ∑ k ∈ ι, ∏ μ : Fin 4, w (k μ) (x μ) = ∏ μ : Fin 4, ∑ j ∈ I, w j (x μ) :=
        (Finset.prod_univ_sum (t := fun _ : Fin 4 => I) (f := fun μ j => w j (x μ))).symm
      rw [hfp]
      refine Finset.prod_eq_one fun μ _ => ?_
      have hxμ : |x μ| ≤ K := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ) hxK
      dsimp only [w]
      rw [← Finset.sum_div]
      change S (x μ) / D (x μ) = 1
      rw [← hD_eq_S (x μ) hxμ]
      exact div_self (lt_of_lt_of_le zero_lt_one (hD_ge_one (x μ))).ne'
    have hsum_complex : ∑ k ∈ ι, ((∏ μ : Fin 4, w (k μ) (x μ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hsum_real, Complex.ofReal_one]
    rw [hsum_complex, one_mul]

/-! ### Section 3: Density of Translated Small-Ball Bumps in `TestFn4D` -/

/-- For any nonempty open `𝒪 ⊆ ℝ⁴`, there exist `x₀ ∈ 𝒪` and `R > 0` with `Metric.ball x₀ R ⊆ 𝒪`
such that the linear span of spacetime translates of Schwartz functions supported inside
`Metric.ball x₀ (R / 2)` is dense in `TestFn4D`. -/
theorem dense_span_smallBall_translates_testFn4D {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪)
    (h𝒪_ne : 𝒪.Nonempty) :
    ∃ (x₀ : Momentum) (R : ℝ), 0 < R ∧ Metric.ball x₀ R ⊆ 𝒪 ∧
      Dense (Submodule.span ℂ
        { h : TestFn4D | ∃ (f : TestFn4D) (a : Momentum),
          Function.support f ⊆ Metric.ball x₀ (R / 2) ∧
          h = poincareTestAct (poincareTrans a) f } : Set TestFn4D) := by
  rcases h𝒪_ne with ⟨x₀, hx₀⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp h𝒪_open x₀ hx₀
  refine ⟨x₀, R, hR, hball, ?_⟩
  set S : Set TestFn4D := { h : TestFn4D | ∃ (f : TestFn4D) (a : Momentum),
    Function.support f ⊆ Metric.ball x₀ (R / 2) ∧ h = poincareTestAct (poincareTrans a) f }
  have hsub : { g : TestFn4D | HasCompactSupport (⇑g) } ⊆ (Submodule.span ℂ S : Set TestFn4D) := by
    intro g hg
    obtain ⟨ι, y, h, hsupp, hsum⟩ := compactSupport_eq_finset_sum_smallBall hg (half_pos hR)
    rw [hsum]
    refine Submodule.sum_mem _ fun k hk => Submodule.subset_span ?_
    let a : Momentum := y k - x₀
    let f : TestFn4D := poincareTestAct (poincareTrans (-a)) (h k)
    refine ⟨f, a, fun x hx => ?_, ?_⟩
    · have hxk : h k (x + a) ≠ 0 := by
        simpa [f, poincareTestAct_apply, poincareTrans, sl2Act_one, sub_neg_eq_add] using hx
      have hmem := hsupp k hk hxk
      rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
      have heq : x - x₀ = (x + a) - y k := by dsimp only [a]; abel
      rwa [heq]
    · ext x
      simp [f, poincareTestAct_apply, poincareTrans, sl2Act_one, sub_neg_eq_add, sub_add_cancel]
  exact dense_hasCompactSupport_testFn4D.mono hsub

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
