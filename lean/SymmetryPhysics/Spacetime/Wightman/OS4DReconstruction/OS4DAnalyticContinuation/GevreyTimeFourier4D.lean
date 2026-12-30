/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.ConeSupport4D

/-!
# Difference-Variable Wick Embedding and 1D Gevrey Fourier Multipliers

Provides the geometric and harmonic-analysis ingredients for spatial slice matching on
`ForwardTube m`:

1. `euclidWickOfDiff`, `euclidWickDiff_eq_ofDiff`, `euclidWickOfDiff_mem_forwardTube`, and
   `euclidWickOfDiff_joinTimeSpace4D`: difference-variable Euclidean Wick embedding
   `(τ, y) ↦ (I * τ, y)` into `ForwardTube m`.
2. `gevreyFourier1DDeriv`, `gevreyFourierProd`, `norm_iteratedFDeriv_gevreyFourierProd_le`,
   `norm_gevreyFourierProd_sub_one_le`, and `nPointMinkFourierPos_timeMollify4D`: smooth
   bounded Fourier multiplier `∏ j, ∫ s, gevreyScaled1D 1 s * exp (I * r * p_j⁰ * s)` with
   polynomial-free derivative bounds `‖D^k‖ ≤ (m * r)^k` and `‖· - 1‖ ≤ m * r * ‖p‖`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Difference-Variable Euclidean Wick Embedding -/

/-- Difference-variable Euclidean Wick-rotation map `ξ ↦ (fun k => ![I * ξ k 0, ξ k 1, ξ k 2, ξ k 3])`. -/
def euclidWickOfDiff (m : ℕ) (ξ : Fin m → Momentum) : Fin m → (Fin 4 → ℂ) :=
  fun k => ![I * (ξ k 0 : ℂ), (ξ k 1 : ℂ), (ξ k 2 : ℂ), (ξ k 3 : ℂ)]

lemma euclidWickDiff_eq_ofDiff (m : ℕ) (x : Fin (m + 1) → Momentum) :
    euclidWickDiff m x = euclidWickOfDiff m (fun k => x k.succ - x k.castSucc) := by
  ext k μ; fin_cases μ <;> simp [euclidWickDiff, euclidWickOfDiff]

lemma euclidWickOfDiff_mem_forwardTube {m : ℕ} {ξ : Fin m → Momentum} (hξ : ∀ k : Fin m, 0 < ξ k 0) :
    euclidWickOfDiff m ξ ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
  have him : imVec (euclidWickOfDiff m ξ k) = ![ξ k 0, 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [imVec, euclidWickOfDiff]
  rw [him]
  exact ⟨by simp [hξ k], by simp [minkowskiQuad]; exact sq_pos_of_pos (hξ k)⟩

lemma euclidWickOfDiff_joinTimeSpace4D (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    euclidWickOfDiff m (joinTimeSpace4D m τ y) =
      ofRealConfig (joinTimeSpace4D m 0 y) + (((1 : ℝ) : ℂ) * I) • ofRealConfig (joinTimeSpace4D m τ 0) := by
  ext k μ
  refine Fin.cases ?_ (fun a => ?_) μ
  · simp [euclidWickOfDiff, ofRealConfig, ofRealVec, joinTimeSpace4D_apply_zero]
  · fin_cases a
    · change (joinTimeSpace4D m τ y k 1 : ℂ) = (joinTimeSpace4D m 0 y k 1 : ℂ) +
        (((1 : ℝ) : ℂ) * I) * (joinTimeSpace4D m τ 0 k 1 : ℂ)
      rw [show (1 : Fin 4) = Fin.succ 0 from rfl, joinTimeSpace4D_apply_succ,
        joinTimeSpace4D_apply_succ, joinTimeSpace4D_apply_succ]; simp
    · change (joinTimeSpace4D m τ y k 2 : ℂ) = (joinTimeSpace4D m 0 y k 2 : ℂ) +
        (((1 : ℝ) : ℂ) * I) * (joinTimeSpace4D m τ 0 k 2 : ℂ)
      rw [show (2 : Fin 4) = Fin.succ 1 from rfl, joinTimeSpace4D_apply_succ,
        joinTimeSpace4D_apply_succ, joinTimeSpace4D_apply_succ]; simp
    · change (joinTimeSpace4D m τ y k 3 : ℂ) = (joinTimeSpace4D m 0 y k 3 : ℂ) +
        (((1 : ℝ) : ℂ) * I) * (joinTimeSpace4D m τ 0 k 3 : ℂ)
      rw [show (3 : Fin 4) = Fin.succ 2 from rfl, joinTimeSpace4D_apply_succ,
        joinTimeSpace4D_apply_succ, joinTimeSpace4D_apply_succ]; simp

lemma continuous_euclidWickOfDiff (m : ℕ) : Continuous (euclidWickOfDiff m) := by
  refine continuous_pi fun k => continuous_pi fun μ => ?_
  fin_cases μ <;> simp only [euclidWickOfDiff] <;> fun_prop

/-! ### Bounded 1D Gevrey Fourier Multiplier `gevreyFourierProd` -/

lemma integrable_gevreyScaled1D {r : ℝ} (hr : 0 < r) : Integrable (gevreyScaled1D r) volume := by
  refine gevreyScaled1D_contDiff.continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(r / 2)) (b := r / 2)) fun s hs => ?_
  by_contra hnot
  have hge : r / 2 ≤ |s| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hs (gevreyScaled1D_eq_zero_of_abs_ge hr hge)

/-- `k`-th derivative of the 1D Fourier transform of `gevreyScaled1D 1`:
`t ↦ ∫ s, (I * s)^k * gevreyScaled1D 1 s * exp (I * s * t)`. -/
def gevreyFourier1DDeriv (k : ℕ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, (I * (s : ℂ)) ^ k * (gevreyScaled1D 1 s : ℂ) * Complex.exp (I * (s : ℂ) * (t : ℂ))

private lemma gevreyFourier1DDeriv_zero_at_zero : gevreyFourier1DDeriv 0 0 = 1 := by
  unfold gevreyFourier1DDeriv
  simp only [pow_zero, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  change (∫ s : ℝ, Complex.ofRealCLM (gevreyScaled1D 1 s)) = 1
  rw [Complex.ofRealCLM.integral_comp_comm (integrable_gevreyScaled1D zero_lt_one),
    Complex.ofRealCLM_apply, gevreyScaled1D_integral zero_lt_one, Complex.ofReal_one]

private lemma norm_gevreyFourier1DDeriv_le (k : ℕ) (t : ℝ) :
    ‖gevreyFourier1DDeriv k t‖ ≤ (1 / 2 : ℝ) ^ k := by
  unfold gevreyFourier1DDeriv
  have hle : ‖∫ s : ℝ, (I * (s : ℂ)) ^ k * (gevreyScaled1D 1 s : ℂ) * Complex.exp (I * (s : ℂ) * (t : ℂ))‖ ≤
      ∫ s : ℝ, (1 / 2 : ℝ) ^ k * gevreyScaled1D 1 s := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_gevreyScaled1D zero_lt_one).const_mul ((1 / 2 : ℝ) ^ k)) (ae_of_all _ fun s => ?_))
    dsimp only
    by_cases hs : |s| < 1 / 2
    · rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg zero_lt_one s)]
      have hexp : ‖Complex.exp (I * (s : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs.le k) (gevreyScaled1D_nonneg zero_lt_one s)
    · push Not at hs; rw [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hs]; simp
  exact hle.trans_eq (by rw [integral_const_mul, gevreyScaled1D_integral zero_lt_one, mul_one])

private lemma hasDerivAt_gevreyFourier1DDeriv (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (gevreyFourier1DDeriv k) (gevreyFourier1DDeriv (k + 1) t₀) t₀ := by
  let F (t s : ℝ) : ℂ := (I * (s : ℂ)) ^ k * (gevreyScaled1D 1 s : ℂ) * Complex.exp (I * (s : ℂ) * (t : ℂ))
  let F' (t s : ℝ) : ℂ := (I * (s : ℂ)) ^ (k + 1) * (gevreyScaled1D 1 s : ℂ) * Complex.exp (I * (s : ℂ) * (t : ℂ))
  have hF_cont (t : ℝ) : Continuous (F t) :=
    (((continuous_const.mul Complex.continuous_ofReal).pow k).mul
      (Complex.continuous_ofReal.comp gevreyScaled1D_contDiff.continuous)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hF'_cont : Continuous (F' t₀) :=
    (((continuous_const.mul Complex.continuous_ofReal).pow (k + 1)).mul
      (Complex.continuous_ofReal.comp gevreyScaled1D_contDiff.continuous)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hbound_int : Integrable (fun s : ℝ => (1 / 2 : ℝ) ^ (k + 1) * gevreyScaled1D 1 s) volume :=
    (integrable_gevreyScaled1D zero_lt_one).const_mul ((1 / 2 : ℝ) ^ (k + 1))
  have hint_t0 : Integrable (F t₀) volume := by
    refine ((integrable_gevreyScaled1D zero_lt_one).const_mul ((1 / 2 : ℝ) ^ k)).mono'
      (hF_cont t₀).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    dsimp only [F]
    by_cases hs : |s| < 1 / 2
    · rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg zero_lt_one s),
        show I * (s : ℂ) * (t₀ : ℂ) = ((s * t₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs.le k) (gevreyScaled1D_nonneg zero_lt_one s)
    · push Not at hs; rw [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hs]; simp
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable) hint_t0
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun s t _ => by
      dsimp only [F']
      by_cases hs : |s| < 1 / 2
      · rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg zero_lt_one s),
          show I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs.le (k + 1)) (gevreyScaled1D_nonneg zero_lt_one s)
      · push Not at hs; rw [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hs]; simp)
    hbound_int
    (ae_of_all _ fun s t _ => by
      have h1 : HasDerivAt (fun u : ℝ => I * (s : ℂ) * (u : ℂ)) (I * (s : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (s : ℂ))
      have h2 := h1.cexp.const_mul ((I * (s : ℂ)) ^ k * (gevreyScaled1D 1 s : ℂ))
      exact h2.congr_deriv (by dsimp only [F']; rw [pow_succ]; ring))
  exact hd.2

private lemma iteratedDeriv_gevreyFourier1D (k : ℕ) :
    iteratedDeriv k (gevreyFourier1DDeriv 0) = gevreyFourier1DDeriv k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hasDerivAt_gevreyFourier1DDeriv k t).deriv

private lemma contDiff_gevreyFourier1D : ContDiff ℝ (⊤ : ℕ∞) (gevreyFourier1DDeriv 0) := by
  have hnat (n : ℕ) : ∀ k : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (gevreyFourier1DDeriv k) := by
    induction n with
    | zero =>
      intro k; change ContDiff ℝ (0 : WithTop ℕ∞) (gevreyFourier1DDeriv k)
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gevreyFourier1DDeriv k t).continuousAt
    | succ n ih =>
      intro k; change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (gevreyFourier1DDeriv k)
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_gevreyFourier1DDeriv k t).differentiableAt, by simp, ?_⟩
      have hd : deriv (gevreyFourier1DDeriv k) = gevreyFourier1DDeriv (k + 1) :=
        funext fun t => (hasDerivAt_gevreyFourier1DDeriv k t).deriv
      rw [hd]; exact ih (k + 1)
  exact contDiff_infty.mpr fun n => hnat n 0

/-- Product of 1D Gevrey Fourier multipliers `p ↦ ∏ j, gevreyFourier1DDeriv 0 (r * p j 0)`. -/
def gevreyFourierProd (m : ℕ) (r : ℝ) (p : Fin m → Momentum) : ℂ :=
  ∏ j : Fin m, gevreyFourier1DDeriv 0 (r * p j 0)

private lemma contDiff_finset_prod_f {ι : Type*} (s : Finset ι) (f : ι → (Fin m → Momentum) → ℂ)
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → Momentum => (1 : ℂ)))
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ j ∈ insert a s, f j x) = fun x => f a x * ∏ j ∈ s, f j x :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun]; exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma contDiff_gevreyFourierProd (m : ℕ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gevreyFourierProd m r) :=
  contDiff_finset_prod_f Finset.univ _ fun j _ =>
    contDiff_gevreyFourier1D.comp
      (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j)))

lemma norm_iteratedFDeriv_gevreyFourierProd_le {m : ℕ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (p : Fin m → Momentum) :
    ‖iteratedFDeriv ℝ n (gevreyFourierProd m r) p‖ ≤ ((m : ℝ) * r) ^ n := by
  have hsingle (j : Fin m) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun q : Fin m → Momentum => gevreyFourier1DDeriv 0 (r * q j 0)) p‖ ≤ r ^ i := by
    let L : (Fin m → Momentum) →L[ℝ] ℝ :=
      r • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j))
    have hL_norm : ‖L‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr.le fun q => by
      change ‖r * q j 0‖ ≤ r * ‖q‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (q j) 0).trans (norm_le_pi_norm q j)) hr.le
    rw [show (fun q : Fin m → Momentum => gevreyFourier1DDeriv 0 (r * q j 0)) = gevreyFourier1DDeriv 0 ∘ L from rfl,
      L.iteratedFDeriv_comp_right contDiff_gevreyFourier1D p (WithTop.coe_le_coe.mpr le_top)]
    refine ((iteratedFDeriv ℝ i (gevreyFourier1DDeriv 0) (L p)).norm_compContinuousLinearMap_le _).trans ?_
    have hder : ‖iteratedFDeriv ℝ i (gevreyFourier1DDeriv 0) (L p)‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_gevreyFourier1D]
      exact (norm_gevreyFourier1DDeriv_le i (L p)).trans (pow_le_one₀ (by positivity) (by norm_num))
    have hprod_L : ∏ _a : Fin i, ‖L‖ ≤ r ^ i :=
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL_norm).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    exact (mul_le_mul hder hprod_L (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hind (s : Finset (Fin m)) : ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun q : Fin m → Momentum => ∏ j ∈ s, gevreyFourier1DDeriv 0 (r * q j 0)) p‖ ≤
        ((s.card : ℝ) * r) ^ k := by
    induction s using Finset.induction_on with
    | empty =>
      intro k; simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (1 : ℂ), Pi.zero_apply, norm_zero]; positivity
    | @insert j₀ s hj₀ ih =>
      intro k
      have hfun : (fun q : Fin m → Momentum => ∏ j ∈ insert j₀ s, gevreyFourier1DDeriv 0 (r * q j 0)) =
          fun q => gevreyFourier1DDeriv 0 (r * q j₀ 0) * ∏ j ∈ s, gevreyFourier1DDeriv 0 (r * q j 0) :=
        funext fun _ => Finset.prod_insert hj₀
      rw [hfun]
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => gevreyFourier1DDeriv 0 (r * q j₀ 0)) :=
        contDiff_gevreyFourier1D.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j₀)))
      have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => ∏ j ∈ s, gevreyFourier1DDeriv 0 (r * q j 0)) :=
        contDiff_finset_prod_f s _ fun j _ => contDiff_gevreyFourier1D.comp
          (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j)))
      refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞)) hcd1 hcd2 p (WithTop.coe_le_coe.mpr le_top)).trans ?_
      have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q => gevreyFourier1DDeriv 0 (r * q j₀ 0)) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun q => ∏ j ∈ s, gevreyFourier1DDeriv 0 (r * q j 0)) p‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (r ^ i * ((s.card : ℝ) * r) ^ (k - i)) :=
        Finset.sum_le_sum fun i _ => by
          have hm := mul_le_mul (hsingle j₀ i) (ih (k - i)) (norm_nonneg _) (by positivity)
          calc (k.choose i : ℝ) * _ * _ = (k.choose i : ℝ) * (_ * _) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      refine hsum.trans_eq ?_
      rw [Finset.card_insert_of_notMem hj₀, Nat.cast_add, Nat.cast_one]
      have hbin : (r + (s.card : ℝ) * r) ^ k =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (r ^ i * ((s.card : ℝ) * r) ^ (k - i)) := by
        rw [add_pow]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hbin]; congr 1; ring
  change ‖iteratedFDeriv ℝ n (fun q : Fin m → Momentum => ∏ j : Fin m, gevreyFourier1DDeriv 0 (r * q j 0)) p‖ ≤ _
  simpa only [Finset.card_univ, Fintype.card_fin] using hind Finset.univ n

lemma norm_gevreyFourierProd_sub_one_le {m : ℕ} {r : ℝ} (hr : 0 < r) (p : Fin m → Momentum) :
    ‖gevreyFourierProd m r p - 1‖ ≤ ((m : ℝ) * r) * ‖p‖ := by
  have h0 : gevreyFourierProd m r 0 = 1 := by
    unfold gevreyFourierProd; simp [gevreyFourier1DDeriv_zero_at_zero]
  rw [← h0]
  have hbd : ∀ q ∈ segment ℝ (0 : Fin m → Momentum) p, ‖fderiv ℝ (gevreyFourierProd m r) q‖ ≤ (m : ℝ) * r := fun q _ => by
    simpa [norm_iteratedFDeriv_one, pow_one] using norm_iteratedFDeriv_gevreyFourierProd_le (m := m) hr 1 q
  simpa [sub_zero] using (convex_segment (0 : Fin m → Momentum) p).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => (contDiff_gevreyFourierProd m r).differentiable (by simp) q) hbd
    (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p)

lemma integrable_pow_mul_pi_schwartz {m d : ℕ} (f : SchwartzMap (Fin m → Fin d → ℝ) ℂ) (k : ℕ) :
    Integrable (fun x : Fin m → Fin d → ℝ => ‖x‖ ^ k * ‖f x‖) volume := by
  let N : ℕ := k + 2 * (m * d)
  let C : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * SchwartzMap.seminorm ℂ i 0 f
  have hdom : Integrable (fun x : Fin m → Fin d → ℝ =>
      C * ∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|)⁻¹ ^ 2) volume := by
    refine Integrable.const_mul ?_ C
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin m) (v : Fin d → ℝ) => ∏ a : Fin d, (1 + |v a|)⁻¹ ^ 2) fun _ => by
      rw [volume_pi]
      exact Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) => (1 + |t|)⁻¹ ^ 2) fun _ =>
        integrable_inv_one_add_abs_sq
  refine hdom.mono' ((continuous_norm.pow k).mul f.continuous.norm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))]
  have hprod_le : (∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|) ^ 2) ≤ (1 + ‖x‖) ^ (2 * (m * d)) := by
    have h1 : ∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|) ^ 2 ≤
        ∏ _j : Fin m, ∏ _a : Fin d, (1 + ‖x‖) ^ 2 :=
      Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun j _ =>
        Finset.prod_le_prod (fun _ _ => by positivity) fun a _ =>
          pow_le_pow_left₀ (by positivity) (by
            have := (norm_le_pi_norm (x j) a).trans (norm_le_pi_norm x j)
            rw [Real.norm_eq_abs] at this; linarith) 2
    refine h1.trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; congr 1; ring
  have hbound : (1 + ‖x‖) ^ N * ‖f x‖ ≤ C := by
    have hbin : (1 + ‖x‖) ^ N = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ‖x‖ ^ i := by
      rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
    rw [hbin, Finset.sum_mul]; dsimp only [C]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs := SchwartzMap.le_seminorm ℂ i 0 f x
    rw [norm_iteratedFDeriv_zero] at hs
    calc (N.choose i : ℝ) * ‖x‖ ^ i * ‖f x‖ = (N.choose i : ℝ) * (‖x‖ ^ i * ‖f x‖) := by ring
      _ ≤ (N.choose i : ℝ) * SchwartzMap.seminorm ℂ i 0 f :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have hpos_prod : 0 < ∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|) ^ 2 :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hinv : (∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|)⁻¹ ^ 2) =
      (∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|) ^ 2)⁻¹ := by
    simp only [inv_pow, Finset.prod_inv_distrib]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos_prod]
  have hk_le : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
  calc ‖x‖ ^ k * ‖f x‖ * (∏ j : Fin m, ∏ a : Fin d, (1 + |x j a|) ^ 2)
      ≤ (1 + ‖x‖) ^ k * ‖f x‖ * (1 + ‖x‖) ^ (2 * (m * d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)) hprod_le hpos_prod.le (by positivity)
    _ = (1 + ‖x‖) ^ N * ‖f x‖ := by dsimp only [N]; rw [pow_add]; ring
    _ ≤ C := hbound

lemma nPointMinkFourierPos_timeMollify4D {m : ℕ} {r : ℝ} (hr : 0 < r)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) (p : Fin m → Momentum) :
    nPointMinkFourierPosCLE m (timeMollify4D 0 r g) p =
      gevreyFourierProd m r p * spatialFT4DCLE m g (fun j a => p j a.succ) := by
  rw [nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  let e := (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv.symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hint : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      timeMollify4D 0 r g (joinTimeSpace4D m q.1 q.2) *
        Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (joinTimeSpace4D m q.1 q.2 j) : ℂ)))
      (volume.prod volume) := by
    change Integrable ((fun ξ => timeMollify4D 0 r g ξ *
      Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ξ j) : ℂ))) ∘ e) _
    refine (hmp.integrable_comp_emb e.measurableEmbedding).mpr ?_
    have hnorm_int : Integrable (fun ξ : Fin m → Momentum => ‖timeMollify4D 0 r g ξ‖) volume := by
      simpa using integrable_pow_mul_pi_schwartz (timeMollify4D 0 r g) 0
    refine hnorm_int.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((timeMollify4D 0 r g).continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun j _ => Complex.continuous_ofReal.comp
          (by
            have hmb : (fun ξ : Fin m → Momentum => minkowskiBilin (p j) (ξ j)) =
                fun ξ => p j 0 * ξ j 0 - p j 1 * ξ j 1 - p j 2 * ξ j 2 - p j 3 * ξ j 3 := rfl
            rw [hmb]; fun_prop))))).aestronglyMeasurable
    · rw [norm_mul, show I * ∑ j : Fin m, (minkowskiBilin (p j) (ξ j) : ℂ) =
          ((∑ j : Fin m, minkowskiBilin (p j) (ξ j) : ℝ) : ℂ) * I by rw [Complex.ofReal_sum, mul_comm],
        Complex.norm_exp_ofReal_mul_I, mul_one]
  change (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      timeMollify4D 0 r g (joinTimeSpace4D m q.1 q.2) *
        Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (joinTimeSpace4D m q.1 q.2 j) : ℂ))
      ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_prod _ hint]
  have hfact : (∫ τ : Fin m → ℝ, ∫ y : Fin m → Fin 3 → ℝ,
      timeMollify4D 0 r g (joinTimeSpace4D m τ y) *
        Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (joinTimeSpace4D m τ y j) : ℂ))) =
      (∫ τ : Fin m → ℝ, ∏ j : Fin m, ((gevreyScaled1D r (τ j) : ℂ) * Complex.exp (I * (τ j : ℂ) * (p j 0 : ℂ)))) *
        spatialFT4DCLE m g (fun j a => p j a.succ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only; rw [spatialFT4DCLE_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    change (∏ j : Fin m, (gevreyScaled1D r (joinTimeSpace4D m τ y j 0 - 0) : ℂ)) *
        g (fun j a => joinTimeSpace4D m τ y j a.succ) *
        Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (joinTimeSpace4D m τ y j) : ℂ)) = _
    simp_rw [joinTimeSpace4D_apply_zero, joinTimeSpace4D_apply_succ, sub_zero]
    have hph : I * ∑ j : Fin m, (minkowskiBilin (p j) (joinTimeSpace4D m τ y j) : ℂ) =
        (∑ j : Fin m, I * (τ j : ℂ) * (p j 0 : ℂ)) +
        (-I * ∑ j : Fin m, ∑ a : Fin 3, ((p j a.succ * y j a : ℝ) : ℂ)) := by
      have hterm (j : Fin m) : (minkowskiBilin (p j) (joinTimeSpace4D m τ y j) : ℂ) =
          (p j 0 : ℂ) * (τ j : ℂ) - ∑ a : Fin 3, ((p j a.succ * y j a : ℝ) : ℂ) := by
        unfold minkowskiBilin minkDot
        have h1 : joinTimeSpace4D m τ y j 1 = y j 0 := joinTimeSpace4D_apply_succ τ y j 0
        have h2 : joinTimeSpace4D m τ y j 2 = y j 1 := joinTimeSpace4D_apply_succ τ y j 1
        have h3 : joinTimeSpace4D m τ y j 3 = y j 2 := joinTimeSpace4D_apply_succ τ y j 2
        simp only [joinTimeSpace4D_apply_zero, h1, h2, h3, Fin.sum_univ_three,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      have h1 : (∑ j : Fin m, I * ((p j 0 : ℂ) * (τ j : ℂ))) = ∑ j : Fin m, I * (τ j : ℂ) * (p j 0 : ℂ) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hph, Complex.exp_add, Complex.exp_sum, Finset.prod_mul_distrib]; ring
  rw [hfact]; congr 1
  rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j : Fin m => fun t : ℝ => (gevreyScaled1D r t : ℂ) * Complex.exp (I * (t : ℂ) * (p j 0 : ℂ)))]
  unfold gevreyFourierProd
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
    (fun s : ℝ => (gevreyScaled1D r s : ℂ) * Complex.exp (I * (s : ℂ) * (p j 0 : ℂ))) r (hR := hr.le)
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hdim, pow_one] at hsc
  have h1 := congrArg (r • ·) hsc
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h1
  rw [← h1, Complex.real_smul, ← integral_const_mul]
  unfold gevreyFourier1DDeriv
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only; simp only [smul_eq_mul, pow_zero, one_mul, gevreyScaled1D,
    mul_div_cancel_left₀ _ hr.ne', div_one, inv_one, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  congr 2; ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
