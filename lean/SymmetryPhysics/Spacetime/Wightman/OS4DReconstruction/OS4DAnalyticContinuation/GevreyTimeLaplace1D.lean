/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidDiffMatch4D

/-!
# 1D Gevrey Time-Laplace Multiplier and Time-Mollified Schwartz Approximation

Constructs:
1. The smooth 1D Gevrey-2 Laplace multiplier product `gevreyLaplaceProd m r` with exponential
   derivative bounds `norm_iteratedFDeriv_gevreyLaplaceProd_le` and
   `norm_gevreyLaplaceProd_sub_one_le`.
2. The time-mollified Schwartz test function `timeMollify4D τ₀ r g` and its exact factorization
   `euclidLaplaceRaw_timeMollify4D` into `gevreyLaplaceProd m r` times the Euclidean exponential
   wave `exp (-∑ τ₀ j * p j 0) * spatialFT4DCLE m g (p_sp)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical Matrix

noncomputable section

/-! ### 1D Gevrey Laplace Multiplier `gevreyLaplace1DDeriv` and Product `gevreyLaplaceProd` -/

private def gevreyLaplace1DDeriv (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, (-s) ^ k * gevreyScaled1D 1 s * Real.exp (-s * t)

private lemma gevreyLaplace1DDeriv_zero_at_zero : gevreyLaplace1DDeriv 0 0 = 1 := by
  unfold gevreyLaplace1DDeriv; simp [gevreyScaled1D_integral zero_lt_one]

private lemma integrable_mul_gevreyScaled1D (F₀ : ℝ → ℝ) (hF₀ : Continuous F₀) :
    Integrable (fun s : ℝ => F₀ s * gevreyScaled1D 1 s) volume :=
  (hF₀.mul gevreyScaled1D_contDiff.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun s hs => by
      by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have h0 : gevreyScaled1D 1 s = 0 := gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one (by
        rcases hnot with h | h
        · exact le_trans (by linarith) (neg_le_abs s)
        · exact le_trans h.le (le_abs_self s))
      exact hs (by simp [h0]))

private lemma abs_gevreyLaplace1DDeriv_le (k : ℕ) (t : ℝ) :
    |gevreyLaplace1DDeriv k t| ≤ (1 / 2 : ℝ) ^ k * Real.exp (|t| / 2) := by
  unfold gevreyLaplace1DDeriv
  have hint1 : Integrable (gevreyScaled1D 1) volume := by
    simpa using integrable_mul_gevreyScaled1D (fun _ => 1) continuous_const
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∫ s : ℝ, |(-s) ^ k * gevreyScaled1D 1 s * Real.exp (-s * t)| ≤
      ∫ s : ℝ, gevreyScaled1D 1 s * ((1 / 2 : ℝ) ^ k * Real.exp (|t| / 2)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint1.mul_const _) (ae_of_all _ fun s => ?_)
    dsimp only
    by_cases hs : |s| < 1 / 2
    · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg (gevreyScaled1D_nonneg zero_lt_one s),
        abs_of_pos (Real.exp_pos _)]
      have h1 : |s| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg s) hs.le k
      have h2 : Real.exp (-s * t) ≤ Real.exp (|t| / 2) := Real.exp_le_exp.mpr (by
        have ha : -s * t ≤ |s| * |t| := by
          have := le_abs_self (-s * t); rw [abs_mul, abs_neg] at this; exact this
        have hb : |s| * |t| ≤ (1 / 2 : ℝ) * |t| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg t)
        linarith)
      have hmul := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      calc |s| ^ k * gevreyScaled1D 1 s * Real.exp (-s * t)
          = gevreyScaled1D 1 s * (|s| ^ k * Real.exp (-s * t)) := by ring
        _ ≤ gevreyScaled1D 1 s * ((1 / 2 : ℝ) ^ k * Real.exp (|t| / 2)) :=
            mul_le_mul_of_nonneg_left hmul (gevreyScaled1D_nonneg zero_lt_one s)
    · push Not at hs; rw [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hs]; simp
  exact hle.trans_eq (by rw [integral_mul_const, gevreyScaled1D_integral zero_lt_one, one_mul])

private lemma hasDerivAt_gevreyLaplace1DDeriv (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (gevreyLaplace1DDeriv k) (gevreyLaplace1DDeriv (k + 1) t₀) t₀ := by
  let F (t s : ℝ) : ℝ := (-s) ^ k * gevreyScaled1D 1 s * Real.exp (-s * t)
  let F' (t s : ℝ) : ℝ := (-s) ^ (k + 1) * gevreyScaled1D 1 s * Real.exp (-s * t)
  have hF_cont (t : ℝ) : Continuous (F t) :=
    (((continuous_neg.pow k).mul gevreyScaled1D_contDiff.continuous).mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)))
  have hF'_cont : Continuous (F' t₀) :=
    (((continuous_neg.pow (k + 1)).mul gevreyScaled1D_contDiff.continuous).mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)))
  have hbound_int : Integrable (fun s : ℝ => (1 / 2 : ℝ) ^ (k + 1) * Real.exp ((|t₀| + 1) / 2) * gevreyScaled1D 1 s) volume :=
    integrable_mul_gevreyScaled1D _ continuous_const
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    (by
      have hrew : F t₀ = fun s => ((-s) ^ k * Real.exp (-s * t₀)) * gevreyScaled1D 1 s :=
        funext fun s => by dsimp only [F]; ring
      rw [hrew]; exact integrable_mul_gevreyScaled1D _ (by fun_prop))
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun s t ht => by
      dsimp only [F']; rw [Real.norm_eq_abs]
      by_cases hs : |s| < 1 / 2
      · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg (gevreyScaled1D_nonneg zero_lt_one s),
          abs_of_pos (Real.exp_pos _)]
        have ht_le : |t| ≤ |t₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht; have := abs_sub_abs_le_abs_sub t t₀; linarith
        have h1 : |s| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg s) hs.le (k + 1)
        have h2 : Real.exp (-s * t) ≤ Real.exp ((|t₀| + 1) / 2) := Real.exp_le_exp.mpr (by
          have ha : -s * t ≤ |s| * |t| := by
            have := le_abs_self (-s * t); rw [abs_mul, abs_neg] at this; exact this
          nlinarith [abs_nonneg s, abs_nonneg t])
        have hmul := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        calc |s| ^ (k + 1) * gevreyScaled1D 1 s * Real.exp (-s * t)
            = (|s| ^ (k + 1) * Real.exp (-s * t)) * gevreyScaled1D 1 s := by ring
          _ ≤ ((1 / 2 : ℝ) ^ (k + 1) * Real.exp ((|t₀| + 1) / 2)) * gevreyScaled1D 1 s :=
              mul_le_mul_of_nonneg_right hmul (gevreyScaled1D_nonneg zero_lt_one s)
      · push Not at hs; rw [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hs]; simp)
    hbound_int
    (ae_of_all _ fun s t _ => by
      have h1 : HasDerivAt (fun u : ℝ => -s * u) (-s) t := by simpa using (hasDerivAt_id t).const_mul (-s)
      have h2 := h1.exp.const_mul ((-s) ^ k * gevreyScaled1D 1 s)
      exact h2.congr_deriv (by dsimp only [F']; rw [pow_succ]; ring))
  exact hd.2

private lemma iteratedDeriv_gevreyLaplace1D (k : ℕ) :
    iteratedDeriv k (gevreyLaplace1DDeriv 0) = gevreyLaplace1DDeriv k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hasDerivAt_gevreyLaplace1DDeriv k t).deriv

private lemma contDiff_gevreyLaplace1D : ContDiff ℝ (⊤ : ℕ∞) (gevreyLaplace1DDeriv 0) := by
  have hnat (n : ℕ) : ∀ k : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (gevreyLaplace1DDeriv k) := by
    induction n with
    | zero =>
      intro k
      change ContDiff ℝ (0 : WithTop ℕ∞) (gevreyLaplace1DDeriv k)
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gevreyLaplace1DDeriv k t).continuousAt
    | succ n ih =>
      intro k
      change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (gevreyLaplace1DDeriv k)
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_gevreyLaplace1DDeriv k t).differentiableAt, ?_, ?_⟩
      · exact by simp
      · have hd : deriv (gevreyLaplace1DDeriv k) = gevreyLaplace1DDeriv (k + 1) :=
          funext fun t => (hasDerivAt_gevreyLaplace1DDeriv k t).deriv
        rw [hd]; exact ih (k + 1)
  exact contDiff_infty.mpr fun n => hnat n 0

private lemma contDiff_finset_prod_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℂ)))
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ j ∈ insert a s, f j x) = fun x => f a x * ∏ j ∈ s, f j x :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Product of 1D Gevrey Laplace multipliers `p ↦ ∏ j, gevreyLaplace1DDeriv 0 (r * p j 0)`. -/
def gevreyLaplaceProd (m : ℕ) (r : ℝ) (p : Fin m → Momentum) : ℂ :=
  ∏ j : Fin m, (gevreyLaplace1DDeriv 0 (r * p j 0) : ℂ)

lemma contDiff_gevreyLaplaceProd (m : ℕ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gevreyLaplaceProd m r) :=
  contDiff_finset_prod_c Finset.univ _ fun j _ =>
    Complex.ofRealCLM.contDiff.comp (contDiff_gevreyLaplace1D.comp
      (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j))))

lemma gevreyLaplaceProd_zero (m : ℕ) (r : ℝ) : gevreyLaplaceProd m r 0 = 1 := by
  unfold gevreyLaplaceProd; simp [gevreyLaplace1DDeriv_zero_at_zero]

lemma norm_iteratedFDeriv_gevreyLaplaceProd_le {m : ℕ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (p : Fin m → Momentum) :
    ‖iteratedFDeriv ℝ n (gevreyLaplaceProd m r) p‖ ≤
      ((m : ℝ) * r) ^ n * Real.exp ((r / 2) * ∑ j : Fin m, |p j 0|) := by
  have hsingle (j : Fin m) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun q : Fin m → Momentum => (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) p‖ ≤
        r ^ i * Real.exp ((r / 2) * |p j 0|) := by
    let L : (Fin m → Momentum) →L[ℝ] ℝ :=
      r • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j))
    have hL_norm : ‖L‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr.le fun q => by
      change ‖r * q j 0‖ ≤ r * ‖q‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (q j) 0).trans (norm_le_pi_norm q j)) hr.le
    have hfun : (fun q : Fin m → Momentum => (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) =
        Complex.ofRealCLM ∘ (gevreyLaplace1DDeriv 0 ∘ L) := rfl
    rw [hfun]
    have hcomp1 := Complex.ofRealCLM.iteratedFDeriv_comp_left (i := i) (x := p)
      ((contDiff_gevreyLaplace1D.comp L.contDiff).contDiffAt) (WithTop.coe_le_coe.mpr le_top)
    rw [hcomp1]
    have hclm1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simp [Complex.norm_real]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    refine (mul_le_mul_of_nonneg_right hclm1 (norm_nonneg _)).trans ?_
    rw [one_mul, L.iteratedFDeriv_comp_right contDiff_gevreyLaplace1D p (by exact_mod_cast le_top)]
    refine ((iteratedFDeriv ℝ i (gevreyLaplace1DDeriv 0) (L p)).norm_compContinuousLinearMap_le _).trans ?_
    have hder_eq : ‖iteratedFDeriv ℝ i (gevreyLaplace1DDeriv 0) (L p)‖ ≤ Real.exp ((r / 2) * |p j 0|) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_gevreyLaplace1D, Real.norm_eq_abs]
      refine (abs_gevreyLaplace1DDeriv_le i (L p)).trans ?_
      have hhalf : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have habs : |L p| / 2 = (r / 2) * |p j 0| := by
        change |r * p j 0| / 2 = _; rw [abs_mul, abs_of_pos hr]; ring
      rw [habs]; exact mul_le_of_le_one_left (Real.exp_pos _).le hhalf
    have hprod_L : ∏ _a : Fin i, ‖L‖ ≤ r ^ i := by
      calc ∏ _a : Fin i, ‖L‖ ≤ ∏ _a : Fin i, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL_norm
        _ = r ^ i := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul hder_eq hprod_L (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
  have hind (s : Finset (Fin m)) : ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun q : Fin m → Momentum => ∏ j ∈ s, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) p‖ ≤
        ((s.card : ℝ) * r) ^ k * Real.exp ((r / 2) * ∑ j ∈ s, |p j 0|) := by
    induction s using Finset.induction_on with
    | empty =>
      intro k; simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (1 : ℂ), Pi.zero_apply, norm_zero]; positivity
    | @insert j₀ s hj₀ ih =>
      intro k
      have hfun : (fun q : Fin m → Momentum => ∏ j ∈ insert j₀ s, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) =
          fun q => (gevreyLaplace1DDeriv 0 (r * q j₀ 0) : ℂ) * ∏ j ∈ s, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ) :=
        funext fun _ => Finset.prod_insert hj₀
      rw [hfun]
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => (gevreyLaplace1DDeriv 0 (r * q j₀ 0) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_gevreyLaplace1D.comp
          (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j₀))))
      have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => ∏ j ∈ s, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) :=
        contDiff_finset_prod_c s _ fun j _ => Complex.ofRealCLM.contDiff.comp (contDiff_gevreyLaplace1D.comp
          (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j))))
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞)) hcd1 hcd2 p (by exact_mod_cast le_top)
      refine hleib.trans ?_
      have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q => (gevreyLaplace1DDeriv 0 (r * q j₀ 0) : ℂ)) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun q => ∏ j ∈ s, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) p‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (r ^ i * ((s.card : ℝ) * r) ^ (k - i)) *
            Real.exp ((r / 2) * ∑ j ∈ insert j₀ s, |p j 0|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmul := mul_le_mul (hsingle j₀ i) (ih (k - i)) (norm_nonneg _) (by positivity)
        have hexp : Real.exp ((r / 2) * |p j₀ 0|) * Real.exp ((r / 2) * ∑ j ∈ s, |p j 0|) =
            Real.exp ((r / 2) * ∑ j ∈ insert j₀ s, |p j 0|) := by
          rw [← Real.exp_add, Finset.sum_insert hj₀]; congr 1; ring
        calc (k.choose i : ℝ) * _ * _ = (k.choose i : ℝ) * (_ * _) := by ring
          _ ≤ (k.choose i : ℝ) * ((r ^ i * Real.exp ((r / 2) * |p j₀ 0|)) *
                (((s.card : ℝ) * r) ^ (k - i) * Real.exp ((r / 2) * ∑ j ∈ s, |p j 0|))) :=
              mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
          _ = (k.choose i : ℝ) * (r ^ i * ((s.card : ℝ) * r) ^ (k - i)) *
                (Real.exp ((r / 2) * |p j₀ 0|) * Real.exp ((r / 2) * ∑ j ∈ s, |p j 0|)) := by ring
          _ = _ := by rw [hexp]
      refine hsum.trans_eq ?_
      rw [← Finset.sum_mul, Finset.card_insert_of_notMem hj₀, Nat.cast_add, Nat.cast_one]
      congr 1
      have hbin : (r + (s.card : ℝ) * r) ^ k =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (r ^ i * ((s.card : ℝ) * r) ^ (k - i)) := by
        rw [add_pow]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hbin]; congr 1; ring
  change ‖iteratedFDeriv ℝ n (fun q : Fin m → Momentum => ∏ j : Fin m, (gevreyLaplace1DDeriv 0 (r * q j 0) : ℂ)) p‖ ≤ _
  simpa only [Finset.card_univ, Fintype.card_fin] using hind Finset.univ n

lemma norm_gevreyLaplaceProd_sub_one_le {m : ℕ} {r : ℝ} (hr : 0 < r) (p : Fin m → Momentum) :
    ‖gevreyLaplaceProd m r p - 1‖ ≤ ((m : ℝ) * r) * Real.exp ((r / 2) * ∑ j : Fin m, |p j 0|) * ‖p‖ := by
  rw [← gevreyLaplaceProd_zero m r]
  have hbd : ∀ q ∈ segment ℝ (0 : Fin m → Momentum) p,
      ‖fderiv ℝ (gevreyLaplaceProd m r) q‖ ≤ ((m : ℝ) * r) * Real.exp ((r / 2) * ∑ j : Fin m, |p j 0|) := by
    intro q hq
    rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add]
    have h1 := norm_iteratedFDeriv_gevreyLaplaceProd_le (m := m) hr 1 (b • p)
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hb1 : b ≤ 1 := by linarith
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg _) hb1
  simpa [sub_zero] using (convex_segment (0 : Fin m → Momentum) p).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => (contDiff_gevreyLaplaceProd m r).differentiable (by simp) q) hbd
    (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p)

/-! ### Time-Mollified Approximation of `euclidWaveSchwartz` -/

/-- Compactly-supported time-mollified Schwartz function `G_r (τ, y) = (∏ j, gevreyScaled1D r (τ j - τ₀ j)) * g y`. -/
def timeMollify4D {m : ℕ} (τ₀ : Fin m → ℝ) (r : ℝ)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) : SchwartzConfig m where
  toFun ξ := (∏ j : Fin m, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) * g (fun j a => ξ j a.succ)
  smooth' := by
    let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
    exact (contDiff_finset_prod_c Finset.univ _ fun j _ => Complex.ofRealCLM.contDiff.comp (gevreyScaled1D_contDiff.comp
      (((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j)).sub contDiff_const))).mul
      ((g.smooth ⊤).comp projSp.contDiff)
  decay' k n := by
    have htg_t : Function.HasTemperateGrowth (fun ξ : Fin m → Momentum =>
        ∏ j : Fin m, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) := by
      have h1 (j : Fin m) : Function.HasTemperateGrowth (fun ξ : Fin m → Momentum =>
          (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) := by
        have hcomp : HasCompactSupport (fun t : ℝ => (gevreyScaled1D r (t - τ₀ j) : ℂ)) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := τ₀ j - |r| / 2 - 1) (b := τ₀ j + |r| / 2 + 1)) fun t ht => ?_
          by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          by_cases hr0 : 0 < r
          · refine ht (by
              have hge : r / 2 ≤ |t - τ₀ j| := by
                rw [abs_of_pos hr0] at hnot
                rcases hnot with h | h
                · exact le_trans (by linarith) (neg_le_abs (t - τ₀ j))
                · exact le_trans (by linarith) (le_abs_self (t - τ₀ j))
              simp [gevreyScaled1D_eq_zero_of_abs_ge hr0 hge])
          · refine ht ?_
            have h0 : gevreyScaled1D r (t - τ₀ j) = 0 := by
              unfold gevreyScaled1D
              by_cases hr' : r = 0
              · simp [hr']
              · have hneg : r < 0 := lt_of_le_of_ne (not_lt.mp hr0) hr'
                have hge : 1 / 2 ≤ |(t - τ₀ j) / r| := by
                  rw [abs_div, le_div_iff₀ (abs_pos.mpr hr')]
                  rcases hnot with h | h
                  · have : -(t - τ₀ j) ≥ |r| / 2 + 1 := by linarith
                    linarith [neg_le_abs (t - τ₀ j)]
                  · have : t - τ₀ j ≥ |r| / 2 + 1 := by linarith
                    linarith [le_abs_self (t - τ₀ j)]
                simp [gevreyBump1D_eq_zero_of_abs_ge hge]
            simp [h0]
        have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (gevreyScaled1D r (t - τ₀ j) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (gevreyScaled1D_contDiff.comp (contDiff_id.sub contDiff_const))
        have htg1 : Function.HasTemperateGrowth (fun t : ℝ => (gevreyScaled1D r (t - τ₀ j) : ℂ)) :=
          ⟨hcd1, fun d => by
            obtain ⟨C, hC⟩ := (hcomp.iteratedFDeriv d).exists_bound_of_continuous
              (hcd1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
            exact ⟨0, max C 0, fun t => by rw [pow_zero, mul_one]; exact (hC t).trans (le_max_left C 0)⟩⟩
        let Pj : (Fin m → Momentum) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j)
        exact htg1.comp Pj.hasTemperateGrowth
      have hfin (s : Finset (Fin m)) : Function.HasTemperateGrowth (fun ξ : Fin m → Momentum =>
          ∏ j ∈ s, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) := by
        induction s using Finset.induction_on with
        | empty => simp [Function.HasTemperateGrowth.const]
        | @insert a s ha ih =>
          have hfun : (fun ξ : Fin m → Momentum => ∏ j ∈ insert a s, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) =
              fun ξ => (gevreyScaled1D r (ξ a 0 - τ₀ a) : ℂ) * ∏ j ∈ s, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ) :=
            funext fun _ => Finset.prod_insert ha
          rw [hfun]; exact (h1 a).mul ih
      exact hfin Finset.univ
    -- Product of compactly supported time factor and Schwartz spatial factor decays faster than any power of `‖ξ‖`:
    let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
    let R_t : ℝ := ‖τ₀‖ + |r| / 2 + 1
    choose k_t C_t hC_t_nn hC_t using fun i => htg_t.norm_iteratedFDeriv_le_uniform i
    let K_s : ℕ := k + (Finset.range (n + 1)).sup k_t
    let C_s (i : ℕ) : ℝ := ‖projSp‖ ^ i * ∑ j ∈ Finset.range (K_s + 1), (K_s.choose j : ℝ) * SchwartzMap.seminorm ℂ j i g
    let M : ℝ := (1 + R_t) ^ K_s * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_t i * C_s (n - i)
    refine ⟨M, fun ξ => ?_⟩
    by_cases ht_in : ∀ j : Fin m, |ξ j 0 - τ₀ j| < |r| / 2 + 1
    · have hnorm_le : 1 + ‖ξ‖ ≤ (1 + R_t) * (1 + ‖projSp ξ‖) := by
        have h1 : ‖ξ‖ ≤ R_t + ‖projSp ξ‖ := by
          refine (pi_norm_le_iff_of_nonneg (by dsimp only [R_t]; positivity)).mpr fun j =>
            (pi_norm_le_iff_of_nonneg (by dsimp only [R_t]; positivity)).mpr fun μ => ?_
          refine Fin.cases ?_ (fun a => ?_) μ
          · rw [Real.norm_eq_abs]
            have hτj : |τ₀ j| ≤ ‖τ₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ₀ j
            have hsub := abs_sub_abs_le_abs_sub (ξ j 0) (τ₀ j)
            have htj := ht_in j
            dsimp only [R_t]; linarith [norm_nonneg (projSp ξ)]
          · have hsp : ‖ξ j a.succ‖ ≤ ‖projSp ξ‖ :=
              (norm_le_pi_norm (projSp ξ j) a).trans (norm_le_pi_norm (projSp ξ) j)
            dsimp only [R_t]; linarith [norm_nonneg τ₀, abs_nonneg r]
        have hRt : 0 ≤ R_t := by dsimp only [R_t]; positivity
        have hsp : 0 ≤ ‖projSp ξ‖ := norm_nonneg _
        nlinarith
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞)) htg_t.1 ((g.smooth ⊤).comp projSp.contDiff) ξ
        (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg ξ) (by linarith : ‖ξ‖ ≤ 1 + ‖ξ‖) k) hleib (norm_nonneg _) (by positivity)).trans ?_
      rw [Finset.mul_sum]; dsimp only [M]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hsp_bd : (1 + ‖projSp ξ‖) ^ K_s * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖ ≤ C_s (n - i) := by
        have hcomp : ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖ ≤ ‖iteratedFDeriv ℝ (n - i) (⇑g) (projSp ξ)‖ * ‖projSp‖ ^ (n - i) := by
          rw [projSp.iteratedFDeriv_comp_right (g.smooth ⊤) ξ (WithTop.coe_le_coe.mpr le_top)]
          exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        have hbin : (1 + ‖projSp ξ‖) ^ K_s * ‖iteratedFDeriv ℝ (n - i) (⇑g) (projSp ξ)‖ ≤
            ∑ j ∈ Finset.range (K_s + 1), (K_s.choose j : ℝ) * SchwartzMap.seminorm ℂ j (n - i) g := by
          rw [add_comm, add_pow, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [one_pow, mul_one, mul_comm (‖projSp ξ‖ ^ j), mul_assoc]
          exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ j (n - i) g (projSp ξ)) (Nat.cast_nonneg _)
        calc (1 + ‖projSp ξ‖) ^ K_s * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖
            ≤ (1 + ‖projSp ξ‖) ^ K_s * (‖iteratedFDeriv ℝ (n - i) (⇑g) (projSp ξ)‖ * ‖projSp‖ ^ (n - i)) :=
              mul_le_mul_of_nonneg_left hcomp (by positivity)
          _ = ‖projSp‖ ^ (n - i) * ((1 + ‖projSp ξ‖) ^ K_s * ‖iteratedFDeriv ℝ (n - i) (⇑g) (projSp ξ)‖) := by ring
          _ ≤ C_s (n - i) := mul_le_mul_of_nonneg_left hbin (by positivity)
      have hpow_le : (1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) ^ (k_t i) ≤ (1 + R_t) ^ K_s * (1 + ‖projSp ξ‖) ^ K_s := by
        rw [← pow_add, ← mul_pow]
        exact (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (Nat.add_le_add_left (Finset.le_sup hi) k)).trans
          (pow_le_pow_left₀ (by positivity) hnorm_le K_s)
      calc (1 + ‖ξ‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => ∏ j : Fin m, (gevreyScaled1D r (q j 0 - τ₀ j) : ℂ)) ξ‖ *
              ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖)
          ≤ (1 + ‖ξ‖) ^ k * ((n.choose i : ℝ) * (C_t i * (1 + ‖ξ‖) ^ (k_t i)) * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hC_t i i le_rfl ξ) (Nat.cast_nonneg _)) (norm_nonneg _)) (by positivity)
        _ = (n.choose i : ℝ) * C_t i * ((1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) ^ (k_t i) * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖) := by ring
        _ ≤ (n.choose i : ℝ) * C_t i * (((1 + R_t) ^ K_s * (1 + ‖projSp ξ‖) ^ K_s) * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (hC_t_nn i))
        _ = (1 + R_t) ^ K_s * ((n.choose i : ℝ) * C_t i * ((1 + ‖projSp ξ‖) ^ K_s * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ ⇑projSp) ξ‖)) := by ring
        _ ≤ (1 + R_t) ^ K_s * ((n.choose i : ℝ) * C_t i * C_s (n - i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp_bd (mul_nonneg (Nat.cast_nonneg _) (hC_t_nn i))) (by positivity)
    · push Not at ht_in; obtain ⟨j₀, hj₀⟩ := ht_in
      have hc_abs : Continuous fun q : Fin m → Momentum => |q j₀ 0 - τ₀ j₀| := by fun_prop
      have hopen : IsOpen {q : Fin m → Momentum | |r| / 2 < |q j₀ 0 - τ₀ j₀|} :=
        isOpen_lt continuous_const hc_abs
      have hev : (fun q : Fin m → Momentum => (∏ j : Fin m, (gevreyScaled1D r (q j 0 - τ₀ j) : ℂ)) * g (fun j a => q j a.succ)) =ᶠ[𝓝 ξ]
          fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds (by show |r| / 2 < |ξ j₀ 0 - τ₀ j₀|; linarith)) fun q hq => by
          rw [Set.mem_ofPred_eq] at hq; dsimp only
          have h0 : gevreyScaled1D r (q j₀ 0 - τ₀ j₀) = 0 := by
            by_cases hr0 : 0 < r
            · rw [abs_of_pos hr0] at hq; exact gevreyScaled1D_eq_zero_of_abs_ge hr0 hq.le
            · unfold gevreyScaled1D; by_cases hr' : r = 0
              · simp [hr']
              · have hge : 1 / 2 ≤ |(q j₀ 0 - τ₀ j₀) / r| := by
                  rw [abs_div, le_div_iff₀ (abs_pos.mpr hr')]; linarith
                simp [gevreyBump1D_eq_zero_of_abs_ge hge]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h0]), zero_mul]
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (by dsimp only [R_t]; positivity)
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_t_nn i))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))))

lemma euclidLaplaceRaw_timeMollify4D {m : ℕ} (τ₀ : Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) {R₀ : ℝ} (hgR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R₀)
    (p : Fin m → Momentum) :
    euclidLaplaceRaw m (timeMollify4D τ₀ r g) p =
      gevreyLaplaceProd m r p * Complex.exp (-∑ j : Fin m, (τ₀ j : ℂ) * (p j 0 : ℂ)) *
        spatialFT4DCLE m g (fun j a => p j a.succ) := by
  unfold euclidLaplaceRaw
  let e := (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv.symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hR_tot : ∀ ξ, timeMollify4D τ₀ r g ξ ≠ 0 → ‖ξ‖ ≤ max (‖τ₀‖ + r / 2) R₀ := fun ξ hne => by
    have hprod_ne : (∏ j : Fin m, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) ≠ 0 := fun h0 => hne (by
      change (∏ j, (gevreyScaled1D r (ξ j 0 - τ₀ j) : ℂ)) * _ = 0; rw [h0, zero_mul])
    have hg_ne : g (fun j a => ξ j a.succ) ≠ 0 := fun h0 => hne (by
      change _ * g (fun j a => ξ j a.succ) = 0; rw [h0, mul_zero])
    refine (pi_norm_le_iff_of_nonneg (le_trans (by positivity) (le_max_left _ _))).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (le_trans (by positivity) (le_max_left _ _))).mpr fun μ => ?_
    refine Fin.cases ?_ (fun a => ?_) μ
    · rw [Real.norm_eq_abs]
      have hj_lt : |ξ j 0 - τ₀ j| < r / 2 := by
        by_contra hge; push Not at hge
        exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gevreyScaled1D_eq_zero_of_abs_ge hr hge]))
      have hτj : |τ₀ j| ≤ ‖τ₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ₀ j
      have hsub := abs_sub_abs_le_abs_sub (ξ j 0) (τ₀ j)
      linarith [le_max_left (‖τ₀‖ + r / 2) R₀]
    · have hy_le : ‖ξ j a.succ‖ ≤ R₀ :=
        ((norm_le_pi_norm (fun b : Fin 3 => ξ j b.succ) a).trans
          (norm_le_pi_norm (fun (i : Fin m) (b : Fin 3) => ξ i b.succ) j)).trans (hgR _ hg_ne)
      exact hy_le.trans (le_max_right _ _)
  have hint : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      timeMollify4D τ₀ r g (joinTimeSpace4D m q.1 q.2) *
        Complex.exp (euclidPhase m (joinTimeSpace4D m q.1 q.2) p)) (volume.prod volume) := by
    change Integrable ((fun ξ => timeMollify4D τ₀ r g ξ * Complex.exp (euclidPhase m ξ p)) ∘ (splitTimeSpace4D m).symm) _
    exact (hmp.integrable_comp_emb (splitTimeSpace4D m).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
      (by simpa using integrable_euclidLaplaceRaw_deriv hR_tot 0 p Fin.elim0)
  change (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      timeMollify4D τ₀ r g (joinTimeSpace4D m q.1 q.2) *
        Complex.exp (euclidPhase m (joinTimeSpace4D m q.1 q.2) p) ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_prod _ hint]
  have hfact : (∫ τ : Fin m → ℝ, ∫ y : Fin m → Fin 3 → ℝ,
      timeMollify4D τ₀ r g (joinTimeSpace4D m τ y) * Complex.exp (euclidPhase m (joinTimeSpace4D m τ y) p)) =
      (∫ τ : Fin m → ℝ, (∏ j : Fin m, ((gevreyScaled1D r (τ j - τ₀ j) : ℂ) * Complex.exp (-(τ j : ℂ) * (p j 0 : ℂ))))) *
        spatialFT4DCLE m g (fun j a => p j a.succ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only; rw [spatialFT4DCLE_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only; change (∏ j : Fin m, (gevreyScaled1D r (joinTimeSpace4D m τ y j 0 - τ₀ j) : ℂ)) *
      g (fun j a => joinTimeSpace4D m τ y j a.succ) * Complex.exp (euclidPhase m (joinTimeSpace4D m τ y) p) = _
    simp_rw [joinTimeSpace4D_apply_zero, joinTimeSpace4D_apply_succ]
    rw [euclidPhase_apply, sub_eq_add_neg, Complex.exp_add]
    simp_rw [joinTimeSpace4D_apply_zero, joinTimeSpace4D_apply_succ]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_neg_distrib]
    have hsp : (-(I * ∑ j : Fin m, ∑ a : Fin 3, (y j a : ℂ) * (p j a.succ : ℂ))) =
        -I * ∑ j : Fin m, ∑ a : Fin 3, ((p j a.succ * y j a : ℝ) : ℂ) := by
      rw [neg_mul]; congr 2; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by push_cast; ring
    have ht : (∑ j : Fin m, -((τ j : ℂ) * (p j 0 : ℂ))) = -(∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) := by
      rw [Finset.sum_neg_distrib]
    have ht' : (∑ j : Fin m, -(τ j : ℂ) * (p j 0 : ℂ)) = -(∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsp, ht, ht']; ring
  rw [hfact]; congr 1
  rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j : Fin m => fun t : ℝ => (gevreyScaled1D r (t - τ₀ j) : ℂ) * Complex.exp (-(t : ℂ) * (p j 0 : ℂ)))]
  rw [gevreyLaplaceProd, ← Finset.sum_neg_distrib, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => (gevreyScaled1D r (t - τ₀ j) : ℂ) * Complex.exp (-(t : ℂ) * (p j 0 : ℂ))) (τ₀ j)
  rw [← hsh]
  have heq1 : (∫ s : ℝ, (gevreyScaled1D r (s + τ₀ j - τ₀ j) : ℂ) * Complex.exp (-((s + τ₀ j : ℝ) : ℂ) * (p j 0 : ℂ))) =
      (∫ s : ℝ, (gevreyScaled1D r s : ℂ) * Complex.exp (-(s : ℂ) * (p j 0 : ℂ))) *
        Complex.exp (-((τ₀ j : ℂ) * (p j 0 : ℂ))) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only; rw [add_sub_cancel_right, Complex.ofReal_add, neg_add, add_mul, neg_mul, neg_mul, Complex.exp_add]; ring
  rw [heq1]; congr 1
  have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
    (fun s : ℝ => (gevreyScaled1D r s : ℂ) * Complex.exp (-(s : ℂ) * (p j 0 : ℂ))) r (hR := hr.le)
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hdim, pow_one] at hsc
  have h1 := congrArg (r • ·) hsc
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h1
  rw [← h1, Complex.real_smul, ← integral_const_mul]
  have heq2 : (∫ s : ℝ, (r : ℂ) * ((gevreyScaled1D r (r * s) : ℂ) * Complex.exp (-((r * s : ℝ) : ℂ) * (p j 0 : ℂ)))) =
      ∫ s : ℝ, ((gevreyScaled1D 1 s * Real.exp (-s * (r * p j 0)) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only; simp only [gevreyScaled1D, mul_div_cancel_left₀ _ hr.ne', div_one, inv_one, one_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    congr 2; ring
  simp only [smul_eq_mul]; rw [heq2]
  have hint_s : Integrable (fun s : ℝ => gevreyScaled1D 1 s * Real.exp (-s * (r * p j 0))) volume := by
    have hrew : (fun s : ℝ => gevreyScaled1D 1 s * Real.exp (-s * (r * p j 0))) =
        fun s => Real.exp (-s * (r * p j 0)) * gevreyScaled1D 1 s := funext fun _ => mul_comm _ _
    rw [hrew]; exact integrable_mul_gevreyScaled1D _ (by fun_prop)
  exact (Complex.ofRealCLM.integral_comp_comm hint_s).trans (by
    rw [Complex.ofRealCLM_apply]; congr 1; unfold gevreyLaplace1DDeriv; simp)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
