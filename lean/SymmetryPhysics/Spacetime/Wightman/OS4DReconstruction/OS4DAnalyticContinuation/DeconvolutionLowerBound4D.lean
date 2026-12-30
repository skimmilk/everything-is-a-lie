/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.DeconvolutionKernel4D

/-!
# Positive Lower Bound for `regMult4D` and Uniform Derivative Bounds for Reciprocals

Proves:
1. Exact 1D Laplace/Fourier product factorization `regMult4D_eq_prod`.
2. Strict positive lower bound `regMult4D_lower_bound`: on `‖p‖ ≤ R`, whenever
   `ε * (4 * (m + 1) * (R + 1)) ≤ 1`, `‖regMult4D m ε p‖ ≥ (1 / 2) ^ (3 * (m + 1) + 1)`.
3. Uniform derivative bound `norm_iteratedFDeriv_inv_le` for reciprocals `q ↦ (f q)⁻¹` on any open
   set where `c ≤ ‖f q‖` and `‖iteratedFDeriv ℝ k f q‖ ≤ M k`, with constants depending ONLY on
   `(c, M)`!
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Exact 1D Product Factorization and Uniform Positive Lower Bound on Balls -/

private lemma sum_diffMom_coord {m : ℕ} (p : Fin m → Momentum) (u : Fin (m + 1) → Momentum) (μ : Fin 4) :
    ∑ k : Fin (m + 1), diffMom m p k μ * u k μ =
      ∑ j : Fin m, p j μ * (u j.succ μ - u j.castSucc μ) := by
  have h1 : ∀ k : Fin (m + 1), diffMom m p k μ * u k μ =
      (if h : 0 < k.1 then p ⟨k.1 - 1, by omega⟩ μ * u k μ else 0) -
      (if h : k.1 < m then p ⟨k.1, h⟩ μ * u k μ else 0) := fun k => by
    simp only [diffMom, Pi.sub_apply, sub_mul]; split_ifs <;> simp
  simp_rw [h1, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]; simp
  · rw [Fin.sum_univ_castSucc]; simp

/-- Exact factorization of `regMult4D` into `4 (m + 1)` 1D Laplace/Fourier integrals. -/
theorem regMult4D_eq_prod {m : ℕ} (ε : ℝ) (p : Fin m → Momentum) :
    regMult4D m ε p =
      Complex.exp (-(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)) *
        ∏ k : Fin (m + 1),
          ((∫ t : ℝ, (gevreyScaled1D ε t : ℂ) * Complex.exp (-(t : ℂ) * (diffMom m p k 0 : ℂ))) *
           ∏ a : Fin 3, ∫ x : ℝ, (gevreyScaled1D ε x : ℂ) * Complex.exp (-I * (x : ℂ) * (diffMom m p k a.succ : ℂ))) := by
  unfold regMult4D regBumpWeight
  have hexp (u : Fin (m + 1) → Momentum) :
      Complex.exp (regMultPhase m ε u p) =
        Complex.exp (-(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)) *
          ∏ k : Fin (m + 1),
            (Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ)) *
             ∏ a : Fin 3, Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) := by
    have hinner : ∀ k : Fin (m + 1),
        Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ)) *
          ∏ a : Fin 3, Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ)) =
        Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ) +
          ∑ a : Fin 3, (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) := fun k => by
      rw [← Complex.exp_sum, ← Complex.exp_add]
    simp_rw [hinner, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [regMultPhase_apply]
    have h0 := congrArg (Complex.ofReal) (sum_diffMom_coord p u 0)
    have ha (a : Fin 3) := congrArg (Complex.ofReal) (sum_diffMom_coord p u a.succ)
    push_cast at h0 ha
    rw [Finset.sum_add_distrib]
    have htime : -(∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ)) =
        -(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ) + ∑ k : Fin (m + 1), -(u k 0 : ℂ) * (diffMom m p k 0 : ℂ) := by
      have h0' : ∑ k : Fin (m + 1), -(u k 0 : ℂ) * (diffMom m p k 0 : ℂ) =
          ∑ j : Fin m, -((u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ) := by
        have hneg : ∑ k : Fin (m + 1), -(u k 0 : ℂ) * (diffMom m p k 0 : ℂ) =
            -(∑ k : Fin (m + 1), (diffMom m p k 0 : ℂ) * (u k 0 : ℂ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hneg, h0, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [h0', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    have hsp : -(I * ∑ j : Fin m, ∑ a : Fin 3, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)) =
        ∑ k : Fin (m + 1), ∑ a : Fin 3, -I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ) := by
      rw [← neg_mul, Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha' : ∑ k : Fin (m + 1), (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ) =
          ∑ j : Fin m, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ) := by
        simpa [mul_comm] using ha a
      rw [← ha', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sub_eq_add_neg, htime, hsp]; ring
  have hrew (u : Fin (m + 1) → Momentum) :
      ((∏ k : Fin (m + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u k μ) : ℝ) : ℂ) *
        Complex.exp (regMultPhase m ε u p) =
      Complex.exp (-(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)) *
        ∏ k : Fin (m + 1),
          (((gevreyScaled1D ε (u k 0) : ℂ) * Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ))) *
           ∏ a : Fin 3, ((gevreyScaled1D ε (u k a.succ) : ℂ) *
             Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ)))) := by
    rw [hexp u, ← mul_assoc, mul_comm (Complex.ofReal _), mul_assoc]; congr 1
    push_cast; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_succ (f := fun μ : Fin 4 => (gevreyScaled1D ε (u k μ) : ℂ))]
    have hsp_prod : (∏ a : Fin 3, (gevreyScaled1D ε (u k a.succ) : ℂ)) *
        (∏ a : Fin 3, Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) =
        ∏ a : Fin 3, ((gevreyScaled1D ε (u k a.succ) : ℂ) *
          Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) := by
      rw [← Finset.prod_mul_distrib]
    calc ((gevreyScaled1D ε (u k 0) : ℂ) * ∏ a : Fin 3, (gevreyScaled1D ε (u k a.succ) : ℂ)) *
          (Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ)) *
            ∏ a : Fin 3, Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ)))
        = ((gevreyScaled1D ε (u k 0) : ℂ) * Complex.exp (-(u k 0 : ℂ) * (diffMom m p k 0 : ℂ))) *
          ((∏ a : Fin 3, (gevreyScaled1D ε (u k a.succ) : ℂ)) *
            ∏ a : Fin 3, Complex.exp (-I * (u k a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) := by ring
      _ = _ := by rw [hsp_prod]
  rw [integral_congr_ae (ae_of_all _ hrew), integral_const_mul]; congr 1
  change ∫ u : Fin (m + 1) → Fin 4 → ℝ, (∏ k, _) ∂(Measure.pi fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod fun (k : Fin (m + 1)) (v : Fin 4 → ℝ) =>
    ((gevreyScaled1D ε (v 0) : ℂ) * Complex.exp (-(v 0 : ℂ) * (diffMom m p k 0 : ℂ))) *
      ∏ a : Fin 3, ((gevreyScaled1D ε (v a.succ) : ℂ) *
        Complex.exp (-I * (v a.succ : ℂ) * (diffMom m p k a.succ : ℂ)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h4 (v : Fin 4 → ℝ) :
      ((gevreyScaled1D ε (v 0) : ℂ) * Complex.exp (-(v 0 : ℂ) * (diffMom m p k 0 : ℂ))) *
        ∏ a : Fin 3, ((gevreyScaled1D ε (v a.succ) : ℂ) *
          Complex.exp (-I * (v a.succ : ℂ) * (diffMom m p k a.succ : ℂ))) =
      ∏ μ : Fin 4, if μ = 0 then
        (gevreyScaled1D ε (v μ) : ℂ) * Complex.exp (-(v μ : ℂ) * (diffMom m p k 0 : ℂ))
      else
        (gevreyScaled1D ε (v μ) : ℂ) * Complex.exp (-I * (v μ : ℂ) * (diffMom m p k μ : ℂ)) := by
    rw [Fin.prod_univ_succ (f := fun μ : Fin 4 => if μ = 0 then
      (gevreyScaled1D ε (v μ) : ℂ) * Complex.exp (-(v μ : ℂ) * (diffMom m p k 0 : ℂ))
    else
      (gevreyScaled1D ε (v μ) : ℂ) * Complex.exp (-I * (v μ : ℂ) * (diffMom m p k μ : ℂ)))]
    simp only [↓reduceIte, Fin.succ_ne_zero]
  simp_rw [h4]
  change ∫ v : Fin 4 → ℝ, (∏ μ : Fin 4, _) ∂(Measure.pi fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod fun μ (t : ℝ) =>
    if μ = 0 then (gevreyScaled1D ε t : ℂ) * Complex.exp (-(t : ℂ) * (diffMom m p k 0 : ℂ))
    else (gevreyScaled1D ε t : ℂ) * Complex.exp (-I * (t : ℂ) * (diffMom m p k μ : ℂ))]
  rw [Fin.prod_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero]

private lemma hasCompactSupport_gevreyScaled1D {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (gevreyScaled1D ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)) fun t ht => by
    by_contra hnot; refine ht (gevreyScaled1D_eq_zero_of_abs_ge hε ?_)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact le_trans (by linarith) (neg_le_abs t)
    · exact le_trans h.le (le_abs_self t)

/-- Strict positive lower bound on `‖regMult4D m ε p‖` on `‖p‖ ≤ R` when `ε * (4 * (m + 1) * (R + 1)) ≤ 1`. -/
theorem regMult4D_lower_bound {m : ℕ} {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hεR : ε * (4 * ((m : ℝ) + 1) * (R + 1)) ≤ 1)
    {p : Fin m → Momentum} (hp : ‖p‖ ≤ R) :
    ((1 / 2 : ℝ) ^ (3 * (m + 1) + 1)) ≤ ‖regMult4D m ε p‖ := by
  have hcs := hasCompactSupport_gevreyScaled1D hε
  rw [regMult4D_eq_prod, norm_mul, norm_prod]
  -- 1. Prefactor `exp (-ε * ∑ p_j⁰)`:
  have hpre : (1 / 2 : ℝ) ≤ ‖Complex.exp (-(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ))‖ := by
    rw [Complex.norm_exp]
    have hre : (-(ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)).re = -ε * ∑ j : Fin m, p j 0 := by
      simp [Complex.mul_re, Complex.re_sum]
    rw [hre]
    have habs : |ε * ∑ j : Fin m, p j 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      have hs : |∑ j : Fin m, p j 0| ≤ (m : ℝ) * R := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin m, |p j 0| ≤ ∑ _j : Fin m, R := Finset.sum_le_sum fun j _ => by
              simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j)).trans hp
          _ = (m : ℝ) * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : ε * ((m : ℝ) * R) ≤ ε * (((m : ℝ) + 1) * (R + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hε.le
      nlinarith
    have hge : -(1 / 4 : ℝ) ≤ -ε * ∑ j : Fin m, p j 0 := by linarith [(abs_le.mp habs).2]
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at this
        norm_num at this; linarith [(abs_le.mp this).2]
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div (by norm_num) (Real.exp_pos _)).mpr h1
    exact hexp_half.trans (Real.exp_le_exp.mpr hge)
  -- 2. Time 1D factor `≥ 1` for EVERY `q ∈ ℝ`:
  have htime (q : ℝ) : (1 : ℝ) ≤ ‖∫ t : ℝ, (gevreyScaled1D ε t : ℂ) * Complex.exp (-(t : ℂ) * (q : ℂ))‖ := by
    have hint1 : Integrable (fun t : ℝ => gevreyScaled1D ε t * Real.exp (-t * q)) volume :=
      (gevreyScaled1D_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
    have hint2 : Integrable (fun t : ℝ => gevreyScaled1D ε t * Real.exp (t * q)) volume :=
      (gevreyScaled1D_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
    have hreal : (∫ t : ℝ, (gevreyScaled1D ε t : ℂ) * Complex.exp (-(t : ℂ) * (q : ℂ))) =
        Complex.ofRealCLM (∫ t : ℝ, gevreyScaled1D ε t * Real.exp (-t * q)) := by
      rw [← Complex.ofRealCLM.integral_comp_comm hint1]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [Complex.ofReal_exp]
    rw [hreal, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t =>
      mul_nonneg (gevreyScaled1D_nonneg hε t) (Real.exp_pos _).le)]
    have hneg : ∫ t : ℝ, gevreyScaled1D ε t * Real.exp (-t * q) =
        ∫ t : ℝ, gevreyScaled1D ε t * Real.exp (t * q) := by
      have := MeasureTheory.integral_neg_eq_self (fun t : ℝ => gevreyScaled1D ε t * Real.exp (-t * q)) volume
      rw [← this]; refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [gevreyScaled1D_even]
    have havg : ∫ t : ℝ, gevreyScaled1D ε t * Real.exp (-t * q) =
        ∫ t : ℝ, gevreyScaled1D ε t * ((Real.exp (-t * q) + Real.exp (t * q)) / 2) := by
      have hdiv : (fun t : ℝ => gevreyScaled1D ε t * ((Real.exp (-t * q) + Real.exp (t * q)) / 2)) =
          fun t => (1 / 2 : ℝ) * (gevreyScaled1D ε t * Real.exp (-t * q) + gevreyScaled1D ε t * Real.exp (t * q)) :=
        funext fun t => by ring
      rw [hdiv, integral_const_mul, integral_add hint1 hint2, ← hneg]; ring
    rw [havg, ← gevreyScaled1D_integral hε]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => gevreyScaled1D_nonneg hε t)
      ((gevreyScaled1D_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right)
      (ae_of_all _ fun t => ?_)
    dsimp only
    have hcosh : (1 : ℝ) ≤ (Real.exp (-t * q) + Real.exp (t * q)) / 2 := by
      have hpos := Real.exp_pos (t * q)
      rw [neg_mul, Real.exp_neg]
      have hsq : 0 ≤ (Real.exp (t * q) - 1) ^ 2 := sq_nonneg _
      have h2 : 2 ≤ (Real.exp (t * q))⁻¹ + Real.exp (t * q) := by
        rw [← mul_le_mul_iff_right₀ hpos]; field_simp [hpos.ne']; nlinarith
      linarith
    nlinarith [gevreyScaled1D_nonneg hε t]
  -- 3. Spatial 1D factor `≥ 1/2` whenever `|q| ≤ 2 R`:
  have hsp (q : ℝ) (hq : |q| ≤ 2 * R) :
      (1 / 2 : ℝ) ≤ ‖∫ x : ℝ, (gevreyScaled1D ε x : ℂ) * Complex.exp (-I * (x : ℂ) * (q : ℂ))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have hint_c : Integrable (fun x : ℝ => (gevreyScaled1D ε x : ℂ) * Complex.exp (-I * (x : ℂ) * (q : ℂ))) volume :=
      ((Complex.continuous_ofReal.comp gevreyScaled1D_contDiff.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hcs.comp_left Complex.ofReal_zero).mul_right)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    have hre_fn (x : ℝ) : Complex.reCLM ((gevreyScaled1D ε x : ℂ) * Complex.exp (-I * (x : ℂ) * (q : ℂ))) =
        gevreyScaled1D ε x * Real.cos (x * q) := by
      rw [Complex.reCLM_apply, show -I * (x : ℂ) * (q : ℂ) = (((-(x * q) : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp_rw [hre_fn]
    have hhalf : (1 / 2 : ℝ) = ∫ x : ℝ, (1 / 2 : ℝ) * gevreyScaled1D ε x := by
      rw [integral_const_mul, gevreyScaled1D_integral hε, mul_one]
    rw [hhalf]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by norm_num) (gevreyScaled1D_nonneg hε x))
      ((gevreyScaled1D_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right)
      (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : |x| ≤ ε / 2
    · have hxq : |x * q| ≤ 1 / 4 := by
        rw [abs_mul]
        have h1 : |x| * |q| ≤ (ε / 2) * (2 * R) := mul_le_mul hx hq (abs_nonneg _) (by positivity)
        have h2 : ε * R ≤ ε * (((m : ℝ) + 1) * (R + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hε.le
        nlinarith
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (x * q) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := x * q)
        have hsq : (x * q) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxq 2
        linarith
      nlinarith [gevreyScaled1D_nonneg hε x]
    · push Not at hx
      rw [gevreyScaled1D_eq_zero_of_abs_ge hε hx.le]; simp
  have hprod_ge : ((1 / 2 : ℝ) ^ 3) ^ (m + 1) ≤
      ∏ k : Fin (m + 1), ‖(∫ t : ℝ, (gevreyScaled1D ε t : ℂ) * Complex.exp (-(t : ℂ) * (diffMom m p k 0 : ℂ))) *
        ∏ a : Fin 3, ∫ x : ℝ, (gevreyScaled1D ε x : ℂ) * Complex.exp (-I * (x : ℂ) * (diffMom m p k a.succ : ℂ))‖ := by
    calc ((1 / 2 : ℝ) ^ 3) ^ (m + 1)
        = ∏ _k : Fin (m + 1), ((1 : ℝ) * ∏ _a : Fin 3, (1 / 2 : ℝ)) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by
          rw [norm_mul, norm_prod]
          refine mul_le_mul (htime (diffMom m p k 0))
            (Finset.prod_le_prod (fun _ _ => by norm_num) fun a _ => hsp (diffMom m p k a.succ) ?_)
            (by positivity) (norm_nonneg _)
          have h1 : |(if h : 0 < k.1 then p ⟨k.1 - 1, by omega⟩ else 0) a.succ| ≤ R := by
            split_ifs
            · simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (p _) a.succ).trans (norm_le_pi_norm p _)).trans hp
            · simpa using hR
          have h2 : |(if h : k.1 < m then p ⟨k.1, h⟩ else 0) a.succ| ≤ R := by
            split_ifs
            · simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (p _) a.succ).trans (norm_le_pi_norm p _)).trans hp
            · simpa using hR
          exact (abs_sub _ _).trans (by linarith)
  calc ((1 / 2 : ℝ) ^ (3 * (m + 1) + 1))
      = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 3) ^ (m + 1) := by rw [pow_succ, ← pow_mul, mul_comm]
    _ ≤ _ := mul_le_mul hpre hprod_ge (by positivity) (norm_nonneg _)

/-! ### Uniform Derivative Bounds for Reciprocals `q ↦ (f q)⁻¹` on Open Sets -/

/-- Recursive uniform bound on `‖iteratedFDeriv ℝ n (fun q => (f q)⁻¹) q‖` for any `C^∞` function
`f : E → ℂ` bounded below by `c > 0` with `‖iteratedFDeriv ℝ k f q‖ ≤ M k` on an open set `U`.
Crucially, the bound `B n` depends ONLY on `(c, M)` — completely independent of `f` and `U`! -/
theorem norm_iteratedFDeriv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) (M : ℕ → ℝ) (hM_nn : ∀ k, 0 ≤ M k) :
    ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (U : Set E) (_hU : IsOpen U) (f : E → ℂ),
        ContDiffOn ℝ (⊤ : ℕ∞) f U →
        (∀ q ∈ U, c ≤ ‖f q‖) →
        (∀ k, ∀ q ∈ U, ‖iteratedFDeriv ℝ k f q‖ ≤ M k) →
        ∀ q ∈ U, ‖iteratedFDeriv ℝ n (fun x => (f x)⁻¹) q‖ ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun U _ f _ hlow _ q hq => ?_⟩
      rw [norm_iteratedFDeriv_zero, norm_inv]
      exact inv_anti₀ hc (hlow q hq)
    | succ k =>
      choose B_i hBi_nn hBi using fun i : Fin (k + 1) => ih i.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ i.2))
      let B_sq (i : Fin (k + 1)) : ℝ :=
        ∑ j : Fin (i.1 + 1), (Nat.choose i.1 j.1 : ℝ) *
          B_i ⟨j.1, by omega⟩ * B_i ⟨i.1 - j.1, by omega⟩
      let B : ℝ := ∑ i : Fin (k + 1), (Nat.choose k i.1 : ℝ) * B_sq i * M (k - i.1 + 1)
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBi_nn _)) (hBi_nn _)))
          (hM_nn _)
      refine ⟨B, hB_nn, fun U hU f hf hlow hM q hq => ?_⟩
      have hne : ∀ x ∈ U, f x ≠ 0 := fun x hx h0 => by linarith [hlow x hx, show ‖f x‖ = 0 by simp [h0]]
      have hf_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (f x)⁻¹) U := hf.inv hne
      have hfd_eq : fderiv ℝ (fun x => (f x)⁻¹) =ᶠ[𝓝 q]
          fun x => -((f x)⁻¹ * (f x)⁻¹) • fderiv ℝ f x :=
        Filter.eventually_of_mem (hU.mem_nhds hq) fun x hx => by
          have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
            (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
          have hinv : HasFDerivAt (fun y => (f y)⁻¹)
              ((-(f x ^ 2)⁻¹ : ℂ) • fderiv ℝ f x) x := by
            have h1 := ((hasDerivAt_inv (hne x hx)).hasFDerivAt.restrictScalars ℝ).comp x hdf
            exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul, mul_comm])
          rw [hinv.fderiv]; congr 1; simp [sq]
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        (hfd_eq.iteratedFDeriv ℝ k).self_of_nhds, ← iteratedFDerivWithin_of_isOpen _ hU hq]
      have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => -((f x)⁻¹ * (f x)⁻¹)) U := (hf_inv_cd.mul hf_inv_cd).neg
      have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := fun x hx =>
        ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
      have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞))
        (f := fun x => -((f x)⁻¹ * (f x)⁻¹)) (g := fderiv ℝ f) hg_cd hfd_cd hU.uniqueDiffOn hq
        (WithTop.coe_le_coe.mpr le_top)
      refine hsmul.trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq_bd : ‖iteratedFDerivWithin ℝ i.1 (fun x => -((f x)⁻¹ * (f x)⁻¹)) U q‖ ≤ B_sq i := by
        rw [iteratedFDerivWithin_of_isOpen _ hU hq,
          show (fun x => -((f x)⁻¹ * (f x)⁻¹)) = -(fun x => (f x)⁻¹ * (f x)⁻¹) from rfl,
          iteratedFDeriv_neg_apply, norm_neg, ← iteratedFDerivWithin_of_isOpen _ hU hq]
        have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := i.1) (N := (⊤ : ℕ∞))
          (f := fun x => (f x)⁻¹) (g := fun x => (f x)⁻¹) hf_inv_cd hf_inv_cd hU.uniqueDiffOn hq
          (WithTop.coe_le_coe.mpr le_top)
        refine hmul.trans ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [iteratedFDerivWithin_of_isOpen _ hU hq, iteratedFDerivWithin_of_isOpen _ hU hq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBi ⟨j.1, by omega⟩ U hU f hf hlow hM q hq) (Nat.cast_nonneg _))
          (hBi ⟨i.1 - j.1, by omega⟩ U hU f hf hlow hM q hq) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBi_nn _))
      have hfd_bd : ‖iteratedFDerivWithin ℝ (k - i.1) (fderiv ℝ f) U q‖ ≤ M (k - i.1 + 1) := by
        rw [iteratedFDerivWithin_of_isOpen _ hU hq]
        have h1 : ‖iteratedFDeriv ℝ (k - i.1 + 1) f q‖ = ‖iteratedFDeriv ℝ (k - i.1) (fderiv ℝ f) q‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [← h1]; exact hM (k - i.1 + 1) q hq
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_bd (Nat.cast_nonneg _)) hfd_bd
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBi_nn _)) (hBi_nn _)))

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
