/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.MultiPeriodicFourierBase
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multidimensional Integration by Parts, Rapid Decay, and Fourier Inversion on `[-π, π]^D`

Builds on `MultiPeriodicFourierBase` to establish:

1. **Multidimensional Integration by Parts (`multiFourierCoeff_iterPartialDeriv`):**
   For smooth `f : (Fin D → ℝ) → ℂ` vanishing outside `(-2, 2)^D`,
   `(∏ i, (I * M i) ^ (r i)) * multiFourierCoeff D f M = multiFourierCoeff D (iterPartialDeriv r f) M`.
2. **Rapid Decay & Summability (`norm_multiFourierCoeff_decay`, `summable_multiFourierCoeff`):**
   For every exponent `Q : ℕ`, `(∏ i, (1 + |M i|)^Q) * ‖multiFourierCoeff D f M‖ ≤ 4^{DQ} * B`.
3. **Pointwise Multidimensional Fourier Inversion (`hasSum_multiFourier_pointwise`):**
   Every smooth `f` vanishing outside `(-2, 2)^D` equals its absolutely convergent `D`-dimensional
   periodic Fourier series everywhere on `[-π, π]^D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex MeasureTheory

noncomputable section

private lemma hasDerivAt_multiFourierCoeff :
    ∀ {D : ℕ} (f : ℝ → (Fin D → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f) → ∀ (M : Fin D → ℤ) (t : ℝ),
        HasDerivAt (fun s => multiFourierCoeff D (f s) M)
          (multiFourierCoeff D (fun y => deriv (fun s => f s y) t) M) t
  | 0, f, hf, _, t => by
    have hd : DifferentiableAt ℝ (fun s => f s Fin.elim0) t :=
      ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
    exact hd.hasDerivAt
  | D + 1, f, hf, M, t => by
    have hrew : (fun s => multiFourierCoeff (D + 1) (f s) M) =
        fun s => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ u in (-Real.pi)..Real.pi,
            Complex.exp (-I * (M 0 : ℂ) * (u : ℂ)) *
              multiFourierCoeff D (fun y => f s (Fin.cons u y)) (fun j => M j.succ) :=
      funext fun s => fourierCoeffOn_neg_pi_pi_eq _ (M 0)
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq]
    refine HasDerivAt.const_mul _ ?_
    let g : ℝ → ℝ → (Fin D → ℝ) → ℂ := fun s u y => f s (Fin.cons u y)
    have hgf (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun s y => g s u y)) :=
      hf.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun i =>
        Fin.cases contDiff_const (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd) i))
    have hg_all : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (Fin D → ℝ) => g p.1.1 p.1.2 p.2) :=
      hf.comp (contDiff_fst.fst.prodMk (contDiff_pi.mpr fun i =>
        Fin.cases contDiff_fst.snd (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd) i))
    let f' : ℝ → (Fin (D + 1) → ℝ) → ℂ := fun s z => deriv (fun r => f r z) s
    have hf'_cont : Continuous (Function.uncurry f') := by
      have heq : Function.uncurry f' =
          fun p : ℝ × (Fin (D + 1) → ℝ) => fderiv ℝ (Function.uncurry f) p (1, 0) :=
        funext fun ⟨s, z⟩ => by
          have h1 : HasDerivAt (fun r : ℝ => (r, z)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
          have h2 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (s, z)) (s, z) :=
            ((hf.differentiable (by simp)) (s, z)).hasFDerivAt
          exact (h2.comp_hasDerivAt s h1).deriv
      rw [heq]
      exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    let Kbox : Set (ℝ × (Fin (D + 1) → ℝ)) :=
      (Set.Icc (t - 1) (t + 1)) ×ˢ Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)
    have hK_comp : IsCompact Kbox := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hf'_cont.continuousOn
    let F : ℝ → ℝ → ℂ := fun s u =>
      Complex.exp (-I * (M 0 : ℂ) * (u : ℂ)) *
        multiFourierCoeff D (fun y => g s u y) (fun j => M j.succ)
    let F' : ℝ → ℝ → ℂ := fun s u =>
      Complex.exp (-I * (M 0 : ℂ) * (u : ℂ)) *
        multiFourierCoeff D (fun y => deriv (fun r => g r u y) s) (fun j => M j.succ)
    have hF_cont (s : ℝ) : Continuous (F s) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_multiFourierCoeff (fun u y => g s u y)
          (hg_all.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) _)
    have hF'_cont (s : ℝ) : Continuous (F' s) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_multiFourierCoeff (fun u y => f' s (Fin.cons u y))
          (hf'_cont.comp (continuous_const.prodMk (continuous_pi fun i =>
            Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i))) _)
    have hdiff_pt : ∀ u : ℝ, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun r => F r u) (F' s u) s := fun u s _ =>
      (hasDerivAt_multiFourierCoeff (fun r y => g r u y) (hgf u) (fun j => M j.succ) s).const_mul _
    have hbound : ∀ u ∈ Set.uIoc (-Real.pi) Real.pi, ∀ s ∈ Metric.ball t 1, ‖F' s u‖ ≤ max B 0 := fun u hu s hs => by
      rw [Set.uIoc_of_le neg_pi_lt_pi.le] at hu
      have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hs_icc : s ∈ Set.Icc (t - 1) (t + 1) := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
      dsimp only [F']
      rw [norm_mul, show -I * (M 0 : ℂ) * (u : ℂ) = (((-(M 0 : ℝ) * u : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      refine norm_multiFourierCoeff_le (le_max_right B 0) (fun y hy => ?_) _
      have hmem : (s, Fin.cons u y) ∈ Kbox :=
        ⟨hs_icc, fun i _ => abs_le.mp (Fin.cases hu_abs hy i)⟩
      exact (hB (s, Fin.cons u y) hmem).trans (le_max_left B 0)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      ((hF_cont t).intervalIntegrable _ _)
      (hF'_cont t).aestronglyMeasurable
      (ae_of_all _ hbound)
      (intervalIntegrable_const)
      (ae_of_all _ fun u _ s hs => hdiff_pt u s hs)).2

private lemma fourierCoeffOn_iteratedDeriv_ibp (k : ℕ) (m : ℤ) (g : ℝ → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : ∀ t : ℝ, 2 < |t| → g t = 0) :
    (I * (m : ℂ)) ^ k * fourierCoeffOn neg_pi_lt_pi g m =
      fourierCoeffOn neg_pi_lt_pi (iteratedDeriv k g) m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih]
    set h : ℝ → ℂ := iteratedDeriv k g
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
      have heq : h = ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℂ (fun _ => (1 : ℝ)) ∘
          iteratedFDeriv ℝ k g := funext fun t => by
        change iteratedDeriv k g t = iteratedFDeriv ℝ k g t (fun _ => (1 : ℝ))
        rw [iteratedDeriv_eq_iteratedFDeriv]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℂ (fun _ => (1 : ℝ))).contDiff.comp
        (hg.iteratedFDeriv_right (by
          change ((⊤ : ℕ∞) : WithTop ℕ∞) + (((k : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          rw [← WithTop.coe_add, top_add]))
    have hh_zero : ∀ t : ℝ, 2 < |t| → h t = 0 := fun t ht => by
      have hopen : IsOpen { s : ℝ | 2 < |s| } := isOpen_lt continuous_const continuous_abs
      have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℂ) := Filter.eventually_of_mem (hopen.mem_nhds ht) hsupp
      change iteratedDeriv k g t = 0
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_zero, Pi.zero_apply]; rfl
    have hpi_gt : (2 : ℝ) < |Real.pi| := by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
    have hmpi_gt : (2 : ℝ) < |-Real.pi| := by rw [abs_neg]; exact hpi_gt
    have hb : h Real.pi = 0 := hh_zero Real.pi hpi_gt
    have ha : h (-Real.pi) = 0 := hh_zero (-Real.pi) hmpi_gt
    rw [iteratedDeriv_succ]
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, mul_zero, zero_mul]
      rw [fourierCoeffOn_neg_pi_pi_eq]
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hh_cd.differentiable (by simp)) x)
        ((hh_cd.continuous_deriv (by simp)).intervalIntegrable _ _), hb, ha, sub_self, mul_zero]
    · have hibp := fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hm
        (fun x _ => ((hh_cd.differentiable (by simp)) x).hasDerivAt)
        ((hh_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
      rw [hb, ha, sub_self, mul_zero, zero_sub] at hibp
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [hibp]
      have hsub : ((Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by push_cast; ring
      rw [hsub]
      field_simp [hpi_ne, hm_ne, Complex.I_ne_zero]
      ring

private lemma contDiff_multiFourierCoeff_param {D : ℕ} (f : ℝ → (Fin D → ℝ) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (M : Fin D → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => multiFourierCoeff D (f t) M) ∧
    ∀ k (t : ℝ), iteratedDeriv k (fun s => multiFourierCoeff D (f s) M) t =
      multiFourierCoeff D (fun y => iteratedDeriv k (fun s => f s y) t) M := by
  have hiter : ∀ k : ℕ, ∀ (g : ℝ → (Fin D → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) →
      (∀ t : ℝ, iteratedDeriv k (fun s => multiFourierCoeff D (g s) M) t =
        multiFourierCoeff D (fun y => iteratedDeriv k (fun s => g s y) t) M) ∧
      ContDiff ℝ (k : ℕ∞) (fun t => multiFourierCoeff D (g t) M) := by
    intro k
    induction k with
    | zero =>
      intro g hg
      refine ⟨fun t => by simp, ?_⟩
      rw [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
      exact continuous_multiFourierCoeff g hg.continuous M
    | succ k ih =>
      intro g hg
      let g' : ℝ → (Fin D → ℝ) → ℂ := fun s y => deriv (fun r => g r y) s
      have hg'_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g') := by
        have heq : Function.uncurry g' =
            fun p : ℝ × (Fin D → ℝ) => fderiv ℝ (Function.uncurry g) p (1, 0) :=
          funext fun ⟨s, y⟩ => by
            have h1 : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
              (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
            have h2 : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (s, y)) (s, y) :=
              ((hg.differentiable (by simp)) (s, y)).hasFDerivAt
            exact (h2.comp_hasDerivAt s h1).deriv
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin D → ℝ))).contDiff.comp
          (hg.fderiv_right (by
            change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
            rw [← WithTop.coe_add, top_add]))
      have hd_eq : deriv (fun s => multiFourierCoeff D (g s) M) = fun s => multiFourierCoeff D (g' s) M :=
        funext fun s => (hasDerivAt_multiFourierCoeff g hg M s).deriv
      obtain ⟨hih_eq, hih_cd⟩ := ih g' hg'_cd
      refine ⟨fun t => ?_, ?_⟩
      · rw [iteratedDeriv_succ', hd_eq, hih_eq t]
        congr 1; funext y; exact (congr_fun (iteratedDeriv_succ' (f := fun s => g s y) (n := k)) t).symm
      · change ContDiff ℝ (((k : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) (fun t => multiFourierCoeff D (g t) M)
        rw [WithTop.coe_add, WithTop.coe_one]
        refine contDiff_succ_iff_deriv.mpr ⟨fun s => (hasDerivAt_multiFourierCoeff g hg M s).differentiableAt,
          fun h => absurd h (WithTop.coe_ne_top), ?_⟩
        rw [hd_eq]; exact hih_cd
  refine ⟨contDiff_infty.mpr fun n => (hiter n f hf).2, fun k t => (hiter k f hf).1 t⟩

/-- **Multidimensional Integration by Parts for Periodic Fourier Coefficients:**
For every smooth `f : (Fin D → ℝ) → ℂ` vanishing outside `(-2, 2)^D`, every `r : Fin D → ℕ`, and
every `M : Fin D → ℤ`,
`(∏ i, (I * M i) ^ (r i)) * multiFourierCoeff D f M = multiFourierCoeff D (iterPartialDeriv r f) M`. -/
theorem multiFourierCoeff_iterPartialDeriv :
    ∀ {D : ℕ} (r : Fin D → ℕ) (f : (Fin D → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x : Fin D → ℝ, (∃ i, 2 ≤ |x i|) → f x = 0) →
      ∀ M : Fin D → ℤ,
        (∏ i : Fin D, (I * (M i : ℂ)) ^ (r i)) * multiFourierCoeff D f M =
          multiFourierCoeff D (iterPartialDeriv r f) M
  | 0, _, f, _, _, _ => by simp [multiFourierCoeff, iterPartialDeriv]
  | D + 1, r, f, hf, hsupp, M => by
    rw [Fin.prod_univ_succ, mul_assoc]
    simp only [multiFourierCoeff]
    have hpull : (∏ j : Fin D, (I * (M j.succ : ℂ)) ^ (r j.succ)) *
        fourierCoeffOn neg_pi_lt_pi
          (fun t => multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ)) (M 0) =
        fourierCoeffOn neg_pi_lt_pi
          (fun t => multiFourierCoeff D
            (fun y => iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons t y')) y)
            (fun j => M j.succ)) (M 0) := by
      rw [← fourierCoeffOn.const_mul]
      congr 1; funext t
      have hft : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin D → ℝ => f (Fin.cons t y)) :=
        hf.comp (contDiff_pi.mpr fun i => Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i)
      exact multiFourierCoeff_iterPartialDeriv (fun j => r j.succ) _ hft
        (fun y ⟨j, hj⟩ => hsupp (Fin.cons t y) ⟨j.succ, by simpa using hj⟩) (fun j => M j.succ)
    rw [hpull]
    let g : ℝ → (Fin D → ℝ) → ℂ := fun t y =>
      iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons t y')) y
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) := by
      have heq : Function.uncurry g =
          iterPartialDeriv (Fin.cons 0 (fun j => r j.succ)) f ∘ fun p : ℝ × (Fin D → ℝ) => Fin.cons p.1 p.2 :=
        funext fun ⟨t, y⟩ => by
          change iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons t y')) y =
            iteratedDeriv 0 (fun s => iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons s y')) y) t
          simp
      rw [heq]
      exact (contDiff_iterPartialDeriv _ hf).comp
        (contDiff_pi.mpr fun i => Fin.cases contDiff_fst (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd) i)
    obtain ⟨hparam_cd, hparam_iter⟩ := contDiff_multiFourierCoeff_param g hg_cd (fun j => M j.succ)
    have hparam_supp : ∀ t : ℝ, 2 < |t| → multiFourierCoeff D (g t) (fun j => M j.succ) = 0 := fun t ht => by
      have hzero : ∀ y : Fin D → ℝ, g t y = 0 := fun y => by
        have hft : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Fin D → ℝ => f (Fin.cons t y')) :=
          hf.comp (contDiff_pi.mpr fun i => Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i)
        have hft_zero : (fun y' : Fin D → ℝ => f (Fin.cons t y')) = fun _ => (0 : ℂ) :=
          funext fun y' => hsupp (Fin.cons t y') ⟨0, by simpa using ht.le⟩
        change iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons t y')) y = 0
        rw [iterPartialDeriv_eq_iteratedFDeriv _ _ hft y, hft_zero, iteratedFDeriv_fun_zero, Pi.zero_apply]
        rfl
      rw [show g t = fun _ => (0 : ℂ) from funext hzero, multiFourierCoeff_zero]
    rw [fourierCoeffOn_iteratedDeriv_ibp (r 0) (M 0) _ hparam_cd hparam_supp]
    congr 1; funext t
    rw [hparam_iter (r 0) t]; rfl

/-- Rapid-decay bound for `multiFourierCoeff D f M` for smooth `f` vanishing outside `(-2, 2)^D`. -/
theorem norm_multiFourierCoeff_decay {D : ℕ} (Q : ℕ) {f : (Fin D → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ x : Fin D → ℝ, (∃ i, 2 ≤ |x i|) → f x = 0)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ k ≤ D * Q, ∀ x : Fin D → ℝ, (∀ i, |x i| ≤ 2) → ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (M : Fin D → ℤ) :
    (∏ i : Fin D, (1 + |(M i : ℝ)|) ^ Q) * ‖multiFourierCoeff D f M‖ ≤
      (4 : ℝ) ^ (D * Q) * B := by
  have h1 : ∏ i : Fin D, (1 + |(M i : ℝ)|) ^ Q ≤
      (2 : ℝ) ^ (D * Q) * ∑ S : Finset (Fin D), ∏ i ∈ S, |(M i : ℝ)| ^ Q := by
    have hprod_le : ∏ i : Fin D, (1 + |(M i : ℝ)|) ^ Q ≤
        ∏ i : Fin D, ((2 : ℝ) ^ Q * (1 + |(M i : ℝ)| ^ Q)) :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
        one_add_pow_le_two_pow |(M i : ℝ)| (abs_nonneg _) Q
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm Q D, Finset.prod_one_add] at hprod_le
    exact hprod_le
  have hterm (S : Finset (Fin D)) :
      (∏ i ∈ S, |(M i : ℝ)| ^ Q) * ‖multiFourierCoeff D f M‖ ≤ B := by
    let r : Fin D → ℕ := fun i => if i ∈ S then Q else 0
    have hprod_eq : (∏ i ∈ S, |(M i : ℝ)| ^ Q) = ‖∏ i : Fin D, (I * (M i : ℂ)) ^ (r i)‖ := by
      rw [norm_prod]
      have hite (i : Fin D) : ‖(I * (M i : ℂ)) ^ (r i)‖ = if i ∈ S then |(M i : ℝ)| ^ Q else 1 := by
        dsimp only [r]
        split_ifs
        · rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        · simp
      simp_rw [hite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hprod_eq, ← norm_mul, multiFourierCoeff_iterPartialDeriv r f hf hsupp M]
    refine norm_multiFourierCoeff_le hB_nn (fun x _ => ?_) M
    by_cases hx : ∀ i : Fin D, |x i| ≤ 2
    · have hsum_le : ∑ i : Fin D, r i ≤ D * Q := by
        calc ∑ i : Fin D, r i ≤ ∑ _i : Fin D, Q :=
              Finset.sum_le_sum fun i _ => by dsimp only [r]; split_ifs <;> omega
          _ = D * Q := by simp
      exact (norm_iterPartialDeriv_le r hf x).trans (hB _ hsum_le x hx)
    · push Not at hx
      rw [iterPartialDeriv_eq_zero_of_support r hf hsupp hx, norm_zero]
      exact hB_nn
  have hsum_bd : (∑ S : Finset (Fin D), ∏ i ∈ S, |(M i : ℝ)| ^ Q) * ‖multiFourierCoeff D f M‖ ≤
      (2 : ℝ) ^ D * B := by
    rw [Finset.sum_mul]
    calc ∑ S : Finset (Fin D), (∏ i ∈ S, |(M i : ℝ)| ^ Q) * ‖multiFourierCoeff D f M‖
        ≤ ∑ _S : Finset (Fin D), B := Finset.sum_le_sum fun S _ => hterm S
      _ = (2 : ℝ) ^ D * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have h2pow : (2 : ℝ) ^ (D * Q) * (2 : ℝ) ^ D ≤ (4 : ℝ) ^ (D * Q) ∨ Q = 0 := by
    by_cases hQ : Q = 0
    · exact Or.inr hQ
    · left
      have hle : D ≤ D * Q := Nat.le_mul_of_pos_right D (Nat.pos_of_ne_zero hQ)
      calc (2 : ℝ) ^ (D * Q) * (2 : ℝ) ^ D
          ≤ (2 : ℝ) ^ (D * Q) * (2 : ℝ) ^ (D * Q) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
        _ = (4 : ℝ) ^ (D * Q) := by rw [← mul_pow]; norm_num
  rcases h2pow with h2le | rfl
  · calc (∏ i : Fin D, (1 + |(M i : ℝ)|) ^ Q) * ‖multiFourierCoeff D f M‖
        ≤ ((2 : ℝ) ^ (D * Q) * ∑ S : Finset (Fin D), ∏ i ∈ S, |(M i : ℝ)| ^ Q) * ‖multiFourierCoeff D f M‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (2 : ℝ) ^ (D * Q) * ((∑ S : Finset (Fin D), ∏ i ∈ S, |(M i : ℝ)| ^ Q) * ‖multiFourierCoeff D f M‖) := by ring
      _ ≤ (2 : ℝ) ^ (D * Q) * ((2 : ℝ) ^ D * B) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = ((2 : ℝ) ^ (D * Q) * (2 : ℝ) ^ D) * B := by ring
      _ ≤ (4 : ℝ) ^ (D * Q) * B := mul_le_mul_of_nonneg_right h2le hB_nn
  · simp only [pow_zero, Finset.prod_const_one, one_mul, mul_zero]
    refine norm_multiFourierCoeff_le hB_nn (fun x _ => ?_) M
    by_cases hx : ∀ i : Fin D, |x i| ≤ 2
    · simpa [norm_iteratedFDeriv_zero] using hB 0 le_rfl x hx
    · push Not at hx; rcases hx with ⟨i, hi⟩
      rw [hsupp x ⟨i, hi.le⟩, norm_zero]; exact hB_nn

lemma summable_multiFourierCoeff {D : ℕ} {f : (Fin D → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ x : Fin D → ℝ, (∃ i, 2 ≤ |x i|) → f x = 0) :
    Summable (fun M : Fin D → ℤ => multiFourierCoeff D f M) := by
  let Kbox : Set (Fin D → ℝ) := Set.univ.pi (fun _ => Set.Icc (-2) 2)
  have hK : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hbd_k (k : ℕ) : ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ x : Fin D → ℝ, (∀ i, |x i| ≤ 2) → ‖iteratedFDeriv ℝ k f x‖ ≤ Bk := by
    have hcont : Continuous fun x : Fin D → ℝ => ‖iteratedFDeriv ℝ k f x‖ :=
      (hf.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    have hmem : x ∈ Kbox := fun i _ => abs_le.mp (hx i)
    have h1 := hC x hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose Bk hBk_nn hBk using hbd_k
  let B : ℝ := ∑ k ∈ Finset.range (D * 2 + 1), Bk k
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => hBk_nn k
  have hB : ∀ k ≤ D * 2, ∀ x : Fin D → ℝ, (∀ i, |x i| ≤ 2) → ‖iteratedFDeriv ℝ k f x‖ ≤ B := fun k hk x hx =>
    (hBk k x hx).trans (Finset.single_le_sum (fun j _ => hBk_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  refine Summable.of_norm_bounded (g := fun M : Fin D → ℤ =>
    ((4 : ℝ) ^ (D * 2) * B) * ∏ i : Fin D, ((1 + |(M i : ℝ)|) ^ 2)⁻¹)
    ((summable_fin_int_inv_sq D).mul_left _) fun M => ?_
  have hdec := norm_multiFourierCoeff_decay 2 hf hsupp hB_nn hB M
  have hpos : 0 < ∏ i : Fin D, (1 + |(M i : ℝ)|) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  exact (le_div_iff₀' hpos).mpr hdec

private lemma hasSum_fourier_1D_pointwise {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ t : ℝ, 2 ≤ |t| → g t = 0) (hsumm : Summable (fun m : ℤ => fourierCoeffOn neg_pi_lt_pi g m))
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    HasSum (fun m : ℤ => fourierCoeffOn neg_pi_lt_pi g m * Complex.exp (I * (m : ℂ) * (t : ℂ))) (g t) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hadd : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
  have hpi2 : (2 : ℝ) ≤ |Real.pi| := by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
  have hmpi2 : (2 : ℝ) ≤ |-Real.pi| := by rw [abs_neg]; exact hpi2
  have hper : g (-Real.pi) = g (-Real.pi + 2 * Real.pi) := by rw [hadd, hsupp _ hmpi2, hsupp _ hpi2]
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) g,
      AddCircle.liftIco_continuous hper hg.continuous.continuousOn⟩
  have hcoeff (m : ℤ) : fourierCoeff G m = fourierCoeffOn neg_pi_lt_pi g m := by
    change fourierCoeff (AddCircle.liftIco (2 * Real.pi) (-Real.pi) g) m = _
    rw [fourierCoeff_liftIco_eq]
    simp only [fourierCoeffOn_eq_integral, hadd]
  have hsummG : Summable (fourierCoeff G) := hsumm.congr fun m => (hcoeff m).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsummG (t : AddCircle (2 * Real.pi))
  have hval : G (t : AddCircle (2 * Real.pi)) = g t := by
    rcases eq_or_lt_of_le (abs_le.mp ht).2 with rfl | hlt
    · have heq : (Real.pi : AddCircle (2 * Real.pi)) = ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [← AddCircle.coe_add_period (2 * Real.pi) (-Real.pi), hadd]
      rw [heq]
      change AddCircle.liftIco (2 * Real.pi) (-Real.pi) g ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = g Real.pi
      rw [AddCircle.liftIco_coe_apply (Set.left_mem_Ico.mpr (by linarith [Real.pi_pos])),
        hsupp _ hmpi2, hsupp _ hpi2]
    · change AddCircle.liftIco (2 * Real.pi) (-Real.pi) g (t : AddCircle (2 * Real.pi)) = g t
      exact AddCircle.liftIco_coe_apply ⟨(abs_le.mp ht).1, by linarith⟩
  rw [hval] at hpt
  exact hpt.congr_fun fun m => by rw [hcoeff m, smul_eq_mul, fourier_two_pi_apply]

/-- **Multidimensional Pointwise Fourier Inversion on `[-π, π]^D`:**
Every smooth `f : (Fin D → ℝ) → ℂ` vanishing outside `(-2, 2)^D` equals the sum of its
`D`-dimensional periodic Fourier series everywhere on `[-π, π]^D`. -/
theorem hasSum_multiFourier_pointwise :
    ∀ {D : ℕ} {f : (Fin D → ℝ) → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x : Fin D → ℝ, (∃ i, 2 ≤ |x i|) → f x = 0) →
      ∀ x : Fin D → ℝ, (∀ i, |x i| ≤ Real.pi) →
        HasSum (fun M : Fin D → ℤ =>
          multiFourierCoeff D f M * ∏ i : Fin D, Complex.exp (I * (M i : ℂ) * (x i : ℂ))) (f x)
  | 0, f, _, _, x, _ => by
    rw [Subsingleton.elim x Fin.elim0]
    have h0 : ∑ M : Fin 0 → ℤ,
        multiFourierCoeff 0 f M * ∏ i : Fin 0, Complex.exp (I * (M i : ℂ) * (Fin.elim0 i : ℂ)) =
        f Fin.elim0 := by simp [multiFourierCoeff]
    rw [← h0]; exact hasSum_fintype _
  | D + 1, f, hf, hsupp, x, hx => by
    let term : (Fin (D + 1) → ℤ) → ℂ := fun M =>
      multiFourierCoeff (D + 1) f M * ∏ i : Fin (D + 1), Complex.exp (I * (M i : ℂ) * (x i : ℂ))
    have hsumm_all : Summable term := by
      refine Summable.of_norm_bounded (g := fun M => ‖multiFourierCoeff (D + 1) f M‖)
        (summable_multiFourierCoeff hf hsupp).norm fun M => ?_
      dsimp only [term]
      rw [norm_mul, norm_prod]
      have h1 : ∏ i : Fin (D + 1), ‖Complex.exp (I * (M i : ℂ) * (x i : ℂ))‖ = 1 :=
        Finset.prod_eq_one fun i _ => by
          rw [show I * (M i : ℂ) * (x i : ℂ) = ((((M i : ℝ) * x i : ℝ) : ℂ) * I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
    let e : (ℤ × (Fin D → ℤ)) ≃ (Fin (D + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun j => v j.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun v => Fin.cons_self_tail v }
    have hsumm_prod : Summable (term ∘ e) := (Equiv.summable_iff e).mpr hsumm_all
    have htsum_eq : ∑' M : Fin (D + 1) → ℤ, term M = f x := by
      rw [← e.tsum_eq term]
      change ∑' p : ℤ × (Fin D → ℤ), (term ∘ e) p = f x
      rw [Summable.tsum_prod' hsumm_prod fun m0 => hsumm_prod.comp_injective (Prod.mk_right_injective m0),
        ← Summable.tsum_comm (f := fun m0 M' => (term ∘ e) (m0, M')) hsumm_prod]
      have hinner (M' : Fin D → ℤ) :
          ∑' m0 : ℤ, (term ∘ e) (m0, M') =
          multiFourierCoeff D (fun y => f (Fin.cons (x 0) y)) M' *
            ∏ j : Fin D, Complex.exp (I * (M' j : ℂ) * (x j.succ : ℂ)) := by
        let g : ℝ → ℂ := fun t => multiFourierCoeff D (fun y => f (Fin.cons t y)) M'
        have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
          (contDiff_multiFourierCoeff_param (fun t y => f (Fin.cons t y))
            (hf.comp (contDiff_pi.mpr fun i =>
              Fin.cases contDiff_fst (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd) i)) M').1
        have hg_supp : ∀ t : ℝ, 2 ≤ |t| → g t = 0 := fun t ht => by
          have h0 : (fun y : Fin D → ℝ => f (Fin.cons t y)) = fun _ => (0 : ℂ) :=
            funext fun y => hsupp (Fin.cons t y) ⟨0, by simpa using ht⟩
          change multiFourierCoeff D (fun y => f (Fin.cons t y)) M' = 0
          rw [h0, multiFourierCoeff_zero]
        have hsumm_g : Summable (fun m0 : ℤ => fourierCoeffOn neg_pi_lt_pi g m0) :=
          ((summable_multiFourierCoeff hf hsupp).comp_injective
            (fun a b hab => congr_fun hab 0 : Function.Injective fun m0 => e (m0, M'))).congr
            fun m0 => rfl
        have h1d := (hasSum_fourier_1D_pointwise hg_cd hg_supp hsumm_g (hx 0)).tsum_eq
        have hfac (m0 : ℤ) :
            (term ∘ e) (m0, M') =
            (fourierCoeffOn neg_pi_lt_pi g m0 * Complex.exp (I * (m0 : ℂ) * (x 0 : ℂ))) *
              ∏ j : Fin D, Complex.exp (I * (M' j : ℂ) * (x j.succ : ℂ)) := by
          dsimp only [Function.comp_apply, term]
          rw [Fin.prod_univ_succ]
          have h0 : e (m0, M') 0 = m0 := rfl
          have hs (j : Fin D) : e (m0, M') j.succ = M' j := rfl
          have hm : multiFourierCoeff (D + 1) f (e (m0, M')) = fourierCoeffOn neg_pi_lt_pi g m0 := by
            simp only [multiFourierCoeff, h0, hs, g]
          rw [hm, h0]; simp_rw [hs]; ring
        simp_rw [hfac, tsum_mul_right, h1d]; rfl
      simp_rw [hinner]
      have hfx : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin D → ℝ => f (Fin.cons (x 0) y)) :=
        hf.comp (contDiff_pi.mpr fun i => Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i)
      have hih := (hasSum_multiFourier_pointwise hfx
        (fun y ⟨j, hj⟩ => hsupp (Fin.cons (x 0) y) ⟨j.succ, by simpa using hj⟩)
        (fun j => x j.succ) (fun j => hx j.succ)).tsum_eq
      have hxt : Fin.cons (x 0) (fun j : Fin D => x j.succ) = x := Fin.cons_self_tail x
      rw [hih, hxt]
    rw [← htsum_eq]
    exact hsumm_all.hasSum

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
