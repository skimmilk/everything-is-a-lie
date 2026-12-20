/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DNeumannNelson
import Mathlib.Analysis.Matrix.PosDef

/-!
# Periodic-to-Neumann Covariance Domination on Scaled Tori `T²_L`

Establishes the finite-dimensional Guerra–Rosen–Simon covariance operator inequality
`C_{per, L, N} ≤ ⊕_{j ∈ (Fin L)²} C_{Neu, Q_j}`:

1. **1D cosine/sine orthonormality, IBP, and 2D Neumann Bessel inequality (`bessel_neuEig_2d`):**
   for any smooth function `u` on `[0, 1]²`,
   `∑_{n ∈ [0,K]²} (π² |n|² + m²) ⟨u, c_n⟩² ≤ ∫_{[0,1]²} (|∇u|² + m² u²)`.
2. **Finite-dimensional covariance operator inequality (`periodic_le_neumann_psd`):**
   on `NeuIdx L K = (Fin L × Fin L) × (Fin (K + 1) × Fin (K + 1))`, the difference
   `neuCovMat m L K - perCovMat m L N K` is positive semidefinite for every `m > 0`, `L ≥ 1`,
   `N`, `K`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. 1D Cosine/Sine Orthonormality, Integration by Parts, and 2D Neumann Bessel -/

private lemma integral_cos_nat_mul_pi (k : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * (k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hne : Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.sin (Real.pi * (k : ℝ) * s) / (Real.pi * (k : ℝ)))
          (Real.cos (Real.pi * (k : ℝ) * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun s => Real.pi * (k : ℝ) * s) (Real.pi * (k : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi * (k : ℝ))
      simpa [mul_div_cancel_right₀ _ hne] using
        ((Real.hasDerivAt_sin _).comp t h1).div_const (Real.pi * (k : ℝ))
    have hint : IntervalIntegrable (fun t => Real.cos (Real.pi * (k : ℝ) * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [mul_one, mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi]

theorem integral_cos1D_mul_cos1D (n r : ℕ) :
    ∫ t in (0 : ℝ)..1, cos1D n t * cos1D r t = if n = r then 1 else 0 := by
  unfold cos1D
  by_cases hn : n = 0 <;> by_cases hr : r = 0
  · subst hn hr; simp
  · subst hn; simp only [↓reduceIte, hr, one_mul, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_pi, mul_zero, eq_comm]
  · subst hr; simp only [hn, ↓reduceIte, mul_one, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_pi, mul_zero]
  · simp only [hn, hr, ↓reduceIte]
    have hrew : (fun t => Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * t) *
        (Real.sqrt 2 * Real.cos (Real.pi * (r : ℝ) * t))) =
        fun t => Real.cos (Real.pi * ((n + r : ℕ) : ℝ) * t) +
          Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t) := funext fun t => by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hadd := Real.cos_add (Real.pi * (n : ℝ) * t) (Real.pi * (r : ℝ) * t)
      have hsub := Real.cos_sub (Real.pi * (n : ℝ) * t) (Real.pi * (r : ℝ) * t)
      have h1 : Real.pi * ((n + r : ℕ) : ℝ) * t = Real.pi * (n : ℝ) * t + Real.pi * (r : ℝ) * t := by push_cast; ring
      have h2 : Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t) =
          Real.cos (Real.pi * (n : ℝ) * t - Real.pi * (r : ℝ) * t) := by
        split_ifs with hle
        · congr 1; rw [Nat.cast_sub hle]; ring
        · rw [show Real.pi * ((r - n : ℕ) : ℝ) * t = -(Real.pi * (n : ℝ) * t - Real.pi * (r : ℝ) * t) by
            rw [Nat.cast_sub (by omega)]; ring, Real.cos_neg]
      rw [h1, h2, hadd, hsub]
      linear_combination Real.cos (Real.pi * (n : ℝ) * t) * Real.cos (Real.pi * (r : ℝ) * t) * hs
    have hi1 : IntervalIntegrable (fun t => Real.cos (Real.pi * ((n + r : ℕ) : ℝ) * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [hrew, intervalIntegral.integral_add hi1 hi2, integral_cos_nat_mul_pi, integral_cos_nat_mul_pi]
    have hne : n + r ≠ 0 := by omega
    simp only [hne, ↓reduceIte, zero_add]
    split_ifs <;> first | rfl | omega

theorem integral_sin1D_mul_sin1D (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) :
    ∫ t in (0 : ℝ)..1, sin1D n t * sin1D r t = if n = r then 1 else 0 := by
  unfold sin1D; simp only [hn, hr, ↓reduceIte]
  have hrew : (fun t => Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * t) *
      (Real.sqrt 2 * Real.sin (Real.pi * (r : ℝ) * t))) =
      fun t => Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t) -
        Real.cos (Real.pi * ((n + r : ℕ) : ℝ) * t) := funext fun t => by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hadd := Real.cos_add (Real.pi * (n : ℝ) * t) (Real.pi * (r : ℝ) * t)
    have hsub := Real.cos_sub (Real.pi * (n : ℝ) * t) (Real.pi * (r : ℝ) * t)
    have h1 : Real.pi * ((n + r : ℕ) : ℝ) * t = Real.pi * (n : ℝ) * t + Real.pi * (r : ℝ) * t := by push_cast; ring
    have h2 : Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t) =
        Real.cos (Real.pi * (n : ℝ) * t - Real.pi * (r : ℝ) * t) := by
      split_ifs with hle
      · congr 1; rw [Nat.cast_sub hle]; ring
      · rw [show Real.pi * ((r - n : ℕ) : ℝ) * t = -(Real.pi * (n : ℝ) * t - Real.pi * (r : ℝ) * t) by
          rw [Nat.cast_sub (by omega)]; ring, Real.cos_neg]
    rw [h1, h2, hadd, hsub]
    linear_combination Real.sin (Real.pi * (n : ℝ) * t) * Real.sin (Real.pi * (r : ℝ) * t) * hs
  have hi1 : IntervalIntegrable (fun t => Real.cos (Real.pi * ((if r ≤ n then n - r else r - n : ℕ) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => Real.cos (Real.pi * ((n + r : ℕ) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hrew, intervalIntegral.integral_sub hi1 hi2, integral_cos_nat_mul_pi, integral_cos_nat_mul_pi]
  have hne : n + r ≠ 0 := by omega
  simp only [hne, ↓reduceIte, sub_zero]
  split_ifs <;> first | rfl | omega

private lemma bessel_1d_abstract {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → ℝ → ℝ)
    (he_cont : ∀ i ∈ s, Continuous (e i))
    (he_orth : ∀ i ∈ s, ∀ j ∈ s, ∫ t in (0 : ℝ)..1, e i t * e j t = if i = j then 1 else 0)
    {w : ℝ → ℝ} (hw : Continuous w) :
    ∑ i ∈ s, (∫ t in (0 : ℝ)..1, w t * e i t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (w t) ^ 2 := by
  let c : ι → ℝ := fun i => ∫ t in (0 : ℝ)..1, w t * e i t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (w t - ∑ i ∈ s, c i * e i t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hcont_sum : Continuous fun t => ∑ i ∈ s, c i * e i t :=
    continuous_finsetSum s fun i hi => continuous_const.mul (he_cont i hi)
  have hexp : ∫ t in (0 : ℝ)..1, (w t - ∑ i ∈ s, c i * e i t) ^ 2 =
      (∫ t in (0 : ℝ)..1, (w t) ^ 2) - ∑ i ∈ s, (c i) ^ 2 := by
    have h1 : (fun t => (w t - ∑ i ∈ s, c i * e i t) ^ 2) =
        fun t => ((w t) ^ 2 - 2 * (w t * ∑ i ∈ s, c i * e i t)) + (∑ i ∈ s, c i * e i t) ^ 2 :=
      funext fun _ => by ring
    have hiw2 : IntervalIntegrable (fun t => (w t) ^ 2) volume 0 1 := (hw.pow 2).intervalIntegrable 0 1
    have hicross : IntervalIntegrable (fun t => 2 * (w t * ∑ i ∈ s, c i * e i t)) volume 0 1 :=
      (continuous_const.mul (hw.mul hcont_sum)).intervalIntegrable 0 1
    have hisum2 : IntervalIntegrable (fun t => (∑ i ∈ s, c i * e i t) ^ 2) volume 0 1 :=
      (hcont_sum.pow 2).intervalIntegrable 0 1
    have hi_sub : IntervalIntegrable (fun t => (w t) ^ 2 - 2 * (w t * ∑ i ∈ s, c i * e i t)) volume 0 1 := hiw2.sub hicross
    have hcross_eq : ∫ t in (0 : ℝ)..1, w t * ∑ i ∈ s, c i * e i t = ∑ i ∈ s, (c i) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (f := fun i t => w t * (c i * e i t)) fun i hi =>
        (hw.mul (continuous_const.mul (he_cont i hi))).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun t => w t * (c i * e i t)) = fun t => c i * (w t * e i t) from funext fun _ => by ring,
        intervalIntegral.integral_const_mul, sq]
    have hsq_eq : ∫ t in (0 : ℝ)..1, (∑ i ∈ s, c i * e i t) ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j ∈ s, c i * e i t * (c j * e j t)) fun i hi =>
        (continuous_finsetSum s fun j hj => (continuous_const.mul (he_cont i hi)).mul
          (continuous_const.mul (he_cont j hj))).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_finsetSum (f := fun j t => c i * e i t * (c j * e j t)) fun j hj =>
        ((continuous_const.mul (he_cont i hi)).mul (continuous_const.mul (he_cont j hj))).intervalIntegrable 0 1]
      have hterm : ∀ j ∈ s, ∫ t in (0 : ℝ)..1, c i * e i t * (c j * e j t) = if i = j then c i * c i else 0 := fun j hj => by
        rw [show (fun t => c i * e i t * (c j * e j t)) = fun t => (c i * c j) * (e i t * e j t) from funext fun _ => by ring,
          intervalIntegral.integral_const_mul, he_orth i hi j hj]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i]; simp [hi]
    rw [h1, intervalIntegral.integral_add hi_sub hisum2,
      intervalIntegral.integral_sub hiw2 hicross, intervalIntegral.integral_const_mul, hcross_eq, hsq_eq]; ring
  linarith

theorem bessel_cos1D (K : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ∑ n : Fin (K + 1), (∫ t in (0 : ℝ)..1, w t * cos1D n.1 t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (w t) ^ 2 :=
  bessel_1d_abstract Finset.univ (fun n : Fin (K + 1) => cos1D n.1)
    (fun n _ => continuous_cos1D n.1)
    (fun i _ j _ => by rw [integral_cos1D_mul_cos1D]; by_cases h : i = j <;> simp [h, Fin.val_inj]) hw

theorem bessel_sin1D (K : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ∑ n : Fin (K + 1), (∫ t in (0 : ℝ)..1, w t * sin1D n.1 t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (w t) ^ 2 := by
  let s : Finset (Fin (K + 1)) := Finset.univ.filter fun n => n.1 ≠ 0
  rw [← Finset.sum_subset (Finset.filter_subset (fun n : Fin (K + 1) => n.1 ≠ 0) Finset.univ) fun n _ hn => by
    have h0 : n.1 = 0 := by simpa [s] using hn
    simp [sin1D, h0]]
  refine bessel_1d_abstract s (fun n : Fin (K + 1) => sin1D n.1) (fun n _ => continuous_sin1D n.1)
    (fun i hi j hj => ?_) hw
  rw [integral_sin1D_mul_sin1D i.1 j.1 (by simpa [s] using hi) (by simpa [s] using hj)]
  by_cases h : i = j <;> simp [h, Fin.val_inj]

theorem integral_cos1D_ibp {w w' : ℝ → ℝ} (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w') (n : ℕ) :
    Real.pi * (n : ℝ) * (∫ t in (0 : ℝ)..1, w t * cos1D n t) = -(∫ t in (0 : ℝ)..1, w' t * sin1D n t) := by
  by_cases hn : n = 0
  · subst hn; simp [sin1D]
  · have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => w s * sin1D n s) (w' t * sin1D n t + w t * (Real.pi * (n : ℝ) * cos1D n t)) t := fun t _ => by
      have hs : HasDerivAt (sin1D n) (Real.pi * (n : ℝ) * cos1D n t) t := by
        unfold sin1D cos1D; simp only [hn, ↓reduceIte]
        have h1 : HasDerivAt (fun s => Real.pi * (n : ℝ) * s) (Real.pi * (n : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.pi * (n : ℝ))
        simpa [mul_assoc, mul_left_comm, mul_comm] using ((Real.hasDerivAt_sin _).comp t h1).const_mul (Real.sqrt 2)
      exact (hw t).mul hs
    have hi1 : IntervalIntegrable (fun t => w' t * sin1D n t) volume 0 1 :=
      (hw'.mul (continuous_sin1D n)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => w t * (Real.pi * (n : ℝ) * cos1D n t)) volume 0 1 :=
      (hwc.mul (continuous_const.mul (continuous_cos1D n))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    have hb0 : sin1D n 0 = 0 := by simp [sin1D, hn]
    have hb1 : sin1D n 1 = 0 := by simp [sin1D, hn, mul_comm Real.pi (n : ℝ), Real.sin_nat_mul_pi]
    rw [hb0, hb1, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
    have hpull : ∫ t in (0 : ℝ)..1, w t * (Real.pi * (n : ℝ) * cos1D n t) =
        Real.pi * (n : ℝ) * ∫ t in (0 : ℝ)..1, w t * cos1D n t := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    linarith

private lemma integral_unitSquare_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, F (x₁, x₂) =
      ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, F (x₁, x₂) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma bessel_2d_tensor (K : ℕ) (e₁ e₂ : ℕ → ℝ → ℝ)
    (h1_c : ∀ n, Continuous (e₁ n)) (h2_c : ∀ n, Continuous (e₂ n))
    (hb1 : ∀ {w : ℝ → ℝ}, Continuous w → ∑ n : Fin (K + 1), (∫ t in (0 : ℝ)..1, w t * e₁ n.1 t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (w t) ^ 2)
    (hb2 : ∀ {w : ℝ → ℝ}, Continuous w → ∑ n : Fin (K + 1), (∫ t in (0 : ℝ)..1, w t * e₂ n.1 t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (w t) ^ 2)
    {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    ∑ n : Fin (K + 1) × Fin (K + 1), (∫ x in unitSquare, u x * (e₁ n.1.1 x.1 * e₂ n.2.1 x.2)) ^ 2 ≤
      ∫ x in unitSquare, (u x) ^ 2 := by
  have hint_u2 : IntegrableOn (fun x => (u x) ^ 2) unitSquare volume :=
    (hu.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint_u2, Fintype.sum_prod_type]
  have hterm : ∀ n₁ : Fin (K + 1),
      ∑ n₂ : Fin (K + 1), (∫ x in unitSquare, u x * (e₁ n₁.1 x.1 * e₂ n₂.1 x.2)) ^ 2 ≤
        ∫ x₂ in (0 : ℝ)..1, (∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * e₁ n₁.1 x₁) ^ 2 := fun n₁ => by
    let F : ℝ → ℝ := fun x₂ => ∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * e₁ n₁.1 x₁
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x₂ x₁ => u (x₁, x₂) * e₁ n₁.1 x₁)
        ((hu.comp (continuous_snd.prodMk continuous_fst)).mul ((h1_c n₁.1).comp continuous_snd)) 0 1
    have hrew : ∀ n₂ : Fin (K + 1),
        ∫ x in unitSquare, u x * (e₁ n₁.1 x.1 * e₂ n₂.1 x.2) = ∫ x₂ in (0 : ℝ)..1, F x₂ * e₂ n₂.1 x₂ := fun n₂ => by
      have hc : Continuous (fun x : ℝ × ℝ => u x * (e₁ n₁.1 x.1 * e₂ n₂.1 x.2)) :=
        hu.mul (((h1_c n₁.1).comp continuous_fst).mul ((h2_c n₂.1).comp continuous_snd))
      rw [integral_unitSquare_eq (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
        integral_unitSquare_swap hc]
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      rw [show (fun x₁ => u (x₁, x₂) * (e₁ n₁.1 x₁ * e₂ n₂.1 x₂)) =
        fun x₁ => (u (x₁, x₂) * e₁ n₁.1 x₁) * e₂ n₂.1 x₂ from funext fun _ => by ring, intervalIntegral.integral_mul_const]
    simp_rw [hrew]; exact hb2 hF_cont
  have hF_c : ∀ n₁ : Fin (K + 1), Continuous (fun x₂ => (∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * e₁ n₁.1 x₁) ^ 2) := fun n₁ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x₂ x₁ => u (x₁, x₂) * e₁ n₁.1 x₁)
      ((hu.comp (continuous_snd.prodMk continuous_fst)).mul ((h1_c n₁.1).comp continuous_snd)) 0 1).pow 2
  calc ∑ n₁ : Fin (K + 1), ∑ n₂ : Fin (K + 1), (∫ x in unitSquare, u x * (e₁ n₁.1 x.1 * e₂ n₂.1 x.2)) ^ 2
      ≤ ∑ n₁ : Fin (K + 1), ∫ x₂ in (0 : ℝ)..1, (∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * e₁ n₁.1 x₁) ^ 2 :=
        Finset.sum_le_sum fun n₁ _ => hterm n₁
    _ = ∫ x₂ in (0 : ℝ)..1, ∑ n₁ : Fin (K + 1), (∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * e₁ n₁.1 x₁) ^ 2 :=
        (intervalIntegral.integral_finsetSum fun n₁ _ => (hF_c n₁).intervalIntegrable 0 1).symm
    _ ≤ ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, (u (x₁, x₂)) ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((continuous_finsetSum _ fun n₁ _ => hF_c n₁).intervalIntegrable 0 1)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x₂ x₁ => (u (x₁, x₂)) ^ 2)
            (show Continuous fun p : ℝ × ℝ => (u (p.2, p.1)) ^ 2 from (hu.comp (continuous_snd.prodMk continuous_fst)).pow 2) 0 1).intervalIntegrable 0 1)
          fun x₂ _ => hb1 (hu.comp (continuous_id.prodMk continuous_const))
    _ = ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, (u (x₁, x₂)) ^ 2 :=
        (integral_unitSquare_swap (hu.pow 2)).symm

/-- **2D Finite Neumann Bessel Energy Inequality on `[0, 1]²`:**
requires no completeness or boundary conditions — only continuous partial derivatives of `u`. -/
theorem bessel_neuEig_2d (m : ℝ) (K : ℕ) {u u₁ u₂ : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hd₁ : ∀ x₁ x₂, HasDerivAt (fun t => u (t, x₂)) (u₁ (x₁, x₂)) x₁)
    (hd₂ : ∀ x₁ x₂, HasDerivAt (fun t => u (x₁, t)) (u₂ (x₁, x₂)) x₂) :
    ∑ n : Fin (K + 1) × Fin (K + 1),
        neuEig m (n.1.1, n.2.1) * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 ≤
      ∫ x in unitSquare, ((u₁ x) ^ 2 + (u₂ x) ^ 2 + m ^ 2 * (u x) ^ 2) := by
  have h1 : ∑ n : Fin (K + 1) × Fin (K + 1),
      (Real.pi * (n.1.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 ≤
      ∫ x in unitSquare, (u₁ x) ^ 2 := by
    have hrew : ∀ n : Fin (K + 1) × Fin (K + 1),
        Real.pi * (n.1.1 : ℝ) * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) =
          -(∫ x in unitSquare, u₁ x * (sin1D n.1.1 x.1 * cos1D n.2.1 x.2)) := fun n => by
      have hc1 : Continuous (fun x : ℝ × ℝ => u x * cos2D (n.1.1, n.2.1) x) := hu.mul (continuous_cos2D _)
      have hc2 : Continuous (fun x : ℝ × ℝ => u₁ x * (sin1D n.1.1 x.1 * cos1D n.2.1 x.2)) :=
        hu₁.mul (((continuous_sin1D _).comp continuous_fst).mul ((continuous_cos1D _).comp continuous_snd))
      rw [integral_unitSquare_eq (hc1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
        integral_unitSquare_eq (hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
        integral_unitSquare_swap hc1, integral_unitSquare_swap hc2,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      have hL : ∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * cos2D (n.1.1, n.2.1) (x₁, x₂) =
          (∫ x₁ in (0 : ℝ)..1, u (x₁, x₂) * cos1D n.1.1 x₁) * cos1D n.2.1 x₂ := by
        rw [← intervalIntegral.integral_mul_const]; congr 1; ext x₁; unfold cos2D; ring
      have hR : ∫ x₁ in (0 : ℝ)..1, u₁ (x₁, x₂) * (sin1D n.1.1 x₁ * cos1D n.2.1 x₂) =
          (∫ x₁ in (0 : ℝ)..1, u₁ (x₁, x₂) * sin1D n.1.1 x₁) * cos1D n.2.1 x₂ := by
        rw [← intervalIntegral.integral_mul_const]; congr 1; ext x₁; ring
      rw [hL, hR, ← mul_assoc, integral_cos1D_ibp (fun x₁ => hd₁ x₁ x₂) (hu₁.comp (continuous_id.prodMk continuous_const))]; ring
    have hsq : ∀ n : Fin (K + 1) × Fin (K + 1),
        (Real.pi * (n.1.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 =
          (∫ x in unitSquare, u₁ x * (sin1D n.1.1 x.1 * cos1D n.2.1 x.2)) ^ 2 := fun n => by
      rw [← mul_pow, hrew n, neg_sq]
    simp_rw [hsq]; exact bessel_2d_tensor K sin1D cos1D continuous_sin1D continuous_cos1D (bessel_sin1D K) (bessel_cos1D K) hu₁
  have h2 : ∑ n : Fin (K + 1) × Fin (K + 1),
      (Real.pi * (n.2.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 ≤
      ∫ x in unitSquare, (u₂ x) ^ 2 := by
    have hrew : ∀ n : Fin (K + 1) × Fin (K + 1),
        Real.pi * (n.2.1 : ℝ) * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) =
          -(∫ x in unitSquare, u₂ x * (cos1D n.1.1 x.1 * sin1D n.2.1 x.2)) := fun n => by
      have hi1 : IntegrableOn (fun x => u x * cos2D (n.1.1, n.2.1) x) unitSquare volume :=
        (hu.mul (continuous_cos2D _)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hi2 : IntegrableOn (fun x => u₂ x * (cos1D n.1.1 x.1 * sin1D n.2.1 x.2)) unitSquare volume :=
        (hu₂.mul (((continuous_cos1D _).comp continuous_fst).mul ((continuous_sin1D _).comp continuous_snd))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [integral_unitSquare_eq hi1, integral_unitSquare_eq hi2,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₁ _ => ?_
      have hL : ∫ x₂ in (0 : ℝ)..1, u (x₁, x₂) * cos2D (n.1.1, n.2.1) (x₁, x₂) =
          cos1D n.1.1 x₁ * ∫ x₂ in (0 : ℝ)..1, u (x₁, x₂) * cos1D n.2.1 x₂ := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x₂; unfold cos2D; ring
      have hR : ∫ x₂ in (0 : ℝ)..1, u₂ (x₁, x₂) * (cos1D n.1.1 x₁ * sin1D n.2.1 x₂) =
          cos1D n.1.1 x₁ * ∫ x₂ in (0 : ℝ)..1, u₂ (x₁, x₂) * sin1D n.2.1 x₂ := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x₂; ring
      rw [hL, hR, mul_left_comm, integral_cos1D_ibp (fun x₂ => hd₂ x₁ x₂) (hu₂.comp (continuous_const.prodMk continuous_id))]; ring
    have hsq : ∀ n : Fin (K + 1) × Fin (K + 1),
        (Real.pi * (n.2.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 =
          (∫ x in unitSquare, u₂ x * (cos1D n.1.1 x.1 * sin1D n.2.1 x.2)) ^ 2 := fun n => by
      rw [← mul_pow, hrew n, neg_sq]
    simp_rw [hsq]; exact bessel_2d_tensor K cos1D sin1D continuous_cos1D continuous_sin1D (bessel_cos1D K) (bessel_sin1D K) hu₂
  have h0 : m ^ 2 * ∑ n : Fin (K + 1) × Fin (K + 1),
      (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 ≤ m ^ 2 * ∫ x in unitSquare, (u x) ^ 2 :=
    mul_le_mul_of_nonneg_left (bessel_2d_tensor K cos1D cos1D continuous_cos1D continuous_cos1D (bessel_cos1D K) (bessel_cos1D K) hu) (sq_nonneg m)
  have hi1 : IntegrableOn (fun x => (u₁ x) ^ 2) unitSquare volume := (hu₁.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi2 : IntegrableOn (fun x => (u₂ x) ^ 2) unitSquare volume := (hu₂.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi12 : IntegrableOn (fun x => (u₁ x) ^ 2 + (u₂ x) ^ 2) unitSquare volume := hi1.add hi2
  have hi0 : IntegrableOn (fun x => m ^ 2 * (u x) ^ 2) unitSquare volume :=
    (continuous_const.mul (hu.pow 2)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_add hi12 hi0, integral_add hi1 hi2, integral_const_mul]
  have hsplit : ∑ n : Fin (K + 1) × Fin (K + 1), neuEig m (n.1.1, n.2.1) * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 =
      (∑ n : Fin (K + 1) × Fin (K + 1), (Real.pi * (n.1.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2) +
      (∑ n : Fin (K + 1) × Fin (K + 1), (Real.pi * (n.2.1 : ℝ)) ^ 2 * (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2) +
      m ^ 2 * ∑ n : Fin (K + 1) × Fin (K + 1), (∫ x in unitSquare, u x * cos2D (n.1.1, n.2.1) x) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold neuEig; ring
  linarith

/-! ### 2. Finite-Dimensional Periodic ≤ Neumann Covariance Inequality -/

/-- Index type for `L × L` unit squares and `[0, K]²` Neumann cosine modes per square. -/
abbrev NeuIdx (L K : ℕ) := (Fin L × Fin L) × (Fin (K + 1) × Fin (K + 1))

/-- Scaled unit-cell point `cellPt L j x = ((j₁ + x₁)/L, (j₂ + x₂)/L) ∈ [0, 1]²`. -/
def cellPt (L : ℕ) (j : Fin L × Fin L) (x : ℝ × ℝ) : ℝ × ℝ :=
  (((j.1.1 : ℝ) + x.1) / (L : ℝ), ((j.2.1 : ℝ) + x.2) / (L : ℝ))

theorem continuous_cellPt (L : ℕ) (j : Fin L × Fin L) : Continuous (cellPt L j) :=
  ((continuous_const.add continuous_fst).div_const _).prodMk ((continuous_const.add continuous_snd).div_const _)

/-- Projection coefficient `∫_{[0,1]²} e_k(cellPt L j x) c_n(x) dx`. -/
def projCoeff (L : ℕ) (α : NeuIdx L K) (k : ℤ × ℤ) : ℝ :=
  ∫ x in unitSquare, fourierBasis2D k (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x

/-- Projected UV-cutoff periodic covariance matrix on `NeuIdx L K`. -/
def perCovMat (m : ℝ) (L N K : ℕ) : Matrix (NeuIdx L K) (NeuIdx L K) ℝ :=
  Matrix.of fun α β => ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k

/-- Block-diagonal decoupled Neumann covariance matrix on `NeuIdx L K`. -/
def neuCovMat (m : ℝ) (L K : ℕ) : Matrix (NeuIdx L K) (NeuIdx L K) ℝ :=
  Matrix.diagonal fun α : NeuIdx L K => (neuEig m (α.2.1.1, α.2.2.1))⁻¹

/-- Exact partition of `[0, 1]²` into `L²` scaled unit cells. -/
theorem integral_unitSquare_eq_sum_cells {L : ℕ} (hL : 0 < L) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ y in unitSquare, f y =
      ((L : ℝ) ^ 2)⁻¹ * ∑ j : Fin L × Fin L, ∫ x in unitSquare, f (cellPt L j x) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1d : ∀ (g : ℝ → ℝ), Continuous g →
      ∫ t in (0 : ℝ)..1, g t = (L : ℝ)⁻¹ * ∑ j : Fin L, ∫ s in (0 : ℝ)..1, g (((j.1 : ℝ) + s) / (L : ℝ)) := fun g hg => by
    have hcell : ∀ j : Fin L, (L : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, g (((j.1 : ℝ) + s) / (L : ℝ)) =
        ∫ t in ((j.1 : ℝ) / (L : ℝ))..(((j.1 : ℝ) + 1) / (L : ℝ)), g t := fun j => by
      have hsub : ∀ s : ℝ, ((j.1 : ℝ) + s) / (L : ℝ) = (L : ℝ)⁻¹ * s + (j.1 : ℝ) / (L : ℝ) := fun s => by ring
      simp_rw [hsub]
      rw [intervalIntegral.integral_comp_mul_add g (inv_ne_zero hLpos.ne') ((j.1 : ℝ) / (L : ℝ))]
      simp only [smul_eq_mul, inv_inv, mul_zero, zero_add, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul, show (L : ℝ)⁻¹ + (j.1 : ℝ) / (L : ℝ) = ((j.1 : ℝ) + 1) / (L : ℝ) by ring]
    rw [Finset.mul_sum]; simp_rw [hcell]
    have htele : ∀ r : ℕ, ∑ i ∈ Finset.range r, ∫ t in ((i : ℝ) / (L : ℝ))..(((i : ℝ) + 1) / (L : ℝ)), g t =
        ∫ t in (0 : ℝ)..((r : ℝ) / (L : ℝ)), g t := fun r => by
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
        push_cast; rfl
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ t in ((i : ℝ) / (L : ℝ))..(((i : ℝ) + 1) / (L : ℝ)), g t) L,
      htele L, div_self hLpos.ne']
  have hint_f : IntegrableOn f unitSquare volume := hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint_f, h1d (fun y₁ => ∫ y₂ in (0 : ℝ)..1, f (y₁, y₂))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y₁ y₂ => f (y₁, y₂)) hf 0 1)]
  simp_rw [h1d (fun y₂ => f (_, y₂)) (hf.comp (continuous_const.prodMk continuous_id)),
    intervalIntegral.integral_const_mul, ← Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type]
  rw [show (L : ℝ)⁻¹ * (L : ℝ)⁻¹ = ((L : ℝ) ^ 2)⁻¹ by ring]
  congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_
  have hint_j : ∀ j₂ : Fin L, IntervalIntegrable (fun s₁ => ∫ s₂ in (0 : ℝ)..1, f (cellPt L (j₁, j₂) (s₁, s₂))) volume 0 1 := fun j₂ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s₁ s₂ => f (cellPt L (j₁, j₂) (s₁, s₂))) (hf.comp (continuous_cellPt L (j₁, j₂))) 0 1).intervalIntegrable 0 1
  change ∫ s₁ in (0 : ℝ)..1, ∑ j₂ : Fin L, ∫ s₂ in (0 : ℝ)..1, f (cellPt L (j₁, j₂) (s₁, s₂)) = _
  rw [intervalIntegral.integral_finsetSum fun j₂ _ => hint_j j₂]
  refine Finset.sum_congr rfl fun j₂ _ =>
    (integral_unitSquare_eq (show IntegrableOn (fun x => f (cellPt L (j₁, j₂) x)) unitSquare volume from
      (hf.comp (continuous_cellPt L (j₁, j₂))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).symm

private lemma hasDerivAt_fourierBasis2D_fst (k : ℤ × ℤ) (x₁ x₂ : ℝ) :
    HasDerivAt (fun t => fourierBasis2D k (t, x₂)) (-(2 * Real.pi * (k.1 : ℝ)) * fourierBasis2D (-k) (x₁, x₂)) x₁ := by
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [fourierBasis2D, h1, hasDerivAt_const]
  · have hnn : - -k = k := neg_neg k
    have hf : (fun t => fourierBasis2D k (t, x₂)) = fun t => Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * t + (k.2 : ℝ) * x₂)) :=
      funext fun t => by simp [fourierBasis2D, h1]
    have hval : fourierBasis2D (-k) (x₁, x₂) = Real.sqrt 2 * Real.sin (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂)) := by
      simp [fourierBasis2D, h2, hnn, h1]
    rw [hf, hval]
    have harg : HasDerivAt (fun t => 2 * Real.pi * ((k.1 : ℝ) * t + (k.2 : ℝ) * x₂)) (2 * Real.pi * (k.1 : ℝ)) x₁ := by
      simpa using (((hasDerivAt_id x₁).const_mul (k.1 : ℝ)).add_const ((k.2 : ℝ) * x₂)).const_mul (2 * Real.pi)
    simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using ((Real.hasDerivAt_cos _).comp x₁ harg).const_mul (Real.sqrt 2)
  · have hf : (fun t => fourierBasis2D k (t, x₂)) = fun t => Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * t + ((-k).2 : ℝ) * x₂)) :=
      funext fun t => by simp [fourierBasis2D, h1, h2]
    have hval : fourierBasis2D (-k) (x₁, x₂) = Real.sqrt 2 * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * x₁ + ((-k).2 : ℝ) * x₂)) := by
      simp [fourierBasis2D, h2]
    rw [hf, hval]
    have harg : HasDerivAt (fun t => 2 * Real.pi * (((-k).1 : ℝ) * t + ((-k).2 : ℝ) * x₂)) (2 * Real.pi * ((-k).1 : ℝ)) x₁ := by
      simpa using (((hasDerivAt_id x₁).const_mul ((-k).1 : ℝ)).add_const (((-k).2 : ℝ) * x₂)).const_mul (2 * Real.pi)
    have hneg : 2 * Real.pi * ((-k).1 : ℝ) = -(2 * Real.pi * (k.1 : ℝ)) := by simp [Prod.fst_neg]
    rw [hneg] at harg
    simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using ((Real.hasDerivAt_sin _).comp x₁ harg).const_mul (Real.sqrt 2)

private lemma hasDerivAt_fourierBasis2D_snd (k : ℤ × ℤ) (x₁ x₂ : ℝ) :
    HasDerivAt (fun t => fourierBasis2D k (x₁, t)) (-(2 * Real.pi * (k.2 : ℝ)) * fourierBasis2D (-k) (x₁, x₂)) x₂ := by
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [fourierBasis2D, h1, hasDerivAt_const]
  · have hnn : - -k = k := neg_neg k
    have hf : (fun t => fourierBasis2D k (x₁, t)) = fun t => Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * t)) :=
      funext fun t => by simp [fourierBasis2D, h1]
    have hval : fourierBasis2D (-k) (x₁, x₂) = Real.sqrt 2 * Real.sin (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂)) := by
      simp [fourierBasis2D, h2, hnn, h1]
    rw [hf, hval]
    have harg : HasDerivAt (fun t => 2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * t)) (2 * Real.pi * (k.2 : ℝ)) x₂ := by
      simpa using (((hasDerivAt_id x₂).const_mul (k.2 : ℝ)).const_add ((k.1 : ℝ) * x₁)).const_mul (2 * Real.pi)
    simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using ((Real.hasDerivAt_cos _).comp x₂ harg).const_mul (Real.sqrt 2)
  · have hf : (fun t => fourierBasis2D k (x₁, t)) = fun t => Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * x₁ + ((-k).2 : ℝ) * t)) :=
      funext fun t => by simp [fourierBasis2D, h1, h2]
    have hval : fourierBasis2D (-k) (x₁, x₂) = Real.sqrt 2 * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * x₁ + ((-k).2 : ℝ) * x₂)) := by
      simp [fourierBasis2D, h2]
    rw [hf, hval]
    have harg : HasDerivAt (fun t => 2 * Real.pi * (((-k).1 : ℝ) * x₁ + ((-k).2 : ℝ) * t)) (2 * Real.pi * ((-k).2 : ℝ)) x₂ := by
      simpa using (((hasDerivAt_id x₂).const_mul ((-k).2 : ℝ)).const_add (((-k).1 : ℝ) * x₁)).const_mul (2 * Real.pi)
    have hneg : 2 * Real.pi * ((-k).2 : ℝ) = -(2 * Real.pi * (k.2 : ℝ)) := by simp [Prod.snd_neg]
    rw [hneg] at harg
    simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using ((Real.hasDerivAt_sin _).comp x₂ harg).const_mul (Real.sqrt 2)

private lemma integral_sq_fourierSum (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) :
    ∫ y in unitSquare, (∑ k ∈ S, a k * fourierBasis2D k y) ^ 2 = ∑ k ∈ S, (a k) ^ 2 := by
  classical
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hi_out : ∀ k ∈ S, IntegrableOn (fun y => ∑ l ∈ S, a k * fourierBasis2D k y * (a l * fourierBasis2D l y)) unitSquare volume := fun k _ =>
    (continuous_finsetSum S fun l _ => (continuous_const.mul (continuous_fourierBasis2D k)).mul
      (continuous_const.mul (continuous_fourierBasis2D l))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_finsetSum S hi_out]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hi_in : ∀ l ∈ S, IntegrableOn (fun y => a k * fourierBasis2D k y * (a l * fourierBasis2D l y)) unitSquare volume := fun l _ =>
    ((continuous_const.mul (continuous_fourierBasis2D k)).mul (continuous_const.mul (continuous_fourierBasis2D l))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_finsetSum S hi_in]
  have hterm : ∀ l ∈ S, ∫ y in unitSquare, a k * fourierBasis2D k y * (a l * fourierBasis2D l y) =
      if k = l then a k * a k else 0 := fun l _ => by
    rw [show (fun y => a k * fourierBasis2D k y * (a l * fourierBasis2D l y)) =
        fun y => (a k * a l) * (fourierBasis2D k y * fourierBasis2D l y) from funext fun _ => by ring,
      integral_const_mul, integral_unitSquare_fourierBasis2D_mul]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S k]; simp [hk]

/-- **Periodic-to-Neumann Covariance Domination (`C_{per, L, N} ≤ ⊕ C_{Neu, Q_j}`):**
the matrix `neuCovMat m L K - perCovMat m L N K` is positive semidefinite for every `m > 0`,
`L ≥ 1`, `N`, `K`. -/
theorem periodic_le_neumann_psd {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 0 < L) (N K : ℕ) :
    (neuCovMat m L K - perCovMat m L N K).PosSemidef := by
  have hLm : 0 < torusMass L m := by unfold torusMass; positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsymm : (neuCovMat m L K - perCovMat m L N K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext α β; simp only [Matrix.transpose_apply, Matrix.sub_apply, neuCovMat, Matrix.diagonal_apply, perCovMat, Matrix.of_apply]
    congr 1
    · by_cases h : α = β <;> simp [h, eq_comm]
    · exact Finset.sum_congr rfl fun _ _ => by ring
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  let c : ℤ × ℤ → ℝ := fun k => (gffEig (torusMass L m) k)⁻¹ * ∑ α : NeuIdx L K, v α * projCoeff L α k
  let u : ℝ × ℝ → ℝ := fun y => ∑ k ∈ box2D N, c k * fourierBasis2D k y
  let u₁ : ℝ × ℝ → ℝ := fun y => ∑ k ∈ box2D N, (-(2 * Real.pi * (k.1 : ℝ)) * c k) * fourierBasis2D (-k) y
  let u₂ : ℝ × ℝ → ℝ := fun y => ∑ k ∈ box2D N, (-(2 * Real.pi * (k.2 : ℝ)) * c k) * fourierBasis2D (-k) y
  have hu_c : Continuous u := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
  have hu1_c : Continuous u₁ := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D (-k))
  have hu2_c : Continuous u₂ := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D (-k))
  have hQ_per : v ⬝ᵥ (perCovMat m L N K *ᵥ v) = ∑ k ∈ box2D N, gffEig (torusMass L m) k * (c k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, perCovMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ α : NeuIdx L K, ∑ β : NeuIdx L K, ∑ k ∈ box2D N, v α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * v β)
        = ∑ α : NeuIdx L K, ∑ k ∈ box2D N, ∑ β : NeuIdx L K, v α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * v β) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ box2D N, ∑ α : NeuIdx L K, ∑ β : NeuIdx L K, v α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * v β) :=
          Finset.sum_comm
      _ = ∑ k ∈ box2D N, gffEig (torusMass L m) k * (c k) ^ 2 := Finset.sum_congr rfl fun k _ => by
          have hpos := (gffEig_pos hLm k).ne'
          have hfact : ∑ α : NeuIdx L K, ∑ β : NeuIdx L K, v α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * v β) =
              (gffEig (torusMass L m) k)⁻¹ * (∑ α : NeuIdx L K, v α * projCoeff L α k) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
          rw [hfact]; dsimp only [c]; field_simp [hpos]
  have hQ_per_nn : 0 ≤ v ⬝ᵥ (perCovMat m L N K *ᵥ v) := by
    rw [hQ_per]; exact Finset.sum_nonneg fun k _ => mul_nonneg (gffEig_pos hLm k).le (sq_nonneg _)
  have hQ_neu : v ⬝ᵥ (neuCovMat m L K *ᵥ v) = ∑ α : NeuIdx L K, (neuEig m (α.2.1.1, α.2.2.1))⁻¹ * (v α) ^ 2 := by
    simp only [dotProduct, neuCovMat, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hQ_inner : v ⬝ᵥ (perCovMat m L N K *ᵥ v) =
      ∑ α : NeuIdx L K, v α * ∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x := by
    rw [hQ_per]
    have hstep1 : ∑ k ∈ box2D N, gffEig (torusMass L m) k * (c k) ^ 2 = ∑ k ∈ box2D N, c k * ∑ α : NeuIdx L K, v α * projCoeff L α k :=
      Finset.sum_congr rfl fun k _ => by dsimp only [c]; field_simp [(gffEig_pos hLm k).ne']
    rw [hstep1]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hi_k : ∀ k ∈ box2D N, IntegrableOn (fun x => c k * (fourierBasis2D k (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x)) unitSquare volume := fun k _ =>
      (continuous_const.mul (((continuous_fourierBasis2D k).comp (continuous_cellPt L α.1)).mul (continuous_cos2D _))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [show (fun x => u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) =
        fun x => ∑ k ∈ box2D N, c k * (fourierBasis2D k (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) from
        funext fun x => by dsimp only [u]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring,
      integral_finsetSum (box2D N) hi_k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; unfold projCoeff; ring
  have hscale : ∑ j : Fin L × Fin L, ∫ x in unitSquare,
      (((L : ℝ)⁻¹ * u₁ (cellPt L j x)) ^ 2 + ((L : ℝ)⁻¹ * u₂ (cellPt L j x)) ^ 2 + m ^ 2 * (u (cellPt L j x)) ^ 2) =
      ∫ y in unitSquare, ((u₁ y) ^ 2 + (u₂ y) ^ 2 + (torusMass L m) ^ 2 * (u y) ^ 2) := by
    have hcell := integral_unitSquare_eq_sum_cells hL (f := fun y => ((L : ℝ)⁻¹ * u₁ y) ^ 2 + ((L : ℝ)⁻¹ * u₂ y) ^ 2 + m ^ 2 * (u y) ^ 2)
      ((((continuous_const.mul hu1_c).pow 2).add ((continuous_const.mul hu2_c).pow 2)).add (continuous_const.mul (hu_c.pow 2)))
    rw [show ∑ j : Fin L × Fin L, ∫ x in unitSquare, (((L : ℝ)⁻¹ * u₁ (cellPt L j x)) ^ 2 + ((L : ℝ)⁻¹ * u₂ (cellPt L j x)) ^ 2 + m ^ 2 * (u (cellPt L j x)) ^ 2) =
        (L : ℝ) ^ 2 * ∫ y in unitSquare, (((L : ℝ)⁻¹ * u₁ y) ^ 2 + ((L : ℝ)⁻¹ * u₂ y) ^ 2 + m ^ 2 * (u y) ^ 2) by
        rw [hcell, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul], ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by unfold torusMass; field_simp [hLpos.ne'])
  have hEnergy : ∑ j : Fin L × Fin L, ∫ x in unitSquare,
      (((L : ℝ)⁻¹ * u₁ (cellPt L j x)) ^ 2 + ((L : ℝ)⁻¹ * u₂ (cellPt L j x)) ^ 2 + m ^ 2 * (u (cellPt L j x)) ^ 2) =
      v ⬝ᵥ (perCovMat m L N K *ᵥ v) := by
    rw [hscale, hQ_per]
    have hneg_sq : ∀ d : ℤ × ℤ → ℝ, (∀ k, d (-k) = -d k) →
        ∫ y in unitSquare, (∑ k ∈ box2D N, (-(2 * Real.pi * d k) * c k) * fourierBasis2D (-k) y) ^ 2 =
          ∑ k ∈ box2D N, (2 * Real.pi * d k) ^ 2 * (c k) ^ 2 := fun d hd => by
      have hrew : ∀ y, ∑ k ∈ box2D N, (-(2 * Real.pi * d k) * c k) * fourierBasis2D (-k) y =
          ∑ k ∈ box2D N, (-(2 * Real.pi * d (-k)) * c (-k)) * fourierBasis2D k y := fun y =>
        (Finset.sum_nbij (fun k : ℤ × ℤ => -k) (fun _ hk => neg_mem_box2D hk) (fun _ _ _ _ h => neg_inj.mp h)
          (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) fun _ _ => by simp).symm
      simp_rw [hrew]; rw [integral_sq_fourierSum]
      exact Finset.sum_nbij (fun k : ℤ × ℤ => -k) (fun _ hk => neg_mem_box2D hk) (fun _ _ _ _ h => neg_inj.mp h)
        (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) fun k _ => by rw [hd k]; ring
    have hi1 : IntegrableOn (fun y => (u₁ y) ^ 2) unitSquare volume := (hu1_c.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi2 : IntegrableOn (fun y => (u₂ y) ^ 2) unitSquare volume := (hu2_c.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi12 : IntegrableOn (fun y => (u₁ y) ^ 2 + (u₂ y) ^ 2) unitSquare volume := hi1.add hi2
    have hi0 : IntegrableOn (fun y => (torusMass L m) ^ 2 * (u y) ^ 2) unitSquare volume :=
      (continuous_const.mul (hu_c.pow 2)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [integral_add hi12 hi0, integral_add hi1 hi2, hneg_sq (fun k => (k.1 : ℝ)) (fun _ => by simp),
      hneg_sq (fun k => (k.2 : ℝ)) (fun _ => by simp), integral_const_mul, integral_sq_fourierSum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold gffEig; ring
  have hBessel_all : ∑ α : NeuIdx L K, neuEig m (α.2.1.1, α.2.2.1) *
      (∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) ^ 2 ≤ v ⬝ᵥ (perCovMat m L N K *ᵥ v) := by
    rw [← hEnergy, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => bessel_neuEig_2d m K
      (u := fun x => u (cellPt L j x)) (u₁ := fun x => (L : ℝ)⁻¹ * u₁ (cellPt L j x)) (u₂ := fun x => (L : ℝ)⁻¹ * u₂ (cellPt L j x))
      (hu_c.comp (continuous_cellPt L j)) (continuous_const.mul (hu1_c.comp (continuous_cellPt L j)))
      (continuous_const.mul (hu2_c.comp (continuous_cellPt L j))) (fun x₁ x₂ => ?_) (fun x₁ x₂ => ?_)
    · have h1 : HasDerivAt (fun t => ((j.1.1 : ℝ) + t) / (L : ℝ)) (L : ℝ)⁻¹ x₁ := by simpa [div_eq_mul_inv] using ((hasDerivAt_id x₁).const_add (j.1.1 : ℝ)).div_const (L : ℝ)
      have hd : HasDerivAt (fun t => ∑ k ∈ box2D N, c k * fourierBasis2D k (((j.1.1 : ℝ) + t) / (L : ℝ), ((j.2.1 : ℝ) + x₂) / (L : ℝ)))
          (∑ k ∈ box2D N, c k * (-(2 * Real.pi * (k.1 : ℝ)) * fourierBasis2D (-k) (cellPt L j (x₁, x₂)) * (L : ℝ)⁻¹)) x₁ :=
        HasDerivAt.fun_sum fun k _ => ((hasDerivAt_fourierBasis2D_fst k _ _).comp x₁ h1).const_mul (c k)
      exact hd.congr_deriv (by dsimp only [u₁]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    · have h2 : HasDerivAt (fun t => ((j.2.1 : ℝ) + t) / (L : ℝ)) (L : ℝ)⁻¹ x₂ := by simpa [div_eq_mul_inv] using ((hasDerivAt_id x₂).const_add (j.2.1 : ℝ)).div_const (L : ℝ)
      have hd : HasDerivAt (fun t => ∑ k ∈ box2D N, c k * fourierBasis2D k (((j.1.1 : ℝ) + x₁) / (L : ℝ), ((j.2.1 : ℝ) + t) / (L : ℝ)))
          (∑ k ∈ box2D N, c k * (-(2 * Real.pi * (k.2 : ℝ)) * fourierBasis2D (-k) (cellPt L j (x₁, x₂)) * (L : ℝ)⁻¹)) x₂ :=
        HasDerivAt.fun_sum fun k _ => ((hasDerivAt_fourierBasis2D_snd k _ _).comp x₂ h2).const_mul (c k)
      exact hd.congr_deriv (by dsimp only [u₂]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (NeuIdx L K))
    (fun α => (Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)))⁻¹ * v α)
    (fun α => Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)) * ∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x)
  rw [show ∑ α : NeuIdx L K, ((Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)))⁻¹ * v α) *
      (Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)) * ∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) =
      v ⬝ᵥ (perCovMat m L N K *ᵥ v) by rw [hQ_inner]; exact Finset.sum_congr rfl fun α _ => by field_simp [(Real.sqrt_pos.mpr (neuEig_pos hm _)).ne'],
    show ∑ α : NeuIdx L K, ((Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)))⁻¹ * v α) ^ 2 = v ⬝ᵥ (neuCovMat m L K *ᵥ v) by
      rw [hQ_neu]; exact Finset.sum_congr rfl fun α _ => by rw [mul_pow, inv_pow, Real.sq_sqrt (neuEig_pos hm _).le],
    show ∑ α : NeuIdx L K, (Real.sqrt (neuEig m (α.2.1.1, α.2.2.1)) * ∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) ^ 2 =
      ∑ α : NeuIdx L K, neuEig m (α.2.1.1, α.2.2.1) * (∫ x in unitSquare, u (cellPt L α.1 x) * cos2D (α.2.1.1, α.2.2.1) x) ^ 2 from
      Finset.sum_congr rfl fun α _ => by rw [mul_pow, Real.sq_sqrt (neuEig_pos hm _).le]] at hCS
  have hprod := hCS.trans (mul_le_mul_of_nonneg_left hBessel_all (by rw [hQ_neu]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (neuEig_pos hm _).le) (sq_nonneg _)))
  rcases hQ_per_nn.eq_or_lt with h0 | hpos
  · rw [← h0, hQ_neu]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (neuEig_pos hm _).le) (sq_nonneg _)
  · nlinarith

end

end EverythingIsALie.Bridge.Phi42D
