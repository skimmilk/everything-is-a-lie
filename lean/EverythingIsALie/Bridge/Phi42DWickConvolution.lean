/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DWickOrthogonality

/-!
# Smeared 2D Wick Powers, Fubini `L²` Inner Products, Bessel's Inequality, and Fourier Convolution

Defines spatially smeared Wick powers `wickSmeared` and spatially integrated Wick actions
`wickAction` on `unitSquare = [0, 1]²`, proves `L^p(gffMeasure m hm)` integrability and exact
Fubini `L²` cross-cutoff inner products, proves Bessel's inequality for complex Fourier
coefficients `fHat` on `[0, 1]²`, and establishes the exact positive Fourier-convolution identity:

1. **Smeared Wick powers and Fubini `L²` identity:** defines `wickSmeared` and `wickAction`,
   proves `MemLp (wickSmeared m N n f) p (gffMeasure m hm)` for all `p < ∞`, and proves
   `E[(wickSmeared m N₂ n f - wickSmeared m N₁ n f)²] = n! (I(N₂) - I(N₁))` for `N₁ ≤ N₂`.
2. **Bessel inequality and Fourier convolution:** proves `∑_{K ∈ T} ‖fHat f K‖² ≤ ∫_{[0,1]²} f²`,
   `∬ C_N(x, y)^n f(x) f(y) dx dy = ∑_{g ∈ (box2D N)^n} (∏_i (gffEig m (g i))⁻¹) ‖f̂(∑_i g i)‖²`,
   and the pure zero-momentum convolution sum for `f ≡ 1`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Smeared Wick Powers, `L^p` Domination, and Exact Fubini `L²` Identity -/

/-- Spatially smeared UV-cutoff Wick power `∫_{[0,1]²} :φ_N^n(x): f(x) dx`. -/
def wickSmeared (m : ℝ) (N n : ℕ) (f : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickPoly n (gffVar m N) (gffCutoff N ω x) * f x

/-- Spatially integrated UV-cutoff Wick action `∫_{[0,1]²} :φ_N^n(x): dx`. -/
def wickAction (m : ℝ) (N n : ℕ) (ω : GFFSample) : ℝ :=
  wickSmeared m N n (fun _ => 1) ω

private def domFun (N n : ℕ) (ω : GFFSample) : ℝ :=
  (1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|) ^ n

private lemma domFun_nonneg (N n : ℕ) (ω : GFFSample) : 0 ≤ domFun N n ω := by
  unfold domFun
  exact pow_nonneg (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg 2)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))) n

private lemma memLp_domFun (m : ℝ) (hm : 0 < m) (N n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (domFun N n) p (gffMeasure m hm) := by
  refine memLp_pow_of_memLp_all (fun q hq => ?_) n p hp
  have hsum : MemLp (fun ω : GFFSample => ∑ k ∈ box2D N, |ω k|) q (gffMeasure m hm) :=
    (memLp_finsetSum' (box2D N) fun k _ => (memLp_gff_eval m hm k q hq).norm).ae_eq
      (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])
  exact (memLp_const (1 : ℝ)).add (hsum.const_mul (Real.sqrt 2))

private lemma abs_wickPoly_gffCutoff_le (m : ℝ) (N n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω x, |wickPoly n (gffVar m N) (gffCutoff N ω x)| ≤ C * domFun N n ω := by
  obtain ⟨C, hC, hb⟩ := wickPoly_bound n (gffVar m N)
  refine ⟨C, hC, fun ω x => (hb (gffCutoff N ω x)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC
  have hcut : |gffCutoff N ω x| ≤ Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| := by
    unfold gffCutoff
    calc
      |∑ k ∈ box2D N, ω k * fourierBasis2D k x|
        ≤ ∑ k ∈ box2D N, |ω k * fourierBasis2D k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, |ω k| * Real.sqrt 2 := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k x) (abs_nonneg _)
      _ = Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| := by rw [← Finset.sum_mul, mul_comm]
  linarith

private lemma measurable_wickIntegrand (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (fun p : GFFSample × (ℝ × ℝ) => wickPoly n (gffVar m N) (gffCutoff N p.1 p.2) * f p.2) := by
  have hcut : Measurable (fun p : GFFSample × (ℝ × ℝ) => gffCutoff N p.1 p.2) :=
    Finset.measurable_sum (box2D N) fun k _ =>
      ((measurable_pi_apply k).comp measurable_fst).mul
        ((continuous_fourierBasis2D k).measurable.comp measurable_snd)
  exact ((continuous_wickPoly n _).measurable.comp hcut).mul (hf_meas.comp measurable_snd)

theorem memLp_wickSmeared (m : ℝ) (hm : 0 < m) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (wickSmeared m N n f) p (gffMeasure m hm) := by
  obtain ⟨C, hC, hbd⟩ := abs_wickPoly_gffCutoff_le m N n
  have hmeas : StronglyMeasurable (wickSmeared m N n f) :=
    (measurable_wickIntegrand m N n hf_meas).stronglyMeasurable.integral_prod_right'
  refine ((memLp_domFun m hm N n p hp).const_mul (C * M)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hCdom : 0 ≤ C * domFun N n ω := mul_nonneg hC (domFun_nonneg N n ω)
  have hle : ‖wickSmeared m N n f ω‖ ≤ ∫ x in unitSquare, (C * M * domFun N n ω) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ (integrable_const _) ?_)
    · refine (integrable_const (C * M * domFun N n ω)).mono'
        ((measurable_wickIntegrand m N n hf_meas).comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul]
      calc |wickPoly n (gffVar m N) (gffCutoff N ω x)| * |f x|
          ≤ (C * domFun N n ω) * M := mul_le_mul (hbd ω x) (hf_bd x hx) (abs_nonneg _) hCdom
        _ = C * M * domFun N n ω := by ring
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      calc |wickPoly n (gffVar m N) (gffCutoff N ω x)| * |f x|
          ≤ (C * domFun N n ω) * M := mul_le_mul (hbd ω x) (hf_bd x hx) (abs_nonneg _) hCdom
        _ = C * M * domFun N n ω := by ring
  simpa [setIntegral_const, Measure.real_def, volume_unitSquare] using hle

/-- **Exact cross-cutoff `L²` inner product of smeared Wick powers via Fubini:**
for all `N₁ ≤ N₂`, `n, k : ℕ`, and bounded measurable `f, g` on `unitSquare`,
`E[wickSmeared m N₁ n f * wickSmeared m N₂ k g] = δ_{nk} n! ∬ C_{N₁}(x, y)^n f(x) g(y) dx dy`. -/
theorem integral_wickSmeared_mul (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (n k : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M₁) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M₂) :
    ∫ ω, wickSmeared m N₁ n f ω * wickSmeared m N₂ k g ω ∂gffMeasure m hm =
      if n = k then
        (n.factorial : ℝ) * ∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N₁ x y) ^ n * (f x * g y)
      else 0 := by
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  let H : GFFSample → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω z =>
    (wickPoly n (gffVar m N₁) (gffCutoff N₁ ω z.1) * f z.1) *
      (wickPoly k (gffVar m N₂) (gffCutoff N₂ ω z.2) * g z.2)
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_wickPoly_gffCutoff_le m N₁ n
  obtain ⟨C₂, hC₂, hbd₂⟩ := abs_wickPoly_gffCutoff_le m N₂ k
  have hD_int : Integrable (fun ω => (C₁ * M₁ * C₂ * M₂) * (domFun N₁ n ω * domFun N₂ k ω))
      (gffMeasure m hm) :=
    ((memLp_domFun m hm N₁ n 2 (by simp)).integrable_mul (memLp_domFun m hm N₂ k 2 (by simp))).const_mul _
  have hH_meas : Measurable (Function.uncurry H) := by
    have hp1 : Measurable (fun p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) => (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hp2 : Measurable (fun p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact ((measurable_wickIntegrand m N₁ n hf_meas).comp hp1).mul
      ((measurable_wickIntegrand m N₂ k hg_meas).comp hp2)
  have hae_z : ∀ᵐ z ∂(ν.prod ν), z.1 ∈ unitSquare ∧ z.2 ∈ unitSquare :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_unitSquare.prod measurableSet_unitSquare)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
          filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy; exact ⟨hx, hy⟩)
  have hH_bd : ∀ ω x y, x ∈ unitSquare → y ∈ unitSquare →
      |H ω (x, y)| ≤ C₁ * M₁ * C₂ * M₂ * (domFun N₁ n ω * domFun N₂ k ω) := fun ω x y hx hy => by
    have h1 : |wickPoly n (gffVar m N₁) (gffCutoff N₁ ω x)| * |f x| ≤ C₁ * M₁ * domFun N₁ n ω :=
      (mul_le_mul (hbd₁ ω x) (hf_bd x hx) (abs_nonneg _) (mul_nonneg hC₁ (domFun_nonneg N₁ n ω))).trans_eq (by ring)
    have h2 : |wickPoly k (gffVar m N₂) (gffCutoff N₂ ω y)| * |g y| ≤ C₂ * M₂ * domFun N₂ k ω :=
      (mul_le_mul (hbd₂ ω y) (hg_bd y hy) (abs_nonneg _) (mul_nonneg hC₂ (domFun_nonneg N₂ k ω))).trans_eq (by ring)
    simp only [H, abs_mul]
    exact (mul_le_mul h1 h2 (by positivity)
      (mul_nonneg (mul_nonneg hC₁ hM₁) (domFun_nonneg N₁ n ω))).trans_eq (by ring)
  have hH_int : Integrable (Function.uncurry H) ((gffMeasure m hm).prod (ν.prod ν)) := by
    have hdom : Integrable (fun p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        C₁ * M₁ * C₂ * M₂ * (domFun N₁ n p.1 * domFun N₂ k p.1)) ((gffMeasure m hm).prod (ν.prod ν)) :=
      (integrable_prod_iff (hD_int.aestronglyMeasurable.comp_fst)).mpr
        ⟨Eventually.of_forall fun _ => by dsimp only; exact integrable_const _, by
          have hprob : (ν.prod ν).real Set.univ = 1 := by simp [Measure.real_def]
          simpa [integral_const, hprob] using hD_int.norm⟩
    refine hdom.mono' hH_meas.aestronglyMeasurable ?_
    have hae_p : ∀ᵐ p ∂((gffMeasure m hm).prod (ν.prod ν)), p.2.1 ∈ unitSquare ∧ p.2.2 ∈ unitSquare :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_unitSquare.prod measurableSet_unitSquare).preimage
        measurable_snd)).mpr (Eventually.of_forall fun _ => hae_z)
    filter_upwards [hae_p] with ⟨ω, ⟨x, y⟩⟩ ⟨hx, hy⟩
    simpa [Function.uncurry, Real.norm_eq_abs] using hH_bd ω x y hx hy
  have hprod_eq : ∀ ω, wickSmeared m N₁ n f ω * wickSmeared m N₂ k g ω = ∫ z, H ω z ∂(ν.prod ν) := fun ω => by
    unfold wickSmeared
    have h1 : (∫ x, wickPoly n (gffVar m N₁) (gffCutoff N₁ ω x) * f x ∂ν) *
        (∫ y, wickPoly k (gffVar m N₂) (gffCutoff N₂ ω y) * g y ∂ν) = ∫ x, ∫ y, H ω (x, y) ∂ν ∂ν := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun _ => (integral_const_mul _ _).symm)
    rw [h1, ← integral_prod (H ω) ?_]
    refine (integrable_const (C₁ * M₁ * C₂ * M₂ * (domFun N₁ n ω * domFun N₂ k ω))).mono'
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hae_z] with ⟨x, y⟩ ⟨hx, hy⟩
    simpa [Real.norm_eq_abs] using hH_bd ω x y hx hy
  simp_rw [hprod_eq]
  rw [integral_integral_swap hH_int]
  have hinner : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
      ∫ ω, H ω z ∂gffMeasure m hm =
        if n = k then (n.factorial : ℝ) * ((gffCov m N₁ z.1 z.2) ^ n * (f z.1 * g z.2)) else 0 := fun z => by
    have hfac : (fun ω => H ω z) = fun ω => (f z.1 * g z.2) *
        (wickPoly n (gffVar m N₁) (gffCutoff N₁ ω z.1) * wickPoly k (gffVar m N₂) (gffCutoff N₂ ω z.2)) :=
      funext fun _ => by simp only [H]; ring
    rw [hfac, integral_const_mul, integral_wickPoly_gffCutoff_mul m hm hN n k z.1 z.2]
    split_ifs <;> ring
  simp_rw [hinner]
  by_cases hnk : n = k
  · subst hnk; simp only [↓reduceIte, integral_const_mul]; congr 1
    have hint_cov : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (gffCov m N₁ z.1 z.2) ^ n * (f z.1 * g z.2)) (ν.prod ν) := by
      have hmeas_c : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (gffCov m N₁ z.1 z.2) ^ n * (f z.1 * g z.2)) :=
        (((Finset.measurable_sum _ fun j _ => measurable_const.mul (by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.cos (2 * Real.pi * ((j.1 : ℝ) * (z.1.1 - z.2.1) + (j.2 : ℝ) * (z.1.2 - z.2.2)))).measurable).pow_const n).mul
          ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)))
      have hcb : ∀ x y, |gffCov m N₁ x y| ≤ gffVar m N₁ := fun x y => by
        unfold gffCov gffVar
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (gffEig_pos hm j).le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (gffEig_pos hm j).le) (Real.abs_cos_le_one _))
      refine (integrable_const ((gffVar m N₁) ^ n * (M₁ * M₂))).mono' hmeas_c.aestronglyMeasurable ?_
      filter_upwards [hae_z] with ⟨x, y⟩ ⟨hx, hy⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcb x y) n)
        (mul_le_mul (hf_bd x hx) (hg_bd y hy) (abs_nonneg _) hM₁) (by positivity)
        (pow_nonneg (gffVar_pos hm N₁).le n)
    exact integral_prod _ hint_cov
  · simp [hnk]

/-- **Exact `L²` Wick-difference identity for `N₁ ≤ N₂`:**
`E[(wickSmeared m N₂ n f - wickSmeared m N₁ n f)²] = n! (I(N₂) - I(N₁))`. -/
theorem integral_wickSmeared_sub_sq (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ ω, (wickSmeared m N₂ n f ω - wickSmeared m N₁ n f ω) ^ 2 ∂gffMeasure m hm =
      (n.factorial : ℝ) *
        ((∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N₂ x y) ^ n * (f x * f y)) -
         (∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N₁ x y) ^ n * (f x * f y))) := by
  have h1 := memLp_wickSmeared m hm N₁ n hf_meas hM hf_bd 2 (by simp)
  have h2 := memLp_wickSmeared m hm N₂ n hf_meas hM hf_bd 2 (by simp)
  have hi22 : Integrable (fun ω => wickSmeared m N₂ n f ω * wickSmeared m N₂ n f ω) (gffMeasure m hm) :=
    (h2.integrable_mul h2).congr (Eventually.of_forall fun _ => rfl)
  have hi12 : Integrable (fun ω => 2 * (wickSmeared m N₁ n f ω * wickSmeared m N₂ n f ω)) (gffMeasure m hm) :=
    ((h1.integrable_mul h2).const_mul 2).congr (Eventually.of_forall fun _ => rfl)
  have hi11 : Integrable (fun ω => wickSmeared m N₁ n f ω * wickSmeared m N₁ n f ω) (gffMeasure m hm) :=
    (h1.integrable_mul h1).congr (Eventually.of_forall fun _ => rfl)
  have hi_sub : Integrable (fun ω => wickSmeared m N₂ n f ω * wickSmeared m N₂ n f ω -
      2 * (wickSmeared m N₁ n f ω * wickSmeared m N₂ n f ω)) (gffMeasure m hm) :=
    (hi22.sub hi12).congr (Eventually.of_forall fun _ => rfl)
  have hexp : (fun ω => (wickSmeared m N₂ n f ω - wickSmeared m N₁ n f ω) ^ 2) =
      fun ω => (wickSmeared m N₂ n f ω * wickSmeared m N₂ n f ω -
        2 * (wickSmeared m N₁ n f ω * wickSmeared m N₂ n f ω)) +
        (wickSmeared m N₁ n f ω * wickSmeared m N₁ n f ω) := funext fun _ => by ring
  rw [hexp, integral_add hi_sub hi11, integral_sub hi22 hi12, integral_const_mul,
    integral_wickSmeared_mul m hm le_rfl n n hf_meas hf_meas hM hM hf_bd hf_bd,
    integral_wickSmeared_mul m hm hN n n hf_meas hf_meas hM hM hf_bd hf_bd,
    integral_wickSmeared_mul m hm le_rfl n n hf_meas hf_meas hM hM hf_bd hf_bd]
  simp only [↓reduceIte]; ring

/-! ### 2. Complex Fourier Coefficients, Bessel Inequality, and Exact Convolution Formula -/

/-- Complex Fourier coefficient `f̂(K) = ∫_{[0,1]²} f(x) exp(2π i K·x) dx` on `unitSquare`. -/
def fHat (f : ℝ × ℝ → ℝ) (K : ℤ × ℤ) : ℂ :=
  ∫ x in unitSquare, (f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2))

private lemma integrableOn_f_mul_cexp {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) (K : ℤ × ℤ) :
    IntegrableOn (fun x : ℝ × ℝ => (f x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2))) unitSquare volume := by
  refine (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop : Continuous fun x : ℝ × ℝ => _).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2) =
      ((2 * Real.pi * ((K.1 : ℝ) * x.1 + (K.2 : ℝ) * x.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hf_bd x hx

/-- **Bessel's inequality on `unitSquare = [0, 1]²`** for any bounded measurable `f` and finite
frequency set `T : Finset (ℤ × ℤ)`. -/
theorem bessel_unitSquare {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) (T : Finset (ℤ × ℤ)) :
    ∑ K ∈ T, ‖fHat f K‖ ^ 2 ≤ ∫ x in unitSquare, (f x) ^ 2 := by
  let e : (ℤ × ℤ) → (ℝ × ℝ) → ℂ := fun K x =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2)))
  let h : (ℝ × ℝ) → ℂ := fun x => (f x : ℂ) - ∑ K ∈ T, fHat f K * e K x
  have hconj_e : ∀ K x, conj (e K x) =
      Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2)) := fun K x => by
    simp only [e, ← Complex.exp_conj, map_neg, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, map_intCast]; congr 1; ring
  have h0 : 0 ≤ ∫ x in unitSquare, ‖h x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnorm_eq : ∀ x : ℝ × ℝ, ‖h x‖ ^ 2 =
      (f x) ^ 2 - 2 * ∑ K ∈ T, (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re +
        ∑ K ∈ T, ∑ L ∈ T, (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re := fun x => by
    have hnsq : ‖h x‖ ^ 2 = (h x * conj (h x)).re := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnsq]; dsimp only [h]
    rw [map_sub, map_sum, sub_mul, mul_sub, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul_sum]
    simp only [map_mul, Complex.conj_ofReal, Complex.sub_re, Complex.re_sum, ← sq,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcross : ∑ K ∈ T, ((f x : ℂ) * (conj (fHat f K) * conj (e K x))).re =
        ∑ K ∈ T, (fHat f K * e K x * (f x : ℂ)).re := Finset.sum_congr rfl fun K _ => by
      rw [← Complex.conj_re (fHat f K * e K x * (f x : ℂ)), map_mul, map_mul, Complex.conj_ofReal]
      congr 1; ring
    have hcross2 : ∑ K ∈ T, ((f x : ℂ) * (conj (fHat f K) * conj (e K x))).re =
        ∑ K ∈ T, (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re :=
      Finset.sum_congr rfl fun K _ => by congr 1; ring
    have hdbl : ∑ K ∈ T, ∑ L ∈ T, (fHat f K * e K x * (conj (fHat f L) * conj (e L x))).re =
        ∑ K ∈ T, ∑ L ∈ T, (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re :=
      Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => by congr 1; ring
    rw [← hcross, hcross2, hdbl]; ring
  have hint_f2 : IntegrableOn (fun x : ℝ × ℝ => (f x) ^ 2) unitSquare volume := by
    refine (integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x hx) 2
  have hint_c : ∀ K ∈ T, IntegrableOn (fun x => (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re)
      unitSquare volume := fun K _ =>
    (Complex.reCLM.integrable_comp ((integrableOn_f_mul_cexp hf_meas hM hf_bd K).const_mul (conj (fHat f K)))).congr
      (Eventually.of_forall fun x => by dsimp only [Complex.reCLM_apply]; rw [hconj_e])
  have hint_d : ∀ K ∈ T, ∀ L ∈ T,
      IntegrableOn (fun x => (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re)
        unitSquare volume := fun _ _ _ _ =>
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_s1 : IntegrableOn (fun x => (f x) ^ 2 - 2 * ∑ K ∈ T,
      (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re) unitSquare volume :=
    (hint_f2.sub ((integrable_finsetSum T hint_c).const_mul 2)).congr (Eventually.of_forall fun _ => rfl)
  have hint_s2 : IntegrableOn (fun x => ∑ K ∈ T, ∑ L ∈ T,
      (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re) unitSquare volume :=
    integrable_finsetSum T fun K hK => integrable_finsetSum T fun L hL => hint_d K hK L hL
  simp_rw [hnorm_eq] at h0
  rw [integral_add hint_s1 hint_s2,
    integral_sub hint_f2 ((integrable_finsetSum T hint_c).const_mul 2), integral_const_mul,
    integral_finsetSum T hint_c,
    integral_finsetSum T fun K hK => integrable_finsetSum T fun L hL => hint_d K hK L hL] at h0
  have hI1 : ∑ K ∈ T, ∫ x in unitSquare, (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re =
      ∑ K ∈ T, ‖fHat f K‖ ^ 2 := Finset.sum_congr rfl fun K _ => by
    have hi : IntegrableOn (fun x => conj (fHat f K) * ((f x : ℂ) * conj (e K x))) unitSquare volume :=
      ((integrableOn_f_mul_cexp hf_meas hM hf_bd K).const_mul (conj (fHat f K))).congr
        (Eventually.of_forall fun x => by dsimp only; rw [hconj_e])
    rw [show (∫ x in unitSquare, (conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re) =
        (∫ x in unitSquare, conj (fHat f K) * ((f x : ℂ) * conj (e K x))).re from integral_re hi,
      integral_const_mul]
    have hfK : ∫ x in unitSquare, (f x : ℂ) * conj (e K x) = fHat f K :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hconj_e])
    rw [hfK, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hI2 : ∑ K ∈ T, ∫ x in unitSquare, ∑ L ∈ T, (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re =
      ∑ K ∈ T, ‖fHat f K‖ ^ 2 := Finset.sum_congr rfl fun K hK => by
    rw [integral_finsetSum T fun L hL => hint_d K hK L hL]
    have hterm : ∀ L ∈ T, ∫ x in unitSquare, (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re =
        if L = K then ‖fHat f K‖ ^ 2 else 0 := fun L _ => by
      have hi : IntegrableOn (fun x => fHat f K * conj (fHat f L) * (e K x * conj (e L x))) unitSquare volume :=
        (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [show (∫ x in unitSquare, (fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re) =
          (∫ x in unitSquare, fHat f K * conj (fHat f L) * (e K x * conj (e L x))).re from integral_re hi,
        integral_const_mul]
      have hce : (fun x : ℝ × ℝ => e K x * conj (e L x)) =
          fun x => Complex.exp (2 * Real.pi * Complex.I * (((L - K).1 : ℂ) * x.1 + ((L - K).2 : ℂ) * x.2)) := by
        ext x; rw [hconj_e, ← Complex.exp_add]; congr 1
        simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
      rw [hce, integral_unitSquare_cexp]
      have h0' : ((0 : ℤ × ℤ)) = (0, 0) := rfl
      by_cases hLK : L = K
      · subst hLK; simp only [sub_self, ← h0', ↓reduceIte, mul_one, mul_comm (fHat f L),
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · have hne : L - K ≠ (0, 0) := by rw [← h0', sub_ne_zero]; exact hLK
        simp [hLK, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hK]
  rw [hI1, hI2] at h0; linarith

/-- Complex exponential representation of `gffCov m N x y` over the symmetric box `box2D N`. -/
theorem gffCov_ofReal_eq_cexp (m : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    (gffCov m N x y : ℂ) = ∑ k ∈ box2D N, ((gffEig m k)⁻¹ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x.1 - y.1) + (k.2 : ℂ) * (x.2 - y.2))) := by
  have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ k ∈ box2D N, F (-k) = ∑ k ∈ box2D N, F k := fun F =>
    Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk)
      (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) (fun _ _ => rfl)
  have h2 : (2 : ℂ) * (gffCov m N x y : ℂ) =
      (2 : ℂ) * ∑ k ∈ box2D N, ((gffEig m k)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x.1 - y.1) + (k.2 : ℂ) * (x.2 - y.2))) := by
    rw [two_mul, two_mul]
    conv_rhs => rhs; rw [← hneg]
    rw [← Finset.sum_add_distrib]
    unfold gffCov; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gffEig_neg]
    set θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))
    have h1 : 2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x.1 - y.1) + (k.2 : ℂ) * (x.2 - y.2)) =
        (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
    have h2' : 2 * Real.pi * Complex.I * (((-k).1 : ℂ) * (x.1 - y.1) + ((-k).2 : ℂ) * (x.2 - y.2)) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
      simp only [θ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; push_cast; ring
    rw [h1, h2', Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    simp only [θ]; push_cast; ring
  exact mul_left_cancel₀ two_ne_zero h2

/-- **Exact positive Fourier-convolution identity:**
`∬ C_N(x, y)^n f(x) f(y) dx dy = ∑_{g ∈ (box2D N)^n} (∏_i (gffEig m (g i))⁻¹) ‖f̂(∑_i g i)‖²`. -/
theorem integral_gffCov_pow_mul_eq_convSum (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N x y) ^ n * (f x * f y) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin n => box2D N),
        (∏ i : Fin n, (gffEig m (g i))⁻¹) * ‖fHat f (∑ i : Fin n, g i)‖ ^ 2 := by
  have hc_eq : ∀ x y : ℝ × ℝ, (((gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin n => box2D N),
        ((∏ i : Fin n, (gffEig m (g i))⁻¹ : ℝ) : ℂ) *
          (((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2))) *
           ((f y : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2))))) := fun x y => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, gffCov_ofReal_eq_cexp,
      Finset.sum_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
    have hsum_arg :
        ∑ i : Fin n, 2 * Real.pi * Complex.I * ((g i).1 * (x.1 - y.1) + (g i).2 * (x.2 - y.2) : ℂ) =
        2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2) +
          -(2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Prod.fst_sum, Prod.snd_sum]; push_cast; ring
    rw [hsum_arg, Complex.exp_add]; push_cast; ring
  have hconj_y : ∀ K : ℤ × ℤ,
      ∫ y in unitSquare, (f y : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((K.1 : ℂ) * y.1 + (K.2 : ℂ) * y.2))) =
        conj (fHat f K) := fun K => by
    rw [fHat, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    congr 2; ring
  have hIy : ∀ x : ℝ × ℝ,
      ∫ y in unitSquare, (((gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin n => box2D N),
          ((∏ i : Fin n, (gffEig m (g i))⁻¹ : ℝ) : ℂ) *
            (((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2))) *
              conj (fHat f (∑ i, g i))) := fun x => by
    simp_rw [hc_eq]
    have hi : ∀ g ∈ Fintype.piFinset (fun _ : Fin n => box2D N), IntegrableOn (fun y : ℝ × ℝ =>
        ((∏ i : Fin n, (gffEig m (g i))⁻¹ : ℝ) : ℂ) *
          (((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2))) *
           ((f y : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2)))))) unitSquare volume := fun g _ => by
      refine (((integrableOn_f_mul_cexp hf_meas hM hf_bd (-(∑ i, g i))).const_mul
        ((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2)))).const_mul
        ((∏ i : Fin n, (gffEig m (g i))⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun y => ?_)
      dsimp only
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (((-(∑ i, g i)).1 : ℂ) * y.1 + ((-(∑ i, g i)).2 : ℂ) * y.2)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2))) := by
        congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
      rw [hexp]
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun g _ => by rw [integral_const_mul, integral_const_mul, hconj_y]
  have hC : ((∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) =
      ((∑ g ∈ Fintype.piFinset (fun _ : Fin n => box2D N),
        (∏ i : Fin n, (gffEig m (g i))⁻¹) * ‖fHat f (∑ i, g i)‖ ^ 2 : ℝ) : ℂ) := by
    have hofR1 : ∀ x : ℝ × ℝ,
        ((∫ y in unitSquare, (gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) =
          ∫ y in unitSquare, (((gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) := fun _ =>
      (integral_ofReal (𝕜 := ℂ)).symm
    have hofR2 : ((∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) =
        ∫ x in unitSquare, ((∫ y in unitSquare, (gffCov m N x y) ^ n * (f x * f y) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR2, Complex.ofReal_sum]; simp_rw [hofR1, hIy]
    rw [integral_finsetSum _ fun g _ =>
      (((integrableOn_f_mul_cexp hf_meas hM hf_bd (∑ i, g i)).mul_const _).const_mul _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_const_mul, integral_mul_const, ← fHat, mul_comm (fHat f _), Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_mul]
  exact Complex.ofReal_injective hC

/-- Exact pure positive zero-momentum Fourier-convolution sum for `f ≡ 1`:
`∬ C_N(x, y)^n dx dy = ∑_{g ∈ (box2D N)^n, ∑ g_i = 0} ∏_i (gffEig m (g i))⁻¹`. -/
theorem integral_gffCov_pow_eq_convSum (m : ℝ) (N n : ℕ) :
    ∫ x in unitSquare, ∫ y in unitSquare, (gffCov m N x y) ^ n =
      ∑ g ∈ (Fintype.piFinset (fun _ : Fin n => box2D N)).filter (fun g => ∑ i : Fin n, g i = (0, 0)),
        ∏ i : Fin n, (gffEig m (g i))⁻¹ := by
  have h := integral_gffCov_pow_mul_eq_convSum m N n (f := fun _ => 1) measurable_const zero_le_one
    (fun _ _ => by simp)
  have hf1 : ∀ K : ℤ × ℤ, ‖fHat (fun _ => 1) K‖ ^ 2 = if K = (0, 0) then 1 else 0 := fun K => by
    unfold fHat; simp only [Complex.ofReal_one, one_mul, integral_unitSquare_cexp]
    split_ifs <;> simp
  simp only [mul_one, hf1, mul_ite, mul_zero] at h
  rwa [← Finset.sum_filter] at h

end

end EverythingIsALie.Bridge.Phi42D
