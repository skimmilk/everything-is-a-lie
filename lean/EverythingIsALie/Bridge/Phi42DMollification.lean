/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DOSPositivity

/-!
# Positive-Time Local Mollification & Fourth-Order Wick Inner Products on `T²`

Constructs the positive-time local mollification `mollTest N δ x` (averaging in Euclidean time
over `[x₁ - δ/2, x₁ + δ/2] ⊆ [0, 1/2]` with spatial Dirichlet kernel of cutoff `N`) and proves:

1. **Exact Fourier action (`integral_mollTest_mul_fourierBasis2D`, `wickSmeared_mollTest_eq_linMode`):**
   `mollTest N δ x` acts diagonally on `fourierBasis2D k` with eigenvalue `mollCoeff N δ k`.
2. **Continuum `L²` Wick limit (`wickMollCutoffLp`, `tendsto_wickMollCutoffLp`):** proves the
   UV-cutoff fourth Wick powers `:φ_{N,δ,K}^4(x):` are Cauchy in `L²(gffMeasure m hm)` and
   converge in `L²` to `wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ x))`.
3. **Exact inner products & strip tail bound (`inner_wickMoll_eq`, `inner_wickMoll_wickSmeared_eq`,
   `integral_rectCov_pow4_sub_le`):** computes `⟪:φ_{N,δ}^4(x):, :φ_{N,δ}^4(y):⟫ = 24 C_{N,δ}(x,y)⁴`
   and bounds the rectangular-vs-box covariance excess by `O((N + 1)⁻¹)`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Sinc Time-Mollifier, Spatial Dirichlet Kernel, and `mollTest` -/

def sincWeight (δ : ℝ) (k₁ : ℤ) : ℝ :=
  if k₁ = 0 then 1 else Real.sin (Real.pi * (k₁ : ℝ) * δ) / (Real.pi * (k₁ : ℝ) * δ)
theorem sincWeight_neg (δ : ℝ) (k₁ : ℤ) : sincWeight δ (-k₁) = sincWeight δ k₁ := by
  unfold sincWeight; by_cases h : k₁ = 0
  · simp [h]
  · simp only [h, neg_ne_zero.mpr h, ↓reduceIte, Int.cast_neg]
    rw [show Real.pi * -(k₁ : ℝ) * δ = -(Real.pi * (k₁ : ℝ) * δ) by ring, Real.sin_neg, neg_div_neg_eq]
theorem abs_sincWeight_le_one (δ : ℝ) (k₁ : ℤ) : |sincWeight δ k₁| ≤ 1 := by
  unfold sincWeight; split_ifs with h
  · simp
  · by_cases h0 : Real.pi * (k₁ : ℝ) * δ = 0
    · simp [h0]
    · rw [abs_div, div_le_one (abs_pos.mpr h0)]; exact Real.abs_sin_le_abs (x := _)
theorem tendsto_sincWeight (k₁ : ℤ) : Tendsto (fun r : ℕ => sincWeight (((r : ℝ) + 5)⁻¹) k₁) atTop (nhds 1) := by
  unfold sincWeight; by_cases h : k₁ = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have harg : Tendsto (fun r : ℕ => Real.pi * (k₁ : ℝ) * ((r : ℝ) + 5)⁻¹) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (Real.pi * (k₁ : ℝ)),
        Eventually.of_forall fun r => mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr h)) (inv_ne_zero (by positivity))⟩
    have hcomp := (Real.hasDerivAt_sin 0).tendsto_slope_zero.comp harg; rw [Real.cos_zero] at hcomp
    exact hcomp.congr fun r => by simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
def mollCoeff (N : ℕ) (δ : ℝ) (k : ℤ × ℤ) : ℝ := if k.2 ∈ Finset.Icc (-(N : ℤ)) N then sincWeight δ k.1 else 0
theorem mollCoeff_neg (N : ℕ) (δ : ℝ) (k : ℤ × ℤ) : mollCoeff N δ (-k) = mollCoeff N δ k := by
  unfold mollCoeff
  have hiff : (-k).2 ∈ Finset.Icc (-(N : ℤ)) N ↔ k.2 ∈ Finset.Icc (-(N : ℤ)) N := by simp only [Prod.snd_neg, Finset.mem_Icc]; omega
  by_cases h : k.2 ∈ Finset.Icc (-(N : ℤ)) N
  · rw [if_pos (hiff.mpr h), if_pos h, Prod.fst_neg, sincWeight_neg]
  · rw [if_neg (mt hiff.mp h), if_neg h]
def dirichlet1D (N : ℕ) (x₂ y₂ : ℝ) : ℝ := ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, Real.cos (2 * Real.pi * (k₂ : ℝ) * (x₂ - y₂))

/-- Positive-time mollifier test function supported in `[x₁ - δ/2, x₁ + δ/2] × [0, 1] ⊆ posHalfSquare`. -/
def mollTest (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (_hδ4 : δ < 1 / 4) (x : ℝ × ℝ)
    (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) : PosTimeTest where
  toFun := fun y => (if y.1 ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) then δ⁻¹ else 0) * dirichlet1D N x.2 y.2
  measurable := ((measurable_const.ite (measurableSet_Icc.preimage measurable_fst) measurable_const).mul
    (by unfold dirichlet1D; fun_prop : Continuous fun y : ℝ × ℝ => dirichlet1D N x.2 y.2).measurable)
  bound := δ⁻¹ * (2 * N + 1)
  bound_nonneg := by positivity
  abs_le := fun y _ => by
    rw [abs_mul]
    have h1 : |if y.1 ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) then δ⁻¹ else 0| ≤ δ⁻¹ := by
      split_ifs <;> simp [abs_of_pos hδ0, hδ0.le]
    have h2 : |dirichlet1D N x.2 y.2| ≤ (2 * N + 1 : ℝ) := by
      unfold dirichlet1D
      calc _ ≤ ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, |Real.cos (2 * Real.pi * (k₂ : ℝ) * (x.2 - y.2))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k₂ ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
        _ = (2 * N + 1 : ℝ) := by rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]; norm_cast; omega
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  support_pos := fun y _ hy => by
    have hnot : y.1 ∉ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) := fun hm => by linarith [hm.2, hx.2]
    simp [hnot]

private def cexp2Pi (k : ℤ × ℤ) (z : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2))

private lemma norm_cexp2Pi (k : ℤ × ℤ) (z : ℝ × ℝ) : ‖cexp2Pi k z‖ = 1 := by
  unfold cexp2Pi
  rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2) =
    ((2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cexp2Pi_re (k : ℤ × ℤ) (z : ℝ × ℝ) :
    (cexp2Pi k z).re = Real.cos (2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2)) := by
  unfold cexp2Pi
  rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2) =
    ((2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

private lemma cexp2Pi_im (k : ℤ × ℤ) (z : ℝ × ℝ) :
    (cexp2Pi k z).im = Real.sin (2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2)) := by
  unfold cexp2Pi
  rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2) =
    ((2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]

private lemma hasDerivAt_cexp_div (c : ℂ) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_div_cancel_right₀ _ hc] using (((by simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c :
    HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t).cexp).div_const c)

private lemma integral_unitSquare_mul_posHalfInd (F : ℝ × ℝ → ℝ) :
    ∫ y in unitSquare, F y * posHalfInd y = ∫ y in posHalfSquare, F y := by
  rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator measurableSet_posHalfSquare]
  congr 1; ext y; unfold posHalfInd; by_cases hp : y ∈ posHalfSquare
  · have hu : y ∈ unitSquare := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩; simp [hp, hu]
  · by_cases hu : y ∈ unitSquare <;> simp [hp, hu]

theorem integral_mollTest_mul_fourierBasis2D (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) (k : ℤ × ℤ) :
    ∫ y in unitSquare, (mollTest N δ hδ0 hδ4 x hx).toFun y * fourierBasis2D k y =
      mollCoeff N δ k * fourierBasis2D k x := by
  have hint_c : ∀ l : ℤ × ℤ, IntegrableOn (fun y : ℝ × ℝ => ((mollTest N δ hδ0 hδ4 x hx).toFun y : ℂ) * cexp2Pi l y) unitSquare volume := fun l =>
    (integrableOn_const (C := δ⁻¹ * (2 * N + 1)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((Complex.continuous_ofReal.measurable.comp (mollTest N δ hδ0 hδ4 x hx).measurable).mul
        (by unfold cexp2Pi; fun_prop : Continuous _).measurable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [norm_mul, norm_cexp2Pi, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact (mollTest N δ hδ0 hδ4 x hx).abs_le y hy)
  have hcexp : ∀ l : ℤ × ℤ, ∫ y in unitSquare, ((mollTest N δ hδ0 hδ4 x hx).toFun y : ℂ) * cexp2Pi l y =
      (mollCoeff N δ l : ℂ) * cexp2Pi l x := fun l => by
    rw [integral_unitSquare_eq (hint_c l)]
    simp_rw [show ∀ y₁ y₂ : ℝ, ((mollTest N δ hδ0 hδ4 x hx).toFun (y₁, y₂) : ℂ) * cexp2Pi l (y₁, y₂) =
        (((if y₁ ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) then δ⁻¹ else 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * y₁)) *
        ((dirichlet1D N x.2 y₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * y₂)) from fun y₁ y₂ => by
      simp only [mollTest, cexp2Pi, Complex.ofReal_mul]
      rw [show 2 * Real.pi * Complex.I * ((l.1 : ℂ) * y₁ + (l.2 : ℂ) * y₂) =
        2 * Real.pi * Complex.I * (l.1 : ℂ) * y₁ + 2 * Real.pi * Complex.I * (l.2 : ℂ) * y₂ by ring, Complex.exp_add]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    have hI2 : ∫ y₂ in (0 : ℝ)..1, (dirichlet1D N x.2 y₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * y₂) =
        (if l.2 ∈ Finset.Icc (-(N : ℤ)) N then (1 : ℂ) else 0) * Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * x.2) := by
      have hdir_c : ∀ y₂ : ℝ, (dirichlet1D N x.2 y₂ : ℂ) =
          ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (x.2 - y₂)) := fun y₂ => by
        have hneg : ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * ((-k₂ : ℤ) : ℂ) * (x.2 - y₂)) =
            ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (x.2 - y₂)) :=
          Finset.sum_nbij (fun k₂ => -k₂) (fun k₂ hk => by simp at hk ⊢; omega) (fun _ _ _ _ h => neg_inj.mp h)
            (fun k₂ hk => ⟨-k₂, by simp at hk ⊢; omega, neg_neg _⟩) (fun _ _ => rfl)
        refine mul_left_cancel₀ two_ne_zero ?_
        rw [two_mul, two_mul]; conv_rhs => rhs; rw [← hneg]
        rw [← Finset.sum_add_distrib]; unfold dirichlet1D; push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        set θ : ℝ := 2 * Real.pi * (k₂ : ℝ) * (x.2 - y₂)
        rw [show 2 * Real.pi * Complex.I * (k₂ : ℂ) * (x.2 - y₂) = (θ : ℂ) * Complex.I by simp [θ]; ring,
          show 2 * Real.pi * Complex.I * -(k₂ : ℂ) * (x.2 - y₂) = ((-θ : ℝ) : ℂ) * Complex.I by simp [θ]; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; simp [θ]; ring
      simp_rw [hdir_c, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun k₂ _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      have hterm : ∀ k₂ ∈ Finset.Icc (-(N : ℤ)) N,
          ∫ y₂ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (x.2 - y₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * y₂) =
          if k₂ = l.2 then Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * x.2) else 0 := fun k₂ _ => by
        simp_rw [show ∀ y₂ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (x.2 - y₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (l.2 : ℂ) * y₂) =
            Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * x.2) * Complex.exp (2 * Real.pi * Complex.I * ((l.2 - k₂ : ℤ) : ℂ) * y₂) from fun _ => by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring, intervalIntegral.integral_const_mul]
        by_cases hkl : k₂ = l.2
        · subst hkl; simp
        · rw [if_neg hkl]
          have hcz : (2 * Real.pi * Complex.I * ((l.2 - k₂ : ℤ) : ℂ)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
              (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkl)))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y₂ _ => hasDerivAt_cexp_div _ hcz y₂) ((by fun_prop : Continuous _).intervalIntegrable _ _),
            Complex.ofReal_one, mul_one, show 2 * Real.pi * Complex.I * ((l.2 - k₂ : ℤ) : ℂ) =
              ((l.2 - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs <;> simp
    have hI1 : ∫ y₁ in (0 : ℝ)..1, (((if y₁ ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) then δ⁻¹ else 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * y₁)) =
        (sincWeight δ l.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * x.1) := by
      have hsub : Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) ⊆ Set.Icc (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2, hδ4]⟩
      rw [show ∫ y₁ in (0 : ℝ)..1, (((if y₁ ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2) then δ⁻¹ else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * y₁)) =
            (δ⁻¹ : ℂ) * ∫ y₁ in (x.1 - δ / 2)..(x.1 + δ / 2), Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * y₁) by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), intervalIntegral.integral_of_le (by linarith : x.1 - δ / 2 ≤ x.1 + δ / 2),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_const_mul,
            ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
          congr 1; ext y₁; by_cases hy : y₁ ∈ Set.Icc (x.1 - δ / 2) (x.1 + δ / 2)
          · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy, if_pos hy]; push_cast; rfl
          · by_cases hy2 : y₁ ∈ Set.Icc (0 : ℝ) 1
            · rw [Set.indicator_of_mem hy2, Set.indicator_of_notMem hy, if_neg hy]; simp
            · rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hy]]
      by_cases hl : l.1 = 0
      · simp [hl, sincWeight]; field_simp [hδ0.ne']
      · have hcz : (2 * Real.pi * Complex.I * (l.1 : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hl)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y₁ _ => hasDerivAt_cexp_div _ hcz y₁) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        unfold sincWeight; rw [if_neg hl,
          show Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * ↑(x.1 + δ / 2)) =
            Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * x.1) * Complex.exp (((Real.pi * (l.1 : ℝ) * δ : ℝ) : ℂ) * Complex.I) by
              rw [← Complex.exp_add]; congr 1; push_cast; ring,
          show Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * ↑(x.1 - δ / 2)) =
            Complex.exp (2 * Real.pi * Complex.I * (l.1 : ℂ) * x.1) * Complex.exp (-(((Real.pi * (l.1 : ℝ) * δ : ℝ) : ℂ) * Complex.I)) by
              rw [← Complex.exp_add]; congr 1; push_cast; ring, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
        have hpi : (Real.pi * (l.1 : ℂ) * (δ : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Int.cast_ne_zero.mpr hl)) (Complex.ofReal_ne_zero.mpr hδ0.ne')
        push_cast; field_simp [hcz, hpi, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hδ0.ne']; rw [Complex.I_sq]; ring
    rw [hI2, hI1]; unfold mollCoeff cexp2Pi
    rw [show 2 * Real.pi * Complex.I * ((l.1 : ℂ) * x.1 + (l.2 : ℂ) * x.2) =
      2 * Real.pi * Complex.I * (l.1 : ℂ) * x.1 + 2 * Real.pi * Complex.I * (l.2 : ℂ) * x.2 by ring, Complex.exp_add]
    split_ifs <;> (simp; try ring)
  unfold fourierBasis2D; split_ifs with h1 h2
  · have hre := congrArg Complex.re (hcexp k)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_c k)] at hre
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, cexp2Pi_re] at hre
    rw [show (fun y => (mollTest N δ hδ0 hδ4 x hx).toFun y * (Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2)))) =
        fun y => Real.sqrt 2 * ((mollTest N δ hδ0 hδ4 x hx).toFun y * Real.cos (2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2))) from
        funext fun _ => by ring, integral_const_mul, hre]; ring
  · have him := congrArg Complex.im (hcexp (-k))
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_c (-k))] at him
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, cexp2Pi_im, mollCoeff_neg] at him
    rw [show (fun y => (mollTest N δ hδ0 hδ4 x hx).toFun y * (Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2)))) =
        fun y => Real.sqrt 2 * ((mollTest N δ hδ0 hδ4 x hx).toFun y * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2))) from
        funext fun _ => by ring, integral_const_mul, him]; ring
  · rcases isPosMode2D_trichotomy k with ⟨rfl, _, _⟩ | ⟨ht, _⟩ | ⟨_, ht⟩
    · have hre := congrArg Complex.re (hcexp (0, 0))
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_c (0, 0))] at hre
      simpa [Complex.reCLM_apply, cexp2Pi] using hre
    · exact absurd ht h1
    · exact absurd ht h2

theorem wickSmeared_mollTest_eq_linMode (m : ℝ) (N K : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) (ω : GFFSample) :
    wickSmeared m K 1 (mollTest N δ hδ0 hδ4 x hx).toFun ω =
      linMode (box2D K) (fun k => mollCoeff N δ k * fourierBasis2D k x) ω := by
  unfold wickSmeared linMode gffCutoff; simp_rw [wickPoly_one, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    refine (integrableOn_const (C := |ω k| * Real.sqrt 2 * (δ⁻¹ * (2 * N + 1)))
      (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((measurable_const.mul (continuous_fourierBasis2D k).measurable).mul (mollTest N δ hδ0 hδ4 x hx).measurable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k y) (abs_nonneg _))
          ((mollTest N δ hδ0 hδ4 x hx).abs_le y hy) (abs_nonneg _) (by positivity))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (fun y => ω k * fourierBasis2D k y * (mollTest N δ hδ0 hδ4 x hx).toFun y) =
        fun y => ω k * ((mollTest N δ hδ0 hδ4 x hx).toFun y * fourierBasis2D k y) from funext fun _ => by ring,
      integral_const_mul, integral_mollTest_mul_fourierBasis2D]; ring

/-! ### 2. Mollified Covariances, Continuum Fourth Wick `L²` Limit, and Strip Tail Bound -/

def mollCov (m : ℝ) (N : ℕ) (δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (sincWeight δ k₁) ^ 2 * (gffEig m (k₁, k₂))⁻¹ *
    Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
def mollVar (m : ℝ) (N : ℕ) (δ : ℝ) : ℝ := mollCov m N δ (0, 0) (0, 0)
def mollCrossCov (m : ℝ) (N : ℕ) (δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, sincWeight δ k.1 * (gffEig m k)⁻¹ * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))
def stripCov (m : ℝ) (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
    Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
def rectCov (m : ℝ) (K N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(N : ℤ)) N, (gffEig m k)⁻¹ *
    Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))

theorem sum_box2D_pair_cos (K : ℕ) (w : ℤ × ℤ → ℝ) (hw : ∀ k, w (-k) = w k) (x y : ℝ × ℝ) :
    ∑ k ∈ box2D K, w k * fourierBasis2D k x * fourierBasis2D k y =
      ∑ k ∈ box2D K, w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
  have hneg : ∀ F : ℤ × ℤ → ℝ, ∑ k ∈ box2D K, F (-k) = ∑ k ∈ box2D K, F k := fun F =>
    Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk) (fun _ _ _ _ h => neg_inj.mp h)
      (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) (fun _ _ => rfl)
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul, two_mul]; conv_lhs => rhs; rw [← hneg]
  conv_rhs => rhs; rw [← hneg]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [hw k, mul_assoc, mul_assoc, ← mul_add, ← mul_add, fourierBasis2D_pair_mul]
theorem summable_strip_k1 (m : ℝ) (hm : 0 < m) (N : ℕ) :
    Summable (fun k₁ : ℤ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹) :=
  summable_sum fun k₂ _ => (summable_inv_two_pi_sq_add (spatialMass_pos hm k₂)).congr fun k₁ => by rw [gffEig_eq_spatialMass]
theorem tendsto_sum_Icc_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k) atTop (nhds (∑' k : ℤ, f k)) := by
  have hhas := hf.hasSum; rw [HasSum] at hhas
  refine hhas.comp (tendsto_atTop_atTop.mpr fun S => ⟨S.sup (fun k => k.natAbs), fun K hK k hk => ?_⟩)
  have hle : k.natAbs ≤ K := (Finset.le_sup hk).trans hK; simp only [Finset.mem_Icc]; omega
theorem moll_term_norm_le (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x y : ℝ × ℝ) (k₁ : ℤ) :
    ‖∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (sincWeight δ k₁) ^ 2 * (gffEig m (k₁, k₂))⁻¹ *
      Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))‖ ≤
      ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by
  rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
  have hinv := inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hinv]
  have hsw : (sincWeight δ k₁) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sincWeight_le_one δ k₁) 2).trans_eq (one_pow 2)
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hinv) (Real.abs_cos_le_one _)).trans (by simpa using mul_le_mul_of_nonneg_right hsw hinv)
theorem mollCov_sum_tendsto (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x y : ℝ × ℝ) :
    Tendsto (fun K : ℕ => ∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) *
      (mollCoeff N δ k * fourierBasis2D k y) * (gffEig m k)⁻¹) atTop (nhds (mollCov m N δ x y)) := by
  have hK : ∀ K : ℕ, ∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) *
      (mollCoeff N δ k * fourierBasis2D k y) * (gffEig m k)⁻¹ =
      ∑ k₁ ∈ Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ), ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N,
        (sincWeight δ k₁) ^ 2 * (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2))) := fun K => by
    rw [show ∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) * (mollCoeff N δ k * fourierBasis2D k y) * (gffEig m k)⁻¹ =
        ∑ k ∈ box2D (K + N), ((mollCoeff N δ k) ^ 2 * (gffEig m k)⁻¹) * fourierBasis2D k x * fourierBasis2D k y from Finset.sum_congr rfl fun _ _ => by ring,
      sum_box2D_pair_cos (K + N) _ (fun k => by rw [mollCoeff_neg, gffEig_neg]), box2D, Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hsub : Finset.Icc (-(N : ℤ)) N ⊆ Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ) := fun k₂ hk => by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_subset hsub (fun k₂ _ hnot => by simp [mollCoeff, hnot])]
    exact Finset.sum_congr rfl fun k₂ hk₂ => by simp [mollCoeff, hk₂]
  exact ((tendsto_sum_Icc_of_summable (Summable.of_norm_bounded (summable_strip_k1 m hm N) (moll_term_norm_le m hm N δ x y))).comp
    (tendsto_add_atTop_nat N)).congr fun K => (hK K).symm

private lemma memLp_wickMollCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x : ℝ × ℝ) (K : ℕ) :
    MemLp (fun ω => wickPoly 4 (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹)
      (linMode (box2D (K + N)) (fun k => mollCoeff N δ k * fourierBasis2D k x) ω)) 2 (gffMeasure m hm) := by
  have hall : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (linMode (box2D (K + N)) (fun k => mollCoeff N δ k * fourierBasis2D k x)) p (gffMeasure m hm) :=
    fun p hp => memLp_linMode m hm _ _ p hp
  rw [show (fun ω => wickPoly 4 _ (linMode _ _ ω)) =
      fun ω => (linMode _ _ ω) ^ 4 - 6 * (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹) *
        (linMode _ _ ω) ^ 2 + 3 * (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹) ^ 2 from
      funext fun _ => wickPoly_four _ _]
  exact ((memLp_pow_of_memLp_all hall 4 2 (by simp)).sub ((memLp_pow_of_memLp_all hall 2 2 (by simp)).const_mul _)).add (memLp_const _)

/-- UV-cutoff fourth Wick power `:φ_{N,δ,K+N}^4(x):` as an element of `Lp ℝ 2 (gffMeasure m hm)`. -/
def wickMollCutoffLp (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x : ℝ × ℝ) (K : ℕ) :
    Lp ℝ 2 (gffMeasure m hm) :=
  (memLp_wickMollCutoff m hm N δ x K).toLp _

theorem tendsto_wickMollCutoffLp (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) :
    ∃ (hmem : MemLp (fun ω => wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)) 2 (gffMeasure m hm)),
      Tendsto (wickMollCutoffLp m hm N δ x) atTop
        (nhds (hmem.toLp (fun ω => wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)))) := by
  let a : ℤ × ℤ → ℝ := fun k => mollCoeff N δ k * fourierBasis2D k x
  let v : ℕ → ℝ := fun K => ∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹
  have hv_lim : Tendsto v atTop (nhds (mollVar m N δ)) := by
    have h := mollCov_sum_tendsto m hm N δ x x
    rw [show mollCov m N δ x x = mollVar m N δ by unfold mollVar mollCov; simp] at h
    exact h.congr fun K => Finset.sum_congr rfl fun _ _ => by simp [a, sq]
  have hnorm_sub : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ →
      ‖wickMollCutoffLp m hm N δ x K₂ - wickMollCutoffLp m hm N δ x K₁‖ ^ 2 = 24 * ((v K₂) ^ 4 - (v K₁) ^ 4) := by
    intro K₁ K₂ hle
    have hsub : box2D (K₁ + N) ⊆ box2D (K₂ + N) := box2D_mono (Nat.add_le_add_right hle N)
    let a₁ : ℤ × ℤ → ℝ := fun k => if k ∈ box2D (K₁ + N) then a k else 0
    have ha1_lin : ∀ ω, linMode (box2D (K₂ + N)) a₁ ω = linMode (box2D (K₁ + N)) a ω := fun ω => by
      unfold linMode; rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk]
    have ha1_var : ∑ k ∈ box2D (K₂ + N), (a₁ k) ^ 2 * (gffEig m k)⁻¹ = v K₁ := by
      rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk]
    have hcross : ∑ k ∈ box2D (K₂ + N), a k * a₁ k * (gffEig m k)⁻¹ = v K₁ := by
      rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk, sq]
    have hself : ∀ K, inner ℝ (wickMollCutoffLp m hm N δ x K) (wickMollCutoffLp m hm N δ x K) = 24 * (v K) ^ 4 := fun K => by
      rw [L2.inner_def]; have h := integral_wickPoly_linMode_mul m hm (box2D (K + N)) a a 4 4
      simp_rw [← sq] at h; norm_num at h; rw [← h]
      exact integral_congr_ae ((memLp_wickMollCutoff m hm N δ x K).coeFn_toLp.mono fun ω hω => by
        dsimp only; rw [wickMollCutoffLp, hω, RCLike.inner_apply, conj_trivial]; exact (sq _).symm)
    have h12 : inner ℝ (wickMollCutoffLp m hm N δ x K₁) (wickMollCutoffLp m hm N δ x K₂) = 24 * (v K₁) ^ 4 := by
      rw [L2.inner_def]; have h := integral_wickPoly_linMode_mul m hm (box2D (K₂ + N)) a a₁ 4 4
      rw [ha1_var, hcross] at h; norm_num at h; rw [← h]; refine integral_congr_ae ?_
      filter_upwards [(memLp_wickMollCutoff m hm N δ x K₁).coeFn_toLp, (memLp_wickMollCutoff m hm N δ x K₂).coeFn_toLp] with ω h1 h2
      rw [wickMollCutoffLp, wickMollCutoffLp, h1, h2, RCLike.inner_apply, conj_trivial, ha1_lin]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (wickMollCutoffLp m hm N δ x K₁) (wickMollCutoffLp m hm N δ x K₂), hself K₁, hself K₂, h12]; ring
  have hcauchy : CauchySeq (wickMollCutoffLp m hm N δ x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp (hv_lim.pow 4).cauchySeq (ε ^ 2 / 24) (by positivity)
    refine ⟨K₀, fun i hi j hj => ?_⟩; rw [dist_eq_norm]
    rcases le_total i j with hij | hji
    · have hsq := hnorm_sub hij; have hd := hK₀ j hj i hi; rw [Real.dist_eq] at hd; rw [norm_sub_rev]
      nlinarith [norm_nonneg (wickMollCutoffLp m hm N δ x j - wickMollCutoffLp m hm N δ x i), le_abs_self ((v j) ^ 4 - (v i) ^ 4)]
    · have hsq := hnorm_sub hji; have hd := hK₀ i hi j hj; rw [Real.dist_eq] at hd
      nlinarith [norm_nonneg (wickMollCutoffLp m hm N δ x i - wickMollCutoffLp m hm N δ x j), le_abs_self ((v i) ^ 4 - (v j) ^ 4)]
  obtain ⟨W, hW_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLp_to_meas : ∀ {u : ℕ → Lp ℝ 2 (gffMeasure m hm)} {L : Lp ℝ 2 (gffMeasure m hm)}, Tendsto u atTop (nhds L) →
      TendstoInMeasure (gffMeasure m hm) (fun k => (u k : GFFSample → ℝ)) atTop (L : GFFSample → ℝ) := fun {u L} hu => by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (fun _ => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have ht := ENNReal.tendsto_ofReal (by simpa [sub_self] using (hu.sub (tendsto_const_nhds (x := L))).norm)
    rw [ENNReal.ofReal_zero] at ht
    exact ht.congr fun k => by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]; exact eLpNorm_congr_ae (Lp.coeFn_sub (u k) L)
  have hA_lp := (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) (mollTest N δ hδ0 hδ4 x hx).measurable
    (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le).comp (tendsto_add_atTop_nat N)
  obtain ⟨ns, hns_mono, hA_ae⟩ := (hLp_to_meas hA_lp).exists_seq_tendsto_ae
  obtain ⟨ns', hns'_mono, hW_ae⟩ := (hLp_to_meas (hW_lim.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_id : (W : GFFSample → ℝ) =ᵐ[gffMeasure m hm]
      fun ω => wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω) := by
    have hA_coe : ∀ᵐ ω ∂gffMeasure m hm, ∀ j : ℕ,
        (wickSmearedLp m hm (ns (ns' j) + N) 1 (mollTest N δ hδ0 hδ4 x hx).measurable
          (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le : GFFSample → ℝ) ω =
          linMode (box2D (ns (ns' j) + N)) a ω :=
      ae_all_iff.mpr fun j => (memLp_wickSmeared m hm (ns (ns' j) + N) 1 (mollTest N δ hδ0 hδ4 x hx).measurable
        (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le 2 (by simp)).coeFn_toLp.mono fun ω hω => by
          rw [wickSmearedLp, hω, wickSmeared_mollTest_eq_linMode]
    have hW_coe := ae_all_iff.mpr fun j => (memLp_wickMollCutoff m hm N δ x (ns (ns' j))).coeFn_toLp
    filter_upwards [hA_ae, hW_ae, hA_coe, hW_coe, phiSmeared_ae_eq m hm (mollTest N δ hδ0 hδ4 x hx).measurable
      (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le] with ω hAω hWω hAc hWc hphi
    have hlimA : Tendsto (fun j => linMode (box2D (ns (ns' j) + N)) a ω) atTop (nhds (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)) := by
      simpa [phiSmearedPos, hphi] using (hAω.comp hns'_mono.tendsto_atTop).congr fun j => hAc j
    have hlimV := (hv_lim.comp hns_mono.tendsto_atTop).comp hns'_mono.tendsto_atTop
    have hlim2 : Tendsto (fun j => wickPoly 4 (v (ns (ns' j))) (linMode (box2D (ns (ns' j) + N)) a ω))
        atTop (nhds (wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω))) := by
      simp_rw [wickPoly_four]; exact ((hlimA.pow 4).sub ((hlimV.const_mul 6).mul (hlimA.pow 2))).add ((hlimV.pow 2).const_mul 3)
    exact tendsto_nhds_unique (hWω.congr fun j => hWc j) hlim2
  have hmem := (Lp.memLp W).ae_eq hae_id
  exact ⟨hmem, (by ext1; exact hmem.coeFn_toLp.trans hae_id.symm : hmem.toLp _ = W) ▸ hW_lim⟩

theorem inner_wickMoll_eq (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x y : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) (hy : y.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) :
    inner ℝ ((tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _)
      ((tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 y hy).choose.toLp _) = 24 * (mollCov m N δ x y) ^ 4 := by
  have hlim := Tendsto.inner (𝕜 := ℝ) (tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx).choose_spec
    (tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 y hy).choose_spec
  have hK : ∀ K : ℕ, inner ℝ (wickMollCutoffLp m hm N δ x K) (wickMollCutoffLp m hm N δ y K) =
      24 * (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) *
        (mollCoeff N δ k * fourierBasis2D k y) * (gffEig m k)⁻¹) ^ 4 := fun K => by
    rw [L2.inner_def]
    have h := integral_wickPoly_linMode_mul m hm (box2D (K + N))
      (fun k => mollCoeff N δ k * fourierBasis2D k x) (fun k => mollCoeff N δ k * fourierBasis2D k y) 4 4
    norm_num at h; rw [← h]; refine integral_congr_ae ?_
    filter_upwards [(memLp_wickMollCutoff m hm N δ x K).coeFn_toLp,
      (memLp_wickMollCutoff m hm N δ y K).coeFn_toLp] with ω h1 h2
    rw [wickMollCutoffLp, wickMollCutoffLp, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  exact tendsto_nhds_unique (hlim.congr hK) (((mollCov_sum_tendsto m hm N δ x y).pow 4).const_mul 24)

theorem inner_wickMoll_wickSmeared_eq (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) :
    inner ℝ ((tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _)
      (wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z)) =
      24 * ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4 := by
  have hlim := Tendsto.inner (𝕜 := ℝ) (tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx).choose_spec
    (tendsto_const_nhds (x := wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z)))
  let a : ℤ × ℤ → ℝ := fun k => mollCoeff N δ k * fourierBasis2D k x
  have hconst : ∀ K : ℕ, inner ℝ (wickMollCutoffLp m hm N δ x K)
      (wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z)) =
      24 * ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4 := fun K => by
    rw [L2.inner_def]
    have hrew : ∫ ω, inner ℝ (wickMollCutoffLp m hm N δ x K ω)
        (wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z) ω) ∂gffMeasure m hm =
        ∫ ω, wickPoly 4 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
          (∫ y in unitSquare, wickPoly 4 (gffVar m N) (gffCutoff N ω y) * posHalfInd y) ∂gffMeasure m hm := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_wickMollCutoff m hm N δ x K).coeFn_toLp,
        (memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z) 2 (by simp)).coeFn_toLp] with ω h1 h2
      rw [wickMollCutoffLp, wickSmearedLp, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [hrew]
    let ν : Measure (ℝ × ℝ) := volume.restrict unitSquare
    let H : GFFSample → (ℝ × ℝ) → ℝ := fun ω y =>
      wickPoly 4 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
        (wickPoly 4 (gffVar m N) (gffCutoff N ω y) * posHalfInd y)
    have hH_int : Integrable (Function.uncurry H) ((gffMeasure m hm).prod ν) := by
      obtain ⟨C₂, hC₂, hbd₂⟩ := wickPoly_bound 4 (gffVar m N)
      let D : GFFSample → ℝ := fun ω =>
        |wickPoly 4 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω)| *
          (C₂ * (1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|) ^ 4)
      have hD_int : Integrable D (gffMeasure m hm) := by
        have hall : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => 1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|) q (gffMeasure m hm) := fun q hq =>
          (memLp_const (1 : ℝ)).add (((memLp_finsetSum' (box2D N) fun k _ => (memLp_gff_eval m hm k q hq).norm).ae_eq
            (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul (Real.sqrt 2))
        exact (memLp_wickMollCutoff m hm N δ x K).norm.integrable_mul ((memLp_pow_of_memLp_all hall 4 2 (by simp)).const_mul C₂)
      have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
      have hdom : Integrable (fun p : GFFSample × (ℝ × ℝ) => D p.1) ((gffMeasure m hm).prod ν) :=
        (integrable_prod_iff hD_int.aestronglyMeasurable.comp_fst).mpr ⟨Eventually.of_forall fun ω => integrable_const (D ω), by
          rw [show (fun ω => ∫ _ : ℝ × ℝ, ‖D ω‖ ∂ν) = fun ω => ‖D ω‖ from funext fun ω => by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, volume_unitSquare, ENNReal.toReal_one, one_mul]]
          exact hD_int.norm⟩
      have hH_meas : Measurable (Function.uncurry H) :=
        ((continuous_wickPoly 4 _).measurable.comp ((measurable_linMode _ _).comp measurable_fst)).mul
          (((continuous_wickPoly 4 _).measurable.comp (Finset.measurable_sum (box2D N) fun k _ =>
            ((measurable_pi_apply k).comp measurable_fst).mul ((continuous_fourierBasis2D k).measurable.comp measurable_snd))).mul
            (measurable_posHalfInd.comp measurable_snd))
      refine hdom.mono' hH_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨ω, y⟩ => ?_)
      dsimp only [Function.uncurry, H, D]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hcut : |gffCutoff N ω y| ≤ Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| := by
        unfold gffCutoff
        calc _ ≤ ∑ k ∈ box2D N, |ω k * fourierBasis2D k y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ box2D N, |ω k| * Real.sqrt 2 := Finset.sum_le_sum fun k _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k y) (abs_nonneg _)
          _ = Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| := by rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (abs_posHalfInd_le y)).trans
        ((hbd₂ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) hC₂))) (abs_nonneg _)
    simp_rw [show ∀ ω, wickPoly 4 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
        (∫ y in unitSquare, wickPoly 4 (gffVar m N) (gffCutoff N ω y) * posHalfInd y) = ∫ y, H ω y ∂ν from
        fun _ => (integral_const_mul _ _).symm]
    rw [integral_integral_swap hH_int]
    have hinner_y : ∀ y : ℝ × ℝ, ∫ ω, H ω y ∂gffMeasure m hm = 24 * ((mollCrossCov m N δ x y) ^ 4 * posHalfInd y) := fun y => by
      let b : ℤ × ℤ → ℝ := fun k => if k ∈ box2D N then fourierBasis2D k y else 0
      have hb_var : ∑ k ∈ box2D (K + N), (b k) ^ 2 * (gffEig m k)⁻¹ = gffVar m N := by
        rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot])]
        have h1 : ∑ k ∈ box2D N, (b k) ^ 2 * (gffEig m k)⁻¹ = ∑ k ∈ box2D N, (gffEig m k)⁻¹ * fourierBasis2D k y * fourierBasis2D k y :=
          Finset.sum_congr rfl fun k hk => by simp [b, hk]; ring
        rw [h1, sum_box2D_pair_cos N (fun k => (gffEig m k)⁻¹) (fun k => by rw [gffEig_neg])]; simp [gffVar]
      have hb_lin : ∀ ω, linMode (box2D (K + N)) b ω = gffCutoff N ω y := fun ω => by
        unfold linMode gffCutoff
        rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot])]
        exact Finset.sum_congr rfl fun k hk => by simp [b, hk, mul_comm]
      have hcov_ab : ∑ k ∈ box2D (K + N), a k * b k * (gffEig m k)⁻¹ = mollCrossCov m N δ x y := by
        rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot])]
        have h1 : ∑ k ∈ box2D N, a k * b k * (gffEig m k)⁻¹ =
            ∑ k ∈ box2D N, (sincWeight δ k.1 * (gffEig m k)⁻¹) * fourierBasis2D k x * fourierBasis2D k y :=
          Finset.sum_congr rfl fun k hk => by
            have hk2 : k.2 ∈ Finset.Icc (-(N : ℤ)) N := (Finset.mem_product.mp hk).2
            dsimp only [a, b]; rw [if_pos hk, mollCoeff, if_pos hk2]; ring
        rw [h1, sum_box2D_pair_cos N _ (fun k => by rw [gffEig_neg]; exact congrArg (· * _) (sincWeight_neg δ k.1))]; rfl
      rw [show (fun ω => H ω y) = fun ω => posHalfInd y *
          (wickPoly 4 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
            wickPoly 4 (∑ k ∈ box2D (K + N), (b k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) b ω)) from
          funext fun ω => by dsimp only [H]; rw [hb_var, hb_lin]; ring,
        integral_const_mul, integral_wickPoly_linMode_mul m hm (box2D (K + N)) a b 4 4, hcov_ab]; norm_num; ring
    simp_rw [hinner_y, integral_const_mul]; congr 1
    exact integral_unitSquare_mul_posHalfInd (fun y => (mollCrossCov m N δ x y) ^ 4)
  exact tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds

theorem integral_rectCov_pow4_sub_le (m : ℝ) (hm : 0 < m) {N K : ℕ} (hNK : N ≤ K) :
    (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m K N x y) ^ 4) -
      (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) ≤
      wickConvConst m 4 * (∫ x in unitSquare, (posHalfInd x) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(N : ℤ)) N
  have hS_neg : ∀ k, k ∈ S → -k ∈ S := fun k hk => by
    simp only [S, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hk ⊢; omega
  have hrect_cexp : ∀ x y : ℝ × ℝ, (rectCov m K N x y : ℂ) =
      ∑ k ∈ S, ((gffEig m k)⁻¹ : ℂ) * cexp2Pi k (x.1 - y.1, x.2 - y.2) := fun x y => by
    have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ k ∈ S, F (-k) = ∑ k ∈ S, F k := fun F =>
      Finset.sum_nbij (fun k => -k) hS_neg (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, hS_neg k hk, neg_neg k⟩) (fun _ _ => rfl)
    have h2 : (2 : ℂ) * (rectCov m K N x y : ℂ) =
        (2 : ℂ) * ∑ k ∈ S, ((gffEig m k)⁻¹ : ℂ) * cexp2Pi k (x.1 - y.1, x.2 - y.2) := by
      rw [two_mul, two_mul]; conv_rhs => rhs; rw [← hneg]
      rw [← Finset.sum_add_distrib]; unfold rectCov; push_cast; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gffEig_neg]; set θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))
      unfold cexp2Pi
      rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * ↑(x.1 - y.1) + (k.2 : ℂ) * ↑(x.2 - y.2)) = (θ : ℂ) * Complex.I by simp [θ]; ring,
        show 2 * Real.pi * Complex.I * (((-k).1 : ℂ) * ↑(x.1 - y.1) + ((-k).2 : ℂ) * ↑(x.2 - y.2)) = ((-θ : ℝ) : ℂ) * Complex.I by
          simp [θ, Prod.fst_neg, Prod.snd_neg]; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      simp [θ]; ring
    exact mul_left_cancel₀ two_ne_zero h2
  have hpos_eq : ∀ F : ℝ × ℝ → ℝ × ℝ → ℝ, ∫ x in posHalfSquare, ∫ y in posHalfSquare, F x y =
      ∫ x in unitSquare, ∫ y in unitSquare, F x y * (posHalfInd x * posHalfInd y) := fun F => by
    have hin : ∀ x : ℝ × ℝ, ∫ y in unitSquare, F x y * (posHalfInd x * posHalfInd y) = posHalfInd x * ∫ y in posHalfSquare, F x y := fun x => by
      rw [show (fun y => F x y * (posHalfInd x * posHalfInd y)) = fun y => posHalfInd x * (F x y * posHalfInd y) from funext fun _ => by ring,
        integral_const_mul, integral_unitSquare_mul_posHalfInd]
    simp_rw [hin, mul_comm (posHalfInd _)]; exact (integral_unitSquare_mul_posHalfInd _).symm
  have hconv_S : ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m K N x y) ^ 4 =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), (∏ i : Fin 4, gffEig m (g i))⁻¹ * ‖fHat posHalfInd (∑ i, g i)‖ ^ 2 := by
    rw [hpos_eq]; refine Complex.ofReal_injective ?_
    have hint_cexp : ∀ L : ℤ × ℤ, IntegrableOn (fun y : ℝ × ℝ => (posHalfInd y : ℂ) * cexp2Pi L y) unitSquare volume := fun L =>
      (integrableOn_const (C := 1) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((Complex.continuous_ofReal.measurable.comp measurable_posHalfInd).mul
          (by unfold cexp2Pi; fun_prop : Continuous _).measurable).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y _ => by
          rw [norm_mul, norm_cexp2Pi, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact abs_posHalfInd_le y)
    have hconj_y : ∀ L : ℤ × ℤ, ∫ y in unitSquare, (posHalfInd y : ℂ) * cexp2Pi (-L) y = conj (fHat posHalfInd L) := fun L => by
      rw [fHat, ← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [cexp2Pi]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      congr 2; ring
    have hc_eq : ∀ x y : ℝ × ℝ, (((rectCov m K N x y) ^ 4 * (posHalfInd x * posHalfInd y) : ℝ) : ℂ) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), (((∏ i : Fin 4, gffEig m (g i))⁻¹ : ℝ) : ℂ) *
          (((posHalfInd x : ℂ) * cexp2Pi (∑ i, g i) x) * ((posHalfInd y : ℂ) * cexp2Pi (-(∑ i, g i)) y)) := fun x y => by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, hrect_cexp, Finset.sum_pow', Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Complex.ofReal_prod]; unfold cexp2Pi; rw [← Complex.exp_sum]
      rw [show ∑ i : Fin 4, 2 * Real.pi * Complex.I * ((g i).1 * ↑(x.1 - y.1) + (g i).2 * ↑(x.2 - y.2) : ℂ) =
          2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2) +
          2 * Real.pi * Complex.I * (((-(∑ i, g i)).1 : ℂ) * y.1 + ((-(∑ i, g i)).2 : ℂ) * y.2) by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_sub, Prod.fst_sum, Prod.snd_sum]; push_cast; ring,
        Complex.exp_add]; push_cast; ring
    rw [show ((∫ x in unitSquare, ∫ y in unitSquare, (rectCov m K N x y) ^ 4 * (posHalfInd x * posHalfInd y) : ℝ) : ℂ) =
        ∫ x in unitSquare, ((∫ y in unitSquare, (rectCov m K N x y) ^ 4 * (posHalfInd x * posHalfInd y) : ℝ) : ℂ) from (integral_ofReal (𝕜 := ℂ)).symm,
      Complex.ofReal_sum]
    simp_rw [show ∀ x : ℝ × ℝ, ((∫ y in unitSquare, (rectCov m K N x y) ^ 4 * (posHalfInd x * posHalfInd y) : ℝ) : ℂ) =
        ∫ y in unitSquare, (((rectCov m K N x y) ^ 4 * (posHalfInd x * posHalfInd y) : ℝ) : ℂ) from fun _ => (integral_ofReal (𝕜 := ℂ)).symm,
      hc_eq, show ∀ x : ℝ × ℝ, ∫ y in unitSquare, ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S),
          (((∏ i : Fin 4, gffEig m (g i))⁻¹ : ℝ) : ℂ) *
            (((posHalfInd x : ℂ) * cexp2Pi (∑ i, g i) x) * ((posHalfInd y : ℂ) * cexp2Pi (-(∑ i, g i)) y)) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), (((∏ i : Fin 4, gffEig m (g i))⁻¹ : ℝ) : ℂ) *
          (((posHalfInd x : ℂ) * cexp2Pi (∑ i, g i) x) * conj (fHat posHalfInd (∑ i, g i))) from fun x => by
        rw [integral_finsetSum _ fun g _ => ((hint_cexp (-(∑ i, g i))).const_mul _).const_mul _]
        exact Finset.sum_congr rfl fun g _ => by rw [integral_const_mul, integral_const_mul, hconj_y]]
    rw [integral_finsetSum _ fun g _ => ((hint_cexp (∑ i, g i)).mul_const _).const_mul _]
    exact Finset.sum_congr rfl fun g _ => by
      rw [integral_const_mul, integral_mul_const, show ∫ x in unitSquare, (posHalfInd x : ℂ) * cexp2Pi (∑ i, g i) x = fHat posHalfInd (∑ i, g i) from rfl,
        mul_comm (fHat posHalfInd _), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul]
  have hS_sub : Fintype.piFinset (fun _ : Fin 4 => S) ⊆ Fintype.piFinset (fun _ : Fin 4 => box2D K) := fun g hg =>
    Fintype.mem_piFinset.mpr fun i => by have hi := Fintype.mem_piFinset.mp hg i; simp only [S, box2D, Finset.mem_product, Finset.mem_Icc] at hi ⊢; omega
  have hle_K := integral_wickSmeared_sub_sq_le m hm hNK (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
  rw [integral_wickSmeared_sub_sq m hm hNK 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x),
    integral_gffCov_pow_mul_eq_convSum m K 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x),
    integral_gffCov_pow_mul_eq_convSum m N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)] at hle_K
  norm_num at hle_K
  have hsum_le : ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => S), (∏ i : Fin 4, gffEig m (g i))⁻¹ * ‖fHat posHalfInd (∑ i, g i)‖ ^ 2 ≤
      ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => box2D K), (∏ i : Fin 4, gffEig m (g i))⁻¹ * ‖fHat posHalfInd (∑ i, g i)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => (gffEig_pos hm _).le)) (sq_nonneg _)
  rw [hconv_S, hpos_eq, integral_gffCov_pow_mul_eq_convSum m N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)]
  simp_rw [Finset.prod_inv_distrib]; linarith

end

end EverythingIsALie.Bridge.Phi42D
