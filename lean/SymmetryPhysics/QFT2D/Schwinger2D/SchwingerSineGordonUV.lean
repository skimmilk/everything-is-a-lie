/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerSineGordonLogBound
import SymmetryPhysics.QFT2D.Schwinger2D.ColemanBosonization
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelWick

/-!
# Subcritical (`β² < 4π`) UV Cutoff Removal for the 2D Sine-Gordon Interaction on `T²`

Proves `L²(gffMeasure m hm)` UV-cutoff removal for the heat-kernel regularized Wick-ordered
sine-Gordon interaction `:cos(β Φ + θ):` on the unit square torus `T²` for every mass `m > 0`,
every vacuum angle `θ ∈ ℝ`, and every subcritical coupling `0 ≤ β² < 4π`:

1. **Heat-kernel regularized Wick cosine (`heatFieldCutoff`, `heatVar`, `wickCosineHeat`,
   `sineGordonHeatCutoff`):** agrees identically with `sineGordonActionCutoff` at `δ = 0`,
   with exact two-cutoff inner product
   `E[V_{δ₁, N₁} V_{δ₂, N₂}] = (1/2) ∫_{T² × T²} (e^{β² C_{(δ₁+δ₂)/2, N₁}} + cos(2θ) e^{-β² C_{(δ₁+δ₂)/2, N₁}})`
   for all `N₁ ≤ N₂`.
2. **Mode-cutoff removal (`N → ∞`) at fixed `δ > 0` (`sineGordonHeatAction`,
   `inner_sineGordonHeatAction`):** passes to the continuum-mode limit `V_δ ∈ L²(gffMeasure m hm)`
   whose `L²` inner product is given by `unitGreenHeat m ((δ₁ + δ₂) / 2)`.
3. **Subcritical UV cutoff removal (`δ → 0⁺`) for `β² < 4π` (`tendsto_sineGordonHeatAction_L2_subcritical`,
   `sineGordonContAction`):** uses `SchwingerSineGordonLogBound` to prove `V_δ → V_0` in
   `L²(gffMeasure m hm)` as `δ → 0⁺` with exact finite continuum variance
   `‖V_0‖² = (1/2) ∫_{T² × T²} (e^{β² G_0(x,y)} + cos(2θ) e^{-β² G_0(x,y)}) dx dy > 0`.

**Scope boundary:** This module proves `L²(gffMeasure m hm)` convergence of `:cos(β Φ + θ):`
for strictly subcritical `0 ≤ β² < 4π`. The massive Schwinger model sits at `β² = 4π`
(`colemanBeta = 2√π`), where the `L²` norm diverges logarithmically (`coleman_uv_radial_dichotomy`),
so this `β² < 4π` UV-cutoff removal does not reach the massive Schwinger point `β² = 4π`.
Constructing the UV-cutoff-removed sine-Gordon Gibbs measure `Z⁻¹ exp(g V_0) dμ_{GFF}` on `T²`
additionally requires uniform exponential integrability `sup_δ E[exp(g V_δ)] < ∞`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Heat-Kernel Regularized Wick Cosine & Exact Two-Cutoff Inner Product -/

/-- Heat-kernel smoothed finite-mode Gaussian free field on `box2D N`. -/
def heatFieldCutoff (m δ : ℝ) (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x

/-- Heat-kernel regularized finite-mode GFF variance `∑_{k ∈ box2D N} exp(-δ λ_k) λ_k⁻¹`. -/
def heatVar (m δ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹

/-- Heat-kernel UV-regularized Wick-ordered cosine vertex `:cos(β Φ_{δ, N}(x) + θ):`. -/
def wickCosineHeat (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  Real.exp (β ^ 2 / 2 * heatVar m δ N) * Real.cos (β * heatFieldCutoff m δ N ω x + θ)

/-- Integrated heat-kernel UV-regularized sine-Gordon interaction on `T²`. -/
def sineGordonHeatCutoff (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickCosineHeat m δ N β θ ω x

/-- At `δ = 0`, `sineGordonHeatCutoff` recovers `sineGordonActionCutoff` identically. -/
theorem sineGordonHeatCutoff_zero_eq (m : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    sineGordonHeatCutoff m 0 N β θ ω = sineGordonActionCutoff m N β θ ω := by
  unfold sineGordonHeatCutoff sineGordonActionCutoff wickCosineHeat wickCosineCutoff
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  have hvar : heatVar m 0 N = gffVar m N := by
    unfold heatVar gffVar; exact Finset.sum_congr rfl fun k _ => by simp
  have hfld : heatFieldCutoff m 0 N ω x = gffCutoff N ω x := by
    unfold heatFieldCutoff gffCutoff; exact Finset.sum_congr rfl fun k _ => by simp
  rw [hvar, hfld]

theorem abs_sineGordonHeatCutoff_le (m δ : ℝ) (N : ℕ) (β θ : ℝ) (ω : GFFSample) :
    |sineGordonHeatCutoff m δ N β θ ω| ≤ Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
  unfold sineGordonHeatCutoff
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := unitSquare) (f := wickCosineHeat m δ N β θ ω) (C := Real.exp (β ^ 2 / 2 * heatVar m δ N))
    (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
    (fun x _ => by
      unfold wickCosineHeat
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  simpa [Real.norm_eq_abs, Measure.real_def, volume_unitSquare] using hle

theorem measurable_sineGordonHeatCutoff (m δ : ℝ) (N : ℕ) (β θ : ℝ) :
    Measurable (sineGordonHeatCutoff m δ N β θ) := by
  let proj : GFFSample → (box2D N → ℝ) := fun ω k => ω k.1
  have hproj : Measurable proj := measurable_pi_lambda _ fun k => measurable_pi_apply k.1
  let F : (box2D N → ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    Real.exp (β ^ 2 / 2 * heatVar m δ N) *
      Real.cos (β * (∑ k : box2D N, Real.exp (-δ * gffEig m k.1 / 2) * p.1 k * fourierBasis2D k.1 p.2) + θ)
  have hcont : Continuous F := by
    refine continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul ?_).add continuous_const))
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_apply k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k.1).comp continuous_snd)
  have hmeas_int : Measurable fun v : box2D N → ℝ => ∫ x in unitSquare, F (v, x) :=
    hcont.stronglyMeasurable.integral_prod_right.measurable
  have hfac : sineGordonHeatCutoff m δ N β θ = (fun v => ∫ x in unitSquare, F (v, x)) ∘ proj := by
    ext ω; dsimp only [Function.comp_apply, F, proj, sineGordonHeatCutoff, wickCosineHeat, heatFieldCutoff]
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach (box2D N)
      (fun k => Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x)]
  rw [hfac]; exact hmeas_int.comp hproj

theorem memLp_sineGordonHeatCutoff {m : ℝ} (hm : 0 < m) (δ : ℝ) (N : ℕ) (β θ : ℝ) :
    MemLp (sineGordonHeatCutoff m δ N β θ) 2 (gffMeasure m hm) :=
  MemLp.of_bound (measurable_sineGordonHeatCutoff m δ N β θ).aestronglyMeasurable
    (Real.exp (β ^ 2 / 2 * heatVar m δ N))
    (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_sineGordonHeatCutoff_le m δ N β θ ω)

private lemma box2D_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) : box2D N₁ ⊆ box2D N₂ := fun k hk => by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega

/-- Exact two-cutoff pointwise Wick-cosine correlation for any `δ₁, δ₂ : ℝ` and `N₁ ≤ N₂`. -/
theorem integral_wickCosineHeat_mul {m : ℝ} (hm : 0 < m) (δ₁ δ₂ : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (β θ : ℝ) (x y : ℝ × ℝ) :
    ∫ ω, wickCosineHeat m δ₁ N₁ β θ ω x * wickCosineHeat m δ₂ N₂ β θ ω y ∂gffMeasure m hm =
      (1 / 2) * (Real.exp (β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ x y) +
        Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ x y))) := by
  have hsub : box2D N₁ ⊆ box2D N₂ := box2D_mono hN
  have hpair_sq : ∀ (δ : ℝ) (N : ℕ) (z : ℝ × ℝ),
      ∑ k ∈ box2D N, (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ =
        heatVar m δ N := fun δ N z => by
    have hneg : ∑ k ∈ box2D N, (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ =
        ∑ k ∈ box2D N, (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D (-k) z) ^ 2 * (gffEig m k)⁻¹ :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        (fun k _ => by rw [gffEig_neg, neg_neg])
    have h2 : 2 * ∑ k ∈ box2D N, (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ =
        2 * heatVar m δ N := by
      rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib]
      have hp : ∀ k : ℤ × ℤ,
          (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D k z) ^ 2 * (gffEig m k)⁻¹ +
          (Real.exp (-δ * gffEig m k / 2) * fourierBasis2D (-k) z) ^ 2 * (gffEig m k)⁻¹ =
          2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) := fun k => by
        have hexp : (Real.exp (-δ * gffEig m k / 2)) ^ 2 = Real.exp (-δ * gffEig m k) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hfb := fourierBasis2D_pair_sq k z
        rw [mul_pow, mul_pow, hexp]
        linear_combination (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) * hfb
      simp_rw [hp, ← Finset.mul_sum]; rfl
    linarith
  have hcos_int : ∀ (s φ0 : ℝ),
      ∫ ω, Real.cos (β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0)
        ∂gffMeasure m hm =
      Real.cos φ0 * Real.exp (-(β ^ 2 / 2) *
        (heatVar m δ₁ N₁ + s ^ 2 * heatVar m δ₂ N₂ + 2 * s * heatCov m ((δ₁ + δ₂) / 2) N₁ x y)) := by
    intro s φ0
    let a : (ℤ × ℤ) → ℝ := fun k =>
      β * ((if k ∈ box2D N₁ then Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x else 0) +
        s * (Real.exp (-δ₂ * gffEig m k / 2) * fourierBasis2D k y))
    have hlin : ∀ ω, β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) =
        ∑ k ∈ box2D N₂, a k * ω k := fun ω => by
      unfold heatFieldCutoff
      have h1 : ∑ k ∈ box2D N₁, Real.exp (-δ₁ * gffEig m k / 2) * ω k * fourierBasis2D k x =
          ∑ k ∈ box2D N₂, (if k ∈ box2D N₁ then Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x else 0) * ω k := by
        have h2 : ∑ k ∈ box2D N₂, (if k ∈ box2D N₁ then Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x else 0) * ω k =
            ∑ k ∈ box2D N₂, if k ∈ box2D N₁ then Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x * ω k else 0 :=
          Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [h2, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ => by ring
        ext k; simp only [Finset.mem_filter]; exact ⟨fun hk => ⟨hsub hk, hk⟩, fun h => h.2⟩
      rw [h1, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [a]; ring
    have ha_sum : ∑ k ∈ box2D N₂, (a k) ^ 2 * (gffEig m k)⁻¹ =
        β ^ 2 * (heatVar m δ₁ N₁ + s ^ 2 * heatVar m δ₂ N₂ + 2 * s * heatCov m ((δ₁ + δ₂) / 2) N₁ x y) := by
      have hexp : ∀ k : ℤ × ℤ, (a k) ^ 2 * (gffEig m k)⁻¹ =
          β ^ 2 * ((if k ∈ box2D N₁ then (Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹ else 0) +
            s ^ 2 * ((Real.exp (-δ₂ * gffEig m k / 2) * fourierBasis2D k y) ^ 2 * (gffEig m k)⁻¹) +
            2 * s * (if k ∈ box2D N₁ then
              Real.exp (-((δ₁ + δ₂) / 2) * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y else 0)) := fun k => by
        dsimp only [a]
        by_cases hk : k ∈ box2D N₁
        · simp only [hk, ↓reduceIte]
          have hE : Real.exp (-δ₁ * gffEig m k / 2) * Real.exp (-δ₂ * gffEig m k / 2) =
              Real.exp (-((δ₁ + δ₂) / 2) * gffEig m k) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination (2 * β ^ 2 * s * fourierBasis2D k x * fourierBasis2D k y * (gffEig m k)⁻¹) * hE
        · simp only [hk, ↓reduceIte]; ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hf1 : ∑ k ∈ box2D N₂, (if k ∈ box2D N₁ then (Real.exp (-δ₁ * gffEig m k / 2) * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹ else 0) =
          heatVar m δ₁ N₁ := by
        rw [← Finset.sum_filter, show (box2D N₂).filter (fun k => k ∈ box2D N₁) = box2D N₁ by
          ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk => hsub hk]
        exact hpair_sq δ₁ N₁ x
      have hf3 : ∑ k ∈ box2D N₂, (if k ∈ box2D N₁ then
          Real.exp (-((δ₁ + δ₂) / 2) * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y else 0) =
          heatCov m ((δ₁ + δ₂) / 2) N₁ x y := by
        rw [← Finset.sum_filter, show (box2D N₂).filter (fun k => k ∈ box2D N₁) = box2D N₁ by
          ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk => hsub hk]
        rfl
      rw [hf1, hpair_sq δ₂ N₂ y, hf3]
    have hcf := integral_cexp_linear_gff m hm N₂ a
    have hce : ∫ ω, Complex.exp (Complex.I * ((β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0 : ℝ) : ℂ))
        ∂gffMeasure m hm =
        Complex.exp (Complex.I * (φ0 : ℂ)) *
          ((Real.exp (-(1 / 2) * ∑ k ∈ box2D N₂, (a k) ^ 2 * (gffEig m k)⁻¹) : ℝ) : ℂ) := by
      have hrew : (fun ω => Complex.exp (Complex.I * ((β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0 : ℝ) : ℂ))) =
          fun ω => Complex.exp (Complex.I * (φ0 : ℂ)) *
            Complex.exp (Complex.I * ((∑ k ∈ box2D N₂, a k * ω k : ℝ) : ℂ)) := funext fun ω => by
        rw [← Complex.exp_add, ← hlin ω]; congr 1; push_cast; ring
      rw [hrew, integral_const_mul, hcf]
    have hm1 : Measurable (fun ω : GFFSample => heatFieldCutoff m δ₁ N₁ ω x) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul (measurable_pi_apply k)).mul measurable_const
    have hm2 : Measurable (fun ω : GFFSample => heatFieldCutoff m δ₂ N₂ ω y) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul (measurable_pi_apply k)).mul measurable_const
    have hint_c : Integrable (fun ω => Complex.exp (Complex.I *
        ((β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0 : ℝ) : ℂ))) (gffMeasure m hm) :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (hm1.add (measurable_const.mul hm2))).add measurable_const)))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    have hre_lhs : (∫ ω, Complex.exp (Complex.I *
        ((β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0 : ℝ) : ℂ)) ∂gffMeasure m hm).re =
        ∫ ω, Real.cos (β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0) ∂gffMeasure m hm := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hre := congrArg Complex.re hce
    rw [hre_lhs] at hre
    rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    congr 2; rw [ha_sum]; ring
  have hprod : (fun ω : GFFSample => wickCosineHeat m δ₁ N₁ β θ ω x * wickCosineHeat m δ₂ N₂ β θ ω y) =
      fun ω => (1 / 2 * Real.exp (β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂))) *
        (Real.cos (β * (heatFieldCutoff m δ₁ N₁ ω x + (-1) * heatFieldCutoff m δ₂ N₂ ω y) + 0) +
         Real.cos (β * (heatFieldCutoff m δ₁ N₁ ω x + 1 * heatFieldCutoff m δ₂ N₂ ω y) + 2 * θ)) := funext fun ω => by
    unfold wickCosineHeat
    have htrig := Real.two_mul_cos_mul_cos (β * heatFieldCutoff m δ₁ N₁ ω x + θ)
      (β * heatFieldCutoff m δ₂ N₂ ω y + θ)
    have hsub : (β * heatFieldCutoff m δ₁ N₁ ω x + θ) - (β * heatFieldCutoff m δ₂ N₂ ω y + θ) =
        β * (heatFieldCutoff m δ₁ N₁ ω x + (-1) * heatFieldCutoff m δ₂ N₂ ω y) + 0 := by ring
    have hadd : (β * heatFieldCutoff m δ₁ N₁ ω x + θ) + (β * heatFieldCutoff m δ₂ N₂ ω y + θ) =
        β * (heatFieldCutoff m δ₁ N₁ ω x + 1 * heatFieldCutoff m δ₂ N₂ ω y) + 2 * θ := by ring
    rw [hsub, hadd] at htrig
    have hexp : Real.exp (β ^ 2 / 2 * heatVar m δ₁ N₁) * Real.exp (β ^ 2 / 2 * heatVar m δ₂ N₂) =
        Real.exp (β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (Real.exp (β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂)) / 2) * htrig +
      (Real.cos (β * heatFieldCutoff m δ₁ N₁ ω x + θ) * Real.cos (β * heatFieldCutoff m δ₂ N₂ ω y + θ)) * hexp
  have hint_cos : ∀ (s φ0 : ℝ), Integrable (fun ω : GFFSample =>
      Real.cos (β * (heatFieldCutoff m δ₁ N₁ ω x + s * heatFieldCutoff m δ₂ N₂ ω y) + φ0)) (gffMeasure m hm) := fun s φ0 => by
    have hm1 : Measurable (fun ω : GFFSample => heatFieldCutoff m δ₁ N₁ ω x) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul (measurable_pi_apply k)).mul measurable_const
    have hm2 : Measurable (fun ω : GFFSample => heatFieldCutoff m δ₂ N₂ ω y) :=
      Finset.measurable_sum _ fun k _ => (measurable_const.mul (measurable_pi_apply k)).mul measurable_const
    exact (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp
        ((measurable_const.mul (hm1.add (measurable_const.mul hm2))).add measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [hprod, integral_const_mul, integral_add (hint_cos (-1) 0) (hint_cos 1 (2 * θ)),
    hcos_int (-1) 0, hcos_int 1 (2 * θ), Real.cos_zero, one_mul]
  have h1 : β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂) +
      -(β ^ 2 / 2) * (heatVar m δ₁ N₁ + (-1 : ℝ) ^ 2 * heatVar m δ₂ N₂ + 2 * (-1) * heatCov m ((δ₁ + δ₂) / 2) N₁ x y) =
      β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ x y := by ring
  have h2 : β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂) +
      -(β ^ 2 / 2) * (heatVar m δ₁ N₁ + (1 : ℝ) ^ 2 * heatVar m δ₂ N₂ + 2 * 1 * heatCov m ((δ₁ + δ₂) / 2) N₁ x y) =
      -(β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ x y) := by ring
  rw [mul_add, mul_assoc (1 / 2), mul_assoc (1 / 2), ← Real.exp_add, h1,
    mul_left_comm (Real.exp (β ^ 2 / 2 * (heatVar m δ₁ N₁ + heatVar m δ₂ N₂))), ← Real.exp_add, h2]; ring

/-- Exact integrated two-cutoff `L²` inner product of `sineGordonHeatCutoff` for `N₁ ≤ N₂`. -/
theorem integral_sineGordonHeatCutoff_mul {m : ℝ} (hm : 0 < m) (δ₁ δ₂ : ℝ) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (β θ : ℝ) :
    ∫ ω, sineGordonHeatCutoff m δ₁ N₁ β θ ω * sineGordonHeatCutoff m δ₂ N₂ β θ ω ∂gffMeasure m hm =
      (1 / 2) * ∫ p in unitSquare ×ˢ unitSquare,
        (Real.exp (β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ p.1 p.2) +
          Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ p.1 p.2))) := by
  let μ := gffMeasure m hm
  let ν : Measure (ℝ × ℝ) := volume.restrict unitSquare
  let H : GFFSample → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun ω p =>
    wickCosineHeat m δ₁ N₁ β θ ω p.1 * wickCosineHeat m δ₂ N₂ β θ ω p.2
  have hH_meas : Measurable (Function.uncurry H) := by
    have hpart : ∀ (δ : ℝ) (N : ℕ) (proj : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ), Measurable proj →
        Measurable (fun q : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) => wickCosineHeat m δ N β θ q.1 (proj q)) :=
      fun δ N proj hp =>
        measurable_const.mul (Real.continuous_cos.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum (box2D N) fun k _ =>
            (measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)).mul
              ((continuous_fourierBasis2D k).measurable.comp hp))).add measurable_const))
    exact (hpart δ₁ N₁ (fun q => q.2.1) (measurable_fst.comp measurable_snd)).mul
      (hpart δ₂ N₂ (fun q => q.2.2) (measurable_snd.comp measurable_snd))
  have hH_int : Integrable (Function.uncurry H) (μ.prod (ν.prod ν)) := by
    let B : ℝ := Real.exp (β ^ 2 / 2 * heatVar m δ₁ N₁) * Real.exp (β ^ 2 / 2 * heatVar m δ₂ N₂)
    have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]; exact ENNReal.one_lt_top⟩
    refine (integrable_const B).mono' hH_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨ω, ⟨x, y⟩⟩ => ?_)
    dsimp only [Function.uncurry, H, wickCosineHeat, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) (by positivity) (Real.exp_pos _).le
  have hprod_eq : ∀ ω, sineGordonHeatCutoff m δ₁ N₁ β θ ω * sineGordonHeatCutoff m δ₂ N₂ β θ ω =
      ∫ p, H ω p ∂(ν.prod ν) := fun ω => by
    unfold sineGordonHeatCutoff
    rw [← integral_prod_mul (f := wickCosineHeat m δ₁ N₁ β θ ω) (g := wickCosineHeat m δ₂ N₂ β θ ω)]
  simp_rw [hprod_eq]
  rw [integral_integral_swap hH_int]
  have hinner : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ∫ ω, H ω p ∂μ =
      (1 / 2) * (Real.exp (β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ p.1 p.2) +
        Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m ((δ₁ + δ₂) / 2) N₁ p.1 p.2))) := fun p =>
    integral_wickCosineHeat_mul hm δ₁ δ₂ hN β θ p.1 p.2
  simp_rw [hinner, integral_const_mul]
  congr 1; simp only [ν, Measure.prod_restrict, Measure.volume_eq_prod]

/-! ### 2. Mode-Cutoff Removal (`N → ∞`) at Fixed `δ > 0` -/

/-- Integrated exponential covariance functional for the sine-Gordon `L²` inner product:
`I(m, δ, β, θ) = (1/2) ∫_{T² × T²} (e^{β² G_{m,δ}(x,y)} + cos(2θ) e^{-β² G_{m,δ}(x,y)}) dx dy`. -/
def sineGordonHeatKernelInt (m δ β θ : ℝ) : ℝ :=
  (1 / 2) * ∫ p in unitSquare ×ˢ unitSquare,
    (Real.exp (β ^ 2 * unitGreenHeat m δ p.1 p.2) +
      Real.cos (2 * θ) * Real.exp (-(β ^ 2 * unitGreenHeat m δ p.1 p.2)))

theorem tendsto_integral_sineGordonHeatCutoff_mul {m : ℝ} (hm : 0 < m) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (β θ : ℝ) :
    Tendsto (fun N : ℕ =>
        ∫ ω, sineGordonHeatCutoff m δ₁ N β θ ω * sineGordonHeatCutoff m δ₂ N β θ ω ∂gffMeasure m hm)
      atTop (nhds (sineGordonHeatKernelInt m ((δ₁ + δ₂) / 2) β θ)) := by
  let δ := (δ₁ + δ₂) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  simp_rw [integral_sineGordonHeatCutoff_mul hm δ₁ δ₂ le_rfl β θ]
  unfold sineGordonHeatKernelInt
  refine Tendsto.const_mul (1 / 2) ?_
  let M : ℝ := 2 * ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
  have hsum := summable_exp_neg_mul_gffEig_inv hm hδ
  have hcov_bd : ∀ (N : ℕ) (x y : ℝ × ℝ), |heatCov m δ N x y| ≤ M := fun N x y => by
    unfold heatCov
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc |∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y|
        ≤ ∑ k ∈ box2D N, |Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) :=
          Finset.sum_le_sum fun k _ => by
            have hc_nn : 0 ≤ Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
              mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
            have h1 := mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y) (abs_nonneg _) (Real.sqrt_nonneg _)
            rw [hsq] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
            linarith
      _ = 2 * ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ M := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (box2D N) fun k _ =>
          mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)) zero_le_two
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * Real.exp (β ^ 2 * M)) ?_
    (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp)) ?_ ?_
  · intro N
    have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => heatCov m δ N p.1 p.2) :=
      continuous_finsetSum _ fun k _ =>
        ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
          ((continuous_fourierBasis2D k).comp continuous_snd))
    exact ((Real.continuous_exp.comp (continuous_const.mul hcont)).add
      (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hcont).neg)))).aestronglyMeasurable
  · intro N
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    have h1 : Real.exp (β ^ 2 * heatCov m δ N p.1 p.2) ≤ Real.exp (β ^ 2 * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcov_bd N p.1 p.2)) (sq_nonneg β))
    have h2 : |Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m δ N p.1 p.2))| ≤ Real.exp (β ^ 2 * M) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
      exact Real.exp_le_exp.mpr (by
        have hneg : -(heatCov m δ N p.1 p.2) ≤ M := (neg_le_abs _).trans (hcov_bd N p.1 p.2)
        nlinarith [sq_nonneg β])
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (Real.exp_pos _)]; linarith)
  · refine Eventually.of_forall fun p => ?_
    have hpt : Tendsto (fun N : ℕ => heatCov m δ N p.1 p.2) atTop (nhds (unitGreenHeat m δ p.1 p.2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := tendsto_unitGreenHeat_box2D_uniform hm hδ ε hε
      exact ⟨N₀, fun N hN => by simpa [Real.dist_eq, heatCov] using hN₀ N hN p.1 p.2⟩
    exact ((Real.continuous_exp.tendsto _).comp (hpt.const_mul (β ^ 2))).add
      (((Real.continuous_exp.tendsto _).comp (hpt.const_mul (β ^ 2)).neg).const_mul (Real.cos (2 * θ)))

/-- At fixed `δ > 0`, the heat-kernel cutoff sine-Gordon interactions converge in `L²(gffMeasure m hm)`
as `N → ∞`. -/
theorem exists_sineGordonHeatAction_L2 {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (β θ : ℝ) :
    ∃ V : Lp ℝ 2 (gffMeasure m hm),
      Tendsto (fun N : ℕ => (memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ))
        atTop (nhds V) := by
  let μ := gffMeasure m hm
  let f : ℕ → Lp ℝ 2 μ := fun N =>
    (memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ)
  have hdist_sq : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ →
      dist (f N₁) (f N₂) ^ 2 =
        (∫ ω, sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω ∂μ) -
        (∫ ω, sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω ∂μ) := by
    intro N₁ N₂ hN
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun ω => inner ℝ ((f N₁ - f N₂) ω) ((f N₁ - f N₂) ω)) =ᵐ[μ]
        fun ω => sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω -
          2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω) +
          sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω := by
      filter_upwards [Lp.coeFn_sub (f N₁) (f N₂),
        (memLp_sineGordonHeatCutoff hm δ N₁ β θ).coeFn_toLp,
        (memLp_sineGordonHeatCutoff hm δ N₂ β θ).coeFn_toLp] with ω hsub h1 h2
      simp only [Pi.sub_apply] at hsub
      rw [hsub, h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae]
    have hint : ∀ (A B : ℕ), Integrable (fun ω =>
        sineGordonHeatCutoff m δ A β θ ω * sineGordonHeatCutoff m δ B β θ ω) μ := fun A B =>
      (memLp_sineGordonHeatCutoff hm δ A β θ).integrable_mul (memLp_sineGordonHeatCutoff hm δ B β θ)
    rw [integral_add
        (f := fun ω => sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω -
          2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω))
        (g := fun ω => sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω)
        ((hint N₁ N₁).sub ((hint N₁ N₂).const_mul 2)) (hint N₂ N₂),
      integral_sub
        (f := fun ω => sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω)
        (g := fun ω => 2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω))
        (hint N₁ N₁) ((hint N₁ N₂).const_mul 2), integral_const_mul]
    have hcross : ∫ ω, sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω ∂μ =
        ∫ ω, sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω ∂μ := by
      rw [integral_sineGordonHeatCutoff_mul hm δ δ hN β θ,
        integral_sineGordonHeatCutoff_mul hm δ δ le_rfl β θ]
    linarith
  have hlim := tendsto_integral_sineGordonHeatCutoff_mul hm hδ hδ β θ
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N₁ h1 N₂ h2 => ?_⟩
    rcases le_total N₁ N₂ with hle | hle
    · have hd2 := hdist_sq hle
      have hlt : |∫ ω, sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω ∂μ -
          ∫ ω, sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω ∂μ| < ε ^ 2 := by
        simpa [Real.dist_eq] using hN₀ N₂ h2 N₁ h1
      have hsq : dist (f N₁) (f N₂) ^ 2 < ε ^ 2 := by rw [hd2]; exact (le_abs_self _).trans_lt hlt
      nlinarith [dist_nonneg (x := f N₁) (y := f N₂)]
    · rw [dist_comm]
      have hd2 := hdist_sq hle
      have hlt : |∫ ω, sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω ∂μ -
          ∫ ω, sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω ∂μ| < ε ^ 2 := by
        simpa [Real.dist_eq] using hN₀ N₁ h1 N₂ h2
      have hsq : dist (f N₂) (f N₁) ^ 2 < ε ^ 2 := by rw [hd2]; exact (le_abs_self _).trans_lt hlt
      nlinarith [dist_nonneg (x := f N₂) (y := f N₁)]
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Continuum-mode (`N → ∞`) heat-kernel regularized sine-Gordon interaction in `L²(gffMeasure m hm)`. -/
def sineGordonHeatAction (m : ℝ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (β θ : ℝ) :
    Lp ℝ 2 (gffMeasure m hm) :=
  Classical.choose (exists_sineGordonHeatAction_L2 hm hδ β θ)

theorem tendsto_sineGordonHeatCutoff_toLp {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (β θ : ℝ) :
    Tendsto (fun N : ℕ => (memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ))
      atTop (nhds (sineGordonHeatAction m hm δ hδ β θ)) :=
  Classical.choose_spec (exists_sineGordonHeatAction_L2 hm hδ β θ)

/-- Exact `L²` inner product of heat-kernel regularized sine-Gordon interactions at any `δ₁, δ₂ > 0`. -/
theorem inner_sineGordonHeatAction {m : ℝ} (hm : 0 < m) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (β θ : ℝ) :
    inner ℝ (sineGordonHeatAction m hm δ₁ hδ₁ β θ) (sineGordonHeatAction m hm δ₂ hδ₂ β θ) =
      sineGordonHeatKernelInt m ((δ₁ + δ₂) / 2) β θ := by
  let μ := gffMeasure m hm
  let f₁ : ℕ → Lp ℝ 2 μ := fun N =>
    (memLp_sineGordonHeatCutoff hm δ₁ N β θ).toLp (sineGordonHeatCutoff m δ₁ N β θ)
  let f₂ : ℕ → Lp ℝ 2 μ := fun N =>
    (memLp_sineGordonHeatCutoff hm δ₂ N β θ).toLp (sineGordonHeatCutoff m δ₂ N β θ)
  have hlim1 : Tendsto (fun N => inner ℝ (f₁ N) (f₂ N)) atTop
      (nhds (inner ℝ (sineGordonHeatAction m hm δ₁ hδ₁ β θ) (sineGordonHeatAction m hm δ₂ hδ₂ β θ))) :=
    (tendsto_sineGordonHeatCutoff_toLp hm hδ₁ β θ).inner (tendsto_sineGordonHeatCutoff_toLp hm hδ₂ β θ)
  have heq : ∀ N : ℕ, inner ℝ (f₁ N) (f₂ N) =
      ∫ ω, sineGordonHeatCutoff m δ₁ N β θ ω * sineGordonHeatCutoff m δ₂ N β θ ω ∂μ := fun N => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sineGordonHeatCutoff hm δ₁ N β θ).coeFn_toLp,
      (memLp_sineGordonHeatCutoff hm δ₂ N β θ).coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 (tendsto_integral_sineGordonHeatCutoff_mul hm hδ₁ hδ₂ β θ)

/-! ### 3. Subcritical (`β² < 4π`) UV Cutoff Removal `δ → 0⁺` in `L²(gffMeasure m hm)` -/

private lemma integrableOn_cos_exp_neg_unitGreenHeat (m β θ : ℝ) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.cos (2 * θ) * Real.exp (-(β ^ 2 * unitGreenHeat m 0 p.1 p.2)))
      (unitSquare ×ˢ unitSquare) volume :=
  (integrableOn_const (C := (1 : ℝ))
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp)).mono'
    (continuous_const.measurable.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_unitGreenHeat_zero m)).neg))).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg β) (unitGreenHeat_nonneg m 0 p.1 p.2)))))

theorem tendsto_sineGordonHeatKernelInt {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi)
    (θ : ℝ) :
    Tendsto (fun δ : ℝ => sineGordonHeatKernelInt m δ β θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sineGordonHeatKernelInt m 0 β θ)) := by
  have hadd := ((tendsto_integral_exp_beta_sq_unitGreenHeat hm hβ).add
    ((tendsto_integral_exp_neg_beta_sq_unitGreenHeat hm β).const_mul (Real.cos (2 * θ)))).const_mul (1 / 2)
  have h0_eq : sineGordonHeatKernelInt m 0 β θ =
      (1 / 2) * ((∫ p in unitSquare ×ˢ unitSquare, Real.exp (β ^ 2 * unitGreenHeat m 0 p.1 p.2)) +
        Real.cos (2 * θ) * ∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(β ^ 2 * unitGreenHeat m 0 p.1 p.2))) := by
    unfold sineGordonHeatKernelInt
    rw [integral_add (integrableOn_exp_beta_sq_unitGreenHeat hm hβ) (integrableOn_cos_exp_neg_unitGreenHeat m β θ),
      integral_const_mul]
  rw [h0_eq]
  refine hadd.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  dsimp only [sineGordonHeatKernelInt]
  have hcomp : IsCompact (unitSquare ×ˢ unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hp : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (β ^ 2 * unitGreenHeat m δ p.1 p.2))
      (unitSquare ×ˢ unitSquare) volume :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_unitGreenHeat hm hδ))).continuousOn.integrableOn_compact hcomp
  have hm_int : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.cos (2 * θ) * Real.exp (-(β ^ 2 * unitGreenHeat m δ p.1 p.2)))
      (unitSquare ×ˢ unitSquare) volume :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_unitGreenHeat hm hδ)).neg))).continuousOn.integrableOn_compact hcomp
  rw [integral_add hp hm_int, integral_const_mul]

/-- **Subcritical (`β² < 4π`) UV Cutoff Removal Theorem for 2D Sine-Gordon on `T²`:**
for every `m > 0`, `β : ℝ` with `β² < 4π`, and `θ : ℝ`, the heat-kernel regularized Wick-ordered
sine-Gordon interaction `sineGordonHeatAction m hm δ hδ β θ` converges in `L²(gffMeasure m hm)`
as `δ → 0⁺` to `V₀ ∈ L²(gffMeasure m hm)` with `‖V₀‖² = sineGordonHeatKernelInt m 0 β θ`. -/
theorem tendsto_sineGordonHeatAction_L2_subcritical {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    ∃ V₀ : Lp ℝ 2 (gffMeasure m hm),
      Tendsto (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds V₀) ∧
      ‖V₀‖ ^ 2 = sineGordonHeatKernelInt m 0 β θ := by
  let μ := gffMeasure m hm
  let V : ℝ → Lp ℝ 2 μ := fun δ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0
  have hnorm_sub : ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → 0 < δ₂ →
      ‖V δ₁ - V δ₂‖ ^ 2 = sineGordonHeatKernelInt m δ₁ β θ + sineGordonHeatKernelInt m δ₂ β θ -
        2 * sineGordonHeatKernelInt m ((δ₁ + δ₂) / 2) β θ := fun {δ₁ δ₂} hδ₁ hδ₂ => by
    dsimp only [V]; rw [dif_pos hδ₁, dif_pos hδ₂, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sineGordonHeatAction hm hδ₁ hδ₁ β θ, inner_sineGordonHeatAction hm hδ₂ hδ₂ β θ,
      inner_sineGordonHeatAction hm hδ₁ hδ₂ β θ,
      show (δ₁ + δ₁) / 2 = δ₁ by ring, show (δ₂ + δ₂) / 2 = δ₂ by ring]; ring
  have hI_lim := tendsto_sineGordonHeatKernelInt hm hβ θ
  have hcauchy : Cauchy (Filter.map V (nhdsWithin (0 : ℝ) (Set.Ioi 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨(nhdsWithin_Ioi_neBot le_rfl).map V, fun ε hε => ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp hI_lim (ε ^ 2 / 4) (by positivity)).mono fun δ hδ => by
        simpa [Real.dist_eq] using hδ)
    have hbd : ∀ δ : ℝ, 0 < δ → δ < r →
        |sineGordonHeatKernelInt m δ β θ - sineGordonHeatKernelInt m 0 β θ| < ε ^ 2 / 4 :=
      fun δ h0 hlt => hr ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]; exact hlt, h0⟩
    refine ⟨V '' Set.Ioo 0 r, Filter.image_mem_map (Ioo_mem_nhdsGT hr_pos), ?_⟩
    rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩
    have h1 := hbd δ₁ hδ₁.1 hδ₁.2
    have h2 := hbd δ₂ hδ₂.1 hδ₂.2
    have h3 := hbd ((δ₁ + δ₂) / 2) (by linarith [hδ₁.1, hδ₂.1]) (by linarith [hδ₁.2, hδ₂.2])
    have hsq : dist (V δ₁) (V δ₂) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, hnorm_sub hδ₁.1 hδ₂.1]
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2, (abs_lt.mp h3).1]
    nlinarith [dist_nonneg (x := V δ₁) (y := V δ₂)]
  obtain ⟨V₀, hV₀⟩ := CompleteSpace.complete hcauchy
  refine ⟨V₀, hV₀, ?_⟩
  have hnorm_lim : Tendsto (fun δ : ℝ => ‖V δ‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖V₀‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto V₀).comp hV₀
  have hnorm_eq : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖V δ‖ ^ 2 = sineGordonHeatKernelInt m δ β θ :=
    eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => by
      dsimp only [V]; rw [dif_pos hδ, ← real_inner_self_eq_norm_sq,
        inner_sineGordonHeatAction hm hδ hδ β θ, show (δ + δ) / 2 = δ by ring]
  exact tendsto_nhds_unique hnorm_lim (hI_lim.congr' (hnorm_eq.mono fun _ h => h.symm))

/-- Concrete subcritical non-vacuity sanity check (`m = 1, β = 1, θ = 0`, where `β² = 1 < 4π`). -/
theorem sineGordon_subcritical_nonvacuity_check :
    (1 : ℝ) ^ 2 < 4 * Real.pi ∧
    ∃ V₀ : Lp ℝ 2 (gffMeasure 1 zero_lt_one),
      Tendsto (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction 1 zero_lt_one δ hδ 1 0 else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds V₀) ∧
      0 < ‖V₀‖ ^ 2 := by
  have hβ : (1 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨V₀, hlim, hnorm⟩ := tendsto_sineGordonHeatAction_L2_subcritical zero_lt_one hβ 0
  refine ⟨hβ, V₀, hlim, ?_⟩
  rw [hnorm]; unfold sineGordonHeatKernelInt
  have hint_pos : 1 ≤ ∫ p in unitSquare ×ˢ unitSquare,
      (Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) +
        Real.cos (2 * 0) * Real.exp (-((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2))) := by
    have h1 : (1 : ℝ) = ∫ _p in unitSquare ×ˢ unitSquare, (1 : ℝ) := by
      rw [setIntegral_const, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp
    conv_lhs => rw [h1]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp))
      ((integrableOn_exp_beta_sq_unitGreenHeat zero_lt_one hβ).add (integrableOn_cos_exp_neg_unitGreenHeat 1 1 0))
      (measurableSet_unitSquare.prod measurableSet_unitSquare) fun p _ => ?_
    have hge1 : 1 ≤ Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) :=
      Real.one_le_exp (mul_nonneg (sq_nonneg _) (unitGreenHeat_nonneg 1 0 p.1 p.2))
    simp only [mul_zero, Real.cos_zero, one_mul]
    linarith [Real.exp_pos (-((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2))]
  exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hint_pos)

end

end SymmetryPhysics.QFT2D.Schwinger2D
