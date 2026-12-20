/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DFourierComplete

/-!
# Gaussian Integration by Parts (Stein's Lemma) for UV-Cutoff `φ⁴₂`

Establishes coordinate-wise Gaussian integration by parts on `gffMeasure m hm` and derives the
exact mode-by-mode Schwinger–Dyson identity for the UV-cutoff `φ⁴₂` Boltzmann weight
`exp (-lam * wickAction m N 4)` at every coupling `lam ≥ 0` and every power `p ≥ 1`:

1. **1D Gaussian Stein's lemma (`gaussianReal_stein_ibp`):** for `v ≠ 0` and any `C¹` function `H`
   with polynomially bounded `H` and `H'`, `∫ x, x * H x ∂N(0, v) = v * ∫ x, H' x ∂N(0, v)`.
2. **Coordinate-wise GFF Stein's lemma (`gffMeasure_stein_ibp_box2D`):** splits mode `j ∈ box2D N`
   from `(box2D N).erase j` via independence and Fubini to prove
   `∫ ω, ω j * F ω ∂μ_GFF = (gffEig m j)⁻¹ * ∫ ω, F' ω ∂μ_GFF`.
3. **Mode derivatives and UV-cutoff Schwinger–Dyson identity (`wickAction_four_cutoff_stein`):**
   computes `∂/∂ω_j wickSmeared m N 1 g = fourierCoeff2D g j` and
   `∂/∂ω_j wickAction m N 4 = 4 * wickSmeared m N 3 (fourierBasis2D j)`, yielding the exact
   cutoff Schwinger–Dyson identity for every `lam ≥ 0` and `p ≥ 1`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. 1D Gaussian Stein's Lemma -/

private lemma hasDerivAt_gaussianPDFReal_local {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have heq : gaussianPDFReal 0 v = fun t =>
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
    ext t; unfold gaussianPDFReal; simp only [sub_zero]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / (2 * (v : ℝ))) (-(x / (v : ℝ))) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (hsq.neg.div_const (2 * (v : ℝ))).congr_deriv (by field_simp [hvpos.ne'])
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  refine h2.congr_deriv ?_
  ring

private lemma tendsto_poly_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    Tendsto (fun x : ℝ => C * (1 + |x|) ^ d * gaussianPDFReal 0 v x) atTop (nhds 0) ∧
    Tendsto (fun x : ℝ => C * (1 + |x|) ^ d * gaussianPDFReal 0 v x) atBot (nhds 0) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c : ℝ := (2 * (v : ℝ))⁻¹
  have hc : 0 < c := by positivity
  set K : ℝ := C * (2 : ℝ) ^ d * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (((d + 1).factorial : ℝ) / c ^ (d + 1))
  have hbd : ∀ x : ℝ, 1 ≤ |x| → ‖C * (1 + |x|) ^ d * gaussianPDFReal 0 v x‖ ≤ K / x ^ 2 := fun x hx => by
    have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hxne : x ≠ 0 := abs_pos.mp hxpos
    have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    have h1x : (1 + |x|) ^ d ≤ (2 : ℝ) ^ d * (x ^ 2) ^ d := by
      have h1 : 1 + |x| ≤ 2 * x ^ 2 := by nlinarith [sq_abs x]
      exact (pow_le_pow_left₀ (by positivity) h1 d).trans_eq (mul_pow _ _ _)
    have hexp : Real.exp (-(c * x ^ 2)) ≤ ((d + 1).factorial : ℝ) / (c * x ^ 2) ^ (d + 1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ((d + 1).factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) (d + 1))]
    have hpdf : gaussianPDFReal 0 v x = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(c * x ^ 2)) := by
      unfold gaussianPDFReal; congr 2; simp only [c, sub_zero]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) (gaussianPDFReal_nonneg 0 v x)), hpdf]
    calc C * (1 + |x|) ^ d * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(c * x ^ 2)))
        ≤ C * ((2 : ℝ) ^ d * (x ^ 2) ^ d) * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            (((d + 1).factorial : ℝ) / (c * x ^ 2) ^ (d + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1x hC) (mul_le_mul_of_nonneg_left hexp (by positivity))
            (by positivity) (by positivity)
      _ = K / x ^ 2 := by
          simp only [K, mul_pow, pow_succ]; field_simp [hxne, hc.ne']
  have hsq_top : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hsq_bot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop :=
    (hsq_top.comp tendsto_neg_atBot_atTop).congr fun x => by simp
  refine ⟨squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; exact hbd x (by rwa [abs_of_nonneg (by linarith)]))
      (by simpa using (tendsto_const_nhds (x := K)).div_atTop hsq_top),
    squeeze_zero_norm' (by filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx; exact hbd x (by rw [abs_of_nonpos (by linarith)]; linarith))
      (by simpa using (tendsto_const_nhds (x := K)).div_atTop hsq_bot)⟩

private lemma integrable_one_add_abs_pow_gaussianReal (v : ℝ≥0) (d : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ d) (gaussianReal 0 v) := by
  cases d with
  | zero => simp
  | succ k =>
    have hpow : Integrable (fun x : ℝ => |x| ^ (k + 1)) (gaussianReal 0 v) := by
      simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ := 0) (v := v) (k + 1 : ℕ) (by simp)).integrable_norm_pow
        (by positivity)
    refine (((integrable_const (1 : ℝ)).add hpow).const_mul ((2 : ℝ) ^ (k + 1))).mono'
      ((continuous_const.add continuous_abs).pow (k + 1)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    rcases le_total (1 : ℝ) |x| with h | h
    · have h1 : (1 + |x|) ^ (k + 1) ≤ (2 * |x|) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have h1 : (1 + |x|) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      exact h1.trans (by nlinarith [pow_nonneg (abs_nonneg x) (k + 1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 1)])

private lemma integral_gaussianReal_eq_pdf {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal 0 v = ∫ x, gaussianPDFReal 0 v x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (Eventually.of_forall fun x => gaussianPDF_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), smul_eq_mul]

/-- **1D Gaussian Stein's Lemma:** for `v ≠ 0` and any `C¹` function `H` with polynomially bounded
`H` and `H'`, `∫ x, x * H x ∂N(0, v) = v * ∫ x, H' x ∂N(0, v)`. -/
theorem gaussianReal_stein_ibp {v : ℝ≥0} (hv : v ≠ 0) {H H' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt H (H' x) x) (hcont' : Continuous H')
    {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (hH_bd : ∀ x, |H x| ≤ C * (1 + |x|) ^ d) (hH'_bd : ∀ x, |H' x| ≤ C * (1 + |x|) ^ d) :
    ∫ x, x * H x ∂gaussianReal 0 v = (v : ℝ) * ∫ x, H' x ∂gaussianReal 0 v := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hpdf_int : ∀ (f : ℝ → ℝ), Continuous f → (∃ K ≥ 0, ∃ r : ℕ, ∀ x, |f x| ≤ K * (1 + |x|) ^ r) →
      Integrable (fun x => gaussianPDFReal 0 v x * f x) volume := by
    intro f hf ⟨K, hK, r, hbd⟩
    have hg : Integrable f (gaussianReal 0 v) :=
      ((integrable_one_add_abs_pow_gaussianReal v r).const_mul K).mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbd x)
    rw [gaussianReal_of_var_ne_zero 0 hv] at hg
    have hnn : gaussianPDF 0 v = fun x => ((Real.toNNReal (gaussianPDFReal 0 v x) : ℝ≥0) : ℝ≥0∞) := by
      ext x; simp [gaussianPDF, ENNReal.ofReal]
    rw [hnn, integrable_withDensity_iff_integrable_smul ((measurable_gaussianPDFReal 0 v).real_toNNReal)] at hg
    exact hg.congr (Eventually.of_forall fun x => by simp [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 v x)])
  have hint1 : Integrable (fun x => gaussianPDFReal 0 v x * H' x) volume :=
    hpdf_int H' hcont' ⟨C, hC, d, hH'_bd⟩
  have hint2 : Integrable (fun x => gaussianPDFReal 0 v x * (x * H x)) volume :=
    hpdf_int (fun x => x * H x) (continuous_id.mul hcont) ⟨C, hC, d + 1, fun x => by
      rw [abs_mul, pow_succ, ← mul_assoc]
      have h1 : |x| * (C * (1 + |x|) ^ d) ≤ C * (1 + |x|) ^ d * (1 + |x|) := by
        have hle : |x| ≤ 1 + |x| := by linarith
        nlinarith [mul_nonneg hC (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|) d)]
      exact (mul_le_mul_of_nonneg_left (hH_bd x) (abs_nonneg x)).trans h1⟩
  have hprod_deriv : ∀ x, HasDerivAt (fun t => gaussianPDFReal 0 v t * H t)
      (gaussianPDFReal 0 v x * H' x - (v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * (x * H x))) x := fun x =>
    ((hasDerivAt_gaussianPDFReal_local hv x).mul (hderiv x)).congr_deriv (by field_simp [hvpos.ne']; ring)
  have htend := tendsto_poly_mul_gaussianPDFReal_zero hv C hC d
  have htop : Tendsto (fun x => gaussianPDFReal 0 v x * H x) atTop (nhds 0) :=
    squeeze_zero_norm (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_bd x) (gaussianPDFReal_nonneg 0 v x)) htend.1
  have hbot : Tendsto (fun x => gaussianPDFReal 0 v x * H x) atBot (nhds 0) :=
    squeeze_zero_norm (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_bd x) (gaussianPDFReal_nonneg 0 v x)) htend.2
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv
    (hint1.sub (hint2.const_mul (v : ℝ)⁻¹)) hbot htop
  rw [sub_self, integral_sub hint1 (hint2.const_mul _), integral_const_mul, sub_eq_zero] at hftc
  rw [integral_gaussianReal_eq_pdf hv, integral_gaussianReal_eq_pdf hv]
  have hmul := congrArg ((v : ℝ) * ·) hftc.symm
  simp only [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul] at hmul
  simpa only [mul_assoc] using hmul

/-! ### 2. Coordinate-Wise GFF Stein's Lemma on `box2D N` -/

private def patchBox2D (N : ℕ) (j : ℤ × ℤ) (x : ℝ) (y : (box2D N).erase j → ℝ) : GFFSample :=
  fun k => if k = j then x else if hk : k ∈ (box2D N).erase j then y ⟨k, hk⟩ else 0

private lemma measurable_patchBox2D (N : ℕ) (j : ℤ × ℤ) :
    Measurable (fun p : ℝ × ((box2D N).erase j → ℝ) => patchBox2D N j p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold patchBox2D
  by_cases h1 : k = j
  · simp only [h1, ↓reduceIte]; exact measurable_fst
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k ∈ (box2D N).erase j
    · simp only [h2, ↓reduceDIte]; exact (measurable_pi_apply (⟨k, h2⟩ : {i // i ∈ (box2D N).erase j})).comp measurable_snd
    · simp only [h2, ↓reduceDIte]; exact measurable_const

private lemma patchBox2D_eq_update (N : ℕ) (j : ℤ × ℤ) (x : ℝ) (y : (box2D N).erase j → ℝ) :
    patchBox2D N j x y = Function.update (patchBox2D N j 0 y) j x := by
  ext k; unfold patchBox2D
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update, h]

private lemma patchBox2D_agree_on_box2D (N : ℕ) (j : ℤ × ℤ) (ω : GFFSample)
    (k : ℤ × ℤ) (hk : k ∈ box2D N) :
    patchBox2D N j (ω j) (fun i : (box2D N).erase j => ω i.1) k = ω k := by
  unfold patchBox2D
  by_cases h : k = j
  · subst h; simp
  · have hmem : k ∈ (box2D N).erase j := Finset.mem_erase.mpr ⟨h, hk⟩
    simp [h, hmem]

/-- **Coordinate-wise GFF Stein's Lemma on `box2D N`:** for any `j ∈ box2D N` and functions
`F, F'` depending only on `box2D N` with `∂/∂ω_j F = F'` and slicewise polynomial bounds,
`∫ ω, ω j * F ω ∂μ_GFF = (gffEig m j)⁻¹ * ∫ ω, F' ω ∂μ_GFF`. -/
theorem gffMeasure_stein_ibp_box2D (m : ℝ) (hm : 0 < m) (N : ℕ) {j : ℤ × ℤ} (_hj : j ∈ box2D N)
    {F F' : GFFSample → ℝ} (hF_meas : Measurable F) (hF'_meas : Measurable F')
    (hF_dep : ∀ ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → F ω₁ = F ω₂)
    (hF'_dep : ∀ ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → F' ω₁ = F' ω₂)
    (hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω j s)) (F' (Function.update ω j t)) t)
    (hcont' : ∀ ω, Continuous (fun t => F' (Function.update ω j t)))
    (hpoly : ∀ ω, ∃ C ≥ 0, ∃ d : ℕ, ∀ t,
      |F (Function.update ω j t)| ≤ C * (1 + |t|) ^ d ∧ |F' (Function.update ω j t)| ≤ C * (1 + |t|) ^ d)
    (hF_int : Integrable (fun ω => ω j * F ω) (gffMeasure m hm))
    (hF'_int : Integrable F' (gffMeasure m hm)) :
    ∫ ω, ω j * F ω ∂gffMeasure m hm = (gffEig m j)⁻¹ * ∫ ω, F' ω ∂gffMeasure m hm := by
  let μ := gffMeasure m hm
  let Y : GFFSample → ((box2D N).erase j → ℝ) := fun ω k => ω k.1
  have hY_meas : Measurable Y := measurable_pi_lambda _ fun k => measurable_pi_apply k.1
  have hind : IndepFun (fun ω : GFFSample => ω j) Y μ := by
    have hfin := (gff_iIndepFun m hm).indepFun_finset ({j} : Finset (ℤ × ℤ)) ((box2D N).erase j)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j _)) (fun _ => measurable_pi_apply _)
    exact hfin.comp (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩) measurable_id
  have hmap_prod : μ.map (fun ω => (ω j, Y ω)) =
      (gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y) := by
    rw [← gffMeasure_map_eval m hm j]
    exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable hY_meas.aemeasurable).mp hind
  have : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY_meas.aemeasurable
  let Φ : ℝ × ((box2D N).erase j → ℝ) → ℝ := fun p => p.1 * F (patchBox2D N j p.1 p.2)
  let Ψ : ℝ × ((box2D N).erase j → ℝ) → ℝ := fun p => F' (patchBox2D N j p.1 p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.mul (hF_meas.comp (measurable_patchBox2D N j))
  have hΨ_meas : Measurable Ψ := hF'_meas.comp (measurable_patchBox2D N j)
  have hΦ_eq : ∀ ω, Φ (ω j, Y ω) = ω j * F ω := fun ω => by
    simp only [Φ, Y]; congr 1; exact hF_dep _ _ (patchBox2D_agree_on_box2D N j ω)
  have hΨ_eq : ∀ ω, Ψ (ω j, Y ω) = F' ω := fun ω => hF'_dep _ _ (patchBox2D_agree_on_box2D N j ω)
  have hΦ_int_prod : Integrable Φ ((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by
    rw [← hmap_prod, integrable_map_measure hΦ_meas.aestronglyMeasurable
      ((measurable_pi_apply j).prodMk hY_meas).aemeasurable]
    exact hF_int.congr (Eventually.of_forall fun ω => (hΦ_eq ω).symm)
  have hΨ_int_prod : Integrable Ψ ((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by
    rw [← hmap_prod, integrable_map_measure hΨ_meas.aestronglyMeasurable
      ((measurable_pi_apply j).prodMk hY_meas).aemeasurable]
    exact hF'_int.congr (Eventually.of_forall fun ω => (hΨ_eq ω).symm)
  have hLHS : ∫ ω, ω j * F ω ∂μ = ∫ y, (∫ x, x * F (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) := by
    calc ∫ ω, ω j * F ω ∂μ = ∫ ω, Φ (ω j, Y ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω => (hΦ_eq ω).symm)
      _ = ∫ p, Φ p ∂(μ.map (fun ω => (ω j, Y ω))) :=
          (integral_map ((measurable_pi_apply j).prodMk hY_meas).aemeasurable hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ p, Φ p ∂((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by rw [hmap_prod]
      _ = ∫ y, (∫ x, x * F (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) :=
          integral_prod_symm Φ hΦ_int_prod
  have hRHS : ∫ ω, F' ω ∂μ = ∫ y, (∫ x, F' (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) := by
    calc ∫ ω, F' ω ∂μ = ∫ ω, Ψ (ω j, Y ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω => (hΨ_eq ω).symm)
      _ = ∫ p, Ψ p ∂(μ.map (fun ω => (ω j, Y ω))) :=
          (integral_map ((measurable_pi_apply j).prodMk hY_meas).aemeasurable hΨ_meas.aestronglyMeasurable).symm
      _ = ∫ p, Ψ p ∂((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by rw [hmap_prod]
      _ = ∫ y, (∫ x, F' (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) :=
          integral_prod_symm Ψ hΨ_int_prod
  rw [hLHS, hRHS, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let ω₀ := patchBox2D N j 0 y
  obtain ⟨C, hC, d, hbd⟩ := hpoly ω₀
  have h1d := gaussianReal_stein_ibp (v := gffModeVar m hm j) (gffModeVar_pos hm j).ne'
    (H := fun x => F (Function.update ω₀ j x)) (H' := fun x => F' (Function.update ω₀ j x))
    (hderiv ω₀) (hcont' ω₀) hC (fun x => (hbd x).1) (fun x => (hbd x).2)
  change ∫ x, x * F (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j) =
    (gffModeVar m hm j : ℝ) * ∫ x, F' (patchBox2D N j x y) ∂gaussianReal 0 (gffModeVar m hm j)
  simpa only [ω₀, ← patchBox2D_eq_update] using h1d

/-! ### 3. Mode Derivatives of Smeared Linear Fields and Quartic Wick Actions -/

theorem wickSmeared_one_eq_sum (m : ℝ) (N : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (_hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) (ω : GFFSample) :
    wickSmeared m N 1 g ω = ∑ k ∈ box2D N, ω k * fourierCoeff2D g k := by
  unfold wickSmeared gffCutoff fourierCoeff2D
  simp_rw [wickPoly_one, Finset.sum_mul]
  rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
    (f := fun k y => ω k * fourierBasis2D k y * g y) fun k _ =>
      (integrableOn_const (C := |ω k| * (Real.sqrt 2 * M)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (((continuous_fourierBasis2D k).measurable.const_mul (ω k)).mul hg_meas).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_fourierBasis2D_le k y) (hg_bd y hy)
            (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrew : (fun y => ω k * fourierBasis2D k y * g y) = fun y => ω k * (g y * fourierBasis2D k y) :=
    funext fun y => by ring
  rw [hrew, integral_const_mul]

theorem hasDerivAt_wickSmeared_one (m : ℝ) (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => wickSmeared m N 1 g (Function.update ω j s)) (fourierCoeff2D g j) t := by
  have heq : (fun s => wickSmeared m N 1 g (Function.update ω j s)) =
      fun s => s * fourierCoeff2D g j + ∑ k ∈ (box2D N).erase j, ω k * fourierCoeff2D g k := by
    ext s; rw [wickSmeared_one_eq_sum m N hg_meas hM hg_bd, ← Finset.add_sum_erase _ _ hj, Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [heq]
  simpa [one_mul] using ((hasDerivAt_id t).mul_const (fourierCoeff2D g j)).add_const
    (∑ k ∈ (box2D N).erase j, ω k * fourierCoeff2D g k)

private lemma gffCutoff_update_eq (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N) (ω : GFFSample) (s : ℝ) (y : ℝ × ℝ) :
    gffCutoff N (Function.update ω j s) y =
      (∑ k ∈ (box2D N).erase j, ω k * fourierBasis2D k y) + s * fourierBasis2D j y := by
  unfold gffCutoff
  rw [← Finset.add_sum_erase _ _ hj, Function.update_self, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Exact coordinate derivative `∂/∂ω_j (wickAction m N 4) = 4 * wickSmeared m N 3 (fourierBasis2D j)`
for every `j ∈ box2D N`. -/
theorem hasDerivAt_wickAction_four (m : ℝ) (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N)
    (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => wickAction m N 4 (Function.update ω j s))
      (4 * wickSmeared m N 3 (fourierBasis2D j) (Function.update ω j t)) t := by
  let A : ℝ × ℝ → ℝ := fun y => ∑ k ∈ (box2D N).erase j, ω k * fourierBasis2D k y
  let e : ℝ × ℝ → ℝ := fourierBasis2D j
  let v : ℝ := gffVar m N
  have hA_cont : Continuous A :=
    continuous_finsetSum _ fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k)
  have he_cont : Continuous e := continuous_fourierBasis2D j
  have hint_c : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f unitSquare volume := fun f hf =>
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let c0 : ℝ × ℝ → ℝ := fun y => A y ^ 4 - 6 * v * A y ^ 2 + 3 * v ^ 2
  let c1 : ℝ × ℝ → ℝ := fun y => 4 * (A y ^ 3 - 3 * v * A y) * e y
  let c2 : ℝ × ℝ → ℝ := fun y => 6 * (A y ^ 2 - v) * e y ^ 2
  let c3 : ℝ × ℝ → ℝ := fun y => 4 * A y * e y ^ 3
  let c4 : ℝ × ℝ → ℝ := fun y => e y ^ 4
  have hc0 : Continuous c0 := by fun_prop
  have hc1 : Continuous c1 := by fun_prop
  have hc2 : Continuous c2 := by fun_prop
  have hc3 : Continuous c3 := by fun_prop
  have hc4 : Continuous c4 := by fun_prop
  have hpoly_eq : ∀ s : ℝ, wickAction m N 4 (Function.update ω j s) =
      (∫ y in unitSquare, c0 y) + s * (∫ y in unitSquare, c1 y) + s ^ 2 * (∫ y in unitSquare, c2 y) +
      s ^ 3 * (∫ y in unitSquare, c3 y) + s ^ 4 * (∫ y in unitSquare, c4 y) := fun s => by
    unfold wickAction wickSmeared
    have hpt : (fun y => wickPoly 4 v (gffCutoff N (Function.update ω j s) y) * 1) =
        fun y => (((c0 y + s * c1 y) + s ^ 2 * c2 y) + s ^ 3 * c3 y) + s ^ 4 * c4 y := funext fun y => by
      rw [mul_one, wickPoly_four, gffCutoff_update_eq N hj]; dsimp only [A, e, c0, c1, c2, c3, c4]; ring
    have hi01 := integral_add (hint_c c0 hc0) ((hint_c c1 hc1).const_mul s)
    have hi02 := integral_add ((hint_c c0 hc0).add ((hint_c c1 hc1).const_mul s)) ((hint_c c2 hc2).const_mul (s ^ 2))
    have hi03 := integral_add (((hint_c c0 hc0).add ((hint_c c1 hc1).const_mul s)).add ((hint_c c2 hc2).const_mul (s ^ 2)))
      ((hint_c c3 hc3).const_mul (s ^ 3))
    have hi04 := integral_add ((((hint_c c0 hc0).add ((hint_c c1 hc1).const_mul s)).add ((hint_c c2 hc2).const_mul (s ^ 2))).add
      ((hint_c c3 hc3).const_mul (s ^ 3))) ((hint_c c4 hc4).const_mul (s ^ 4))
    simp only [Pi.add_apply, integral_const_mul] at hi01 hi02 hi03 hi04
    rw [hpt, hi04, hi03, hi02, hi01]
  have hder_eq : 4 * wickSmeared m N 3 e (Function.update ω j t) =
      (∫ y in unitSquare, c1 y) + 2 * t * (∫ y in unitSquare, c2 y) +
      3 * t ^ 2 * (∫ y in unitSquare, c3 y) + 4 * t ^ 3 * (∫ y in unitSquare, c4 y) := by
    unfold wickSmeared
    rw [← integral_const_mul]
    have hpt : (fun y => 4 * (wickPoly 3 v (gffCutoff N (Function.update ω j t) y) * e y)) =
        fun y => ((c1 y + (2 * t) * c2 y) + (3 * t ^ 2) * c3 y) + (4 * t ^ 3) * c4 y := funext fun y => by
      rw [wickPoly_three, gffCutoff_update_eq N hj]; dsimp only [A, e, c1, c2, c3, c4]; ring
    have hi12 := integral_add (hint_c c1 hc1) ((hint_c c2 hc2).const_mul (2 * t))
    have hi13 := integral_add ((hint_c c1 hc1).add ((hint_c c2 hc2).const_mul (2 * t))) ((hint_c c3 hc3).const_mul (3 * t ^ 2))
    have hi14 := integral_add (((hint_c c1 hc1).add ((hint_c c2 hc2).const_mul (2 * t))).add ((hint_c c3 hc3).const_mul (3 * t ^ 2)))
      ((hint_c c4 hc4).const_mul (4 * t ^ 3))
    simp only [Pi.add_apply, integral_const_mul] at hi12 hi13 hi14
    rw [hpt, hi14, hi13, hi12]
  rw [show (fun s => wickAction m N 4 (Function.update ω j s)) = _ from funext hpoly_eq, hder_eq]
  have hd1 := (hasDerivAt_id t).mul_const (∫ y in unitSquare, c1 y)
  have hd2 := (hasDerivAt_pow 2 t).mul_const (∫ y in unitSquare, c2 y)
  have hd3 := (hasDerivAt_pow 3 t).mul_const (∫ y in unitSquare, c3 y)
  have hd4 := (hasDerivAt_pow 4 t).mul_const (∫ y in unitSquare, c4 y)
  exact ((((hasDerivAt_const t (∫ y in unitSquare, c0 y)).add hd1).add hd2).add hd3).add hd4 |>.congr_deriv (by
    simp only [Nat.cast_ofNat]; ring)

/-! ### 4. Exact Mode-by-Mode UV-Cutoff Schwinger–Dyson Identity -/

private lemma wickSmeared_dep_box2D (m : ℝ) (N n : ℕ) (f : ℝ × ℝ → ℝ) {ω₁ ω₂ : GFFSample}
    (h : ∀ k ∈ box2D N, ω₁ k = ω₂ k) :
    wickSmeared m N n f ω₁ = wickSmeared m N n f ω₂ := by
  unfold wickSmeared gffCutoff
  congr 1; ext y; congr 2; exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

private lemma measurable_wickSmeared_local (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    Measurable (wickSmeared m N n f) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N n hf_meas hM hf_bd
  rw [show wickSmeared m N n f = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

private lemma abs_wickSmeared_update_le (m : ℝ) (N n : ℕ) (j : ℤ × ℤ) {f : ℝ × ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (ω : GFFSample) :
    ∃ K ≥ 0, ∀ t : ℝ, |wickSmeared m N n f (Function.update ω j t)| ≤ K * (1 + |t|) ^ n := by
  obtain ⟨C, hC, hb⟩ := wickPoly_bound n (gffVar m N)
  let R : ℝ := 1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|
  have hR : 1 ≤ R := by
    have : 0 ≤ Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| := mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  refine ⟨C * M * (Real.sqrt 2 * R) ^ n, by positivity, fun t => ?_⟩
  have hcut : ∀ y, |gffCutoff N (Function.update ω j t) y| ≤ Real.sqrt 2 * (∑ k ∈ box2D N, |ω k| + |t|) := fun y => by
    unfold gffCutoff
    calc |∑ k ∈ box2D N, Function.update ω j t k * fourierBasis2D k y|
        ≤ ∑ k ∈ box2D N, |Function.update ω j t k * fourierBasis2D k y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, |Function.update ω j t k| * Real.sqrt 2 := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k y) (abs_nonneg _)
      _ = Real.sqrt 2 * ∑ k ∈ box2D N, |Function.update ω j t k| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ Real.sqrt 2 * (∑ k ∈ box2D N, |ω k| + |t|) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            by_cases hj : j ∈ box2D N
            · rw [← Finset.add_sum_erase _ _ hj, Function.update_self, ← Finset.add_sum_erase (box2D N) (fun k => |ω k|) hj]
              have hrest : ∑ k ∈ (box2D N).erase j, |Function.update ω j t k| = ∑ k ∈ (box2D N).erase j, |ω k| :=
                Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
              rw [hrest]; linarith [abs_nonneg (ω j)]
            · have hrest : ∑ k ∈ box2D N, |Function.update ω j t k| = ∑ k ∈ box2D N, |ω k| :=
                Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (fun h => hj (by rwa [← h]))]
              rw [hrest]; linarith [abs_nonneg t]
  have h1t : ∀ y, 1 + |gffCutoff N (Function.update ω j t) y| ≤ Real.sqrt 2 * R * (1 + |t|) := fun y => by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : 1 + Real.sqrt 2 * (∑ k ∈ box2D N, |ω k| + |t|) ≤ Real.sqrt 2 * R * (1 + |t|) := by
      have heq : Real.sqrt 2 * (∑ k ∈ box2D N, |ω k| + |t|) = (R - 1) + Real.sqrt 2 * |t| := by simp only [R]; ring
      have hA : R ≤ Real.sqrt 2 * R := by nlinarith
      have hB : Real.sqrt 2 * |t| ≤ Real.sqrt 2 * R * |t| := by
        have := mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg 2)
        nlinarith [abs_nonneg t]
      nlinarith
    linarith [hcut y]
  have hpt : ∀ y ∈ unitSquare, |wickPoly n (gffVar m N) (gffCutoff N (Function.update ω j t) y) * f y| ≤
      C * M * (Real.sqrt 2 * R) ^ n * (1 + |t|) ^ n := fun y hy => by
    rw [abs_mul]
    calc |wickPoly n (gffVar m N) (gffCutoff N (Function.update ω j t) y)| * |f y|
        ≤ (C * (1 + |gffCutoff N (Function.update ω j t) y|) ^ n) * M :=
          mul_le_mul (hb _) (hf_bd y hy) (abs_nonneg _) (by positivity)
      _ ≤ (C * (Real.sqrt 2 * R * (1 + |t|)) ^ n) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h1t y) n) hC) hM
      _ = C * M * (Real.sqrt 2 * R) ^ n * (1 + |t|) ^ n := by rw [mul_pow]; ring
  calc |wickSmeared m N n f (Function.update ω j t)|
      ≤ ∫ y in unitSquare, |wickPoly n (gffVar m N) (gffCutoff N (Function.update ω j t) y) * f y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y in unitSquare, C * M * (Real.sqrt 2 * R) ^ n * (1 + |t|) ^ n := by
        by_cases hint : IntegrableOn (fun y => |wickPoly n (gffVar m N) (gffCutoff N (Function.update ω j t) y) * f y|) unitSquare volume
        · exact setIntegral_mono_on hint (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            measurableSet_unitSquare hpt
        · rw [integral_undef hint]
          exact setIntegral_nonneg measurableSet_unitSquare fun _ _ => by positivity
    _ = C * M * (Real.sqrt 2 * R) ^ n * (1 + |t|) ^ n := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul]

/-- **Exact UV-Cutoff Mode-by-Mode Schwinger–Dyson Identity:**
for every `m > 0`, `lam ≥ 0`, `N : ℕ`, `j ∈ box2D N`, `p ≥ 1`, and bounded measurable `g`:
```
gffEig m j * ∫ e^{-lam V_N} * ω_j * W_N(1, g)^p + 4 lam * ∫ e^{-lam V_N} * W_N(3, e_j) * W_N(1, g)^p
  = p * c_j(g) * ∫ e^{-lam V_N} * W_N(1, g)^{p - 1}.
``` -/
theorem wickAction_four_cutoff_stein (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N) {p : ℕ} (hp : 1 ≤ p)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    gffEig m j * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * ω j * (wickSmeared m N 1 g ω) ^ p ∂gffMeasure m hm +
      4 * lam * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * wickSmeared m N 3 (fourierBasis2D j) ω *
        (wickSmeared m N 1 g ω) ^ p ∂gffMeasure m hm =
    (p : ℝ) * fourierCoeff2D g j *
      ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * (wickSmeared m N 1 g ω) ^ (p - 1) ∂gffMeasure m hm := by
  let E : GFFSample → ℝ := fun ω => Real.exp (-lam * wickAction m N 4 ω)
  let W1 : GFFSample → ℝ := wickSmeared m N 1 g
  let W3 : GFFSample → ℝ := wickSmeared m N 3 (fourierBasis2D j)
  let F : GFFSample → ℝ := fun ω => E ω * (W1 ω) ^ p
  let F' : GFFSample → ℝ := fun ω =>
    (-4 * lam * W3 ω) * E ω * (W1 ω) ^ p + E ω * ((p : ℝ) * (W1 ω) ^ (p - 1) * fourierCoeff2D g j)
  have hE_bd : ∀ ω, 0 < E ω ∧ E ω ≤ Real.exp (6 * lam * (gffVar m N) ^ 2) := fun ω =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [wickAction_four_ge m N ω])⟩
  have hV_meas : Measurable (wickAction m N 4) :=
    measurable_wickSmeared_local m N 4 measurable_const zero_le_one (fun _ _ => by simp)
  have hE_meas : Measurable E := Real.continuous_exp.measurable.comp (hV_meas.const_mul (-lam))
  have hW1_meas : Measurable W1 := measurable_wickSmeared_local m N 1 hg_meas hM hg_bd
  have hW3_meas : Measurable W3 := measurable_wickSmeared_local m N 3
    (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y)
  have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E q (gffMeasure m hm) := fun q _ =>
    MemLp.of_bound hE_meas.aestronglyMeasurable (Real.exp (6 * lam * (gffVar m N) ^ 2))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hE_bd ω).1]; exact (hE_bd ω).2)
  have hW1_mem : ∀ r : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (W1 ω) ^ r) q (gffMeasure m hm) := fun r =>
    memLp_pow_of_memLp_all (memLp_wickSmeared m hm N 1 hg_meas hM hg_bd) r
  have hW3_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp W3 q (gffMeasure m hm) :=
    memLp_wickSmeared m hm N 3 (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2)
      (fun y _ => abs_fourierBasis2D_le j y)
  have hint_E_W3_W1p : Integrable (fun ω => E ω * W3 ω * (W1 ω) ^ p) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem hW3_mem q hq) (hW1_mem p) 1 (by simp))
  have hint_E_W1pm1 : Integrable (fun ω => E ω * (W1 ω) ^ (p - 1)) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all hE_mem (hW1_mem (p - 1)) 1 (by simp))
  have hint_j_F : Integrable (fun ω => ω j * F ω) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (memLp_gff_eval m hm j) (fun q hq => memLp_mul_of_all hE_mem (hW1_mem p) q hq) 1 (by simp))
  have hint_F' : Integrable F' (gffMeasure m hm) := by
    have h1 : Integrable (fun ω => (-4 * lam) * (E ω * W3 ω * (W1 ω) ^ p)) (gffMeasure m hm) :=
      hint_E_W3_W1p.const_mul (-4 * lam)
    have h2 : Integrable (fun ω => ((p : ℝ) * fourierCoeff2D g j) * (E ω * (W1 ω) ^ (p - 1))) (gffMeasure m hm) :=
      hint_E_W1pm1.const_mul ((p : ℝ) * fourierCoeff2D g j)
    exact (h1.add h2).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply, F']; ring)
  have hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω j s)) (F' (Function.update ω j t)) t := fun ω t => by
    have hdE : HasDerivAt (fun s => E (Function.update ω j s))
        ((-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t)) t := by
      have h1 := ((hasDerivAt_wickAction_four m N hj ω t).const_mul (-lam)).exp
      exact h1.congr_deriv (by ring)
    have hdW1p : HasDerivAt (fun s => (W1 (Function.update ω j s)) ^ p)
        ((p : ℝ) * (W1 (Function.update ω j t)) ^ (p - 1) * fourierCoeff2D g j) t :=
      (hasDerivAt_pow p (W1 (Function.update ω j t))).comp t (hasDerivAt_wickSmeared_one m N hj hg_meas hM hg_bd ω t)
    exact (hdE.mul hdW1p).congr_deriv (by simp only [F'])
  have hcont_W1 : ∀ ω, Continuous (fun s => W1 (Function.update ω j s)) := fun ω =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_wickSmeared_one m N hj hg_meas hM hg_bd ω t).continuousAt
  have hcont_V : ∀ ω, Continuous (fun s => wickAction m N 4 (Function.update ω j s)) := fun ω =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_wickAction_four m N hj ω t).continuousAt
  have hcont_W3 : ∀ ω, Continuous (fun s => W3 (Function.update ω j s)) := fun ω => by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N 3 (continuous_fourierBasis2D j).measurable
      (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y)
    have hrew : (fun s => W3 (Function.update ω j s)) =
        fun s => ∑ α ∈ I, c α * ∏ k : box2D N, (Function.update ω j s k.1) ^ (α k) :=
      funext fun s => he (Function.update ω j s)
    rw [hrew]
    refine continuous_finsetSum I fun α _ => continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkj : k.1 = j
    · simp only [hkj, Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hkj]; exact continuous_const
  have hcont' : ∀ ω, Continuous (fun s => F' (Function.update ω j s)) := fun ω => by
    have hE_c : Continuous (fun s => E (Function.update ω j s)) :=
      Real.continuous_exp.comp ((continuous_const (y := -lam)).mul (hcont_V ω))
    have h1 : Continuous (fun s => (-4 * lam * W3 (Function.update ω j s)) * E (Function.update ω j s) *
        (W1 (Function.update ω j s)) ^ p) :=
      (((continuous_const (y := -4 * lam)).mul (hcont_W3 ω)).mul hE_c).mul ((hcont_W1 ω).pow p)
    have h2 : Continuous (fun s => E (Function.update ω j s) *
        ((p : ℝ) * (W1 (Function.update ω j s)) ^ (p - 1) * fourierCoeff2D g j)) :=
      hE_c.mul (((continuous_const (y := (p : ℝ))).mul ((hcont_W1 ω).pow (p - 1))).mul continuous_const)
    exact h1.add h2
  have hpoly : ∀ ω, ∃ C ≥ 0, ∃ d : ℕ, ∀ t,
      |F (Function.update ω j t)| ≤ C * (1 + |t|) ^ d ∧ |F' (Function.update ω j t)| ≤ C * (1 + |t|) ^ d := fun ω => by
    obtain ⟨K1, hK1, hbd1⟩ := abs_wickSmeared_update_le m N 1 j hM hg_bd ω
    obtain ⟨K3, hK3, hbd3⟩ := abs_wickSmeared_update_le m N 3 j (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y) ω
    let B : ℝ := Real.exp (6 * lam * (gffVar m N) ^ 2)
    have hB : 0 ≤ B := (Real.exp_pos _).le
    let C : ℝ := B * K1 ^ p + 4 * lam * B * K3 * K1 ^ p + B * (p : ℝ) * |fourierCoeff2D g j| * K1 ^ (p - 1)
    refine ⟨C, by positivity, p + 3, fun t => ?_⟩
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hpow_le : ∀ a b : ℕ, a ≤ b → (1 + |t|) ^ a ≤ (1 + |t|) ^ b := fun a b hab => pow_le_pow_right₀ h1t hab
    have hw1p : |W1 (Function.update ω j t)| ^ p ≤ K1 ^ p * (1 + |t|) ^ p := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbd1 t) p; rwa [mul_pow, pow_one] at h
    have hw1pm1 : |W1 (Function.update ω j t)| ^ (p - 1) ≤ K1 ^ (p - 1) * (1 + |t|) ^ (p - 1) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbd1 t) (p - 1); rwa [mul_pow, pow_one] at h
    have hF_t : |F (Function.update ω j t)| ≤ B * K1 ^ p * (1 + |t|) ^ (p + 3) := by
      simp only [F]; rw [abs_mul, abs_of_pos (hE_bd _).1, abs_pow]
      calc E (Function.update ω j t) * |W1 (Function.update ω j t)| ^ p
          ≤ B * (K1 ^ p * (1 + |t|) ^ p) := mul_le_mul (hE_bd _).2 hw1p (by positivity) hB
        _ ≤ B * (K1 ^ p * (1 + |t|) ^ (p + 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le p (p + 3) (by omega)) (by positivity)) hB
        _ = B * K1 ^ p * (1 + |t|) ^ (p + 3) := by ring
    have hF'_t : |F' (Function.update ω j t)| ≤
        (4 * lam * B * K3 * K1 ^ p + B * (p : ℝ) * |fourierCoeff2D g j| * K1 ^ (p - 1)) * (1 + |t|) ^ (p + 3) := by
      simp only [F']
      refine (abs_add_le _ _).trans ?_
      have ht1 : |(-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t) * (W1 (Function.update ω j t)) ^ p| ≤
          4 * lam * B * K3 * K1 ^ p * (1 + |t|) ^ (p + 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg hlam, abs_of_pos (hE_bd _).1, abs_pow]
        calc 4 * lam * |W3 (Function.update ω j t)| * E (Function.update ω j t) * |W1 (Function.update ω j t)| ^ p
            ≤ 4 * lam * (K3 * (1 + |t|) ^ 3) * B * (K1 ^ p * (1 + |t|) ^ p) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd3 t) (by positivity)) (hE_bd _).2
                (hE_bd _).1.le (by positivity)) hw1p (by positivity) (by positivity)
          _ = 4 * lam * B * K3 * K1 ^ p * (1 + |t|) ^ (p + 3) := by rw [pow_add]; ring
      have ht2 : |E (Function.update ω j t) * ((p : ℝ) * (W1 (Function.update ω j t)) ^ (p - 1) * fourierCoeff2D g j)| ≤
          B * (p : ℝ) * |fourierCoeff2D g j| * K1 ^ (p - 1) * (1 + |t|) ^ (p + 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hE_bd _).1, abs_of_nonneg (Nat.cast_nonneg p), abs_pow]
        calc E (Function.update ω j t) * ((p : ℝ) * |W1 (Function.update ω j t)| ^ (p - 1) * |fourierCoeff2D g j|)
            ≤ B * ((p : ℝ) * (K1 ^ (p - 1) * (1 + |t|) ^ (p - 1)) * |fourierCoeff2D g j|) :=
              mul_le_mul (hE_bd _).2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1pm1 (Nat.cast_nonneg p))
                (abs_nonneg _)) (by positivity) hB
          _ ≤ B * ((p : ℝ) * (K1 ^ (p - 1) * (1 + |t|) ^ (p + 3)) * |fourierCoeff2D g j|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hpow_le (p - 1) (p + 3) (by omega)) (by positivity)) (Nat.cast_nonneg p))
                (abs_nonneg _)) hB
          _ = B * (p : ℝ) * |fourierCoeff2D g j| * K1 ^ (p - 1) * (1 + |t|) ^ (p + 3) := by ring
      linarith
    exact ⟨hF_t.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [show 0 ≤ 4 * lam * B * K3 * K1 ^ p + B * (p : ℝ) * |fourierCoeff2D g j| * K1 ^ (p - 1) by positivity]) (by positivity)),
      hF'_t.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [show 0 ≤ B * K1 ^ p by positivity]) (by positivity))⟩
  have hstein := gffMeasure_stein_ibp_box2D m hm N hj (F := F) (F' := F')
    (hE_meas.mul (hW1_meas.pow_const p))
    (((hW3_meas.const_mul (-4 * lam)).mul hE_meas).mul (hW1_meas.pow_const p) |>.add
      (hE_meas.mul (((hW1_meas.pow_const (p - 1)).const_mul (p : ℝ)).mul_const (fourierCoeff2D g j))))
    (fun ω₁ ω₂ h => by simp only [F, E, W1, wickAction]; rw [wickSmeared_dep_box2D m N 4 _ h, wickSmeared_dep_box2D m N 1 _ h])
    (fun ω₁ ω₂ h => by simp only [F', E, W1, W3, wickAction]; rw [wickSmeared_dep_box2D m N 4 _ h, wickSmeared_dep_box2D m N 1 _ h, wickSmeared_dep_box2D m N 3 _ h])
    hderiv hcont' hpoly hint_j_F hint_F'
  have hF'_int_eq : ∫ ω, F' ω ∂gffMeasure m hm =
      (-4 * lam) * (∫ ω, E ω * W3 ω * (W1 ω) ^ p ∂gffMeasure m hm) +
      ((p : ℝ) * fourierCoeff2D g j) * (∫ ω, E ω * (W1 ω) ^ (p - 1) ∂gffMeasure m hm) := by
    have hrew : F' = fun ω => (-4 * lam) * (E ω * W3 ω * (W1 ω) ^ p) +
        ((p : ℝ) * fourierCoeff2D g j) * (E ω * (W1 ω) ^ (p - 1)) := funext fun ω => by simp only [F']; ring
    rw [hrew, integral_add (hint_E_W3_W1p.const_mul _) (hint_E_W1pm1.const_mul _),
      integral_const_mul, integral_const_mul]
  have hLHS_eq : ∫ ω, ω j * F ω ∂gffMeasure m hm =
      ∫ ω, E ω * ω j * (W1 ω) ^ p ∂gffMeasure m hm :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [F]; ring)
  rw [hLHS_eq, hF'_int_eq] at hstein
  have heig : gffEig m j ≠ 0 := (gffEig_pos hm j).ne'
  have hmul := congrArg (gffEig m j * ·) hstein
  simp only [← mul_assoc, mul_inv_cancel₀ heig, one_mul] at hmul
  linarith

end

end EverythingIsALie.Bridge.Phi42D
