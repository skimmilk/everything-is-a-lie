/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerSineGordonUV

/-!
# Cutoff Monotonicity, Subcritical Uniform `L²` Bound & Mode-Tail Estimate for 2D Sine–Gordon

Establishes the exact momentum-conserving Taylor-positivity identities, UV-regulator monotonicity,
uniform subcritical `β² < 4π` `L²` bound, and uniform `O(1/π⁴)` mode-truncation tail bound for
the heat-kernel and Fourier-mode regularized sine–Gordon interaction on `T²`:

1. **Convolution-sum positivity (`integral_heatCov_pow_eq_convSum`,
   `integral_sineGordonHeatCutoff_sq_eq_tsum`):** expresses `∫_{T² × T²} (heatCov m δ N)^d` as a
   nonnegative momentum-conserving sum and expands `𝔼[V_{δ, N}²]` as a convergent series of
   nonnegative terms for every `θ ∈ ℝ`.
2. **Cutoff monotonicity & subcritical uniform bound
   (`integral_sineGordonHeatCutoff_sq_anti_delta`, `integral_sineGordonHeatCutoff_sq_mono_N`,
   `integral_sineGordonActionCutoff_sq_le_subcritical`):** proves antitonicity in `δ ≥ 0`,
   monotonicity in `N`, and the sharp uniform bound
   `𝔼[(sineGordonActionCutoff m N β θ)²] ≤ sineGordonHeatKernelInt m 0 β θ` for all `β² < 4π`
   and all `N : ℕ`.
3. **Uniform `O(1/π⁴)` mode-tail bound (`abs_unitGreenHeat_sub_heatCov_le`):** proves
   `|unitGreenHeat m (N⁻²) x y - heatCov m (N⁻²) N x y| ≤ 1 / π⁴` uniformly for all `m > 0`,
   `N ≥ 1`, and `x, y ∈ ℝ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-! ### 1. Exact Convolution-Sum Positivity & Cutoff Monotonicity -/

private lemma heatCov_ofReal_eq_cexp_local (m δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    (heatCov m δ N x y : ℂ) =
      ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig m q) * (gffEig m q)⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 : ℂ) * (x.1 - y.1) + (q.2 : ℂ) * (x.2 - y.2))) := by
  have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ q ∈ box2D N, F (-q) = ∑ q ∈ box2D N, F q := fun F =>
    Finset.sum_nbij (fun q => -q) (fun _ hq => neg_mem_box2D hq)
      (fun _ _ _ _ h => neg_inj.mp h) (fun q hq => ⟨-q, neg_mem_box2D hq, neg_neg q⟩) (fun _ _ => rfl)
  have h2 : (2 : ℂ) * (heatCov m δ N x y : ℂ) =
      (2 : ℂ) * ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig m q) * (gffEig m q)⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 : ℂ) * (x.1 - y.1) + (q.2 : ℂ) * (x.2 - y.2))) := by
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [show (heatCov m δ N x y : ℂ) =
      ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig m (-q)) * (gffEig m (-q))⁻¹ *
        fourierBasis2D (-q) x * fourierBasis2D (-q) y : ℝ) : ℂ) by
      unfold heatCov; push_cast; exact (hneg _).symm]
    conv_rhs => rhs; rw [← hneg]
    unfold heatCov; push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gffEig_neg]
    set θ : ℝ := 2 * Real.pi * ((q.1 : ℝ) * (x.1 - y.1) + (q.2 : ℝ) * (x.2 - y.2))
    have h1 : 2 * Real.pi * Complex.I * ((q.1 : ℂ) * (x.1 - y.1) + (q.2 : ℂ) * (x.2 - y.2)) =
        (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
    have h2' : 2 * Real.pi * Complex.I * (((-q).1 : ℂ) * (x.1 - y.1) + ((-q).2 : ℂ) * (x.2 - y.2)) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
      simp only [θ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; push_cast; ring
    have hpair_r : fourierBasis2D q x * fourierBasis2D q y +
        fourierBasis2D (-q) x * fourierBasis2D (-q) y = 2 * Real.cos θ := by
      have hp := fourierBasis2D_pair_mul q x y
      have hnegθ : 2 * Real.pi * (((-q).1 : ℝ) * (x.1 - y.1) + ((-q).2 : ℝ) * (x.2 - y.2)) = -θ := by
        simp only [θ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
      rw [hnegθ, Real.cos_neg] at hp; linarith
    have hpair : (fourierBasis2D q x : ℂ) * (fourierBasis2D q y : ℂ) +
        (fourierBasis2D (-q) x : ℂ) * (fourierBasis2D (-q) y : ℂ) = (2 : ℂ) * Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_cos]; exact_mod_cast hpair_r
    rw [h1, h2', Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    linear_combination Complex.exp (-↑δ * ↑(gffEig m q)) * (↑(gffEig m q))⁻¹ * hpair
  exact mul_left_cancel₀ two_ne_zero h2

/-- Exact momentum-conserving convolution-sum representation of `∫_{T² × T²} (heatCov m δ N)^d`. -/
theorem integral_heatCov_pow_eq_convSum (m δ : ℝ) (N d : ℕ) :
    ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
        if (∑ i : Fin d, g i) = (0, 0) then
          ∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹
        else 0 := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (heatCov m δ N p.1 p.2) ^ d) :=
    (continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k).comp continuous_snd))).pow d
  have hint : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (heatCov m δ N p.1 p.2) ^ d)
      (unitSquare ×ˢ unitSquare) volume :=
    hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hC : ((∫ x in unitSquare, ∫ y in unitSquare, (heatCov m δ N x y) ^ d : ℝ) : ℂ) =
      ((∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
        if (∑ i : Fin d, g i) = (0, 0) then
          ∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹
        else 0 : ℝ) : ℂ) := by
    have hc_eq : ∀ x y : ℝ × ℝ, (((heatCov m δ N x y) ^ d : ℝ) : ℂ) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
          ((∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2)) *
             Complex.exp (2 * Real.pi * Complex.I *
                (((-(∑ i, g i)).1 : ℂ) * y.1 + ((-(∑ i, g i)).2 : ℂ) * y.2))) := fun x y => by
      rw [Complex.ofReal_pow, heatCov_ofReal_eq_cexp_local, Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, ← Complex.exp_add]
      congr 2
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum]; push_cast; ring
    have hcexp_int : ∀ K : ℤ × ℤ, IntegrableOn (fun z : ℝ × ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * z.1 + (K.2 : ℂ) * z.2)))
        unitSquare volume := fun K =>
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hofR2 : ((∫ x in unitSquare, ∫ y in unitSquare, (heatCov m δ N x y) ^ d : ℝ) : ℂ) =
        ∫ x in unitSquare, ((∫ y in unitSquare, (heatCov m δ N x y) ^ d : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    have hinner : ∀ x : ℝ × ℝ, ((∫ y in unitSquare, (heatCov m δ N x y) ^ d : ℝ) : ℂ) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
          ((∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2)) *
              (if -(∑ i, g i) = (0, 0) then (1 : ℂ) else 0)) := fun x => by
      have hofR1 : ((∫ y in unitSquare, (heatCov m δ N x y) ^ d : ℝ) : ℂ) =
          ∫ y in unitSquare, (((heatCov m δ N x y) ^ d : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hofR1]
      simp_rw [hc_eq x]
      rw [integral_finsetSum _ fun g _ => ((hcexp_int (-(∑ i, g i))).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [integral_const_mul, integral_const_mul, integral_unitSquare_cexp]
    rw [hofR2]
    simp_rw [hinner]
    rw [integral_finsetSum _ fun g _ => ((hcexp_int (∑ i, g i)).mul_const _).const_mul _,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_const_mul, integral_mul_const, integral_unitSquare_cexp]
    by_cases h0 : (∑ i : Fin d, g i) = (0, 0)
    · simp [h0]
    · simp [h0]
  exact Complex.ofReal_injective hC

private lemma cos_parity_weight_bounds (θ : ℝ) (d : ℕ) :
    0 ≤ (1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2 ∧
      (1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2 ≤ 1 := by
  have hc := abs_le.mp (Real.abs_cos_le_one (2 * θ))
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, Even.neg_one_pow (even_two_mul k)]; constructor <;> linarith
  · rw [Odd.neg_one_pow ⟨k, rfl⟩]; constructor <;> linarith

/-- Exact nonnegative Taylor series for the UV-cutoff sine–Gordon second moment `𝔼[V_{δ, N}²]`. -/
theorem integral_sineGordonHeatCutoff_sq_eq_tsum {m : ℝ} (hm : 0 < m) (δ : ℝ) (N : ℕ) (β θ : ℝ) :
    ∫ ω, (sineGordonHeatCutoff m δ N β θ ω) ^ 2 ∂gffMeasure m hm =
      ∑' d : ℕ, ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) *
        ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d := by
  have hsq : (fun ω => (sineGordonHeatCutoff m δ N β θ ω) ^ 2) =
      fun ω => sineGordonHeatCutoff m δ N β θ ω * sineGordonHeatCutoff m δ N β θ ω :=
    funext fun ω => sq _
  rw [hsq, integral_sineGordonHeatCutoff_mul hm δ δ le_rfl β θ, show (δ + δ) / 2 = δ by ring]
  let C : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => heatCov m δ N p.1 p.2
  let M : ℝ := 2 * ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
  have hC_bd : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), |C p| ≤ M := fun p => by
    dsimp [C, heatCov]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc |∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ *
            fourierBasis2D k p.1 * fourierBasis2D k p.2|
        ≤ ∑ k ∈ box2D N, |Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ *
            fourierBasis2D k p.1 * fourierBasis2D k p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) :=
          Finset.sum_le_sum fun k _ => by
            have hc_nn : 0 ≤ Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
              mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
            have h1 := mul_le_mul (abs_fourierBasis2D_le k p.1) (abs_fourierBasis2D_le k p.2)
              (abs_nonneg _) (Real.sqrt_nonneg _)
            rw [hsq2] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
            linarith
      _ = M := (Finset.mul_sum _ _ _).symm
  let F : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun d p =>
    ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) * (C p) ^ d
  have hC_cont : Continuous C :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k).comp continuous_snd))
  have hvol : volume (unitSquare ×ˢ unitSquare) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one]
  have hF_int : ∀ d : ℕ, Integrable (F d) (volume.restrict (unitSquare ×ˢ unitSquare)) := fun d =>
    (continuous_const.mul (hC_cont.pow d)).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hF_sum : Summable fun d : ℕ => ∫ p in unitSquare ×ˢ unitSquare, ‖F d p‖ := by
    have hexp : Summable fun d : ℕ => (β ^ 2 * M) ^ d / (d.factorial : ℝ) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using (NormedSpace.expSeries_div_hasSum_exp (β ^ 2 * M)).summable
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun d => ?_) hexp
    have hpt : ∀ p, ‖F d p‖ ≤ (β ^ 2 * M) ^ d / (d.factorial : ℝ) := fun p => by
      change |((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) * (C p) ^ d| ≤ _
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (β ^ 2) ^ d / (d.factorial : ℝ)),
        abs_of_nonneg (cos_parity_weight_bounds θ d).1, abs_pow, mul_pow, mul_div_right_comm]
      calc ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) * |C p| ^ d
          ≤ ((β ^ 2) ^ d / (d.factorial : ℝ)) * 1 * M ^ d := by
            gcongr; exact (cos_parity_weight_bounds θ d).2; exact hC_bd p
        _ = (β ^ 2) ^ d / (d.factorial : ℝ) * M ^ d := by ring
    calc ∫ p in unitSquare ×ˢ unitSquare, ‖F d p‖
        ≤ ∫ _p in unitSquare ×ˢ unitSquare, ((β ^ 2 * M) ^ d / (d.factorial : ℝ)) :=
          integral_mono (hF_int d).norm (integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)) hpt
      _ = (β ^ 2 * M) ^ d / (d.factorial : ℝ) := by
          rw [setIntegral_const, Measure.real_def, hvol]; simp
  have htsum := (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hpt_sum : ∀ p, (∑' d : ℕ, F d p) =
      (1 / 2) * (Real.exp (β ^ 2 * C p) + Real.cos (2 * θ) * Real.exp (-(β ^ 2 * C p))) := fun p => by
    have hs1 : HasSum (fun d : ℕ => (β ^ 2 * C p) ^ d / (d.factorial : ℝ)) (Real.exp (β ^ 2 * C p)) := by
      simpa [div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (β ^ 2 * C p)
    have hs2 : HasSum (fun d : ℕ => (-(β ^ 2 * C p)) ^ d / (d.factorial : ℝ)) (Real.exp (-(β ^ 2 * C p))) := by
      simpa [div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (-(β ^ 2 * C p))
    have hcomb := (hs1.add (hs2.mul_left (Real.cos (2 * θ)))).mul_left (1 / 2)
    have hterm : ∀ d : ℕ, (1 / 2) * ((β ^ 2 * C p) ^ d / (d.factorial : ℝ) +
        Real.cos (2 * θ) * ((-(β ^ 2 * C p)) ^ d / (d.factorial : ℝ))) = F d p := fun d => by
      dsimp [F]
      rw [show -(β ^ 2 * C p) = (-1 : ℝ) * (β ^ 2 * C p) by ring, mul_pow, mul_pow]
      ring
    exact (hcomb.congr_fun fun d => by rw [← hterm d]).tsum_eq
  rw [← integral_const_mul]
  have hrew : (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (1 / 2) * (Real.exp (β ^ 2 * heatCov m δ N p.1 p.2) +
        Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m δ N p.1 p.2)))) =
      fun p => ∑' d : ℕ, F d p := funext fun p => (hpt_sum p).symm
  rw [hrew, ← htsum]
  refine tsum_congr fun d => ?_
  dsimp [F]; rw [integral_const_mul]

/-- Antitonicity in the heat-kernel UV regulator `δ`: for `δ₁ ≤ δ₂`, `𝔼[V_{δ₂, N}²] ≤ 𝔼[V_{δ₁, N}²]`. -/
theorem integral_sineGordonHeatCutoff_sq_anti_delta {m : ℝ} (hm : 0 < m) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (N : ℕ) (β θ : ℝ) :
    ∫ ω, (sineGordonHeatCutoff m δ₂ N β θ ω) ^ 2 ∂gffMeasure m hm ≤
      ∫ ω, (sineGordonHeatCutoff m δ₁ N β θ ω) ^ 2 ∂gffMeasure m hm := by
  rw [integral_sineGordonHeatCutoff_sq_eq_tsum hm δ₂ N β θ,
    integral_sineGordonHeatCutoff_sq_eq_tsum hm δ₁ N β θ]
  have hcoeff_nn : ∀ d : ℕ, 0 ≤ ((β ^ 2) ^ d / (d.factorial : ℝ)) *
      ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) := fun d =>
    mul_nonneg (by positivity) (cos_parity_weight_bounds θ d).1
  have hpow_le : ∀ d : ℕ,
      ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ₂ N p.1 p.2) ^ d ≤
        ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ₁ N p.1 p.2) ^ d := fun d => by
    rw [integral_heatCov_pow_eq_convSum, integral_heatCov_pow_eq_convSum]
    refine Finset.sum_le_sum fun g _ => ?_
    split_ifs
    · refine Finset.prod_le_prod (fun i _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm _).le))
        (fun i _ => mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [gffEig_pos hm (g i)])) (inv_nonneg.mpr (gffEig_pos hm _).le))
    · exact le_rfl
  have hsum : ∀ δ : ℝ, Summable (fun d : ℕ =>
      ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) *
        ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d) := fun δ => by
    let M : ℝ := 2 * ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
    have hexp : Summable fun d : ℕ => (β ^ 2 * M) ^ d / (d.factorial : ℝ) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using (NormedSpace.expSeries_div_hasSum_exp (β ^ 2 * M)).summable
    have hI_nn : ∀ d : ℕ, 0 ≤ ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d := fun d => by
      rw [integral_heatCov_pow_eq_convSum]
      exact Finset.sum_nonneg fun g _ => by
        split_ifs
        · exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm _).le)
        · exact le_rfl
    refine Summable.of_nonneg_of_le (fun d => mul_nonneg (hcoeff_nn d) (hI_nn d)) (fun d => ?_) hexp
    have hI_le : ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d ≤ M ^ d := by
      rw [integral_heatCov_pow_eq_convSum]
      have hS_nn : 0 ≤ ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
      calc ∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
            (if (∑ i : Fin d, g i) = (0, 0) then
              ∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹ else 0)
          ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin d => box2D N),
            ∏ i : Fin d, Real.exp (-δ * gffEig m (g i)) * (gffEig m (g i))⁻¹ :=
            Finset.sum_le_sum fun g _ => by
              split_ifs
              · exact le_rfl
              · exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm _).le)
        _ = (∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) ^ d := by
            rw [Finset.sum_pow']
        _ ≤ M ^ d := pow_le_pow_left₀ hS_nn (by dsimp [M]; linarith) d
    calc ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) *
          ∫ p in unitSquare ×ˢ unitSquare, (heatCov m δ N p.1 p.2) ^ d
        ≤ ((β ^ 2) ^ d / (d.factorial : ℝ)) * 1 * M ^ d := by
          have h1 : ((β ^ 2) ^ d / (d.factorial : ℝ)) * ((1 + (-1 : ℝ) ^ d * Real.cos (2 * θ)) / 2) ≤
              ((β ^ 2) ^ d / (d.factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (cos_parity_weight_bounds θ d).2 (by positivity)
          exact mul_le_mul h1 hI_le (hI_nn d) (by positivity)
      _ = (β ^ 2 * M) ^ d / (d.factorial : ℝ) := by rw [mul_pow]; ring
  exact (hsum δ₂).tsum_le_tsum (fun d => mul_le_mul_of_nonneg_left (hpow_le d) (hcoeff_nn d)) (hsum δ₁)

/-- Monotonicity in the Fourier mode cutoff `N`: for `N₁ ≤ N₂`, `𝔼[V_{δ, N₁}²] ≤ 𝔼[V_{δ, N₂}²]`. -/
theorem integral_sineGordonHeatCutoff_sq_mono_N {m : ℝ} (hm : 0 < m) (δ : ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (β θ : ℝ) :
    ∫ ω, (sineGordonHeatCutoff m δ N₁ β θ ω) ^ 2 ∂gffMeasure m hm ≤
      ∫ ω, (sineGordonHeatCutoff m δ N₂ β θ ω) ^ 2 ∂gffMeasure m hm := by
  have hsq : ∀ N, (fun ω => (sineGordonHeatCutoff m δ N β θ ω) ^ 2) =
      fun ω => sineGordonHeatCutoff m δ N β θ ω * sineGordonHeatCutoff m δ N β θ ω :=
    fun _ => funext fun ω => sq _
  have hdiff : 0 ≤ ∫ ω, (sineGordonHeatCutoff m δ N₂ β θ ω - sineGordonHeatCutoff m δ N₁ β θ ω) ^ 2
      ∂gffMeasure m hm := integral_nonneg fun _ => sq_nonneg _
  have hint : ∀ A B : ℕ, Integrable (fun ω =>
      sineGordonHeatCutoff m δ A β θ ω * sineGordonHeatCutoff m δ B β θ ω) (gffMeasure m hm) :=
    fun A B => (memLp_sineGordonHeatCutoff hm δ A β θ).integrable_mul
      (memLp_sineGordonHeatCutoff hm δ B β θ)
  have hexp : (fun ω => (sineGordonHeatCutoff m δ N₂ β θ ω - sineGordonHeatCutoff m δ N₁ β θ ω) ^ 2) =
      fun ω => (sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω -
        2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω)) +
        sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω :=
    funext fun _ => by ring
  rw [hexp,
    integral_add
      (f := fun ω => sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω -
        2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω))
      (g := fun ω => sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₁ β θ ω)
      ((hint N₂ N₂).sub ((hint N₁ N₂).const_mul 2)) (hint N₁ N₁),
    integral_sub
      (f := fun ω => sineGordonHeatCutoff m δ N₂ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω)
      (g := fun ω => 2 * (sineGordonHeatCutoff m δ N₁ β θ ω * sineGordonHeatCutoff m δ N₂ β θ ω))
      (hint N₂ N₂) ((hint N₁ N₂).const_mul 2),
    integral_const_mul,
    integral_sineGordonHeatCutoff_mul hm δ δ hN β θ,
    ← integral_sineGordonHeatCutoff_mul hm δ δ le_rfl β θ] at hdiff
  rw [hsq N₁, hsq N₂]; linarith

/-- **Sharp Uniform Subcritical `L²` Bound (`β² < 4π`):**
for every `m > 0`, `β² < 4π`, `θ ∈ ℝ`, and every mode cutoff `N : ℕ`,
`𝔼[(sineGordonActionCutoff m N β θ)²] ≤ sineGordonHeatKernelInt m 0 β θ < ∞`. -/
theorem integral_sineGordonActionCutoff_sq_le_subcritical {m : ℝ} (hm : 0 < m)
    {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) (N : ℕ) :
    ∫ ω, (sineGordonActionCutoff m N β θ ω) ^ 2 ∂gffMeasure m hm ≤
      sineGordonHeatKernelInt m 0 β θ := by
  have hle_delta : ∀ δ : ℝ, 0 < δ →
      ∫ ω, (sineGordonHeatCutoff m δ N β θ ω) ^ 2 ∂gffMeasure m hm ≤
        sineGordonHeatKernelInt m δ β θ := fun δ hδ => by
    have hlim := tendsto_integral_sineGordonHeatCutoff_mul hm hδ hδ β θ
    rw [show (δ + δ) / 2 = δ by ring] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    simpa [sq] using integral_sineGordonHeatCutoff_sq_mono_N hm δ hM β θ
  have hlim_lhs : Tendsto (fun δ : ℝ => ∫ ω, (sineGordonHeatCutoff m δ N β θ ω) ^ 2 ∂gffMeasure m hm)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ ω, (sineGordonActionCutoff m N β θ ω) ^ 2 ∂gffMeasure m hm)) := by
    have heq : ∀ δ : ℝ, ∫ ω, (sineGordonHeatCutoff m δ N β θ ω) ^ 2 ∂gffMeasure m hm =
        (1 / 2) * ∫ p in unitSquare ×ˢ unitSquare,
          (Real.exp (β ^ 2 * heatCov m δ N p.1 p.2) +
            Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m δ N p.1 p.2))) := fun δ => by
      simpa [sq, show (δ + δ) / 2 = δ by ring] using
        integral_sineGordonHeatCutoff_mul hm δ δ le_rfl β θ
    have h0 : ∫ ω, (sineGordonActionCutoff m N β θ ω) ^ 2 ∂gffMeasure m hm =
        (1 / 2) * ∫ p in unitSquare ×ˢ unitSquare,
          (Real.exp (β ^ 2 * heatCov m 0 N p.1 p.2) +
            Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m 0 N p.1 p.2))) := by
      simpa [sineGordonHeatCutoff_zero_eq] using heq 0
    simp_rw [heq]; rw [h0]
    refine Tendsto.const_mul (1 / 2) ?_
    let M : ℝ := 2 * ∑ k ∈ box2D N, (gffEig m k)⁻¹
    have hcov_bd : ∀ δ : ℝ, 0 < δ → ∀ p : (ℝ × ℝ) × (ℝ × ℝ), |heatCov m δ N p.1 p.2| ≤ M := by
      intro δ hδ p
      unfold heatCov
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc |∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ *
              fourierBasis2D k p.1 * fourierBasis2D k p.2|
          ≤ ∑ k ∈ box2D N, |Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ *
              fourierBasis2D k p.1 * fourierBasis2D k p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ box2D N, 2 * (gffEig m k)⁻¹ := Finset.sum_le_sum fun k _ => by
            have he : Real.exp (-δ * gffEig m k) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [gffEig_pos hm k])
            have hc_nn : 0 ≤ Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
              mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
            have h1 := mul_le_mul (abs_fourierBasis2D_le k p.1) (abs_fourierBasis2D_le k p.2)
              (abs_nonneg _) (Real.sqrt_nonneg _)
            rw [hsq2] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
            have h3 := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (gffEig_pos hm k).le)
            linarith
        _ = M := (Finset.mul_sum _ _ _).symm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * Real.exp (β ^ 2 * M)) ?_ ?_
      (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp)) ?_
    · refine eventually_nhdsWithin_of_forall fun δ _ => ?_
      have hc : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => heatCov m δ N p.1 p.2) :=
        continuous_finsetSum _ fun k _ =>
          ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
            ((continuous_fourierBasis2D k).comp continuous_snd))
      exact ((Real.continuous_exp.comp (continuous_const.mul hc)).add
        (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hc).neg)))).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs]
      have h1 : Real.exp (β ^ 2 * heatCov m δ N p.1 p.2) ≤ Real.exp (β ^ 2 * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcov_bd δ hδ p)) (sq_nonneg β))
      have h2 : |Real.cos (2 * θ) * Real.exp (-(β ^ 2 * heatCov m δ N p.1 p.2))| ≤ Real.exp (β ^ 2 * M) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
        exact Real.exp_le_exp.mpr (by
          have hneg : -(heatCov m δ N p.1 p.2) ≤ M := (neg_le_abs _).trans (hcov_bd δ hδ p)
          nlinarith [sq_nonneg β])
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (Real.exp_pos _)]; linarith)
    · refine Eventually.of_forall fun p => ?_
      have hpt : Continuous (fun δ : ℝ => heatCov m δ N p.1 p.2) :=
        continuous_finsetSum _ fun k _ =>
          ((((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul continuous_const).mul
            continuous_const).mul continuous_const)
      have ht : Tendsto (fun δ : ℝ => heatCov m δ N p.1 p.2) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (heatCov m 0 N p.1 p.2)) :=
        (hpt.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ((Real.continuous_exp.tendsto _).comp (ht.const_mul (β ^ 2))).add
        (((Real.continuous_exp.tendsto _).comp (ht.const_mul (β ^ 2)).neg).const_mul (Real.cos (2 * θ)))
  exact le_of_tendsto_of_tendsto hlim_lhs (tendsto_sineGordonHeatKernelInt hm hβ θ)
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => hle_delta δ hδ)

/-! ### 2. Uniform `O(1 / π⁴)` Mode-Truncation Tail Bound -/

private lemma card_box2D_sdiff_local (r : ℕ) : (box2D (r + 1) \ box2D r).card = 8 * (r + 1) := by
  have hcard : ∀ N : ℕ, (box2D N).card = (2 * N + 1) ^ 2 := fun N => by
    have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [box2D, Finset.card_product, Int.card_Icc, h1, sq]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (box2D_mono (Nat.le_succ r)),
    hcard, hcard]
  have h1 : (2 * (r + 1) + 1) ^ 2 = (2 * r + 1) ^ 2 + 8 * (r + 1) := by ring
  omega

/-- Elementary telescoping `O(1 / N²)` upper bound on the cubic tail `∑_{r=N}^{N+K-1} (r+1)⁻³`. -/
theorem sum_inv_cube_tail_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∑ r ∈ Finset.Ico N (N + K), (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
  have hstep : ∀ r : ℕ, N ≤ r →
      (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ (N : ℝ)⁻¹ * ((r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) := fun r hr => by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hrpos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hr)
    have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hNle : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiff : (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ = ((r : ℝ) * ((r + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [hrpos.ne', hr1pos.ne']; push_cast; ring
    rw [hdiff, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hrle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (N : ℝ) * (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h2 : (N : ℝ) * (r : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hr1pos.le
    linarith [show ((r + 1 : ℕ) : ℝ) ^ 3 = ((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) by ring]
  have htel : ∀ K : ℕ, ∑ r ∈ Finset.Ico N (N + K), ((r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) =
      (N : ℝ)⁻¹ - ((N + K : ℕ) : ℝ)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega : N ≤ N + k), ih]
      push_cast; ring
  calc ∑ r ∈ Finset.Ico N (N + K), (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹
      ≤ ∑ r ∈ Finset.Ico N (N + K), (N : ℝ)⁻¹ * ((r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun r hr => hstep r (Finset.mem_Ico.mp hr).1
    _ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ - ((N + K : ℕ) : ℝ)⁻¹) := by rw [← Finset.mul_sum, htel K]
    _ ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = ((N : ℝ) ^ 2)⁻¹ := by rw [← mul_inv, sq]

/-- **Uniform `O(1 / π⁴)` Mode-Truncation Tail Bound:**
at `δ = N⁻²` (`N ≥ 1`), the truncated heat-kernel covariance `heatCov m (N⁻²) N` agrees with
`unitGreenHeat m (N⁻²)` up to `1 / π⁴` uniformly over all `m > 0`, `N ≥ 1`, and `x, y ∈ ℝ²`. -/
theorem abs_unitGreenHeat_sub_heatCov_le {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (x y : ℝ × ℝ) :
    |unitGreenHeat m ((N : ℝ) ^ 2)⁻¹ x y - heatCov m ((N : ℝ) ^ 2)⁻¹ N x y| ≤ 1 / Real.pi ^ 4 := by
  set δ : ℝ := ((N : ℝ) ^ 2)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := by positivity
  have hshell : ∀ r : ℕ,
      ∑ k ∈ box2D (r + 1) \ box2D r, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) ≤
        ((N : ℝ) ^ 2 / Real.pi ^ 4) * (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun r => by
    have hterm : ∀ k ∈ box2D (r + 1) \ box2D r,
        2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) ≤
          2 * ((N : ℝ) ^ 2 / ((2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4)) := fun k hk => by
      have hexp : Real.exp (-δ * gffEig m k) ≤ (δ * gffEig m k)⁻¹ := by
        rw [show -δ * gffEig m k = -(δ * gffEig m k) by ring, Real.exp_neg]
        exact inv_anti₀ (mul_pos hδ (gffEig_pos hm k))
          (by linarith [Real.add_one_le_exp (δ * gffEig m k)])
      have h1 : Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ ≤ (N : ℝ) ^ 2 * ((gffEig m k) ^ 2)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (gffEig_pos hm k).le)
        have hrew : (δ * gffEig m k)⁻¹ * (gffEig m k)⁻¹ = (N : ℝ) ^ 2 * ((gffEig m k) ^ 2)⁻¹ := by
          dsimp [δ]; field_simp [hNpos.ne', (gffEig_pos hm k).ne']
        rwa [hrew] at hmul
      rw [Finset.mem_sdiff] at hk
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
      have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have hcases : k.1 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.1 ∨
            k.2 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.2 := by omega
        rcases hcases with h | h | h | h
        · have hr : (k.1 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : (k.2 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
      have heig : (2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤ gffEig m k := by
        unfold gffEig; nlinarith [sq_nonneg m, sq_nonneg (2 * Real.pi)]
      have heig2 : (2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4 ≤ (gffEig m k) ^ 2 := by
        have := mul_self_le_mul_self (by positivity) heig
        linarith [show ((2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) *
          ((2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) =
          (2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4 by ring, sq (gffEig m k)]
      have hinv2 := inv_anti₀ (by positivity) heig2
      have h2 : (N : ℝ) ^ 2 * ((gffEig m k) ^ 2)⁻¹ ≤ (N : ℝ) ^ 2 / ((2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv2 (sq_nonneg (N : ℝ))
      linarith
    calc ∑ k ∈ box2D (r + 1) \ box2D r, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹)
        ≤ ∑ _k ∈ box2D (r + 1) \ box2D r, 2 * ((N : ℝ) ^ 2 / ((2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4)) :=
          Finset.sum_le_sum hterm
      _ = (8 * (r + 1 : ℕ) : ℝ) * (2 * ((N : ℝ) ^ 2 / ((2 * Real.pi) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 4))) := by
          rw [Finset.sum_const, card_box2D_sdiff_local, nsmul_eq_mul]; push_cast; ring
      _ = ((N : ℝ) ^ 2 / Real.pi ^ 4) * (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
          field_simp [Real.pi_ne_zero, (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]; ring
  have hpart_le : ∀ K : ℕ, ∑ k ∈ box2D (N + K) \ box2D N, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) ≤
      ((N : ℝ) ^ 2 / Real.pi ^ 4) * ∑ r ∈ Finset.Ico N (N + K), (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hdisj : Disjoint (box2D (N + k + 1) \ box2D (N + k)) (box2D (N + k) \ box2D N) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
      have hunion : box2D (N + (k + 1)) \ box2D N =
          (box2D (N + k + 1) \ box2D (N + k)) ∪ (box2D (N + k) \ box2D N) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hmid : z ∈ box2D (N + k)
          · exact Or.inr ⟨hmid, h2⟩
          · exact Or.inl ⟨by simpa [Nat.add_assoc] using h1, hmid⟩
        · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
          · refine ⟨by simpa [Nat.add_assoc] using h1, fun hNmem => ?_⟩
            exact absurd (box2D_mono (Nat.le_add_right N k) hNmem) (by tauto)
          · exact ⟨box2D_mono (by omega : N + k ≤ N + (k + 1)) h1, h2⟩
      rw [hunion, Finset.sum_union hdisj, show N + (k + 1) = (N + k) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : N ≤ N + k), mul_add]
      linarith [hshell (N + k), ih]
  have hdiff_le : ∀ K : ℕ, |heatCov m δ (N + K) x y - heatCov m δ N x y| ≤ 1 / Real.pi ^ 4 := fun K => by
    have hsdiff : heatCov m δ (N + K) x y - heatCov m δ N x y =
        ∑ k ∈ box2D (N + K) \ box2D N,
          Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y := by
      unfold heatCov
      rw [← Finset.sum_sdiff (box2D_mono (Nat.le_add_right N K))]; ring
    rw [hsdiff]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc |∑ k ∈ box2D (N + K) \ box2D N,
            Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y|
        ≤ ∑ k ∈ box2D (N + K) \ box2D N,
            |Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D (N + K) \ box2D N, 2 * (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) :=
          Finset.sum_le_sum fun k _ => by
            have hc_nn : 0 ≤ Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ :=
              mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le)
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
            have h1 := mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y)
              (abs_nonneg _) (Real.sqrt_nonneg _)
            rw [hsq2] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
            linarith
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 4) * ∑ r ∈ Finset.Ico N (N + K), (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := hpart_le K
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 4) * ((N : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inv_cube_tail_le hN K) (by positivity)
      _ = 1 / Real.pi ^ 4 := by field_simp [hNpos.ne', Real.pi_ne_zero]
  have hlim : Tendsto (fun K : ℕ => |heatCov m δ (N + K) x y - heatCov m δ N x y|) atTop
      (nhds |unitGreenHeat m δ x y - heatCov m δ N x y|) := by
    have hpt : Tendsto (fun K : ℕ => heatCov m δ (N + K) x y) atTop (nhds (unitGreenHeat m δ x y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := tendsto_unitGreenHeat_box2D_uniform hm hδ ε hε
      exact ⟨N₀, fun K hK => by simpa [Real.dist_eq, heatCov] using hN₀ (N + K) (by omega) x y⟩
    exact (hpt.sub_const _).abs
  exact le_of_tendsto hlim (Eventually.of_forall hdiff_le)

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
