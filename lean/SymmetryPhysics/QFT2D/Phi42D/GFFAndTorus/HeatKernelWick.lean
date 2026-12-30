/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelIntegrals
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.WickContraction
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessTile
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.FourierComplete

/-!
# Heat-Kernel Regularized Wick Powers, `L²` Approximation, and Summable-`L²` Fatou Passage

Establishes the analytic UV-regularization bridge between the periodic heat-kernel Green's function
(`Phi42DHeatKernelIntegrals`) and finite-mode Wick contractions (`Phi42DWickContraction`):

1. **Heat-kernel smoothed Wick powers (`heatModeWeight`, `heatCov`, `heatWickSmeared`):**
   defines the heat-kernel damped Fourier mode weights, covariance, and smeared Wick powers on
   `box2D N`, proving `L^p` integrability and exact Fourier-convolution `L²` inner products.
2. **Uniform-in-`N` `L²` approximation (`integral_heatWickSmeared_sub_sq_le`):** bounds
   `E[(heatWickSmeared mL δ N d₀ f - wickSmeared mL N d₀ f)²]` by a `δ`-vanishing low-mode term
   on `box2D K` plus the `O((K + 1)⁻¹)` UV tail uniformly in `N ≥ K`.
3. **Summable-`L²` Fatou passage (`lintegral_prod_le_of_L2_summable`):** passes finite-cutoff
   product moment bounds to the continuum `L²` limit along a summable-`L²` sequence.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Heat-Kernel Smoothed Wick Powers and Uniform-in-`N` `L²` Approximation -/

/-- Heat-kernel damped Fourier mode weight `exp(-δ λ_q / 2) e_q(x)`. -/
def heatModeWeight (mL δ : ℝ) (x : ℝ × ℝ) (q : ℤ × ℤ) : ℝ :=
  Real.exp (-δ * gffEig mL q / 2) * fourierBasis2D q x

/-- Finite-box heat-kernel covariance `∑_{q ∈ box2D N} exp(-δ λ_q) λ_q⁻¹ e_q(x) e_q(y)`. -/
def heatCov (mL δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ q ∈ box2D N, Real.exp (-δ * gffEig mL q) * (gffEig mL q)⁻¹ * fourierBasis2D q x * fourierBasis2D q y

/-- Heat-kernel regularized smeared Wick power of degree `d₀` on `box2D N`. -/
def heatWickSmeared (mL δ : ℝ) (N d₀ : ℕ) (f : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ x))
    (linMode (box2D N) (heatModeWeight mL δ x) ω) * f x

theorem abs_heatModeWeight_le {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 ≤ δ) (x : ℝ × ℝ) (q : ℤ × ℤ) :
    |heatModeWeight mL δ x q| ≤ Real.sqrt 2 := by
  unfold heatModeWeight
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-δ * gffEig mL q / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [gffEig_pos hmL q])
  exact (mul_le_mul hexp (abs_fourierBasis2D_le q x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem gffModeCov_heatModeWeight (mL δ₁ δ₂ : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    gffModeCov mL N (heatModeWeight mL δ₁ x) (heatModeWeight mL δ₂ y) =
      heatCov mL ((δ₁ + δ₂) / 2) N x y := by
  unfold gffModeCov heatCov heatModeWeight
  refine Finset.sum_congr rfl fun q _ => ?_
  have hexp : Real.exp (-δ₁ * gffEig mL q / 2) * Real.exp (-δ₂ * gffEig mL q / 2) =
      Real.exp (-((δ₁ + δ₂) / 2) * gffEig mL q) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (fourierBasis2D q x * fourierBasis2D q y * (gffEig mL q)⁻¹) * hexp

theorem heatWickSmeared_zero_eq (mL : ℝ) (N d₀ : ℕ) (f : ℝ × ℝ → ℝ) (ω : GFFSample) :
    heatWickSmeared mL 0 N d₀ f ω = wickSmeared mL N d₀ f ω := by
  unfold heatWickSmeared wickSmeared
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  have hlin : linMode (box2D N) (heatModeWeight mL 0 x) ω = gffCutoff N ω x := by
    unfold linMode heatModeWeight gffCutoff
    exact Finset.sum_congr rfl fun q _ => by simp [mul_comm]
  have hvar : gffModeVarBox mL N (heatModeWeight mL 0 x) = gffVar mL N := by
    have h1 : gffModeVarBox mL N (heatModeWeight mL 0 x) =
        ∑ q ∈ box2D N, (gffEig mL q)⁻¹ * (fourierBasis2D q x * fourierBasis2D q x) :=
      Finset.sum_congr rfl fun q _ => by unfold heatModeWeight; simp [sq]; ring
    rw [h1, sum_box2D_fourierBasis2D_mul, gffCov_self]
  rw [hlin, hvar]

private lemma heatCov_ofReal_eq_cexp (mL δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    (heatCov mL δ N x y : ℂ) = ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig mL q) * (gffEig mL q)⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((q.1 : ℂ) * (x.1 - y.1) + (q.2 : ℂ) * (x.2 - y.2))) := by
  have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ q ∈ box2D N, F (-q) = ∑ q ∈ box2D N, F q := fun F =>
    Finset.sum_nbij (fun q => -q) (fun _ hq => neg_mem_box2D hq)
      (fun _ _ _ _ h => neg_inj.mp h) (fun q hq => ⟨-q, neg_mem_box2D hq, neg_neg q⟩) (fun _ _ => rfl)
  have h2 : (2 : ℂ) * (heatCov mL δ N x y : ℂ) =
      (2 : ℂ) * ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig mL q) * (gffEig mL q)⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 : ℂ) * (x.1 - y.1) + (q.2 : ℂ) * (x.2 - y.2))) := by
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [show (heatCov mL δ N x y : ℂ) =
      ∑ q ∈ box2D N, ((Real.exp (-δ * gffEig mL (-q)) * (gffEig mL (-q))⁻¹ *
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
    linear_combination Complex.exp (-↑δ * ↑(gffEig mL q)) * (↑(gffEig mL q))⁻¹ * hpair
  exact mul_left_cancel₀ two_ne_zero h2

private lemma integral_heatCov_pow_mul_eq_convSum (mL δ : ℝ) (N d₀ : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ x in unitSquare, ∫ y in unitSquare, (heatCov mL δ N x y) ^ d₀ * (f x * f y) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin d₀ => box2D N),
        (∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i)) * (gffEig mL (g i))⁻¹) *
          ‖fHat f (∑ i : Fin d₀, g i)‖ ^ 2 := by
  have hc_eq : ∀ x y : ℝ × ℝ, (((heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin d₀ => box2D N),
        ((∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i)) * (gffEig mL (g i))⁻¹ : ℝ) : ℂ) *
          (((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2))) *
           ((f y : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I *
              (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2))))) := fun x y => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, heatCov_ofReal_eq_cexp,
      Finset.sum_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
    have hsum_arg :
        ∑ i : Fin d₀, 2 * Real.pi * Complex.I * ((g i).1 * (x.1 - y.1) + (g i).2 * (x.2 - y.2) : ℂ) =
        2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2) +
          -(2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Prod.fst_sum, Prod.snd_sum]; push_cast; ring
    rw [hsum_arg, Complex.exp_add]; push_cast; ring
  have hcexp_int : ∀ K : ℤ × ℤ, IntegrableOn (fun y : ℝ × ℝ =>
      (f y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((K.1 : ℂ) * y.1 + (K.2 : ℂ) * y.2)))
      unitSquare volume := fun K =>
    (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
        (Complex.continuous_exp.measurable.comp (by fun_prop))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show 2 * Real.pi * Complex.I * ((K.1 : ℂ) * y.1 + (K.2 : ℂ) * y.2) =
            ((2 * Real.pi * ((K.1 : ℝ) * y.1 + (K.2 : ℝ) * y.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hf_bd y hy)
  have hconj_y : ∀ K : ℤ × ℤ,
      ∫ y in unitSquare, (f y : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((K.1 : ℂ) * y.1 + (K.2 : ℂ) * y.2))) =
        conj (fHat f K) := fun K => by
    rw [fHat, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    congr 2; ring
  have hIy : ∀ x : ℝ × ℝ,
      ∫ y in unitSquare, (((heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin d₀ => box2D N),
          ((∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i)) * (gffEig mL (g i))⁻¹ : ℝ) : ℂ) *
            (((f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, g i).1 : ℂ) * x.1 + ((∑ i, g i).2 : ℂ) * x.2))) *
              conj (fHat f (∑ i, g i))) := fun x => by
    simp_rw [hc_eq]
    rw [integral_finsetSum _ fun g _ =>
      (((hcexp_int (-(∑ i, g i))).const_mul _).const_mul _).congr (Eventually.of_forall fun y => by
        dsimp only
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (((-(∑ i, g i)).1 : ℂ) * y.1 + ((-(∑ i, g i)).2 : ℂ) * y.2)) =
            Complex.exp (-(2 * Real.pi * Complex.I * (((∑ i, g i).1 : ℂ) * y.1 + ((∑ i, g i).2 : ℂ) * y.2))) := by
          congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
        rw [hexp])]
    exact Finset.sum_congr rfl fun g _ => by rw [integral_const_mul, integral_const_mul, hconj_y]
  have hC : ((∫ x in unitSquare, ∫ y in unitSquare, (heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) =
      ((∑ g ∈ Fintype.piFinset (fun _ : Fin d₀ => box2D N),
        (∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i)) * (gffEig mL (g i))⁻¹) * ‖fHat f (∑ i, g i)‖ ^ 2 : ℝ) : ℂ) := by
    have hofR1 : ∀ x : ℝ × ℝ,
        ((∫ y in unitSquare, (heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) =
          ∫ y in unitSquare, (((heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) := fun _ =>
      (integral_ofReal (𝕜 := ℂ)).symm
    have hofR2 : ((∫ x in unitSquare, ∫ y in unitSquare, (heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) =
        ∫ x in unitSquare, ((∫ y in unitSquare, (heatCov mL δ N x y) ^ d₀ * (f x * f y) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR2, Complex.ofReal_sum]; simp_rw [hofR1, hIy]
    rw [integral_finsetSum _ fun g _ => (((hcexp_int (∑ i, g i)).mul_const _).const_mul _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_const_mul, integral_mul_const, ← fHat, mul_comm (fHat f _), Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_mul]
  exact Complex.ofReal_injective hC

private lemma measurable_wickPoly_prod (d₀ : ℕ) :
    Measurable (fun p : ℝ × ℝ => wickPoly d₀ p.1 p.2) := by
  induction d₀ using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact measurable_const | 1 => exact measurable_snd
    | r + 2 => exact (measurable_snd.mul (ih (r + 1) (by omega))).sub ((measurable_const.mul measurable_fst).mul (ih r (by omega)))

theorem measurable_heatWickSmeared {mL δ : ℝ} (N d₀ : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (heatWickSmeared mL δ N d₀ f) := by
  have hm_int : Measurable (fun p : GFFSample × (ℝ × ℝ) =>
      wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ p.2))
        (linMode (box2D N) (heatModeWeight mL δ p.2) p.1) * f p.2) := by
    have hv : Measurable (fun p : GFFSample × (ℝ × ℝ) => gffModeVarBox mL N (heatModeWeight mL δ p.2)) :=
      Finset.measurable_sum (box2D N) fun q _ =>
        (((measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp measurable_snd)).pow_const 2).mul measurable_const)
    have hl : Measurable (fun p : GFFSample × (ℝ × ℝ) => linMode (box2D N) (heatModeWeight mL δ p.2) p.1) :=
      Finset.measurable_sum (box2D N) fun q _ =>
        (measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp measurable_snd)).mul ((measurable_pi_apply q).comp measurable_fst)
    exact ((measurable_wickPoly_prod d₀).comp (hv.prodMk hl)).mul (hf.comp measurable_snd)
  exact hm_int.stronglyMeasurable.integral_prod_right'.measurable

private lemma heatWick_pointwise_dom {mL : ℝ} (hmL : 0 < mL) (N d₀ : ℕ) :
    ∃ D : GFFSample → ℝ, (∀ ω, 0 ≤ D ω) ∧ (∀ q : ℝ≥0∞, q ≠ ∞ → MemLp D q (gffMeasure mL hmL)) ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ ω x,
        |wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ x)) (linMode (box2D N) (heatModeWeight mL δ x) ω)| ≤ D ω := by
  set V₀ : ℝ := 2 * ∑ j ∈ box2D N, (gffEig mL j)⁻¹
  have hV₀ : 0 ≤ V₀ := mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (gffEig_pos hmL j).le)
  obtain ⟨C₀, hC₀, hW_unif⟩ := wickPoly_bound_uniform d₀ hV₀
  refine ⟨fun ω => C₀ * (1 + Real.sqrt 2 * ∑ j ∈ box2D N, |ω j|) ^ d₀,
    fun _ => mul_nonneg hC₀ (pow_nonneg (by positivity) _),
    fun q hq => (memLp_pow_of_memLp_all (fun r hr => (memLp_const (1 : ℝ)).add
      (((memLp_finsetSum' (box2D N) fun j _ => (memLp_gff_eval mL hmL j r hr).norm).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul (Real.sqrt 2))) d₀ q hq).const_mul C₀,
    fun δ hδ ω x => ?_⟩
  have hvar : |gffModeVarBox mL N (heatModeWeight mL δ x)| ≤ V₀ := by
    unfold gffModeVarBox
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (gffEig_pos hmL j).le))]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_heatModeWeight_le hmL hδ x j) 2).trans_eq (Real.sq_sqrt zero_le_two))
      (inv_nonneg.mpr (gffEig_pos hmL j).le)).trans_eq (Finset.mul_sum _ _ _).symm
  have hX : |linMode (box2D N) (heatModeWeight mL δ x) ω| ≤ Real.sqrt 2 * ∑ j ∈ box2D N, |ω j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_heatModeWeight_le hmL hδ x j) (abs_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm)
  have h1X : 1 + |linMode (box2D N) (heatModeWeight mL δ x) ω| ≤ 1 + Real.sqrt 2 * ∑ j ∈ box2D N, |ω j| := by linarith
  exact (hW_unif _ _ hvar).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1X d₀) hC₀)

theorem memLp_heatWickSmeared {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 ≤ δ) (N d₀ : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (q : ℝ≥0∞) (hq : q ≠ ∞) : MemLp (heatWickSmeared mL δ N d₀ f) q (gffMeasure mL hmL) := by
  obtain ⟨D, hDnn, hDlp, hWbd⟩ := heatWick_pointwise_dom hmL N d₀
  refine ((hDlp q hq).const_mul M).mono' (measurable_heatWickSmeared N d₀ hf_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hpt : ∀ x ∈ unitSquare, ‖wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ x))
      (linMode (box2D N) (heatModeWeight mL δ x) ω) * f x‖ ≤ M * D ω := fun x hx => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul (hWbd δ hδ ω x) (hf_bd x hx) (abs_nonneg _) (hDnn ω)
  have hm_x : Measurable (fun x : ℝ × ℝ => wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ x))
      (linMode (box2D N) (heatModeWeight mL δ x) ω) * f x) :=
    ((measurable_wickPoly_prod d₀).comp
      ((Finset.measurable_sum (box2D N) fun j _ => (((measurable_const.mul (continuous_fourierBasis2D j).measurable).pow_const 2).mul measurable_const)).prodMk
       (Finset.measurable_sum (box2D N) fun j _ => (measurable_const.mul (continuous_fourierBasis2D j).measurable).mul measurable_const))).mul hf_meas
  have hint_x := (integrableOn_const (C := M * D ω) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    hm_x.norm.aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_norm]; exact hpt x hx)
  have hle : ‖heatWickSmeared mL δ N d₀ f ω‖ ≤ ∫ _x in unitSquare, M * D ω :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_x
      (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
      ((ae_restrict_mem measurableSet_unitSquare).mono hpt))
  rw [setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_smul] at hle
  exact hle

private lemma integral_heatWickSmeared_mul {mL δ₁ δ₂ : ℝ} (hmL : 0 < mL) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (N d₀ : ℕ) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ ω, heatWickSmeared mL δ₁ N d₀ f ω * heatWickSmeared mL δ₂ N d₀ f ω ∂gffMeasure mL hmL =
      (d₀.factorial : ℝ) * ∫ x in unitSquare, ∫ y in unitSquare,
        (heatCov mL ((δ₁ + δ₂) / 2) N x y) ^ d₀ * (f x * f y) := by
  let μ := gffMeasure mL hmL
  let ν : Measure (ℝ × ℝ) := volume.restrict unitSquare
  set V₀ : ℝ := 2 * ∑ q ∈ box2D N, (gffEig mL q)⁻¹
  have hV₀ : 0 ≤ V₀ := mul_nonneg zero_le_two (Finset.sum_nonneg fun q _ => inv_nonneg.mpr (gffEig_pos hmL q).le)
  obtain ⟨D, hDnn, hDlp, hWbd⟩ := heatWick_pointwise_dom hmL N d₀
  let H : GFFSample → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω z =>
    (wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₁ z.1)) (linMode (box2D N) (heatModeWeight mL δ₁ z.1) ω) * f z.1) *
    (wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₂ z.2)) (linMode (box2D N) (heatModeWeight mL δ₂ z.2) ω) * f z.2)
  have hH_meas : Measurable (Function.uncurry H) := by
    have hpart : ∀ (δ : ℝ) (proj : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ), Measurable proj →
        Measurable (fun p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) =>
          wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ (proj p)))
            (linMode (box2D N) (heatModeWeight mL δ (proj p)) p.1) * f (proj p)) := fun δ proj hp =>
      ((measurable_wickPoly_prod d₀).comp
        ((Finset.measurable_sum (box2D N) fun q _ =>
            (((measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp hp)).pow_const 2).mul measurable_const)).prodMk
         (Finset.measurable_sum (box2D N) fun q _ =>
            (measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp hp)).mul ((measurable_pi_apply q).comp measurable_fst)))).mul
        (hf_meas.comp hp)
    exact (hpart δ₁ (fun p => p.2.1) (measurable_fst.comp measurable_snd)).mul
      (hpart δ₂ (fun p => p.2.2) (measurable_snd.comp measurable_snd))
  have hae_z : ∀ᵐ z ∂(ν.prod ν), z.1 ∈ unitSquare ∧ z.2 ∈ unitSquare :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_unitSquare.prod measurableSet_unitSquare)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
          filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy; exact ⟨hx, hy⟩)
  have hH_bd : ∀ ω x y, x ∈ unitSquare → y ∈ unitSquare → |H ω (x, y)| ≤ (D ω * M) ^ 2 := fun ω x y hx hy => by
    dsimp only [H]; rw [abs_mul, abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (hWbd δ₁ hδ₁ ω x) (hf_bd x hx) (abs_nonneg _) (hDnn ω))
      (mul_le_mul (hWbd δ₂ hδ₂ ω y) (hf_bd y hy) (abs_nonneg _) (hDnn ω)) (by positivity) (mul_nonneg (hDnn ω) hM)
  have hD2_int : Integrable (fun ω => (D ω * M) ^ 2) μ :=
    (((hDlp 2 (by simp)).integrable_sq).const_mul (M ^ 2)).congr (Eventually.of_forall fun _ => by ring)
  have hH_int : Integrable (Function.uncurry H) (μ.prod (ν.prod ν)) := by
    have hprob : (ν.prod ν).real Set.univ = 1 := by simp [ν, Measure.real_def]
    have hdom : Integrable (fun p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) => (D p.1 * M) ^ 2) (μ.prod (ν.prod ν)) :=
      (integrable_prod_iff hD2_int.aestronglyMeasurable.comp_fst).mpr
        ⟨Eventually.of_forall fun ω => integrable_const ((D ω * M) ^ 2), by simpa [integral_const, hprob] using hD2_int.norm⟩
    have hae : ∀ᵐ p : GFFSample × ((ℝ × ℝ) × (ℝ × ℝ)) ∂(μ.prod (ν.prod ν)), p.2.1 ∈ unitSquare ∧ p.2.2 ∈ unitSquare :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_unitSquare.prod measurableSet_unitSquare).preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ => hae_z)
    exact hdom.mono' hH_meas.aestronglyMeasurable (hae.mono fun ⟨ω, ⟨x, y⟩⟩ ⟨hx, hy⟩ => by
      simpa [Function.uncurry, Real.norm_eq_abs] using hH_bd ω x y hx hy)
  have hprod_eq : ∀ ω, heatWickSmeared mL δ₁ N d₀ f ω * heatWickSmeared mL δ₂ N d₀ f ω = ∫ z, H ω z ∂(ν.prod ν) := fun ω => by
    unfold heatWickSmeared
    have h1 : (∫ x, wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₁ x))
        (linMode (box2D N) (heatModeWeight mL δ₁ x) ω) * f x ∂ν) *
        (∫ y, wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₂ y))
        (linMode (box2D N) (heatModeWeight mL δ₂ y) ω) * f y ∂ν) = ∫ x, ∫ y, H ω (x, y) ∂ν ∂ν := by
      simp_rw [H, integral_const_mul, integral_mul_const]
    have hHω : Integrable (H ω) (ν.prod ν) :=
      (integrable_const ((D ω * M) ^ 2)).mono' (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hae_z.mono fun ⟨x, y⟩ ⟨hx, hy⟩ => by simpa [Real.norm_eq_abs] using hH_bd ω x y hx hy)
    rw [h1, integral_prod _ hHω]
  simp_rw [hprod_eq]; rw [integral_integral_swap hH_int]
  have hinner : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), ∫ ω, H ω z ∂μ =
      (d₀.factorial : ℝ) * ((heatCov mL ((δ₁ + δ₂) / 2) N z.1 z.2) ^ d₀ * (f z.1 * f z.2)) := fun ⟨x, y⟩ => by
    have hrew : (fun ω => H ω (x, y)) = fun ω => (f x * f y) *
        (wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₁ x)) (linMode (box2D N) (heatModeWeight mL δ₁ x) ω) *
         wickPoly d₀ (gffModeVarBox mL N (heatModeWeight mL δ₂ y)) (linMode (box2D N) (heatModeWeight mL δ₂ y) ω)) :=
      funext fun _ => by dsimp only [H]; ring
    rw [hrew, integral_const_mul]
    have hwick := integral_wickPoly_linMode_mul mL hmL (box2D N) (heatModeWeight mL δ₁ x) (heatModeWeight mL δ₂ y) d₀ d₀
    simp only [↓reduceIte] at hwick
    change (f x * f y) * ∫ ω, wickPoly d₀ (∑ q ∈ box2D N, (heatModeWeight mL δ₁ x q) ^ 2 * (gffEig mL q)⁻¹) _ *
      wickPoly d₀ (∑ q ∈ box2D N, (heatModeWeight mL δ₂ y q) ^ 2 * (gffEig mL q)⁻¹) _ ∂gffMeasure mL hmL = _
    rw [hwick, show ∑ q ∈ box2D N, heatModeWeight mL δ₁ x q * heatModeWeight mL δ₂ y q * (gffEig mL q)⁻¹ =
      heatCov mL ((δ₁ + δ₂) / 2) N x y from gffModeCov_heatModeWeight mL δ₁ δ₂ N x y]; ring
  simp_rw [hinner]; rw [integral_const_mul, integral_prod]
  refine (integrable_const ((V₀ ^ d₀) * M ^ 2)).mono'
    ((((Finset.measurable_sum (box2D N) fun q _ =>
      (measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp measurable_fst)).mul
        ((continuous_fourierBasis2D q).measurable.comp measurable_snd)).pow_const d₀).mul
      ((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)))).aestronglyMeasurable
    (hae_z.mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul]
  have hcb : |heatCov mL ((δ₁ + δ₂) / 2) N x y| ≤ V₀ := by
    rw [← gffModeCov_heatModeWeight mL δ₁ δ₂ N x y]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (gffEig_pos hmL q))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (abs_heatModeWeight_le hmL hδ₁ x q) (abs_heatModeWeight_le hmL hδ₂ y q)
          (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two))
        (inv_nonneg.mpr (gffEig_pos hmL q).le)).trans_eq (Finset.mul_sum _ _ _).symm)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcb d₀)
    ((mul_le_mul (hf_bd x hx) (hf_bd y hy) (abs_nonneg _) hM).trans_eq (sq M).symm) (by positivity) (pow_nonneg hV₀ d₀)

/-- **Uniform-in-`N` `L²` approximation of `wickSmeared` by `heatWickSmeared`:**
for every `K ≤ N`, `δ ≥ 0`, `1 ≤ d₀`, and bounded measurable `f` on `unitSquare`, the `L²` error
splits into a `δ`-vanishing low-mode piece on `box2D K` plus the `O((K + 1)⁻¹)` UV tail. -/
theorem integral_heatWickSmeared_sub_sq_le {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 ≤ δ)
    {K N : ℕ} (hKN : K ≤ N) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    let Λ_K : ℝ := mL ^ 2 + (2 * Real.pi) ^ 2 * (2 * (K : ℝ) ^ 2)
    ∫ ω, (heatWickSmeared mL δ N d₀ f ω - wickSmeared mL N d₀ f ω) ^ 2 ∂gffMeasure mL hmL ≤
      ((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * (∫ ω, (wickSmeared mL K d₀ f ω) ^ 2 ∂gffMeasure mL hmL) +
      wickConvConst mL d₀ * (∫ x in unitSquare, (f x) ^ 2) * ((K : ℝ) + 1)⁻¹ := by
  intro Λ_K
  let μ := gffMeasure mL hmL
  have hsub_eq : ∫ ω, (heatWickSmeared mL δ N d₀ f ω - wickSmeared mL N d₀ f ω) ^ 2 ∂μ =
      (d₀.factorial : ℝ) * ∑ g ∈ Fintype.piFinset (fun _ : Fin d₀ => box2D N),
        (1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 *
        ((∏ i : Fin d₀, (gffEig mL (g i))⁻¹) * ‖fHat f (∑ i : Fin d₀, g i)‖ ^ 2) := by
    have h1 := integral_heatWickSmeared_mul hmL hδ hδ N d₀ hf_meas hM hf_bd
    have h2 := integral_heatWickSmeared_mul hmL hδ le_rfl N d₀ hf_meas hM hf_bd
    have h3 := integral_heatWickSmeared_mul hmL le_rfl le_rfl N d₀ hf_meas hM hf_bd
    simp_rw [heatWickSmeared_zero_eq] at h2 h3
    rw [show (δ + δ) / 2 = δ by ring, integral_heatCov_pow_mul_eq_convSum mL δ N d₀ hf_meas hf_bd] at h1
    rw [show (δ + 0) / 2 = δ / 2 by ring, integral_heatCov_pow_mul_eq_convSum mL (δ / 2) N d₀ hf_meas hf_bd] at h2
    rw [show (0 + 0) / 2 = (0 : ℝ) by norm_num, integral_heatCov_pow_mul_eq_convSum mL 0 N d₀ hf_meas hf_bd] at h3
    have hint_h : MemLp (heatWickSmeared mL δ N d₀ f) 2 μ := memLp_heatWickSmeared hmL hδ N d₀ hf_meas hf_bd 2 (by simp)
    have hint_w : MemLp (wickSmeared mL N d₀ f) 2 μ := memLp_wickSmeared mL hmL N d₀ hf_meas hM hf_bd 2 (by simp)
    have hi_hh : Integrable (fun ω => heatWickSmeared mL δ N d₀ f ω * heatWickSmeared mL δ N d₀ f ω) μ := hint_h.integrable_mul hint_h
    have hi_hw : Integrable (fun ω => 2 * (heatWickSmeared mL δ N d₀ f ω * wickSmeared mL N d₀ f ω)) μ := (hint_h.integrable_mul hint_w).const_mul 2
    have hi_sub : Integrable (fun ω => heatWickSmeared mL δ N d₀ f ω * heatWickSmeared mL δ N d₀ f ω -
        2 * (heatWickSmeared mL δ N d₀ f ω * wickSmeared mL N d₀ f ω)) μ := hi_hh.sub hi_hw
    have hi_ww : Integrable (fun ω => wickSmeared mL N d₀ f ω * wickSmeared mL N d₀ f ω) μ := hint_w.integrable_mul hint_w
    have hexp : ∫ ω, (heatWickSmeared mL δ N d₀ f ω - wickSmeared mL N d₀ f ω) ^ 2 ∂μ =
        ∫ ω, heatWickSmeared mL δ N d₀ f ω * heatWickSmeared mL δ N d₀ f ω ∂μ -
        2 * ∫ ω, heatWickSmeared mL δ N d₀ f ω * wickSmeared mL N d₀ f ω ∂μ +
        ∫ ω, wickSmeared mL N d₀ f ω * wickSmeared mL N d₀ f ω ∂μ := by
      have hrew : (fun ω => (heatWickSmeared mL δ N d₀ f ω - wickSmeared mL N d₀ f ω) ^ 2) =
          fun ω => (heatWickSmeared mL δ N d₀ f ω * heatWickSmeared mL δ N d₀ f ω -
            2 * (heatWickSmeared mL δ N d₀ f ω * wickSmeared mL N d₀ f ω)) +
            wickSmeared mL N d₀ f ω * wickSmeared mL N d₀ f ω := funext fun _ => by ring
      rw [hrew, integral_add hi_sub hi_ww, integral_sub hi_hh hi_hw, integral_const_mul]
    rw [hexp, h1, h2, h3, ← mul_assoc 2, mul_comm 2 (d₀.factorial : ℝ), mul_assoc (d₀.factorial : ℝ),
      ← mul_sub, ← mul_add, Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    have hfa : ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i)) * (gffEig mL (g i))⁻¹ =
        (∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 * ∏ i : Fin d₀, (gffEig mL (g i))⁻¹ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow]; congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_nat_mul]; congr 1; ring
    have hfb : ∏ i : Fin d₀, Real.exp (-(δ / 2) * gffEig mL (g i)) * (gffEig mL (g i))⁻¹ =
        (∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) * ∏ i : Fin d₀, (gffEig mL (g i))⁻¹ := by
      rw [Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun i _ => by congr 1; ring
    have hfc : ∏ i : Fin d₀, Real.exp (-(0 : ℝ) * gffEig mL (g i)) * (gffEig mL (g i))⁻¹ =
        ∏ i : Fin d₀, (gffEig mL (g i))⁻¹ := Finset.prod_congr rfl fun i _ => by simp
    rw [hfa, hfb, hfc]; ring
  let P_K := Fintype.piFinset (fun _ : Fin d₀ => box2D K)
  let P_N := Fintype.piFinset (fun _ : Fin d₀ => box2D N)
  have hsub : P_K ⊆ P_N := fun g hg => Fintype.mem_piFinset.mpr fun i => box2D_mono hKN (Fintype.mem_piFinset.mp hg i)
  let term : (Fin d₀ → ℤ × ℤ) → ℝ := fun g =>
    (∏ i : Fin d₀, (gffEig mL (g i))⁻¹) * ‖fHat f (∑ i : Fin d₀, g i)‖ ^ 2
  have hterm_nn : ∀ g, 0 ≤ term g := fun g =>
    mul_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (gffEig_pos hmL (g i)).le) (sq_nonneg _)
  have hlow : ∑ g ∈ P_K, (1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 * term g ≤
      ((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * ∑ g ∈ P_K, term g := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_right ?_ (hterm_nn g)
    have hmem : ∀ i : Fin d₀, g i ∈ box2D K := Fintype.mem_piFinset.mp hg
    have heig_le : ∀ i : Fin d₀, gffEig mL (g i) ≤ Λ_K := fun i => by
      have h1 : |((g i).1 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp (hmem i)).1))
      have h2 : |((g i).2 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp (hmem i)).2))
      have hsq1 : ((g i).1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq2 : ((g i).2 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      unfold gffEig; dsimp only [Λ_K]; nlinarith [sq_nonneg (2 * Real.pi)]
    have hprod_le1 : ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun i _ =>
        Real.exp_le_one_iff.mpr (by nlinarith [gffEig_pos hmL (g i)])
    have hprod_ge : Real.exp (-((d₀ : ℝ) * δ * Λ_K / 2)) ≤ ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2) := by
      rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
      calc -((d₀ : ℝ) * δ * Λ_K / 2) = ∑ _i : Fin d₀, -(δ * Λ_K / 2) := by simp; ring
        _ ≤ ∑ i : Fin d₀, -δ * gffEig mL (g i) / 2 := Finset.sum_le_sum fun i _ => by nlinarith [heig_le i]
    have h1sub : 1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2) ≤ (d₀ : ℝ) * δ * Λ_K / 2 := by
      linarith [Real.add_one_le_exp (-((d₀ : ℝ) * δ * Λ_K / 2))]
    exact pow_le_pow_left₀ (by linarith) h1sub 2
  have hhigh : (d₀.factorial : ℝ) * ∑ g ∈ P_N \ P_K,
        (1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 * term g ≤
      wickConvConst mL d₀ * (∫ x in unitSquare, (f x) ^ 2) * ((K : ℝ) + 1)⁻¹ := by
    have hstep1 : ∑ g ∈ P_N \ P_K, (1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 * term g ≤
        ∑ g ∈ P_N \ P_K, term g := Finset.sum_le_sum fun g _ => by
      have hp0 : 0 ≤ ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hp1 : ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun i _ =>
          Real.exp_le_one_iff.mpr (by nlinarith [gffEig_pos hmL (g i)])
      exact mul_le_of_le_one_left (hterm_nn g) (by nlinarith)
    have htail_eq : (d₀.factorial : ℝ) * ∑ g ∈ P_N \ P_K, term g =
        ∫ ω, (wickSmeared mL N d₀ f ω - wickSmeared mL K d₀ f ω) ^ 2 ∂μ := by
      rw [integral_wickSmeared_sub_sq mL hmL hKN d₀ hf_meas hM hf_bd,
        integral_gffCov_pow_mul_eq_convSum mL N d₀ hf_meas hM hf_bd,
        integral_gffCov_pow_mul_eq_convSum mL K d₀ hf_meas hM hf_bd,
        ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans
      (htail_eq ▸ integral_wickSmeared_sub_sq_le mL hmL hKN hd₀ hf_meas hM hf_bd)
  have hK_eq : (d₀.factorial : ℝ) * ∑ g ∈ P_K, term g = ∫ ω, (wickSmeared mL K d₀ f ω) ^ 2 ∂μ := by
    have h := integral_wickSmeared_mul mL hmL (N₁ := K) (N₂ := K) le_rfl d₀ d₀ hf_meas hf_meas hM hM hf_bd hf_bd
    simp only [↓reduceIte] at h
    rw [← integral_gffCov_pow_mul_eq_convSum mL K d₀ hf_meas hM hf_bd, ← h]
    exact integral_congr_ae (Eventually.of_forall fun _ => (sq _).symm)
  rw [hsub_eq, ← Finset.sum_sdiff hsub, mul_add, add_comm]
  have hlow' : (d₀.factorial : ℝ) * ∑ g ∈ P_K, (1 - ∏ i : Fin d₀, Real.exp (-δ * gffEig mL (g i) / 2)) ^ 2 * term g ≤
      ((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * ∫ ω, (wickSmeared mL K d₀ f ω) ^ 2 ∂μ := by
    calc _ ≤ (d₀.factorial : ℝ) * (((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * ∑ g ∈ P_K, term g) :=
          mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg d₀.factorial)
      _ = ((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * ((d₀.factorial : ℝ) * ∑ g ∈ P_K, term g) := by ring
      _ = _ := by rw [hK_eq]
  linarith

/-! ### 2. Summable-`L²` Fatou Passage -/

/-- **Summable-`L²` Fatou Passage for Finite Products of Even Powers:**
if `X r α → W α` in `L²(μ)` with `∫ (X r α - W α)² ≤ (1/2)^r` for every `α : ι` (`Fintype ι`),
and `∫ ∏ α, (X r α)^{2q} ≤ B_r` with `B_r → B`, then `∫⁻ ∏ α, ofReal ((W α)^{2q}) ≤ ofReal B`. -/
theorem lintegral_prod_le_of_L2_summable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (q : ℕ) (X : ℕ → ι → Ω → ℝ) (W : ι → Ω → ℝ)
    (hX_m : ∀ r α, Measurable (X r α)) (hW_m : ∀ α, Measurable (W α))
    (hL2 : ∀ r α, ∫ ω, (X r α ω - W α ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) ^ r)
    (hL2_int : ∀ r α, Integrable (fun ω => (X r α ω - W α ω) ^ 2) μ)
    {Bseq : ℕ → ℝ} {B : ℝ} (hB_lim : Tendsto Bseq atTop (nhds B))
    (hprod_int : ∀ r, Integrable (fun ω => ∏ α : ι, (X r α ω) ^ (2 * q)) μ)
    (hprod_le : ∀ r, ∫ ω, ∏ α : ι, (X r α ω) ^ (2 * q) ∂μ ≤ Bseq r) :
    ∫⁻ ω, ∏ α : ι, ENNReal.ofReal ((W α ω) ^ (2 * q)) ∂μ ≤ ENNReal.ofReal B := by
  have hae_conv : ∀ α : ι, ∀ᵐ ω ∂μ, Tendsto (fun r => X r α ω) atTop (nhds (W α ω)) := fun α => by
    have hm_r : ∀ r : ℕ, Measurable (fun ω => ENNReal.ofReal ((X r α ω - W α ω) ^ 2)) := fun r =>
      ENNReal.measurable_ofReal.comp (((hX_m r α).sub (hW_m α)).pow_const 2)
    have hsum_lint : ∫⁻ ω, ∑' r : ℕ, ENNReal.ofReal ((X r α ω - W α ω) ^ 2) ∂μ < ⊤ := by
      rw [lintegral_tsum (f := fun r ω => ENNReal.ofReal ((X r α ω - W α ω) ^ 2)) fun r => (hm_r r).aemeasurable]
      calc ∑' r : ℕ, ∫⁻ ω, ENNReal.ofReal ((X r α ω - W α ω) ^ 2) ∂μ
          = ∑' r : ℕ, ENNReal.ofReal (∫ ω, (X r α ω - W α ω) ^ 2 ∂μ) :=
            tsum_congr fun r => (ofReal_integral_eq_lintegral_ofReal (hL2_int r α) (Eventually.of_forall fun _ => sq_nonneg _)).symm
        _ ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal (hL2 r α)
        _ = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ r) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum hm_r) hsum_lint.ne] with ω hω
    have hsum_r : Summable (fun r : ℕ => (X r α ω - W α ω) ^ 2) :=
      (ENNReal.summable_toReal hω.ne).congr fun r => ENNReal.toReal_ofReal (sq_nonneg _)
    have habs0 : Tendsto (fun r => |X r α ω - W α ω|) atTop (nhds 0) :=
      ((Real.continuous_sqrt.tendsto 0).comp hsum_r.tendsto_atTop_zero).congr
        (fun r => Real.sqrt_sq_eq_abs _) |> fun h => by simpa [Real.sqrt_zero] using h
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Real.norm_eq_abs] using habs0
  have hae_prod : ∀ᵐ ω ∂μ, Tendsto (fun r => ∏ α : ι, ENNReal.ofReal ((X r α ω) ^ (2 * q))) atTop
      (nhds (∏ α : ι, ENNReal.ofReal ((W α ω) ^ (2 * q)))) := by
    filter_upwards [ae_all_iff.mpr hae_conv] with ω hω
    have hR : Tendsto (fun r => ∏ α : ι, (X r α ω) ^ (2 * q)) atTop (nhds (∏ α : ι, (W α ω) ^ (2 * q))) :=
      tendsto_finsetProd Finset.univ fun α _ => (hω α).pow (2 * q)
    have hE := (ENNReal.continuous_ofReal.tendsto _).comp hR
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => (even_two_mul q).pow_nonneg _] at hE
    exact hE.congr fun r => ENNReal.ofReal_prod_of_nonneg fun _ _ => (even_two_mul q).pow_nonneg _
  have hfatou : ∫⁻ ω, ∏ α : ι, ENNReal.ofReal ((W α ω) ^ (2 * q)) ∂μ ≤
      liminf (fun r => ∫⁻ ω, ∏ α : ι, ENNReal.ofReal ((X r α ω) ^ (2 * q)) ∂μ) atTop := by
    rw [lintegral_congr_ae (hae_prod.mono fun ω hω => hω.liminf_eq.symm)]
    exact lintegral_liminf_le fun r => Finset.measurable_prod Finset.univ fun α _ =>
      ENNReal.measurable_ofReal.comp ((hX_m r α).pow_const (2 * q))
  have hstep : ∀ r, ∫⁻ ω, ∏ α : ι, ENNReal.ofReal ((X r α ω) ^ (2 * q)) ∂μ ≤ ENNReal.ofReal (Bseq r) := fun r => by
    have hrew : (fun ω => ∏ α : ι, ENNReal.ofReal ((X r α ω) ^ (2 * q))) =
        fun ω => ENNReal.ofReal (∏ α : ι, (X r α ω) ^ (2 * q)) := funext fun ω =>
      (ENNReal.ofReal_prod_of_nonneg fun _ _ => (even_two_mul q).pow_nonneg _).symm
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (hprod_int r)
      (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (even_two_mul q).pow_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hprod_le r)
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall hstep)).trans_eq
    ((ENNReal.continuous_ofReal.tendsto B).comp hB_lim).liminf_eq)

/-- Elementary `L^{d₀}` shift bound (`d₀ ∈ {1, 2, 3}`) on a probability measure `μ`:
if `|C| ≤ G₀ + η` a.e. (`G₀ ≥ 0`, `η ≥ 0`) and `∫ G₀^{d₀} ≤ M^{d₀}`, then
`(∫ |C|^{d₀})^{1/d₀} ≤ M + η`. -/
theorem rpow_inv_integral_abs_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {d₀ : ℕ} (hd1 : 1 ≤ d₀) (hd3 : d₀ ≤ 3)
    {C G₀ : α → ℝ} (hC_m : Measurable C) (hG_m : Measurable G₀) (hG_nn : ∀ p, 0 ≤ G₀ p)
    (hG_int : Integrable (fun p => (G₀ p) ^ d₀) μ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hae : ∀ᵐ p ∂μ, |C p| ≤ G₀ p + η) (hGM : ∫ p, (G₀ p) ^ d₀ ∂μ ≤ M ^ d₀) :
    (∫ p, |C p| ^ d₀ ∂μ) ^ ((1 : ℝ) / (d₀ : ℝ)) ≤ M + η := by
  have hC_int : Integrable (fun p => |C p| ^ d₀) μ := by
    refine ((hG_int.add (integrable_const (η ^ d₀))).const_mul ((2 : ℝ) ^ d₀)).mono'
      (hC_m.abs.pow_const d₀).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) d₀)]
    have hmax : (max (G₀ p) η) ^ d₀ ≤ (G₀ p) ^ d₀ + η ^ d₀ := by
      rcases le_total (G₀ p) η with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
        linarith [pow_nonneg (hG_nn p) d₀, pow_nonneg hη d₀]
    calc |C p| ^ d₀ ≤ (G₀ p + η) ^ d₀ := pow_le_pow_left₀ (abs_nonneg _) hp d₀
      _ ≤ (2 * max (G₀ p) η) ^ d₀ := pow_le_pow_left₀ (by linarith [hG_nn p]) (by linarith [le_max_left (G₀ p) η, le_max_right (G₀ p) η]) d₀
      _ = (2 : ℝ) ^ d₀ * (max (G₀ p) η) ^ d₀ := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ d₀ * ((G₀ p) ^ d₀ + η ^ d₀) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hG0_nn : 0 ≤ ∫ p, G₀ p ∂μ := integral_nonneg hG_nn
  have hbound : ∫ p, |C p| ^ d₀ ∂μ ≤ (M + η) ^ d₀ := by
    interval_cases d₀
    · simp only [pow_one] at hC_int hG_int hGM ⊢
      have hle : ∫ p, |C p| ∂μ ≤ ∫ p, (G₀ p + η) ∂μ := integral_mono_ae hC_int (hG_int.add (integrable_const η)) hae
      rw [integral_add hG_int (integrable_const η), integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; linarith
    · have hG1_int : Integrable G₀ μ := (hG_int.add (integrable_const (1 : ℝ))).mono' hG_m.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn p)]; dsimp; nlinarith [sq_nonneg (G₀ p - 1)])
      have hG1_le : ∫ p, G₀ p ∂μ ≤ M := by
        have hcs := integral_mul_cauchy_schwarz (μ := μ) (Y := fun _ => (1 : ℝ)) hG_m measurable_const hG_int (integrable_const _)
        simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs; nlinarith
      have h12 : Integrable (fun p => (G₀ p) ^ 2 + 2 * η * G₀ p) μ := hG_int.add (hG1_int.const_mul _)
      have hle : ∫ p, |C p| ^ 2 ∂μ ≤ ∫ p, (((G₀ p) ^ 2 + 2 * η * G₀ p) + η ^ 2) ∂μ :=
        integral_mono_ae hC_int (h12.add (integrable_const (η ^ 2))) (hae.mono fun p hp => by have := pow_le_pow_left₀ (abs_nonneg _) hp 2; linarith)
      rw [integral_add h12 (integrable_const _), integral_add hG_int (hG1_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; nlinarith
    · have hG1_int : Integrable G₀ μ := (hG_int.add (integrable_const (1 : ℝ))).mono' hG_m.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn p)]; dsimp; nlinarith [sq_nonneg (G₀ p - 1), mul_nonneg (hG_nn p) (sq_nonneg (G₀ p - 1))])
      have hG2_int : Integrable (fun p => (G₀ p) ^ 2) μ := (hG_int.add (integrable_const (1 : ℝ))).mono' (hG_m.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (G₀ p - 1), mul_nonneg (hG_nn p) (sq_nonneg (G₀ p - 1))])
      have hG2_le : ∫ p, (G₀ p) ^ 2 ∂μ ≤ M ^ 2 := by
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · have hae0 := (integral_eq_zero_iff_of_nonneg (fun p => pow_nonneg (hG_nn p) 3) hG_int).mp
            (le_antisymm (by simpa using hGM) (integral_nonneg fun p => pow_nonneg (hG_nn p) 3))
          rw [integral_congr_ae (show (fun p => (G₀ p) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) from hae0.mono fun p hp => by
            dsimp at hp; have : G₀ p = 0 := by rcases eq_or_lt_of_le (hG_nn p) with h | h; exact h.symm; exfalso; nlinarith [sq_pos_of_pos h]
            simp [this]), integral_zero]; norm_num
        · have h3 := integral_mono (hG2_int.const_mul (3 * M))
            (show Integrable (fun p => M ^ 3 + 2 * (G₀ p) ^ 3) μ from (integrable_const (M ^ 3)).add (hG_int.const_mul 2)) fun p => by
              nlinarith [mul_nonneg (sq_nonneg (G₀ p - M)) (show 0 ≤ 2 * G₀ p + M by linarith [hG_nn p])]
          rw [integral_const_mul, integral_add (integrable_const _) (hG_int.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul] at h3; nlinarith
      have hG1_le : ∫ p, G₀ p ∂μ ≤ M := by
        have hcs := integral_mul_cauchy_schwarz (μ := μ) (Y := fun _ => (1 : ℝ)) hG_m measurable_const hG2_int (integrable_const _)
        simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs; nlinarith
      have h12 : Integrable (fun p => (G₀ p) ^ 3 + 3 * η * (G₀ p) ^ 2) μ := hG_int.add (hG2_int.const_mul _)
      have h123 : Integrable (fun p => ((G₀ p) ^ 3 + 3 * η * (G₀ p) ^ 2) + 3 * η ^ 2 * G₀ p) μ := h12.add (hG1_int.const_mul _)
      have hle : ∫ p, |C p| ^ 3 ∂μ ≤ ∫ p, ((((G₀ p) ^ 3 + 3 * η * (G₀ p) ^ 2) + 3 * η ^ 2 * G₀ p) + η ^ 3) ∂μ :=
        integral_mono_ae hC_int (h123.add (integrable_const (η ^ 3))) (hae.mono fun p hp => by have := pow_le_pow_left₀ (abs_nonneg _) hp 3; linarith)
      rw [integral_add h123 (integrable_const _), integral_add h12 (hG1_int.const_mul _), integral_add hG_int (hG2_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; nlinarith [sq_nonneg η]
  have hd_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd1
  calc (∫ p, |C p| ^ d₀ ∂μ) ^ ((1 : ℝ) / (d₀ : ℝ))
      ≤ ((M + η) ^ d₀) ^ ((1 : ℝ) / (d₀ : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) d₀) hbound (by positivity)
    _ = M + η := by
        rw [← Real.rpow_natCast (M + η) d₀, ← Real.rpow_mul (by linarith), one_div, mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]

end

end SymmetryPhysics.QFT2D.Phi42D
