/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonJitterMeasure

/-!
# Subcritical `β² < 4π` Cauchy-Determinant & Neutral Coulomb-Gas Stability Bound

Proves the all-`n` neutral Coulomb-gas stability bound for the dominating kernel
`sgDomBigKernel m δ = smoothMasslessGreen2D δ + sgDomPlusKernel m` in the full subcritical
regime `0 ≤ β² < 4π` (`α = β² / (4π) < 1`):

1. **Finite-Sum `L^{2α}` Bound (`sum_rpow_le_card_mul_sum_rpow`):** proves
   `(∑ i, a i)^p ≤ (card ι)^{max(p - 1, 0)} ∑ i, (a i)^p` for all `p ≥ 0` and `a ≥ 0`.
2. **All-`n` Cauchy–Jensen Bound (`exp_neg_beta_sq_neutralPairEnergy_smoothMassless_le`):**
   combines Jensen's inequality for `exp`, `cauchyDet_mul_exp_masslessGreen2D`, Leibniz's
   expansion of the Cauchy determinant, and `sum_rpow_le_card_mul_sum_rpow` to prove
   `exp(-4π α · E(smoothMasslessGreen2D δ; x, y)) ≤ (n!)^{max(2α - 1, 0)} ∑_{σ ∈ S_n} ∏_i sgPairKernel δ α (x_i, y_{σ i})`.
3. **PD Self-Energy & Grid Neutral-Gas Sum (`neg_neutralPairEnergy_sgDomPlusKernel_le`,
   `sum_neutral_exp_sgDomBigKernel_le`, `summable_sg_stability_series`):** combines the
   Cauchy–Jensen bound with positive definiteness of `sgDomPlusKernel m` on `quarterSquare`
   to bound the `2n`-point weighted grid sum by `(n!)^{max(2α, 1)} (e^{β² M_+} J_grid)^n`,
   establishing summability of the full neutral stability series for all `0 ≤ β² < 4π` and `μ ∈ ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

private lemma norm_zOfPt_sub_eq_local (a b : ℝ × ℝ) : ‖zOfPt a - zOfPt b‖ = ‖zOfPt (a - b)‖ := by
  congr 1; unfold zOfPt; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-! ### 1. Finite-Sum `L^{2α}` Bound & Jitter Helper Lemmas -/

/-- Elementary finite-sum `rpow` bound: for all `p ≥ 0` and nonnegative `a : ι → ℝ` on a finite
nonempty type `ι`, `(∑ i, a i) ^ p ≤ (Fintype.card ι : ℝ) ^ (max (p - 1) 0) * ∑ i, (a i) ^ p`. -/
theorem sum_rpow_le_card_mul_sum_rpow {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp : 0 ≤ p)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, a i) ^ p ≤
      ((Fintype.card ι : ℝ) ^ (max (p - 1) 0)) * ∑ i : ι, (a i) ^ p := by
  by_cases hp1 : p ≤ 1
  · rw [max_eq_right (by linarith : p - 1 ≤ 0), Real.rpow_zero, one_mul]
    by_cases hS : ∑ i : ι, a i = 0
    · rw [hS]
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp; exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
      · rw [Real.zero_rpow hp_pos.ne']; exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) p
    · have hS_pos : 0 < ∑ i : ι, a i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha i) (Ne.symm hS)
      have hle : ∀ i : ι, a i / (∑ j : ι, a j) ≤ (a i / (∑ j : ι, a j)) ^ p := fun i => by
        have h0 : 0 ≤ a i / (∑ j : ι, a j) := div_nonneg (ha i) hS_pos.le
        have h1 : a i / (∑ j : ι, a j) ≤ 1 := (div_le_one hS_pos).mpr
          (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))
        rcases eq_or_lt_of_le h0 with hz | hpos
        · rw [← hz]; exact Real.rpow_nonneg le_rfl p
        · conv_lhs => rw [← Real.rpow_one (a i / ∑ j : ι, a j)]
          exact Real.rpow_le_rpow_of_exponent_ge hpos h1 hp1
      have hsum : (1 : ℝ) ≤ ∑ i : ι, (a i / (∑ j : ι, a j)) ^ p := by
        calc (1 : ℝ) = (∑ i : ι, a i) / (∑ j : ι, a j) := (div_self hS_pos.ne').symm
          _ = ∑ i : ι, a i / (∑ j : ι, a j) := by rw [Finset.sum_div]
          _ ≤ ∑ i : ι, (a i / (∑ j : ι, a j)) ^ p := Finset.sum_le_sum fun i _ => hle i
      have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_pos_of_pos hS_pos p).le
      rw [mul_one, Finset.mul_sum] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Real.div_rpow (ha i) hS_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hS_pos p).ne']
  · push Not at hp1
    rw [max_eq_left (by linarith : 0 ≤ p - 1)]
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp1.le
    have hjen := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : ι => ((Fintype.card ι : ℝ)⁻¹)) (p := a)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun i _ => ha i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun i _ => ha i)] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen (Real.rpow_pos_of_pos hcard_pos p).le
    have hl : (Fintype.card ι : ℝ) ^ p * (((Fintype.card ι : ℝ)⁻¹) ^ p * (∑ i : ι, a i) ^ p) =
        (∑ i : ι, a i) ^ p := by
      rw [← mul_assoc, ← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
        mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul]
    have hr : (Fintype.card ι : ℝ) ^ p * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i ^ p) =
        (Fintype.card ι : ℝ) ^ (p - 1) * ∑ i : ι, a i ^ p := by
      rw [← mul_assoc, show (Fintype.card ι : ℝ) ^ p * (Fintype.card ι : ℝ)⁻¹ =
        (Fintype.card ι : ℝ) ^ (p - 1) by rw [Real.rpow_sub hcard_pos, Real.rpow_one, div_eq_mul_inv]]
    linarith

private lemma ae_distinct_jitter {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    ∀ᵐ q ∂jitterProb δ n,
      Function.Injective (fun i => x i + q.1 i) ∧
      Function.Injective (fun j => y j + q.2 j) ∧
      ∀ i j : Fin n, x i + q.1 i ≠ y j + q.2 j := by
  have : IsProbabilityMeasure (gauss2DProb (δ / 2)) := isProbabilityMeasure_gauss2DProb (by positivity)
  let μ_n := jitterProb δ n
  have hdiag_zero : ∀ c : ℝ × ℝ,
      ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = c} = 0 := fun c => by
    have hset : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = c} :=
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
    rw [Measure.prod_apply hset]
    have hsec0 : ∀ u : ℝ × ℝ, gauss2DProb (δ / 2) (Prod.mk u ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = c}) = 0 := fun u => by
      have hsec : Prod.mk u ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = c} = {u - c} := by
        ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
      rw [hsec]; unfold gauss2DProb
      have hv0 : volume ({u - c} : Set (ℝ × ℝ)) = 0 := by
        have hsub : ({u - c} : Set (ℝ × ℝ)) = ({(u - c).1} : Set ℝ) ×ˢ ({(u - c).2} : Set ℝ) := by
          ext p; simp [Prod.ext_iff]
        rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      rw [withDensity_apply _ (measurableSet_singleton _), Measure.restrict_eq_zero.mpr hv0, lintegral_zero_measure]
    rw [lintegral_congr hsec0, lintegral_zero]
  have hzero_of_mp : ∀ (φ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
      MeasurePreserving φ μ_n ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) →
      ∀ᵐ q ∂μ_n, a + (φ q).1 ≠ b + (φ q).2 := fun φ a b hmp => by
    have h0 : μ_n {q | a + (φ q).1 = b + (φ q).2} = 0 := by
      have hpre : {q | a + (φ q).1 = b + (φ q).2} = φ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = b - a} := by
        ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        constructor <;> intro h
        · have h1 := congrArg (· - (a + (φ q).2)) h; abel_nf at h1 ⊢; exact h1
        · have h1 := congrArg (· + (a + (φ q).2)) h; abel_nf at h1 ⊢; exact h1
      have hms : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 - p.2 = b - a} :=
        (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
      rw [hpre, ← Measure.map_apply hmp.measurable hms, hmp.map_eq, hdiag_zero]
    rw [ae_iff]; simpa using h0
  have hxx : ∀ᵐ q ∂μ_n, ∀ i j : Fin n, i ≠ j → x i + q.1 i ≠ x j + q.1 j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (hzero_of_mp (fun q => (q.1 i, q.1 j)) (x i) (x j)
        ((measurePreserving_pi_pair hij).comp MeasureTheory.measurePreserving_fst)).mono fun _ h _ => h
  have hyy : ∀ᵐ q ∂μ_n, ∀ i j : Fin n, i ≠ j → y i + q.2 i ≠ y j + q.2 j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (hzero_of_mp (fun q => (q.2 i, q.2 j)) (y i) (y j)
        ((measurePreserving_pi_pair hij).comp MeasureTheory.measurePreserving_snd)).mono fun _ h _ => h
  have hxy : ∀ᵐ q ∂μ_n, ∀ i j : Fin n, x i + q.1 i ≠ y j + q.2 j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact hzero_of_mp (fun q => (q.1 i, q.2 j)) (x i) (y j)
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n => gauss2DProb (δ / 2)) i).prod
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gauss2DProb (δ / 2)) j))
  filter_upwards [hxx, hyy, hxy] with q h1 h2 h3
  exact ⟨fun i j hij => by_contra fun hne => h1 i j hne hij,
    fun i j hij => by_contra fun hne => h2 i j hne hij, h3⟩

private lemma integral_neutralPairEnergy_jitter {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    Integrable (fun q => neutralPairEnergy masslessGreen2D (fun i => x i + q.1 i) (fun j => y j + q.2 j))
      (jitterProb δ n) ∧
    ∫ q, neutralPairEnergy masslessGreen2D (fun i => x i + q.1 i) (fun j => y j + q.2 j) ∂jitterProb δ n =
      neutralPairEnergy (smoothMasslessGreen2D δ) x y := by
  have : IsProbabilityMeasure (gauss2DProb (δ / 2)) := isProbabilityMeasure_gauss2DProb (by positivity)
  let μ_n := jitterProb δ n
  have hG0_meas : Measurable (fun u : ℝ × ℝ => -(1 / (2 * Real.pi)) * Real.log ‖zOfPt u‖) :=
    measurable_const.mul (Real.measurable_log.comp (by unfold zOfPt; fun_prop : Continuous _).norm.measurable)
  have hpair_eq : ∀ (a b : ℝ × ℝ),
      Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => masslessGreen2D (a + p.1) (b + p.2))
        ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) ∧
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), masslessGreen2D (a + p.1) (b + p.2)
          ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) =
        smoothMasslessGreen2D δ a b := fun a b => by
    have hrew : ∀ u v : ℝ × ℝ, masslessGreen2D u v = -(1 / (2 * Real.pi)) * Real.log ‖zOfPt (u - v)‖ := fun u v => by
      unfold masslessGreen2D; congr 2; exact norm_zOfPt_sub_eq_local u v
    have h := integral_gauss2DProb_prod_sub hδ hG0_meas a b (by
      simpa only [← hrew] using integrable_gauss2D_mul_masslessGreen2D hδ a b)
    simpa only [← hrew, smoothMasslessGreen2D] using h
  have hpair_pull : ∀ (φ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
      MeasurePreserving φ μ_n ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) →
      Integrable (fun q => masslessGreen2D (a + (φ q).1) (b + (φ q).2)) μ_n ∧
      ∫ q, masslessGreen2D (a + (φ q).1) (b + (φ q).2) ∂μ_n = smoothMasslessGreen2D δ a b := fun φ a b hmp => by
    have hpe := hpair_eq a b
    have hmeas_g : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => masslessGreen2D (a + p.1) (b + p.2))
        (Measure.map φ μ_n) := by rw [hmp.map_eq]; exact hpe.1.aestronglyMeasurable
    have heq_int : ∫ q, masslessGreen2D (a + (φ q).1) (b + (φ q).2) ∂μ_n =
        ∫ p, masslessGreen2D (a + p.1) (b + p.2) ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_g]
    exact ⟨hmp.integrable_comp_of_integrable hpe.1, heq_int.trans hpe.2⟩
  have hpair_xx : ∀ {i j : Fin n}, i ≠ j →
      Integrable (fun q => masslessGreen2D (x i + q.1 i) (x j + q.1 j)) μ_n ∧
      ∫ q, masslessGreen2D (x i + q.1 i) (x j + q.1 j) ∂μ_n = smoothMasslessGreen2D δ (x i) (x j) := fun {i j} hij =>
    hpair_pull (fun q => (q.1 i, q.1 j)) (x i) (x j)
      ((measurePreserving_pi_pair (μ := gauss2DProb (δ / 2)) hij).comp MeasureTheory.measurePreserving_fst)
  have hpair_yy : ∀ {i j : Fin n}, i ≠ j →
      Integrable (fun q => masslessGreen2D (y i + q.2 i) (y j + q.2 j)) μ_n ∧
      ∫ q, masslessGreen2D (y i + q.2 i) (y j + q.2 j) ∂μ_n = smoothMasslessGreen2D δ (y i) (y j) := fun {i j} hij =>
    hpair_pull (fun q => (q.2 i, q.2 j)) (y i) (y j)
      ((measurePreserving_pi_pair (μ := gauss2DProb (δ / 2)) hij).comp MeasureTheory.measurePreserving_snd)
  have hpair_xy : ∀ (i j : Fin n),
      Integrable (fun q => masslessGreen2D (x i + q.1 i) (y j + q.2 j)) μ_n ∧
      ∫ q, masslessGreen2D (x i + q.1 i) (y j + q.2 j) ∂μ_n = smoothMasslessGreen2D δ (x i) (y j) := fun i j =>
    hpair_pull (fun q => (q.1 i, q.2 j)) (x i) (y j)
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n => gauss2DProb (δ / 2)) i).prod
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gauss2DProb (δ / 2)) j))
  have hixx : Integrable (fun q => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      masslessGreen2D (x i + q.1 i) (x j + q.1 j)) μ_n :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hpair_xx (ne_of_lt (Finset.mem_filter.mp hj).2)).1
  have hiyy : Integrable (fun q => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      masslessGreen2D (y i + q.2 i) (y j + q.2 j)) μ_n :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hpair_yy (ne_of_lt (Finset.mem_filter.mp hj).2)).1
  have hixy : Integrable (fun q => ∑ i : Fin n, ∑ j : Fin n,
      masslessGreen2D (x i + q.1 i) (y j + q.2 j)) μ_n :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hpair_xy i j).1
  refine ⟨(hixx.add hiyy).sub hixy, ?_⟩
  unfold neutralPairEnergy; dsimp only
  have hixx_yy : Integrable (fun q => (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        masslessGreen2D (x i + q.1 i) (x j + q.1 j)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        masslessGreen2D (y i + q.2 i) (y j + q.2 j)) μ_n := hixx.add hiyy
  rw [integral_sub hixx_yy hixy, integral_add hixx hiyy,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hpair_xx (ne_of_lt (Finset.mem_filter.mp hj).2)).1,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (hpair_yy (ne_of_lt (Finset.mem_filter.mp hj).2)).1,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hpair_xy i j).1]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [integral_finsetSum _ fun j hj => (hpair_xx (ne_of_lt (Finset.mem_filter.mp hj).2)).1]
        exact Finset.sum_congr rfl fun j hj => (hpair_xx (ne_of_lt (Finset.mem_filter.mp hj).2)).2
    · exact Finset.sum_congr rfl fun i _ => by
        rw [integral_finsetSum _ fun j hj => (hpair_yy (ne_of_lt (Finset.mem_filter.mp hj).2)).1]
        exact Finset.sum_congr rfl fun j hj => (hpair_yy (ne_of_lt (Finset.mem_filter.mp hj).2)).2
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ fun j _ => (hpair_xy i j).1]
      exact Finset.sum_congr rfl fun j _ => (hpair_xy i j).2

/-! ### 2. All-`n` Subcritical Cauchy–Jensen Inequality -/

/-- **All-`n` Subcritical Cauchy–Jensen Inequality:** for all `δ > 0`, `0 ≤ α < 1`, `n : ℕ`,
and `x, y : Fin n → ℝ²`,
`exp(-4π α · E(smoothMasslessGreen2D δ; x, y)) ≤ (n!)^{max(2α - 1, 0)} ∑_{σ ∈ S_n} ∏_i sgPairKernel δ α (x_i, y_{σ i})`. -/
theorem exp_neg_beta_sq_neutralPairEnergy_smoothMassless_le {δ α : ℝ} (hδ : 0 < δ)
    (hα : 0 ≤ α) (hα1 : α < 1) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    Real.exp (-(4 * Real.pi * α * neutralPairEnergy (smoothMasslessGreen2D δ) x y)) ≤
      ((n.factorial : ℝ) ^ (max (2 * α - 1) 0)) *
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, sgPairKernel δ α (x i) (y (σ i)) := by
  have : IsProbabilityMeasure (gauss2DProb (δ / 2)) := isProbabilityMeasure_gauss2DProb (by positivity)
  have : IsProbabilityMeasure (jitterProb δ n) := by unfold jitterProb; infer_instance
  let μ_n := jitterProb δ n
  let E_fn : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun q =>
    neutralPairEnergy masslessGreen2D (fun i => x i + q.1 i) (fun j => y j + q.2 j)
  obtain ⟨hE_int, hE_exp⟩ := integral_neutralPairEnergy_jitter hδ x y
  let F : Equiv.Perm (Fin n) → (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun σ q =>
    ∏ i : Fin n, ‖zOfPt (x i + q.1 i) - zOfPt (y (σ i) + q.2 (σ i))‖ ^ (-(2 * α))
  have hF_eval : ∀ σ : Equiv.Perm (Fin n),
      Integrable (F σ) μ_n ∧ ∫ q, F σ q ∂μ_n = ∏ i : Fin n, sgPairKernel δ α (x i) (y (σ i)) := fun σ => by
    have hmp := measurePreserving_prod_pi_zip (μ := gauss2DProb (δ / 2)) σ
    let g_i : Fin n → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun i p =>
      ‖zOfPt (x i + p.1) - zOfPt (y (σ i) + p.2)‖ ^ (-(2 * α))
    have hg_eval : ∀ i : Fin n,
        Integrable (g_i i) ((gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) ∧
        ∫ p, g_i i p ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) =
          sgPairKernel δ α (x i) (y (σ i)) := fun i => by
      have hmeas_n : Measurable (fun u : ℝ × ℝ => ‖zOfPt u‖ ^ (-(2 * α))) :=
        ((by unfold zOfPt; fun_prop : Continuous zOfPt).norm.measurable).pow_const (-(2 * α))
      have h := integral_gauss2DProb_prod_sub hδ hmeas_n (x i) (y (σ i))
        (by
          refine (integrable_gauss2D_mul_rpow_norm hδ hα hα1 (x i) (y (σ i))).congr (Eventually.of_forall fun w => ?_)
          dsimp only; rw [norm_zOfPt_sub_eq_local])
      refine ⟨h.1.congr (Eventually.of_forall fun p => by dsimp only [g_i]; rw [norm_zOfPt_sub_eq_local]), ?_⟩
      have hcongr : ∫ p, g_i i p ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) =
          ∫ p, ‖zOfPt (x i + p.1 - (y (σ i) + p.2))‖ ^ (-(2 * α)) ∂(gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2)) :=
        integral_congr_ae (Eventually.of_forall fun p => by dsimp only [g_i]; rw [norm_zOfPt_sub_eq_local])
      rw [hcongr, h.2]; unfold sgPairKernel
      exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [norm_zOfPt_sub_eq_local])
    have hprod_int := MeasureTheory.Integrable.fintype_prod (fun i => (hg_eval i).1)
    have hprod_eq : ∫ h, (∏ i : Fin n, g_i i (h i))
        ∂(Measure.pi fun _ : Fin n => (gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) =
        ∏ i : Fin n, sgPairKernel δ α (x i) (y (σ i)) := by
      rw [MeasureTheory.integral_fintype_prod_eq_prod]
      exact Finset.prod_congr rfl fun i _ => (hg_eval i).2
    have hmeas_prod : AEStronglyMeasurable (fun h : Fin n → (ℝ × ℝ) × (ℝ × ℝ) => ∏ i : Fin n, g_i i (h i))
        (Measure.map (fun q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => fun i => (q.1 i, q.2 (σ i))) μ_n) := by
      dsimp only [μ_n, jitterProb]; rw [hmp.map_eq]; exact hprod_int.aestronglyMeasurable
    have heq_int : ∫ q, F σ q ∂μ_n = ∫ h, (∏ i : Fin n, g_i i (h i))
        ∂(Measure.pi fun _ : Fin n => (gauss2DProb (δ / 2)).prod (gauss2DProb (δ / 2))) := by
      have h1 := integral_map hmp.measurable.aemeasurable hmeas_prod
      dsimp only [μ_n, jitterProb] at h1 ⊢
      rw [hmp.map_eq] at h1; exact h1.symm
    exact ⟨hmp.integrable_comp_of_integrable hprod_int, heq_int.trans hprod_eq⟩
  let C_fac : ℝ := (n.factorial : ℝ) ^ (max (2 * α - 1) 0)
  have hdom_ae : ∀ᵐ q ∂μ_n, Real.exp (-(4 * Real.pi * α * E_fn q)) ≤ C_fac * ∑ σ : Equiv.Perm (Fin n), F σ q := by
    filter_upwards [ae_distinct_jitter hδ x y] with q ⟨hxq, hyq, hxyq⟩
    have hcauchy := cauchyDet_mul_exp_masslessGreen2D (fun i => x i + q.1 i) (fun j => y j + q.2 j) hxq hyq hxyq
    have hexp_eq : Real.exp (-(4 * Real.pi * E_fn q)) =
        ‖(cauchyMatrix (zOfPt ∘ fun i => x i + q.1 i) (zOfPt ∘ fun j => y j + q.2 j)).det‖ ^ 2 := by
      rw [Real.exp_neg]; exact (eq_inv_of_mul_eq_one_left (by simpa [E_fn] using hcauchy)).symm
    have hpow_eq : Real.exp (-(4 * Real.pi * α * E_fn q)) =
        ‖(cauchyMatrix (zOfPt ∘ fun i => x i + q.1 i) (zOfPt ∘ fun j => y j + q.2 j)).det‖ ^ (2 * α) := by
      have h1 : Real.exp (-(4 * Real.pi * α * E_fn q)) = (Real.exp (-(4 * Real.pi * E_fn q))) ^ α := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [h1, hexp_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; push_cast; rfl
    rw [hpow_eq]
    have hleib : ‖(cauchyMatrix (zOfPt ∘ fun i => x i + q.1 i) (zOfPt ∘ fun j => y j + q.2 j)).det‖ ≤
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ‖zOfPt (x i + q.1 i) - zOfPt (y (σ i) + q.2 (σ i))‖⁻¹ := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [Units.smul_def, zsmul_eq_mul, norm_mul,
        show ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
        one_mul, norm_prod]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => by simp [cauchyMatrix, Matrix.transpose_apply, Function.comp_apply])
    have hstep1 := Real.rpow_le_rpow (norm_nonneg _) hleib (by linarith : 0 ≤ 2 * α)
    have hstep2 := sum_rpow_le_card_mul_sum_rpow (p := 2 * α) (by linarith)
      (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, ‖zOfPt (x i + q.1 i) - zOfPt (y (σ i) + q.2 (σ i))‖⁻¹)
      (fun σ => Finset.prod_nonneg fun i _ => inv_nonneg.mpr (norm_nonneg _))
    refine hstep1.trans (hstep2.trans_eq ?_)
    rw [Fintype.card_perm, Fintype.card_fin]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hpr := Real.finsetProd_rpow Finset.univ
      (fun i : Fin n => ‖zOfPt (x i + q.1 i) - zOfPt (y (σ i) + q.2 (σ i))‖⁻¹)
      (fun i _ => inv_nonneg.mpr (norm_nonneg _)) (2 * α)
    rw [← hpr]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  have hexp_int : Integrable (fun q => Real.exp (-(4 * Real.pi * α * E_fn q))) μ_n := by
    have hdom_int : Integrable (fun q => C_fac * ∑ σ : Equiv.Perm (Fin n), F σ q) μ_n :=
      (integrable_finsetSum _ fun σ _ => (hF_eval σ).1).const_mul C_fac
    have hmeas : AEStronglyMeasurable (fun q => Real.exp (-(4 * Real.pi * α * E_fn q))) μ_n :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable
        hE_int.aestronglyMeasurable
    refine hdom_int.mono' hmeas ?_
    filter_upwards [hdom_ae] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hq
  have hjen : Real.exp (∫ q, -(4 * Real.pi * α * E_fn q) ∂μ_n) ≤
      ∫ q, Real.exp (-(4 * Real.pi * α * E_fn q)) ∂μ_n :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => trivial)
      (hE_int.const_mul (4 * Real.pi * α)).neg hexp_int
  rw [show Real.exp (-(4 * Real.pi * α * neutralPairEnergy (smoothMasslessGreen2D δ) x y)) =
      Real.exp (∫ q, -(4 * Real.pi * α * E_fn q) ∂μ_n) by rw [integral_neg, integral_const_mul, hE_exp]]
  refine hjen.trans ((integral_mono_ae hexp_int ((integrable_finsetSum _ fun σ _ => (hF_eval σ).1).const_mul C_fac) hdom_ae).trans_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hF_eval σ).1]
  congr 1; exact Finset.sum_congr rfl fun σ _ => (hF_eval σ).2

/-! ### 3. Positive-Definite Self-Energy Bound, Grid Sum & Series Summability -/

/-- Positive definiteness of `sgDomPlusKernel m` on `quarterSquare` implies
`-neutralPairEnergy (sgDomPlusKernel m) x y ≤ n * M` whenever diagonal entries are `≤ M`. -/
theorem neg_neutralPairEnergy_sgDomPlusKernel_le {m M_plus : ℝ} (hm : 0 < m)
    (hdiag : ∀ z ∈ quarterSquare, sgDomPlusKernel m z z ≤ M_plus)
    {n : ℕ} (x y : Fin n → ℝ × ℝ) (hx : ∀ i, x i ∈ quarterSquare) (hy : ∀ i, y i ∈ quarterSquare) :
    -(neutralPairEnergy (sgDomPlusKernel m) x y) ≤ (n : ℝ) * M_plus := by
  have hpd := isPDOn_sgDomPlusKernel hm
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let pts : Fin (n + n) → ℝ × ℝ := fun k => Sum.elim x y (e.symm k)
  let c : Fin (n + n) → ℝ := fun k => Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) (e.symm k)
  have hQ_nn : 0 ≤ ∑ a : Fin (n + n), ∑ b : Fin (n + n),
      c a * c b * sgDomPlusKernel m (pts a) (pts b) :=
    hpd (n + n) pts c (fun k => by dsimp only [pts]; rcases e.symm k with i | j; exact hx i; exact hy j)
  have hQ_sum : ∑ a : Fin (n + n), ∑ b : Fin (n + n),
      c a * c b * sgDomPlusKernel m (pts a) (pts b) =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) a *
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) b *
        sgDomPlusKernel m (Sum.elim x y a) (Sum.elim x y b) := by
    refine (Fintype.sum_equiv e.symm _ _ fun a => ?_)
    exact Fintype.sum_equiv e.symm _ _ fun b => rfl
  have hQ_eq : ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
      Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) a *
      Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) b *
      sgDomPlusKernel m (Sum.elim x y a) (Sum.elim x y b) =
      (∑ i : Fin n, ∑ j : Fin n, sgDomPlusKernel m (x i) (x j)) +
      (∑ i : Fin n, ∑ j : Fin n, sgDomPlusKernel m (y i) (y j)) -
      2 * ∑ i : Fin n, ∑ j : Fin n, sgDomPlusKernel m (x i) (y j) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsym : ∑ j : Fin n, ∑ i : Fin n, sgDomPlusKernel m (y j) (x i) =
        ∑ i : Fin n, ∑ j : Fin n, sgDomPlusKernel m (x i) (y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sgDomPlusKernel_symm m _ _
    linarith
  have hne := neutralPairEnergy_eq_quad (sgDomPlusKernel m) (sgDomPlusKernel_symm m) x y
  have hdx : ∑ i : Fin n, sgDomPlusKernel m (x i) (x i) ≤ (n : ℝ) * M_plus := by
    calc ∑ i : Fin n, sgDomPlusKernel m (x i) (x i) ≤ ∑ _i : Fin n, M_plus :=
          Finset.sum_le_sum fun i _ => hdiag (x i) (hx i)
      _ = (n : ℝ) * M_plus := by simp
  have hdy : ∑ i : Fin n, sgDomPlusKernel m (y i) (y i) ≤ (n : ℝ) * M_plus := by
    calc ∑ i : Fin n, sgDomPlusKernel m (y i) (y i) ≤ ∑ _i : Fin n, M_plus :=
          Finset.sum_le_sum fun i _ => hdiag (y i) (hy i)
      _ = (n : ℝ) * M_plus := by simp
  linarith

/-- Grid neutral Coulomb-gas sum bound for `sgDomBigKernel m δ` for all `0 ≤ β² < 4π`. -/
theorem sum_neutral_exp_sgDomBigKernel_le {m δ β M_plus : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (_hδ1 : δ ≤ 1) (hβ : β ^ 2 < 4 * Real.pi)
    (hdiag : ∀ z ∈ quarterSquare, sgDomPlusKernel m z z ≤ M_plus)
    {M n : ℕ} (pts : Fin M → ℝ × ℝ) (hpts : ∀ i, pts i ∈ quarterSquare)
    (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let α := β ^ 2 / (4 * Real.pi)
    ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
        Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) ≤
      ((n.factorial : ℝ) ^ (max (2 * α) 1)) *
        (Real.exp (β ^ 2 * M_plus) * ∑ a : Fin M, ∑ b : Fin M, w a * w b * sgPairKernel δ α (pts a) (pts b)) ^ n := by
  intro α
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; exact hβ
  have h4piα : 4 * Real.pi * α = β ^ 2 := by dsimp [α]; field_simp [Real.pi_ne_zero]
  have hterm : ∀ (I J : Fin n → Fin M),
      Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) ≤
        Real.exp (β ^ 2 * M_plus) ^ n * ((n.factorial : ℝ) ^ (max (2 * α - 1) 0)) *
          ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) := fun I J => by
    have hsplit : neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J) =
        neutralPairEnergy (smoothMasslessGreen2D δ) (pts ∘ I) (pts ∘ J) +
        neutralPairEnergy (sgDomPlusKernel m) (pts ∘ I) (pts ∘ J) := by
      unfold neutralPairEnergy sgDomBigKernel; simp only [Finset.sum_add_distrib]; ring
    rw [hsplit, mul_add, neg_add, Real.exp_add]
    have hplus : Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomPlusKernel m) (pts ∘ I) (pts ∘ J))) ≤
        Real.exp (β ^ 2 * M_plus) ^ n := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hne := neg_neutralPairEnergy_sgDomPlusKernel_le hm hdiag (pts ∘ I) (pts ∘ J)
        (fun r => hpts (I r)) (fun r => hpts (J r))
      have hmul := mul_le_mul_of_nonneg_left hne (sq_nonneg β); linarith
    have hmass := exp_neg_beta_sq_neutralPairEnergy_smoothMassless_le hδ hα_nn hα_lt (pts ∘ I) (pts ∘ J)
    rw [h4piα] at hmass
    simp only [Function.comp_apply] at hmass
    have hprod := mul_le_mul hmass hplus (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sgPairKernel_nonneg _ _ _ _))
    calc _ ≤ _ := hprod
      _ = _ := by ring
  let C0 : ℝ := Real.exp (β ^ 2 * M_plus) ^ n * ((n.factorial : ℝ) ^ (max (2 * α - 1) 0))
  have hsum1 : ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
        Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) ≤
      C0 * ∑ σ : Equiv.Perm (Fin n), ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M,
          (∏ r : Fin n, w (I r) * w (J r)) * ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) := by
    calc _ ≤ ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
            (C0 * ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r)))) :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
            mul_le_mul_of_nonneg_left (hterm I J) (Finset.prod_nonneg fun r _ => mul_nonneg (hw _) (hw _))
      _ = C0 * ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, ∑ σ : Equiv.Perm (Fin n),
            (∏ r : Fin n, w (I r) * w (J r)) * ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ = _ := by
          congr 1
          have h1 : ∀ I : Fin n → Fin M,
              ∑ J : Fin n → Fin M, ∑ σ : Equiv.Perm (Fin n),
                (∏ r : Fin n, w (I r) * w (J r)) * ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) =
              ∑ σ : Equiv.Perm (Fin n), ∑ J : Fin n → Fin M,
                (∏ r : Fin n, w (I r) * w (J r)) * ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
  have hperm_eq : ∀ σ : Equiv.Perm (Fin n),
      ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M,
        (∏ r : Fin n, w (I r) * w (J r)) * ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) =
      (∑ a : Fin M, ∑ b : Fin M, w a * w b * sgPairKernel δ α (pts a) (pts b)) ^ n := fun σ => by
    have hreidx : ∀ I : Fin n → Fin M,
        ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
          ∏ r : Fin n, sgPairKernel δ α (pts (I r)) (pts (J (σ r))) =
        ∑ J : Fin n → Fin M, ∏ r : Fin n, w (I r) * w (J r) * sgPairKernel δ α (pts (I r)) (pts (J r)) := fun I => by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin M))) _ _ fun J => ?_
      have hprod_w : ∏ r : Fin n, w (J r) = ∏ r : Fin n, w (J (σ r)) :=
        (Equiv.prod_comp σ fun r => w (J r)).symm
      rw [Finset.prod_mul_distrib, hprod_w, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => rfl
    simp_rw [hreidx]
    have hpow : (∑ a : Fin M, ∑ b : Fin M, w a * w b * sgPairKernel δ α (pts a) (pts b)) ^ n =
        ∑ K : Fin n → Fin M × Fin M, ∏ r : Fin n, w (K r).1 * w (K r).2 * sgPairKernel δ α (pts (K r).1) (pts (K r).2) := by
      rw [← Fintype.sum_prod_type', Finset.sum_pow', Fintype.piFinset_univ]
    let eZip : ((Fin n → Fin M) × (Fin n → Fin M)) ≃ (Fin n → Fin M × Fin M) :=
      { toFun := fun p r => (p.1 r, p.2 r)
        invFun := fun K => (fun r => (K r).1, fun r => (K r).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hpow, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv eZip _ _ fun _ => rfl
  refine hsum1.trans_eq ?_
  simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_fac : (n.factorial : ℝ) ^ (max (2 * α - 1) 0) * (n.factorial : ℝ) =
      (n.factorial : ℝ) ^ (max (2 * α) 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n.factorial : ℝ)]
    rw [← Real.rpow_add hfac_pos]; congr 1
    by_cases h : 2 * α - 1 ≤ 0
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · push Not at h; rw [max_eq_left h.le, max_eq_left (by linarith)]; ring
  rw [mul_pow]; dsimp only [C0]
  calc Real.exp (β ^ 2 * M_plus) ^ n * (n.factorial : ℝ) ^ (max (2 * α - 1) 0) *
        ((n.factorial : ℝ) * (∑ a : Fin M, ∑ b : Fin M, w a * w b * sgPairKernel δ α (pts a) (pts b)) ^ n)
      = ((n.factorial : ℝ) ^ (max (2 * α - 1) 0) * (n.factorial : ℝ)) *
          (Real.exp (β ^ 2 * M_plus) ^ n * (∑ a : Fin M, ∑ b : Fin M, w a * w b * sgPairKernel δ α (pts a) (pts b)) ^ n) := by ring
    _ = _ := by rw [hexp_fac]

/-- Summability of the subcritical neutral stability series for every `0 ≤ α < 1` and `C ≥ 0`. -/
theorem summable_sg_stability_series {α C : ℝ} (hα1 : α < 1) (hC : 0 ≤ C) :
    Summable fun n : ℕ => ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C ^ n := by
  let γ : ℝ := 2 - max (2 * α) 1
  have hγ : 0 < γ := by dsimp [γ]; rw [sub_pos, max_lt_iff]; exact ⟨by linarith, by norm_num⟩
  have hterm : ∀ n : ℕ, ((n.factorial : ℝ) ^ (max (2 * α) 1) / ((n.factorial : ℝ) ^ 2)) * C ^ n =
      C ^ n / (n.factorial : ℝ) ^ γ := fun n => by
    have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [show ((n.factorial : ℝ) ^ 2) = (n.factorial : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_sub hf, show max (2 * α) 1 - 2 = -γ by dsimp [γ]; ring,
      Real.rpow_neg hf.le, inv_mul_eq_div]
  simp_rw [hterm]
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have htend : Tendsto (fun n : ℕ => C / ((n + 1 : ℝ) ^ γ)) atTop (𝓝 0) := by
    have hinf : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ γ)) atTop atTop :=
      (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.div_atTop hinf
  filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfn_pos : (0 : ℝ) < ((n + 1 : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.mul_rpow hfn_pos.le hf_pos.le, pow_succ]
  have hid : C ^ n * C / ((n + 1 : ℝ) ^ γ * (n.factorial : ℝ) ^ γ) =
      (C / (n + 1 : ℝ) ^ γ) * (C ^ n / (n.factorial : ℝ) ^ γ) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
