/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalHeatJensen
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerSineGordonUV
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Gaussian-Field Covariance Monotonicity for Neutral Coulomb Gases on `T²`

Proves the finite-mode Gaussian-field Jensen monotonicity (`integral_exp_modeCovOf_le`) for the
neutral `n`-pair exponential integral under symmetric modewise covariance dominance `0 ≤ a ≤ b`,
and deduces the finite-box massive-to-massless comparison (`integral_exp_heatCov_le_massless`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-- Finite-mode covariance kernel `∑_{k ∈ S} a_k e_k(x) e_k(y)`. -/
def modeCovOf (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, a k * fourierBasis2D k x * fourierBasis2D k y

/-- Finite-mode variance `∑_{k ∈ S} a_k`. -/
def modeVarOf (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) : ℝ :=
  ∑ k ∈ S, a k

lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  by_cases hf : Integrable f μ
  · exact Complex.ofRealCLM.integral_comp_comm hf
  · rw [integral_undef hf, Complex.ofReal_zero, integral_undef]
    exact fun h => hf ((Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun _ => rfl))

private lemma modeCovOf_symm (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) (x y : ℝ × ℝ) :
    modeCovOf S a x y = modeCovOf S a y x := by
  unfold modeCovOf; exact Finset.sum_congr rfl fun k _ => by ring

private lemma modeCovOf_self (S : Finset (ℤ × ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (a : ℤ × ℤ → ℝ) (ha_sym : ∀ k ∈ S, a (-k) = a k) (x : ℝ × ℝ) :
    modeCovOf S a x x = modeVarOf S a := by
  unfold modeCovOf modeVarOf
  have hneg : ∑ k ∈ S, a k * fourierBasis2D k x * fourierBasis2D k x =
      ∑ k ∈ S, a k * fourierBasis2D (-k) x * fourierBasis2D (-k) x :=
    Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => hS _ hk) (fun _ hk => hS _ hk)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k hk => by rw [ha_sym k hk, neg_neg])
  have h2 : 2 * ∑ k ∈ S, a k * fourierBasis2D k x * fourierBasis2D k x = 2 * ∑ k ∈ S, a k := by
    rw [two_mul]; nth_rw 2 [hneg]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination a k * fourierBasis2D_pair_sq k x
  linarith

private lemma sum_sq_symm_kernel {n : ℕ} (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (hK : ∀ u v, K u v = K v u) (x : Fin n → ℝ × ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, K (x i) (x j)) =
      (∑ i : Fin n, K (x i) (x i)) +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), K (x i) (x j) := by
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, K (x i) (x j) =
      K (x i) (x i) +
      (∑ j ∈ Finset.univ.filter (fun j => i < j), K (x i) (x j)) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), K (x i) (x j)) := fun i => by
    have hun : (Finset.univ : Finset (Fin n)) =
        ({i} ∪ Finset.univ.filter (fun j => i < j)) ∪ Finset.univ.filter (fun j => j < i) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · exact Or.inr h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter (fun j => i < j)) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hd2 : Disjoint ({i} ∪ Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
      rcases hj1 with rfl | hlt
      · exact lt_irrefl _ hj2.2
      · exact lt_asymm hlt.2 hj2.2
    conv_lhs => rw [hun]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), K (x i) (x j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), K (x i) (x j) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j < i
    · simp [h, hK]
    · simp [h]
  rw [hswap]; ring

lemma sum_sq_mode_diff_eq (S : Finset (ℤ × ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (c : ℤ × ℤ → ℝ) (hc_sym : ∀ k ∈ S, c (-k) = c k) {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    ∑ k ∈ S, c k * (∑ i : Fin n, (fourierBasis2D k (x i) - fourierBasis2D k (y i))) ^ 2 =
      2 * (n : ℝ) * modeVarOf S c - 2 * neutralPairEnergyOf (modeCovOf S c) x y := by
  have hexp : ∑ k ∈ S, c k * (∑ i : Fin n, (fourierBasis2D k (x i) - fourierBasis2D k (y i))) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, modeCovOf S c (x i) (x j)) +
      (∑ i : Fin n, ∑ j : Fin n, modeCovOf S c (y i) (y j)) -
      2 * (∑ i : Fin n, ∑ j : Fin n, modeCovOf S c (x i) (y j)) := by
    have hpt : ∀ k ∈ S, c k * (∑ i : Fin n, (fourierBasis2D k (x i) - fourierBasis2D k (y i))) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (c k * fourierBasis2D k (x i) * fourierBasis2D k (x j) +
           c k * fourierBasis2D k (y i) * fourierBasis2D k (y j) -
           c k * fourierBasis2D k (x i) * fourierBasis2D k (y j) -
           c k * fourierBasis2D k (y i) * fourierBasis2D k (x j)) := fun k _ => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin n)))]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcross : (∑ i : Fin n, ∑ j : Fin n, modeCovOf S c (y i) (x j)) =
        ∑ i : Fin n, ∑ j : Fin n, modeCovOf S c (x i) (y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => modeCovOf_symm S c _ _
    change (∑ i, ∑ j, modeCovOf S c (x i) (x j)) + (∑ i, ∑ j, modeCovOf S c (y i) (y j)) -
        (∑ i, ∑ j, modeCovOf S c (x i) (y j)) - (∑ i, ∑ j, modeCovOf S c (y i) (x j)) = _
    rw [hcross]; ring
  rw [hexp, sum_sq_symm_kernel (modeCovOf S c) (modeCovOf_symm S c) x,
    sum_sq_symm_kernel (modeCovOf S c) (modeCovOf_symm S c) y]
  simp_rw [modeCovOf_self S hS c hc_sym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold neutralPairEnergyOf; simp_rw [Finset.sum_add_distrib]; ring

lemma integral_pi_prod_complex :
    ∀ {α : Type*} [MeasurableSpace α] {m : ℕ} (ν : Fin m → Measure α) [∀ i, SigmaFinite (ν i)]
      (g : Fin m → α → ℂ),
      ∫ u : Fin m → α, (∏ i : Fin m, g i (u i)) ∂Measure.pi ν = ∏ i : Fin m, ∫ x, g i x ∂ν i
  | _, _, 0, ν, _, _ => by simp [Measure.real_def]
  | α, _, m + 1, ν, _, g => by
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hmp.integral_comp' (g := fun u => ∏ i, g i (u i))]
    have hcon : (fun q : α × (Fin m → α) =>
        ∏ i : Fin (m + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm q i)) =
        fun q => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i) := funext fun q => by
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
    have hμeq : (fun j : Fin m => ν (Fin.succAbove 0 j)) = fun j : Fin m => ν j.succ :=
      funext fun j => by simp
    have hmul := integral_prod_mul
      (μ := ν 0) (ν := Measure.pi fun j : Fin m => ν j.succ)
      (f := g 0) (g := fun x : Fin m → α => ∏ i : Fin m, g i.succ (x i))
    rw [hcon, hμeq, hmul,
      integral_pi_prod_complex (fun i => ν i.succ) (fun i => g i.succ), Fin.prod_univ_succ]

private lemma integral_cexp_gaussianReal (v : ℝ≥0) (r : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * ((r * x : ℝ) : ℂ)) ∂gaussianReal 0 v =
      ((Real.exp (-(1 / 2) * r ^ 2 * (v : ℝ)) : ℝ) : ℂ) := by
  have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := v) r
  rw [charFun_apply_real] at hcf
  have hrew : (fun x : ℝ => Complex.exp (Complex.I * ((r * x : ℝ) : ℂ))) =
      fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) := funext fun x => by
    rw [Complex.ofReal_mul]; congr 1; ring
  rw [hrew, hcf, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma integral_cexp_gaussFin {m : ℕ} (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (c : Fin m → ℝ) :
    ∫ X : Fin m → ℝ, Complex.exp (Complex.I * ((∑ i : Fin m, c i * X i : ℝ) : ℂ))
        ∂Measure.pi (fun i : Fin m => gaussianReal 0 (Real.toNNReal (v i))) =
      ((Real.exp (-(1 / 2) * ∑ i : Fin m, (c i) ^ 2 * v i) : ℝ) : ℂ) := by
  have hrew : (fun X : Fin m → ℝ => Complex.exp (Complex.I * ((∑ i : Fin m, c i * X i : ℝ) : ℂ))) =
      fun X => ∏ i : Fin m, Complex.exp (Complex.I * ((c i * X i : ℝ) : ℂ)) := funext fun X => by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [hrew, integral_pi_prod_complex (fun i : Fin m => gaussianReal 0 (Real.toNNReal (v i)))
    (fun i x => Complex.exp (Complex.I * ((c i * x : ℝ) : ℂ)))]
  simp_rw [integral_cexp_gaussianReal, Real.coe_toNNReal _ (hv _), ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private def modeWickExp {m : ℕ} (kOf : Fin m → ℤ × ℤ) (v β : ℝ) (Z : Fin m → ℝ) : ℂ :=
  ∫ x in unitSquare, ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) x : ℝ) : ℂ))

private lemma norm_modeWickExp_le {m : ℕ} (kOf : Fin m → ℤ × ℤ) (v β : ℝ) (Z : Fin m → ℝ) :
    ‖modeWickExp kOf v β Z‖ ≤ Real.exp (β ^ 2 / 2 * v) := by
  unfold modeWickExp
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (s := unitSquare)
    (f := fun x : ℝ × ℝ => ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) x : ℝ) : ℂ)))
    (C := Real.exp (β ^ 2 / 2 * v)) (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
    (fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  simpa [Measure.real_def, volume_unitSquare] using hle

private lemma continuous_modeWickExp {m : ℕ} (kOf : Fin m → ℤ × ℤ) (v β : ℝ) :
    Continuous (modeWickExp kOf v β) := by
  refine continuous_of_dominated (bound := fun _ : ℝ × ℝ => Real.exp (β ^ 2 / 2 * v)) ?_ ?_
    (integrableOn_const (C := Real.exp (β ^ 2 / 2 * v)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) ?_
  · intro Z
    have hc : Continuous (fun x : ℝ × ℝ => ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) x : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_fourierBasis2D (kOf i)))))))
    exact hc.aestronglyMeasurable
  · intro Z; refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine Eventually.of_forall fun x => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const)))))

private lemma modeWickExp_norm_sq_pow {m : ℕ} (kOf : Fin m → ℤ × ℤ) (v β : ℝ) (n : ℕ) (Z : Fin m → ℝ) :
    (((‖modeWickExp kOf v β Z‖ ^ 2) ^ n : ℝ) : ℂ) =
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        ((Real.exp ((n : ℝ) * β ^ 2 * v) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ i : Fin m, (β * ∑ r : Fin n,
            (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))) * Z i : ℝ) : ℂ))
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  have hsq_c : (((‖modeWickExp kOf v β Z‖ ^ 2) ^ n : ℝ) : ℂ) =
      (modeWickExp kOf v β Z) ^ n * (star (modeWickExp kOf v β Z)) ^ n := by
    push_cast; rw [← mul_pow]; congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hstar : star (modeWickExp kOf v β Z) = ∫ y in unitSquare, ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) y : ℝ) : ℂ))) := by
    rw [Complex.star_def, modeWickExp, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_unitSquare fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
  let g₁ : ℝ × ℝ → ℂ := fun x => ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) x : ℝ) : ℂ))
  let g₂ : ℝ × ℝ → ℂ := fun y => ((Real.exp (β ^ 2 / 2 * v) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) y : ℝ) : ℂ)))
  have hp1 : (modeWickExp kOf v β Z) ^ n = ∫ x : Fin n → ℝ × ℝ, (∏ r : Fin n, g₁ (x r)) ∂torusPowUnit n := by
    unfold torusPowUnit
    rw [integral_pi_prod_complex (fun _ : Fin n => volume.restrict unitSquare) (fun _ => g₁)]
    simp [g₁, modeWickExp]
  have hp2 : (star (modeWickExp kOf v β Z)) ^ n = ∫ y : Fin n → ℝ × ℝ, (∏ r : Fin n, g₂ (y r)) ∂torusPowUnit n := by
    unfold torusPowUnit
    rw [integral_pi_prod_complex (fun _ : Fin n => volume.restrict unitSquare) (fun _ => g₂)]
    simp [g₂, hstar]
  rw [hsq_c, hp1, hp2, ← integral_prod_mul (μ := torusPowUnit n) (ν := torusPowUnit n)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [g₁, g₂]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  rw [mul_mul_mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Complex.exp_add]
  congr 2
  · congr 1; ring
  · rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hpt : ∀ r : Fin n, Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) (p.1 r) : ℝ) : ℂ) -
        Complex.I * ((β * ∑ i : Fin m, Z i * fourierBasis2D (kOf i) (p.2 r) : ℝ) : ℂ) =
        Complex.I * ((β * ∑ i : Fin m, Z i * (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r)) : ℝ) : ℂ) := fun r => by
      rw [← mul_sub, ← Complex.ofReal_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 3; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpt, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring

private lemma integral_modeWickExp_gaussFin (S : Finset (ℤ × ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (a : ℤ × ℤ → ℝ) (ha_nn : ∀ k ∈ S, 0 ≤ a k) (ha_sym : ∀ k ∈ S, a (-k) = a k)
    (n : ℕ) (β : ℝ) :
    let idx : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let kOf : Fin S.card → ℤ × ℤ := fun i => (idx i).1
    ∫ X : Fin S.card → ℝ, (‖modeWickExp kOf (modeVarOf S a) β X‖ ^ 2) ^ n
        ∂Measure.pi (fun i : Fin S.card => gaussianReal 0 (Real.toNNReal (a (kOf i)))) =
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  intro idx kOf
  have hsum_idx : ∀ F : ℤ × ℤ → ℝ, ∑ i : Fin S.card, F (kOf i) = ∑ k ∈ S, F k := fun F => by
    rw [← Finset.sum_attach S F]; exact Fintype.sum_equiv idx (fun i => F (kOf i)) (fun k => F k.1) fun _ => rfl
  let μa : Measure (Fin S.card → ℝ) := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (a (kOf i)))
  let Φ : (Fin S.card → ℝ) → ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → ℂ := fun X p =>
    ((Real.exp ((n : ℝ) * β ^ 2 * modeVarOf S a) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ i : Fin S.card, (β * ∑ r : Fin n,
        (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))) * X i : ℝ) : ℂ))
  have hΦc : Continuous (Function.uncurry Φ) :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun i _ =>
        (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
          ((continuous_fourierBasis2D (kOf i)).comp ((continuous_apply r).comp (continuous_fst.comp continuous_snd))).sub
          ((continuous_fourierBasis2D (kOf i)).comp ((continuous_apply r).comp (continuous_snd.comp continuous_snd))))).mul
        ((continuous_apply i).comp continuous_fst)))))
  have hΦint : Integrable (Function.uncurry Φ) (μa.prod ((torusPowUnit n).prod (torusPowUnit n))) :=
    (integrable_const (Real.exp ((n : ℝ) * β ^ 2 * modeVarOf S a))).mono' hΦc.aestronglyMeasurable
      (Eventually.of_forall fun ⟨X, p⟩ => by
        dsimp only [Function.uncurry, Φ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex, ← integral_ofReal_complex]
  simp_rw [modeWickExp_norm_sq_pow]
  change ∫ X, (∫ p, Φ X p ∂((torusPowUnit n).prod (torusPowUnit n))) ∂μa = _
  rw [integral_integral_swap hΦint]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [Φ]
  rw [integral_const_mul,
    integral_cexp_gaussFin (fun i => a (kOf i)) (fun i => ha_nn (kOf i) (idx i).2)
      (fun i => β * ∑ r : Fin n, (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))),
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  have hsum_a : ∑ i : Fin S.card, (β * ∑ r : Fin n, (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))) ^ 2 * a (kOf i) =
      β ^ 2 * (2 * (n : ℝ) * modeVarOf S a - 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2) := by
    rw [← sum_sq_mode_diff_eq S hS a ha_sym p.1 p.2,
      ← hsum_idx (fun k => a k * (∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) ^ 2),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_a]; ring

/-- **Gaussian-Field Covariance Monotonicity:**
for any symmetric finite mode set `S`, symmetric weights `0 ≤ a_k ≤ b_k` on `S`, `n : ℕ`, and `β : ℝ`,
`∫_{(T²)^{2n}} exp(β² E_{modeCovOf S a}) ≤ ∫_{(T²)^{2n}} exp(β² E_{modeCovOf S b})`. -/
theorem integral_exp_modeCovOf_le (S : Finset (ℤ × ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (a b : ℤ × ℤ → ℝ) (ha_nn : ∀ k ∈ S, 0 ≤ a k) (ha_sym : ∀ k ∈ S, a (-k) = a k)
    (hb_sym : ∀ k ∈ S, b (-k) = b k) (hab : ∀ k ∈ S, a k ≤ b k) (n : ℕ) (β : ℝ) :
    ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S b) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  let idx : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let kOf : Fin S.card → ℤ × ℤ := fun i => (idx i).1
  have hsum_idx : ∀ F : ℤ × ℤ → ℝ, ∑ i : Fin S.card, F (kOf i) = ∑ k ∈ S, F k := fun F => by
    rw [← Finset.sum_attach S F]; exact Fintype.sum_equiv idx (fun i => F (kOf i)) (fun k => F k.1) fun _ => rfl
  let d : ℤ × ℤ → ℝ := fun k => b k - a k
  have hd_nn : ∀ k ∈ S, 0 ≤ d k := fun k hk => sub_nonneg.mpr (hab k hk)
  have hd_sym : ∀ k ∈ S, d (-k) = d k := fun k hk => by simp [d, hb_sym k hk, ha_sym k hk]
  let μa : Measure (Fin S.card → ℝ) := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (a (kOf i)))
  let μd : Measure (Fin S.card → ℝ) := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (d (kOf i)))
  have hW_avg : ∀ X : Fin S.card → ℝ,
      ∫ Y : Fin S.card → ℝ, modeWickExp kOf (modeVarOf S b) β (X + Y) ∂μd =
        modeWickExp kOf (modeVarOf S a) β X := fun X => by
    let G : (Fin S.card → ℝ) → (ℝ × ℝ) → ℂ := fun Y x =>
      ((Real.exp (β ^ 2 / 2 * modeVarOf S b) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * ∑ i : Fin S.card, (X i + Y i) * fourierBasis2D (kOf i) x : ℝ) : ℂ))
    have hGc : Continuous (Function.uncurry G) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun i _ =>
            (continuous_const.add ((continuous_apply i).comp continuous_fst)).mul
              ((continuous_fourierBasis2D (kOf i)).comp continuous_snd))))))
    have hGint : Integrable (Function.uncurry G) (μd.prod (volume.restrict unitSquare)) :=
      (integrable_const (Real.exp (β ^ 2 / 2 * modeVarOf S b))).mono' hGc.aestronglyMeasurable
        (Eventually.of_forall fun ⟨Y, x⟩ => by
          dsimp only [Function.uncurry, G]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
    change ∫ Y, (∫ x in unitSquare, G Y x) ∂μd = modeWickExp kOf (modeVarOf S a) β X
    rw [integral_integral_swap hGint]
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    have hsplit : (fun Y : Fin S.card → ℝ => G Y x) = fun Y =>
        (((Real.exp (β ^ 2 / 2 * modeVarOf S b) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((β * ∑ i : Fin S.card, X i * fourierBasis2D (kOf i) x : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((∑ i : Fin S.card, (β * fourierBasis2D (kOf i) x) * Y i : ℝ) : ℂ)) :=
      funext fun Y => by
        dsimp only [G]; rw [mul_assoc, ← Complex.exp_add]; congr 2
        rw [← mul_add, ← Complex.ofReal_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 2; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, integral_const_mul,
      integral_cexp_gaussFin (fun i => d (kOf i)) (fun i => hd_nn (kOf i) (idx i).2)
        (fun i => β * fourierBasis2D (kOf i) x)]
    have hsum_d : ∑ i : Fin S.card, (β * fourierBasis2D (kOf i) x) ^ 2 * d (kOf i) = β ^ 2 * modeVarOf S d := by
      have h1 : ∑ i : Fin S.card, (β * fourierBasis2D (kOf i) x) ^ 2 * d (kOf i) =
          β ^ 2 * ∑ k ∈ S, d k * fourierBasis2D k x * fourierBasis2D k x := by
        rw [← hsum_idx (fun k => d k * fourierBasis2D k x * fourierBasis2D k x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ← modeCovOf, modeCovOf_self S hS d hd_sym x]
    have hvar_sub : modeVarOf S b - modeVarOf S d = modeVarOf S a := by
      unfold modeVarOf; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by dsimp [d]; ring
    rw [hsum_d, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3
    linear_combination (β ^ 2 / 2) * hvar_sub
  have hpt_jensen : ∀ X : Fin S.card → ℝ,
      (‖modeWickExp kOf (modeVarOf S a) β X‖ ^ 2) ^ n ≤
        ∫ Y : Fin S.card → ℝ, (‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ^ 2) ^ n ∂μd := fun X => by
    have h1 : ‖modeWickExp kOf (modeVarOf S a) β X‖ ≤
        ∫ Y : Fin S.card → ℝ, ‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ∂μd := by
      rw [← hW_avg X]; exact norm_integral_le_integral_norm _
    have hcont_Y : Continuous (fun Y : Fin S.card → ℝ => ‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖) :=
      continuous_norm.comp ((continuous_modeWickExp kOf _ β).comp (continuous_const.add continuous_id))
    have hint1 : Integrable (fun Y : Fin S.card → ℝ => ‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖) μd :=
      (integrable_const (Real.exp (β ^ 2 / 2 * modeVarOf S b))).mono' hcont_Y.aestronglyMeasurable
        (Eventually.of_forall fun Y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_modeWickExp_le _ _ _ _)
    have hint2 : Integrable (fun Y : Fin S.card → ℝ => ‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ^ (2 * n)) μd :=
      (integrable_const ((Real.exp (β ^ 2 / 2 * modeVarOf S b)) ^ (2 * n))).mono'
        (hcont_Y.pow (2 * n)).aestronglyMeasurable
        (Eventually.of_forall fun Y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_modeWickExp_le _ _ _ _) (2 * n))
    have h2 := (convexOn_pow (2 * n)).map_integral_le (continuous_pow (2 * n)).continuousOn isClosed_Ici
      (Eventually.of_forall fun Y => norm_nonneg _) hint1 hint2
    have hpow : ∀ z : ℂ, (‖z‖ ^ 2) ^ n = ‖z‖ ^ (2 * n) := fun z => by rw [← pow_mul]
    rw [hpow, show (fun Y : Fin S.card → ℝ => (‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ^ 2) ^ n) =
      fun Y => ‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ^ (2 * n) from funext fun Y => hpow _]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * n)).trans h2
  have hjoint_int : Integrable (fun XY : (Fin S.card → ℝ) × (Fin S.card → ℝ) =>
      (‖modeWickExp kOf (modeVarOf S b) β (XY.1 + XY.2)‖ ^ 2) ^ n) (μa.prod μd) :=
    (integrable_const ((Real.exp (β ^ 2 / 2 * modeVarOf S b) ^ 2) ^ n)).mono'
      (((continuous_norm.comp ((continuous_modeWickExp kOf _ β).comp (continuous_fst.add continuous_snd))).pow 2).pow n).aestronglyMeasurable
      (Eventually.of_forall fun XY => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (norm_modeWickExp_le _ _ _ _) 2) n)
  have hrhs_eval : ∫ X : Fin S.card → ℝ, (∫ Y : Fin S.card → ℝ,
      (‖modeWickExp kOf (modeVarOf S b) β (X + Y)‖ ^ 2) ^ n ∂μd) ∂μa =
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S b) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) := by
    let Ψ : ((Fin S.card → ℝ) × (Fin S.card → ℝ)) → ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) → ℂ := fun XY p =>
      ((Real.exp ((n : ℝ) * β ^ 2 * modeVarOf S b) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ i : Fin S.card, (β * ∑ r : Fin n,
          (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))) * (XY.1 i + XY.2 i) : ℝ) : ℂ))
    have hΨc : Continuous (Function.uncurry Ψ) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
            ((continuous_fourierBasis2D (kOf i)).comp ((continuous_apply r).comp (continuous_fst.comp continuous_snd))).sub
            ((continuous_fourierBasis2D (kOf i)).comp ((continuous_apply r).comp (continuous_snd.comp continuous_snd))))).mul
          (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).add
           ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))))))
    have hΨint : Integrable (Function.uncurry Ψ) ((μa.prod μd).prod ((torusPowUnit n).prod (torusPowUnit n))) :=
      (integrable_const (Real.exp ((n : ℝ) * β ^ 2 * modeVarOf S b))).mono' hΨc.aestronglyMeasurable
        (Eventually.of_forall fun ⟨XY, p⟩ => by
          dsimp only [Function.uncurry, Ψ]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [← integral_prod _ hjoint_int]
    apply Complex.ofReal_injective
    rw [← integral_ofReal_complex, ← integral_ofReal_complex]
    simp_rw [modeWickExp_norm_sq_pow]
    change ∫ XY, (∫ p, Ψ XY p ∂((torusPowUnit n).prod (torusPowUnit n))) ∂(μa.prod μd) = _
    rw [integral_integral_swap hΨint]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    let c : Fin S.card → ℝ := fun i => β * ∑ r : Fin n, (fourierBasis2D (kOf i) (p.1 r) - fourierBasis2D (kOf i) (p.2 r))
    have hfac : (fun XY : (Fin S.card → ℝ) × (Fin S.card → ℝ) => Ψ XY p) = fun XY =>
        ((Real.exp ((n : ℝ) * β ^ 2 * modeVarOf S b) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((∑ i : Fin S.card, c i * XY.1 i : ℝ) : ℂ)) *
           Complex.exp (Complex.I * ((∑ i : Fin S.card, c i * XY.2 i : ℝ) : ℂ))) := funext fun XY => by
      dsimp only [Ψ, c]; rw [← Complex.exp_add]; congr 2
      rw [← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 2; exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only
    rw [hfac, integral_const_mul,
      integral_prod_mul (μ := μa) (ν := μd)
        (f := fun X : Fin S.card → ℝ => Complex.exp (Complex.I * ((∑ i : Fin S.card, c i * X i : ℝ) : ℂ)))
        (g := fun Y : Fin S.card → ℝ => Complex.exp (Complex.I * ((∑ i : Fin S.card, c i * Y i : ℝ) : ℂ))),
      integral_cexp_gaussFin (fun i => a (kOf i)) (fun i => ha_nn (kOf i) (idx i).2) c,
      integral_cexp_gaussFin (fun i => d (kOf i)) (fun i => hd_nn (kOf i) (idx i).2) c,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have hsum_b : ∑ i : Fin S.card, (c i) ^ 2 * a (kOf i) + ∑ i : Fin S.card, (c i) ^ 2 * d (kOf i) =
        β ^ 2 * (2 * (n : ℝ) * modeVarOf S b - 2 * neutralPairEnergyOf (modeCovOf S b) p.1 p.2) := by
      rw [← Finset.sum_add_distrib,
        show ∑ i : Fin S.card, ((c i) ^ 2 * a (kOf i) + (c i) ^ 2 * d (kOf i)) =
          ∑ i : Fin S.card, (c i) ^ 2 * b (kOf i) from Finset.sum_congr rfl fun i _ => by dsimp [d]; ring,
        ← sum_sq_mode_diff_eq S hS b hb_sym p.1 p.2,
        ← hsum_idx (fun k => b k * (∑ r : Fin n, (fourierBasis2D k (p.1 r) - fourierBasis2D k (p.2 r))) ^ 2),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [c]; ring
    linarith
  have hint_lhs : Integrable (fun X : Fin S.card → ℝ => (‖modeWickExp kOf (modeVarOf S a) β X‖ ^ 2) ^ n) μa :=
    (integrable_const ((Real.exp (β ^ 2 / 2 * modeVarOf S a) ^ 2) ^ n)).mono'
      (((continuous_norm.comp (continuous_modeWickExp kOf _ β)).pow 2).pow n).aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (norm_modeWickExp_le _ _ _ _) 2) n)
  rw [← integral_modeWickExp_gaussFin S hS a ha_nn ha_sym n β, ← hrhs_eval]
  exact integral_mono hint_lhs hjoint_int.integral_prod_left hpt_jensen

/-- Finite-box massive-to-massless neutral-gas comparison:
`∫ exp(β² E_{heatCov m δ N}) ≤ exp(n β² / m²) ∫ exp(β² E_{masslessHeatCov δ N})`. -/
theorem integral_exp_heatCov_le_massless {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (N n : ℕ) (β : ℝ) :
    ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
      Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
          Real.exp (β ^ 2 * neutralPairEnergyOf (masslessHeatCov δ N) p.1 p.2)
          ∂((torusPowUnit n).prod (torusPowUnit n)) := by
  let S : Finset (ℤ × ℤ) := (box2D N).erase (0, 0)
  have hS : ∀ k ∈ S, -k ∈ S := fun k hk => by
    rw [Finset.mem_erase] at hk ⊢; exact ⟨neg_ne_zero.mpr hk.1, neg_mem_box2D hk.2⟩
  let a : ℤ × ℤ → ℝ := fun k => Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹
  let b : ℤ × ℤ → ℝ := fun k => Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹
  have hzero_mem : (0, 0) ∈ box2D N := by simp only [box2D, Finset.mem_product, Finset.mem_Icc]; omega
  have hheat_eq : ∀ x y : ℝ × ℝ,
      heatCov m δ N x y = Real.exp (-δ * m ^ 2) * (m ^ 2)⁻¹ + modeCovOf S a x y := fun x y => by
    unfold heatCov modeCovOf
    rw [← Finset.add_sum_erase (box2D N) _ hzero_mem]
    have h0 : gffEig m (0, 0) = m ^ 2 := by unfold gffEig; simp
    have hfb0 : ∀ z : ℝ × ℝ, fourierBasis2D (0, 0) z = 1 := fun z => by unfold fourierBasis2D isPosMode2D; simp
    rw [h0, hfb0 x, hfb0 y, mul_one, mul_one]
  have hfac : ∀ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      Real.exp (β ^ 2 * neutralPairEnergyOf (heatCov m δ N) p.1 p.2) =
        Real.exp ((n : ℝ) * β ^ 2 * (Real.exp (-δ * m ^ 2) * (m ^ 2)⁻¹)) *
          Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2) := fun p => by
    have hK : heatCov m δ N = fun u v => (Real.exp (-δ * m ^ 2) * (m ^ 2)⁻¹) + modeCovOf S a u v :=
      funext fun u => funext fun v => hheat_eq u v
    rw [hK, neutralPairEnergyOf_add, neutralPairEnergyOf_const, mul_add, Real.exp_add]; congr 2; ring
  have hzero_le : Real.exp ((n : ℝ) * β ^ 2 * (Real.exp (-δ * m ^ 2) * (m ^ 2)⁻¹)) ≤
      Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hexp1 : Real.exp (-δ * m ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_pos_of_pos hm])
    have hnn : 0 ≤ (n : ℝ) * β ^ 2 * (m ^ 2)⁻¹ := by positivity
    rw [div_eq_mul_inv]; nlinarith
  have hmon : ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2)
      ∂((torusPowUnit n).prod (torusPowUnit n)) ≤
      ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S b) p.1 p.2)
        ∂((torusPowUnit n).prod (torusPowUnit n)) :=
    integral_exp_modeCovOf_le S hS a b
      (fun k _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hm k).le))
      (fun k _ => by dsimp [a]; rw [gffEig_neg])
      (fun k _ => by
        dsimp [b]
        have hlap : lapEigRect 1 1 (-k) = lapEigRect 1 1 k := by
          unfold lapEigRect; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
        rw [hlap])
      (fun k hk => by
        have hk0 : k ≠ (0, 0) := (Finset.mem_erase.mp hk).1
        have hlap_pos : 0 < lapEigRect 1 1 k := lapEigRect_one_pos hk0
        have heig_eq : gffEig m k = m ^ 2 + lapEigRect 1 1 k := by unfold gffEig lapEigRect; simp only [div_one]; ring
        have hle_eig : lapEigRect 1 1 k ≤ gffEig m k := by linarith [sq_pos_of_pos hm]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
          (inv_anti₀ hlap_pos hle_eig) (inv_nonneg.mpr (gffEig_pos hm k).le) (Real.exp_pos _).le)
      n β
  simp_rw [hfac, integral_const_mul]
  have hnn_int : 0 ≤ ∫ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
      Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2)
      ∂((torusPowUnit n).prod (torusPowUnit n)) := integral_nonneg fun _ => (Real.exp_pos _).le
  calc Real.exp ((n : ℝ) * β ^ 2 * (Real.exp (-δ * m ^ 2) * (m ^ 2)⁻¹)) *
        ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2) ∂((torusPowUnit n).prod (torusPowUnit n))
      ≤ Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (modeCovOf S a) p.1 p.2) ∂((torusPowUnit n).prod (torusPowUnit n)) :=
        mul_le_mul_of_nonneg_right hzero_le hnn_int
    _ ≤ Real.exp ((n : ℝ) * β ^ 2 / m ^ 2) *
        ∫ p, Real.exp (β ^ 2 * neutralPairEnergyOf (masslessHeatCov δ N) p.1 p.2) ∂((torusPowUnit n).prod (torusPowUnit n)) :=
        mul_le_mul_of_nonneg_left hmon (Real.exp_pos _).le

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
