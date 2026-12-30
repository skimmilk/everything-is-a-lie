/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Square-Torus Jacobi Theta Infinite Product `θ₁(z; i)` & Flat-Connection Holonomy Weight

Constructs the square-torus (`τ = i`, `q = e^{-π}`) Jacobi theta function `θ₁(z; i)` via its
exact infinite product and defines the standard gauge-invariant flat-connection holonomy weight
`W_flat(a₀, a₁) = exp(-2π a₁²) |θ₁(a₀ + i a₁; i)|²` on `T²_flat = (ℝ/ℤ)²`:

1. **Exact Infinite Product (`jacobiTheta1ProdCut`, `jacobiTheta1Prod`):** proves convergence of
   partial products `P_M(z) → θ₁(z; i)`, exact quasi-periodicity `θ₁(z + 1) = -θ₁(z)` and
   `θ₁(z + i) = -e^{π - 2π i z} θ₁(z)`, exact continuity on `ℂ`, and the exact iff zero
   characterization `jacobiTheta1Prod z = 0 ↔ z ∈ ℤ + i ℤ`.
2. **Gauge-Invariant Holonomy Weight (`flatHolonomyWeight`):** defines
   `W_flat(a₀, a₁) = exp(-2π a₁²) |θ₁(a₀ + i a₁; i)|²`, proving exact `ℤ²` large-gauge
   periodicity, continuity, nonnegativity, exact iff zero characterization
   `W_flat(a) = 0 ↔ a ∈ ℤ²` (vanishing at periodic `a = (0, 0)`, strictly positive at
   antiperiodic `a = (1/2, 0)`).

**Scope note:** This file defines `flatHolonomyWeight` directly from the Jacobi theta product
formula of the standard Ray–Singer / zeta-regularized `T²` Dirac determinant and proves its
analytic and gauge-invariance properties; deriving `flatHolonomyWeight` as a zeta-regularized
limit of the finite-mode twisted Dirac determinant is not carried out in this module.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open Filter _root_.Topology

noncomputable section

/-! ### 1. Exact Infinite-Product Representation `jacobiTheta1Prod` & Zero Characterization -/

/-- Single infinite-product factor for `θ₁(z; i)` at `τ = i` (`q² = e^{-2π}`). -/
def jacobiProdFactor (z : ℂ) (n : ℕ) : ℂ :=
  (1 - Complex.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ)))) *
  (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ))) *
  (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)))

/-- Finite-mode partial product `P_M(z)` approximating `θ₁(z; i)`. -/
def jacobiTheta1ProdCut (M : ℕ) (z : ℂ) : ℂ :=
  ((2 * Real.exp (-Real.pi / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
    ∏ n ∈ Finset.range M, jacobiProdFactor z n

private lemma norm_jacobiProdFactor_sub_one_le (z : ℂ) (n : ℕ) :
    ‖jacobiProdFactor z n - 1‖ ≤
      (4 * Real.exp (2 * Real.pi * |z.im|) + 4 * Real.exp (4 * Real.pi * |z.im|)) *
        Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) := by
  set a : ℂ := Complex.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ)))
  set b : ℂ := Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ))
  set c : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ))
  set r : ℝ := Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ)))
  set E : ℝ := Real.exp (2 * Real.pi * |z.im|)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEr_nn : 0 ≤ E * r := by positivity
  have ha : ‖a‖ = r := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hb : ‖b‖ ≤ E * r := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)).re =
        -(2 * Real.pi * z.im) - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hre]; nlinarith [neg_le_abs z.im, Real.pi_pos]
  have hc : ‖c‖ ≤ E * r := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)).re =
        2 * Real.pi * z.im - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
      simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    rw [hre]; nlinarith [le_abs_self z.im, Real.pi_pos]
  have hexp : jacobiProdFactor z n - 1 = (-a - b - c) + (a * b + a * c + b * c) - a * b * c := by
    dsimp only [jacobiProdFactor, a, b, c]; ring
  have hE2 : E * E = Real.exp (4 * Real.pi * |z.im|) := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have h1 : ‖a * b‖ ≤ E * r := by
    rw [norm_mul, ha]
    exact (mul_le_mul_of_nonneg_left hb hr_pos.le).trans (mul_le_of_le_one_left hEr_nn hr_le1)
  have h2 : ‖a * c‖ ≤ E * r := by
    rw [norm_mul, ha]
    exact (mul_le_mul_of_nonneg_left hc hr_pos.le).trans (mul_le_of_le_one_left hEr_nn hr_le1)
  have h3 : ‖b * c‖ ≤ E * E * r := by
    rw [norm_mul]
    have hbc : ‖b‖ * ‖c‖ ≤ (E * r) * (E * r) := mul_le_mul hb hc (norm_nonneg _) hEr_nn
    have hr2 : r * r ≤ r := mul_le_of_le_one_right hr_pos.le hr_le1
    calc ‖b‖ * ‖c‖ ≤ E * E * (r * r) := by linarith
      _ ≤ E * E * r := mul_le_mul_of_nonneg_left hr2 (by positivity)
  have h4 : ‖a * b * c‖ ≤ E * E * r := by
    rw [norm_mul, norm_mul, ha]
    have hbc : ‖b‖ * ‖c‖ ≤ E * E * r := by rw [← norm_mul]; exact h3
    calc r * ‖b‖ * ‖c‖ = r * (‖b‖ * ‖c‖) := by ring
      _ ≤ 1 * (E * E * r) := mul_le_mul hr_le1 hbc (by positivity) zero_le_one
      _ = E * E * r := one_mul _
  have hr_le_Er : r ≤ E * r := le_mul_of_one_le_left hr_pos.le hE_ge1
  rw [hexp]
  have htri := norm_sub_le ((-a - b - c) + (a * b + a * c + b * c)) (a * b * c)
  have ht1 : ‖-a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    have h1' := norm_sub_le (-a - b) c
    have h2' := norm_sub_le (-a) b
    rw [norm_neg] at h2'; linarith
  have ht2 : ‖a * b + a * c + b * c‖ ≤ ‖a * b‖ + ‖a * c‖ + ‖b * c‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have ht3 := norm_add_le (-a - b - c) (a * b + a * c + b * c)
  have hsum : ‖a‖ + ‖b‖ + ‖c‖ + (‖a * b‖ + ‖a * c‖ + ‖b * c‖) + ‖a * b * c‖ ≤
      (4 * E + 4 * (E * E)) * r := by
    have h5Er : 5 * (E * r) ≤ 4 * (E * r) + (E * E) * r := by
      have : E * r ≤ E * (E * r) := le_mul_of_one_le_left hEr_nn hE_ge1
      linarith
    linarith [ha, hb, hc, h1, h2, h3, h4, hr_le_Er, h5Er,
      show (0 : ℝ) ≤ (E * E) * r by positivity]
  rw [← hE2]; linarith

private lemma summable_exp_neg_two_pi_nat :
    Summable (fun n : ℕ => Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ)))) := by
  have hlt : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-(2 * Real.pi)))).congr fun n => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma exists_tail_cutoff (R : ℝ) :
    ∃ M₀ : ℕ, ∀ (n : ℕ) (z : ℂ), |z.im| ≤ R → M₀ ≤ n → ‖jacobiProdFactor z n - 1‖ ≤ 1 / 2 := by
  let C : ℝ := 4 * Real.exp (2 * Real.pi * max R 0) + 4 * Real.exp (4 * Real.pi * max R 0)
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ)))) atTop (nhds 0) :=
    (summable_exp_neg_two_pi_nat.mul_left C).tendsto_atTop_zero
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  refine ⟨M₀, fun n z hz hn => ?_⟩
  have hR : |z.im| ≤ max R 0 := hz.trans (le_max_left R 0)
  have hC : 4 * Real.exp (2 * Real.pi * |z.im|) + 4 * Real.exp (4 * Real.pi * |z.im|) ≤ C := by
    dsimp [C]; gcongr
  have h1 : ‖jacobiProdFactor z n - 1‖ ≤ C * Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ))) :=
    (norm_jacobiProdFactor_sub_one_le z n).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  have h2 := hM₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact h1.trans h2.le

private lemma norm_clog_factor_le {z : ℂ} {n : ℕ} (hhalf : ‖jacobiProdFactor z n - 1‖ ≤ 1 / 2) :
    ‖Complex.log (jacobiProdFactor z n)‖ ≤ 2 * ‖jacobiProdFactor z n - 1‖ := by
  have hlog := Complex.norm_log_one_add_le (z := jacobiProdFactor z n - 1)
    (lt_of_le_of_lt hhalf (by norm_num))
  rw [show (1 : ℂ) + (jacobiProdFactor z n - 1) = jacobiProdFactor z n by ring] at hlog
  have h2 : ‖jacobiProdFactor z n - 1‖ ^ 2 / (1 - ‖jacobiProdFactor z n - 1‖) ≤
      ‖jacobiProdFactor z n - 1‖ := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - ‖jacobiProdFactor z n - 1‖)]
    nlinarith [norm_nonneg (jacobiProdFactor z n - 1)]
  rw [← div_eq_mul_inv] at hlog; linarith [norm_nonneg (jacobiProdFactor z n - 1)]

private lemma tendsto_cut_of_tail_cutoff {z : ℂ} {M₀ : ℕ}
    (hM₀ : ∀ n : ℕ, M₀ ≤ n → ‖jacobiProdFactor z n - 1‖ ≤ 1 / 2) :
    Tendsto (fun M : ℕ => jacobiTheta1ProdCut M z) atTop
      (nhds (jacobiTheta1ProdCut M₀ z * Complex.exp (∑' k : ℕ, Complex.log (jacobiProdFactor z (k + M₀))))) := by
  let C : ℝ := 4 * Real.exp (2 * Real.pi * |z.im|) + 4 * Real.exp (4 * Real.pi * |z.im|)
  have hsum : Summable (fun k : ℕ => Complex.log (jacobiProdFactor z (k + M₀))) :=
    Summable.of_norm_bounded ((summable_exp_neg_two_pi_nat.comp_injective (add_left_injective M₀)).mul_left (2 * C))
      fun k => (norm_clog_factor_le (hM₀ (k + M₀) (by omega))).trans (by
        have h := norm_jacobiProdFactor_sub_one_le z (k + M₀)
        dsimp only [Function.comp_apply, C] at h ⊢; linarith)
  have hexp_lim : Tendsto (fun M : ℕ => jacobiTheta1ProdCut M₀ z *
      Complex.exp (∑ k ∈ Finset.range (M - M₀), Complex.log (jacobiProdFactor z (k + M₀))))
      atTop (nhds (jacobiTheta1ProdCut M₀ z * Complex.exp (∑' k : ℕ, Complex.log (jacobiProdFactor z (k + M₀))))) :=
    ((Complex.continuous_exp.tendsto _).comp
      (hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat M₀))).const_mul _
  refine hexp_lim.congr' (eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩)
  rw [Complex.exp_sum]
  have hprod_eq : ∏ k ∈ Finset.range (M - M₀), Complex.exp (Complex.log (jacobiProdFactor z (k + M₀))) =
      ∏ k ∈ Finset.range (M - M₀), jacobiProdFactor z (k + M₀) :=
    Finset.prod_congr rfl fun k _ => Complex.exp_log (by
      intro h0; have hle := hM₀ (k + M₀) (by omega)
      rw [h0, zero_sub, norm_neg, norm_one] at hle; norm_num at hle)
  rw [hprod_eq]
  unfold jacobiTheta1ProdCut
  rw [mul_assoc]
  congr 1
  have hshift : ∏ k ∈ Finset.range (M - M₀), jacobiProdFactor z (k + M₀) =
      ∏ k ∈ Finset.range (M - M₀), jacobiProdFactor z (M₀ + k) :=
    Finset.prod_congr rfl fun k _ => by rw [add_comm]
  rw [hshift, ← Finset.prod_range_add, show M₀ + (M - M₀) = M by omega]

private lemma exists_jacobiTheta1Prod_limit (z : ℂ) :
    ∃ L : ℂ, Tendsto (fun M : ℕ => jacobiTheta1ProdCut M z) atTop (nhds L) := by
  obtain ⟨M₀, hM₀⟩ := exists_tail_cutoff |z.im|
  exact ⟨_, tendsto_cut_of_tail_cutoff fun n hn => hM₀ n z le_rfl hn⟩

/-- Exact infinite-product representation of the square-torus Jacobi theta function `θ₁(z; i)`. -/
def jacobiTheta1Prod (z : ℂ) : ℂ :=
  Classical.choose (exists_jacobiTheta1Prod_limit z)

theorem tendsto_jacobiTheta1ProdCut (z : ℂ) :
    Tendsto (fun M : ℕ => jacobiTheta1ProdCut M z) atTop (nhds (jacobiTheta1Prod z)) :=
  Classical.choose_spec (exists_jacobiTheta1Prod_limit z)

private lemma jacobiTheta1Prod_eq_cut_mul_exp {z : ℂ} {M₀ : ℕ}
    (hM₀ : ∀ n : ℕ, M₀ ≤ n → ‖jacobiProdFactor z n - 1‖ ≤ 1 / 2) :
    jacobiTheta1Prod z = jacobiTheta1ProdCut M₀ z *
      Complex.exp (∑' k : ℕ, Complex.log (jacobiProdFactor z (k + M₀))) :=
  tendsto_nhds_unique (tendsto_jacobiTheta1ProdCut z) (tendsto_cut_of_tail_cutoff hM₀)

theorem jacobiTheta1Prod_add_one (z : ℂ) : jacobiTheta1Prod (z + 1) = -jacobiTheta1Prod z := by
  have hcut : ∀ M : ℕ, jacobiTheta1ProdCut M (z + 1) = -jacobiTheta1ProdCut M z := fun M => by
    unfold jacobiTheta1ProdCut
    have hsin : Complex.sin ((Real.pi : ℂ) * (z + 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
      rw [mul_add, mul_one, Complex.sin_add_pi]
    have hfac : ∀ n : ℕ, jacobiProdFactor (z + 1) n = jacobiProdFactor z n := fun n => by
      unfold jacobiProdFactor
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (z + 1) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) := by
        rw [show 2 * Real.pi * Complex.I * (z + 1) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ) =
            (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h2 : Complex.exp (-(2 * Real.pi * Complex.I * (z + 1)) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) := by
        rw [show -(2 * Real.pi * Complex.I * (z + 1)) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ) =
            (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) + -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      rw [h1, h2]
    simp_rw [hsin, hfac]; ring
  exact tendsto_nhds_unique (tendsto_jacobiTheta1ProdCut (z + 1))
    (((tendsto_jacobiTheta1ProdCut z).neg).congr fun M => (hcut M).symm)

theorem jacobiTheta1Prod_add_I (z : ℂ) :
    jacobiTheta1Prod (z + Complex.I) =
      -Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * jacobiTheta1Prod z := by
  have hratio : ∀ M : ℕ,
      jacobiTheta1ProdCut M (z + Complex.I) *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ))) =
      (-Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * jacobiTheta1ProdCut M z) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ))) := by
    intro M
    unfold jacobiTheta1ProdCut jacobiProdFactor
    simp only [Finset.prod_mul_distrib]
    have hA : ∀ n : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 2 : ℕ) : ℂ)) := fun n => by
      congr 1; push_cast; linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I
    have hB : ∀ n : ℕ,
        Complex.exp (-(2 * Real.pi * Complex.I * (z + Complex.I)) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (n : ℂ)) := fun n => by
      congr 1; push_cast; linear_combination -2 * (Real.pi : ℂ) * Complex.I_mul_I
    simp_rw [hA, hB]
    have hshift1 : (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ))) *
        (∏ n ∈ Finset.range M, (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 2 : ℕ) : ℂ)))) =
        (∏ n ∈ Finset.range M, (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ))) := by
      let g : ℕ → ℂ := fun n => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ))
      have h1 := Finset.prod_range_succ' g M
      have h2 := Finset.prod_range_succ g M
      change g 0 * (∏ n ∈ Finset.range M, g (n + 1)) = (∏ n ∈ Finset.range M, g n) * g M
      rw [mul_comm (g 0), ← h1, h2]
    have hshift2 : (∏ n ∈ Finset.range M, (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (n : ℂ)))) *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ))) =
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) *
        (∏ n ∈ Finset.range M, (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)))) := by
      let g : ℕ → ℂ := fun n => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (n : ℂ))
      have h1 := Finset.prod_range_succ g M
      have h2 := Finset.prod_range_succ' g M
      have hg0 : g 0 = 1 - Complex.exp (-(2 * Real.pi * Complex.I * z)) := by simp [g]
      rw [← hg0]
      change (∏ n ∈ Finset.range M, g n) * g M = g 0 * (∏ n ∈ Finset.range M, g (n + 1))
      rw [← h1, h2, mul_comm]
    have hsin_id : Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) * (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) =
        -Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * Complex.sin ((Real.pi : ℂ) * z) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ))) := by
      rw [Complex.sin, Complex.sin]
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [h2i]
      have ha1 : -((Real.pi : ℂ) * (z + Complex.I) * Complex.I) = -((Real.pi : ℂ) * z * Complex.I) + Real.pi := by
        linear_combination -(Real.pi : ℂ) * Complex.I_mul_I
      have ha2 : (Real.pi : ℂ) * (z + Complex.I) * Complex.I = (Real.pi : ℂ) * z * Complex.I - Real.pi := by
        linear_combination (Real.pi : ℂ) * Complex.I_mul_I
      have h1 : Complex.exp (-((Real.pi : ℂ) * (z + Complex.I) * Complex.I)) * Complex.exp (-(2 * Real.pi * Complex.I * z)) =
          Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * Complex.exp (-((Real.pi : ℂ) * z * Complex.I)) := by
        rw [ha1, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp ((Real.pi : ℂ) * (z + Complex.I) * Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I * z)) =
          Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * Complex.exp (-((Real.pi : ℂ) * z * Complex.I)) *
            Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ)) := by
        rw [ha2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; simp; ring
      have h3 : Complex.exp (-((Real.pi : ℂ) * (z + Complex.I) * Complex.I)) =
          Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * Complex.exp ((Real.pi : ℂ) * z * Complex.I) := by
        rw [ha1, ← Complex.exp_add]; congr 1; ring
      have h4 : Complex.exp ((Real.pi : ℂ) * (z + Complex.I) * Complex.I) =
          Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * Complex.exp ((Real.pi : ℂ) * z * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ)) := by
        rw [ha2, ← Complex.exp_add, ← Complex.exp_add]; congr 1; simp; ring
      rw [show -((Real.pi : ℂ) * Complex.I * (z + Complex.I)) = -((Real.pi : ℂ) * (z + Complex.I) * Complex.I) by ring,
        show (Real.pi : ℂ) * Complex.I * (z + Complex.I) = (Real.pi : ℂ) * (z + Complex.I) * Complex.I by ring,
        show -((Real.pi : ℂ) * z * Complex.I * 2) = -(2 * Real.pi * Complex.I * z) by ring,
        show (Real.pi : ℂ) * (1 - z * Complex.I * 2) = (Real.pi : ℂ) - 2 * Real.pi * Complex.I * z by ring,
        show (Real.pi : ℂ) * 2 * (z * Complex.I - ((1 : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ) by simp; ring]
      linear_combination h3 - h4 - h1 + h2
    set C0 : ℂ := ((2 * Real.exp (-Real.pi / 4) : ℝ) : ℂ)
    set Q0 : ℂ := ∏ n ∈ Finset.range M, (1 - Complex.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ))))
    set P1s : ℂ := ∏ n ∈ Finset.range M, (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 2 : ℕ) : ℂ)))
    set P1 : ℂ := ∏ n ∈ Finset.range M, (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)))
    set P2s : ℂ := ∏ n ∈ Finset.range M, (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (n : ℂ)))
    set P2 : ℂ := ∏ n ∈ Finset.range M, (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * ((n + 1 : ℕ) : ℂ)))
    set eM : ℂ := 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ))
    set eMp : ℂ := 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ))
    set e1 : ℂ := 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((1 : ℕ) : ℂ))
    set e0 : ℂ := 1 - Complex.exp (-(2 * Real.pi * Complex.I * z))
    calc C0 * Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) * (Q0 * P1s * P2s) * eM
        = C0 * Q0 * Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) * P1s * (P2s * eM) := by ring
      _ = C0 * Q0 * (Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) * e0) * P1s * P2 := by rw [hshift2]; ring
      _ = C0 * Q0 * (-Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
            Complex.sin ((Real.pi : ℂ) * z)) * (e1 * P1s) * P2 := by rw [hsin_id]; ring
      _ = (-Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) *
            (C0 * Complex.sin ((Real.pi : ℂ) * z) * (Q0 * P1 * P2))) * eMp := by rw [hshift1]; ring
  have hdecay : Tendsto (fun M : ℕ => Real.exp (-(2 * Real.pi * (M : ℝ)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  have h1 : Tendsto (fun M : ℕ => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ)))
      atTop (nhds 1) := by
    have hz0 : Tendsto (fun M : ℕ => Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ)))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrew : (fun M : ℕ => ‖Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (M : ℂ))‖) =
          fun M : ℕ => Real.exp (2 * Real.pi * z.im) * Real.exp (-(2 * Real.pi * (M : ℝ))) := funext fun M => by
        rw [Complex.norm_exp, ← Real.exp_add]; congr 1
        simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, sub_eq_add_neg]
      rw [hrew]; simpa [mul_zero] using hdecay.const_mul (Real.exp (2 * Real.pi * z.im))
    simpa [sub_zero] using tendsto_const_nhds.sub hz0
  have h2 : Tendsto (fun M : ℕ => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ)))
      atTop (nhds 1) := by
    have hz0 : Tendsto (fun M : ℕ => Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ)))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrew : (fun M : ℕ => ‖Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * ((M + 1 : ℕ) : ℂ))‖) =
          fun M : ℕ => Real.exp (-(2 * Real.pi * z.im) - 2 * Real.pi) * Real.exp (-(2 * Real.pi * (M : ℝ))) := funext fun M => by
        rw [Complex.norm_exp, ← Real.exp_add]; congr 1
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hrew]; simpa [mul_zero] using hdecay.const_mul (Real.exp (-(2 * Real.pi * z.im) - 2 * Real.pi))
    simpa [sub_zero] using tendsto_const_nhds.sub hz0
  have hL := (tendsto_jacobiTheta1ProdCut (z + Complex.I)).mul h1
  have hR := ((tendsto_jacobiTheta1ProdCut z).const_mul
    (-Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z))).mul h2
  simp only [mul_one] at hL hR
  exact tendsto_nhds_unique hL (hR.congr fun M => (hratio M).symm)

/-- **Exact Zero Characterization of `jacobiTheta1Prod`:**
`jacobiTheta1Prod z = 0` if and only if `z ∈ ℤ + i ℤ`. -/
theorem jacobiTheta1Prod_eq_zero_iff (z : ℂ) :
    jacobiTheta1Prod z = 0 ↔ ∃ n m : ℤ, z = (n : ℂ) + Complex.I * (m : ℂ) := by
  obtain ⟨M₀, hM₀⟩ := exists_tail_cutoff |z.im|
  have hM₀z : ∀ n : ℕ, M₀ ≤ n → ‖jacobiProdFactor z n - 1‖ ≤ 1 / 2 := fun n hn => hM₀ n z le_rfl hn
  have hne_tail : ∀ n : ℕ, M₀ ≤ n → jacobiProdFactor z n ≠ 0 := fun n hn h0 => by
    have hle := hM₀z n hn; rw [h0, zero_sub, norm_neg, norm_one] at hle; norm_num at hle
  rw [jacobiTheta1Prod_eq_cut_mul_exp hM₀z, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
  unfold jacobiTheta1ProdCut
  have hne0 : (((2 * Real.exp (-Real.pi / 4) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hne0, Finset.prod_eq_zero_iff]
  have hfactor : ∀ n : ℕ, jacobiProdFactor z n = 0 ↔
      (∃ k : ℤ, z = (k : ℂ) - Complex.I * ((n + 1 : ℕ) : ℂ)) ∨
      (∃ k : ℤ, z = (k : ℂ) + Complex.I * ((n + 1 : ℕ) : ℂ)) := fun n => by
    unfold jacobiProdFactor
    have hq_ne : 1 - Complex.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ))) ≠ 0 := by
      intro h
      have hn1 : ‖Complex.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ)))‖ = 1 := by
        rw [(sub_eq_zero.mp h).symm, norm_one]
      rw [Complex.norm_exp] at hn1
      have hre : (-(2 * Real.pi * ((n + 1 : ℕ) : ℂ))).re = -(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := by
        simp [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre] at hn1
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ)))]
    rw [mul_eq_zero, mul_eq_zero, or_iff_right hq_ne, sub_eq_zero, sub_eq_zero,
      eq_comm (a := (1 : ℂ)), eq_comm (a := (1 : ℂ)), Complex.exp_eq_one_iff, Complex.exp_eq_one_iff]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    set m : ℂ := ((n + 1 : ℕ) : ℂ)
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · left; exact ⟨k, mul_left_cancel₀ h2piI (by linear_combination hk + (2 * (Real.pi : ℂ) * m) * Complex.I_mul_I)⟩
      · right; refine ⟨-k, mul_left_cancel₀ h2piI ?_⟩
        rw [Int.cast_neg]; linear_combination -hk - (2 * (Real.pi : ℂ) * m) * Complex.I_mul_I
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · left; exact ⟨k, by linear_combination -(2 * (Real.pi : ℂ) * m) * Complex.I_mul_I⟩
      · right; refine ⟨-k, ?_⟩
        rw [Int.cast_neg]; linear_combination -(2 * (Real.pi : ℂ) * m) * Complex.I_mul_I
  have hsin_zero : Complex.sin ((Real.pi : ℂ) * z) = 0 ↔ ∃ k : ℤ, z = (k : ℂ) := by
    rw [Complex.sin_eq_zero_iff]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact ⟨fun ⟨k, hk⟩ => ⟨k, mul_left_cancel₀ hpi (by linear_combination hk)⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩⟩
  rw [hsin_zero]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨n, _, hn⟩)
    · exact ⟨k, 0, by simp⟩
    · rcases (hfactor n).mp hn with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, -((n + 1 : ℕ) : ℤ), by push_cast; ring⟩
      · exact ⟨k, ((n + 1 : ℕ) : ℤ), by push_cast; ring⟩
  · rintro ⟨k, m, rfl⟩
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · right
      let n := (-m - 1).toNat
      have hn0 : jacobiProdFactor ((k : ℂ) + Complex.I * (m : ℂ)) n = 0 := by
        refine (hfactor n).mpr (Or.inl ⟨k, ?_⟩)
        have hnat : ((n + 1 : ℕ) : ℤ) = -m := by dsimp [n]; omega
        have hc : (((n + 1 : ℕ) : ℂ)) = -(m : ℂ) := by exact_mod_cast hnat
        rw [hc]; ring
      exact ⟨n, Finset.mem_range.mpr (by by_contra hge; push Not at hge; exact hne_tail n hge hn0), hn0⟩
    · left; exact ⟨k, by simp⟩
    · right
      let n := (m - 1).toNat
      have hn0 : jacobiProdFactor ((k : ℂ) + Complex.I * (m : ℂ)) n = 0 := by
        refine (hfactor n).mpr (Or.inr ⟨k, ?_⟩)
        have hnat : ((n + 1 : ℕ) : ℤ) = m := by dsimp [n]; omega
        have hc : (((n + 1 : ℕ) : ℂ)) = (m : ℂ) := by exact_mod_cast hnat
        rw [hc]
      exact ⟨n, Finset.mem_range.mpr (by by_contra hge; push Not at hge; exact hne_tail n hge hn0), hn0⟩

theorem continuous_jacobiTheta1Prod : Continuous jacobiTheta1Prod := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := |z₀.im| + 1
  obtain ⟨M₀, hM₀⟩ := exists_tail_cutoff R
  let C : ℝ := 4 * Real.exp (2 * Real.pi * max R 0) + 4 * Real.exp (4 * Real.pi * max R 0)
  let u : ℕ → ℝ := fun k => 2 * C * Real.exp (-(2 * Real.pi * ((k + M₀ + 1 : ℕ) : ℝ)))
  have hu : Summable u := (summable_exp_neg_two_pi_nat.comp_injective (add_left_injective M₀)).mul_left (2 * C)
  have hS_cont : ContinuousOn (fun z : ℂ => ∑' k : ℕ, Complex.log (jacobiProdFactor z (k + M₀)))
      {z : ℂ | |z.im| ≤ R} := by
    refine continuousOn_tsum (fun k => ?_) hu (fun k z hz => ?_)
    · intro z hz
      have hhalf := hM₀ (k + M₀) z hz (by omega)
      have hre : 0 < (jacobiProdFactor z (k + M₀)).re := by
        have h1 : |(jacobiProdFactor z (k + M₀)).re - 1| ≤ ‖jacobiProdFactor z (k + M₀) - 1‖ := by
          simpa using Complex.abs_re_le_norm (jacobiProdFactor z (k + M₀) - 1)
        linarith [(abs_le.mp (h1.trans hhalf)).1]
      have hcf : ContinuousAt (fun w : ℂ => jacobiProdFactor w (k + M₀)) z :=
        (by unfold jacobiProdFactor; fun_prop : Continuous _).continuousAt
      exact (ContinuousAt.comp (g := Complex.log) (f := fun w : ℂ => jacobiProdFactor w (k + M₀))
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).continuousAt hcf).continuousWithinAt
    · have hhalf := hM₀ (k + M₀) z hz (by omega)
      have hbd : ‖jacobiProdFactor z (k + M₀) - 1‖ ≤ C * Real.exp (-(2 * Real.pi * ((k + M₀ + 1 : ℕ) : ℝ))) :=
        (norm_jacobiProdFactor_sub_one_le z (k + M₀)).trans (mul_le_mul_of_nonneg_right (by
          have hR : |z.im| ≤ max R 0 := hz.trans (le_max_left R 0); dsimp [C]; gcongr) (Real.exp_pos _).le)
      exact (norm_clog_factor_le hhalf).trans (by dsimp [u]; linarith)
  have hmem : {z : ℂ | |z.im| ≤ R} ∈ nhds z₀ :=
    Filter.mem_of_superset ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
      (by dsimp [R]; linarith)) fun z (hz : |z.im| < R) => hz.le
  have hcut_cont : Continuous (jacobiTheta1ProdCut M₀) := by
    unfold jacobiTheta1ProdCut jacobiProdFactor; fun_prop
  have hprod_cont : ContinuousAt (fun z : ℂ => jacobiTheta1ProdCut M₀ z *
      Complex.exp (∑' k : ℕ, Complex.log (jacobiProdFactor z (k + M₀)))) z₀ :=
    hcut_cont.continuousAt.mul ((Complex.continuous_exp.continuousAt).comp (hS_cont.continuousAt hmem))
  refine hprod_cont.congr ?_
  filter_upwards [hmem] with z hz
  exact (jacobiTheta1Prod_eq_cut_mul_exp (fun n hn => hM₀ n z hz hn)).symm

/-! ### 3. Gauge-Invariant Flat-Connection Holonomy Weight `W_flat(a₀, a₁)` -/

/-- Gauge-invariant flat-connection holonomy weight on `T²_flat`, defined by the standard
square-torus Jacobi theta formula `W_flat(a₀, a₁) = exp(-2π a₁²) |θ₁(a₀ + i a₁; i)|²`. -/
def flatHolonomyWeight (a : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * a.2 ^ 2) *
    ‖jacobiTheta1Prod ((a.1 : ℂ) + Complex.I * (a.2 : ℂ))‖ ^ 2

theorem flatHolonomyWeight_nonneg (a : ℝ × ℝ) : 0 ≤ flatHolonomyWeight a := by
  unfold flatHolonomyWeight; positivity

/-- Exact large-gauge `ℤ²`-periodicity of `flatHolonomyWeight` on `T²_flat = (ℝ/ℤ)²`. -/
theorem flatHolonomyWeight_periodic (a : ℝ × ℝ) :
    flatHolonomyWeight (a.1 + 1, a.2) = flatHolonomyWeight a ∧
    flatHolonomyWeight (a.1, a.2 + 1) = flatHolonomyWeight a := by
  constructor
  · unfold flatHolonomyWeight
    have hz : ((a.1 + 1 : ℝ) : ℂ) + Complex.I * (a.2 : ℂ) =
        ((a.1 : ℂ) + Complex.I * (a.2 : ℂ)) + 1 := by push_cast; ring
    rw [hz, jacobiTheta1Prod_add_one, norm_neg]
  · unfold flatHolonomyWeight
    have hz : (a.1 : ℂ) + Complex.I * ((a.2 + 1 : ℝ) : ℂ) =
        ((a.1 : ℂ) + Complex.I * (a.2 : ℂ)) + Complex.I := by push_cast; ring
    rw [hz, jacobiTheta1Prod_add_I, norm_mul, norm_neg, Complex.norm_exp, mul_pow,
      ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    have hre : ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * ((a.1 : ℂ) + Complex.I * (a.2 : ℂ))).re =
        Real.pi + 2 * Real.pi * a.2 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hre]; push_cast; ring

/-- Exact iff zero-mode characterization on the holonomy torus: `W_flat(a) = 0 ↔ a ∈ ℤ²`. -/
theorem flatHolonomyWeight_eq_zero_iff (a : ℝ × ℝ) :
    flatHolonomyWeight a = 0 ↔ (∃ n : ℤ, a.1 = (n : ℝ)) ∧ (∃ m : ℤ, a.2 = (m : ℝ)) := by
  unfold flatHolonomyWeight
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sq_eq_zero_iff, norm_eq_zero,
    jacobiTheta1Prod_eq_zero_iff]
  constructor
  · rintro ⟨n, m, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at hre him
    exact ⟨⟨n, hre⟩, ⟨m, him⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨n, m, by rw [hn, hm]; push_cast; rfl⟩

theorem flatHolonomyWeight_periodic_zero : flatHolonomyWeight (0, 0) = 0 :=
  (flatHolonomyWeight_eq_zero_iff (0, 0)).mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem flatHolonomyWeight_antiperiodic_pos : 0 < flatHolonomyWeight (1 / 2, 0) := by
  refine lt_of_le_of_ne (flatHolonomyWeight_nonneg _) (Ne.symm ?_)
  intro h0
  obtain ⟨⟨n, hn⟩, _⟩ := (flatHolonomyWeight_eq_zero_iff (1 / 2, 0)).mp h0
  have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast (show (1 : ℝ) = 2 * (n : ℝ) by linarith)
  omega

theorem continuous_flatHolonomyWeight : Continuous flatHolonomyWeight := by
  unfold flatHolonomyWeight
  have hz : Continuous (fun a : ℝ × ℝ => (a.1 : ℂ) + Complex.I * (a.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))).mul
    (((continuous_jacobiTheta1Prod.comp hz).norm).pow 2)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
