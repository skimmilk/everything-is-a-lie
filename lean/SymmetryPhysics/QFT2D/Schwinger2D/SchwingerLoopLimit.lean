/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerDiracOp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# 2D Schwinger Model (`QED₂`): Complex Momentum Telescoping & UV-Cutoff Loop Limit

Evaluates the exact `K → ∞` UV-cutoff limit of the 2D complex chiral fermion loop sum on the
square Fourier box `box2D K = [-K, K]²`:

1. **Elementary Riemann Sum (`abs_riemannSum_inv_one_add_sq_sub_pi_div_two`,
   `tendsto_riemannSum_inv_one_add_sq`):** proves
   `|(1 / K) ∑_{k = -K}^K (1 + (k / K)²)⁻¹ - π / 2| ≤ 2 / K → 0` via monotonicity against
   `∫₀¹ (1 + t²)⁻¹ dt = π / 4`.
2. **Exact Complex Partial-Fraction Telescoping (`tendsto_box2D_chiral_loop_sum`):** for every
   nonzero momentum transfer `m ∈ ℤ² \ {(0, 0)}`, splits the 2D telescoping sum over `box2D K`
   into horizontal and vertical boundary strips of thickness `|m₁|, |m₂|`, proving that rotational
   invariance is restored in the limit:
   `∑_{k ∈ box2D K, k - m ∈ box2D K} (pC k * pC (k - m))⁻¹ → -conj (qC m) / (4π qC m)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Elementary Riemann Sum Convergence `(1/K) ∑_{k=-K}^K (1 + (k/K)²)⁻¹ → π/2` -/

private lemma integral_inv_one_add_sq_zero_one :
    ∫ t in (0 : ℝ)..1, (1 + t ^ 2)⁻¹ = Real.pi / 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Real.arctan (1 + t ^ 2)⁻¹ t := fun t _ =>
    (Real.hasDerivAt_arctan t).congr_deriv (one_div _)
  have hint : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) (fun t => by positivity)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.arctan_one, Real.arctan_zero,
    sub_zero]

/-- Elementary Riemann-sum squeeze bound:
`|(1 / K) ∑_{k = -K}^K (1 + (k / K)²)⁻¹ - π / 2| ≤ 2 / K` for all `K ≥ 1`. -/
theorem abs_riemannSum_inv_one_add_sq_sub_pi_div_two {K : ℕ} (hK : 1 ≤ K) :
    |(1 / (K : ℝ)) * (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹) - Real.pi / 2| ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hg_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g b ≤ g a := fun ha hab =>
    inv_anti₀ (by positivity) (by nlinarith)
  have hcont : Continuous g := Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  have hstep : ∀ n : ℕ, n < K →
      (1 / (K : ℝ)) * g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ≤
        ∫ t in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g t ∧
      ∫ t in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g t ≤
        (1 / (K : ℝ)) * g ((n : ℝ) / (K : ℝ)) := by
    intro n _
    have ha : (n : ℝ) / (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (K : ℝ) := by
      apply div_le_div_of_nonneg_right _ hKpos.le; norm_cast; omega
    have hlen : ((n + 1 : ℕ) : ℝ) / (K : ℝ) - (n : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
      push_cast; field_simp [hKpos.ne']; ring
    constructor
    · calc (1 / (K : ℝ)) * g (((n + 1 : ℕ) : ℝ) / (K : ℝ))
          = ∫ _ in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)),
              g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
        _ ≤ ∫ t in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g t :=
            intervalIntegral.integral_mono_on ha intervalIntegrable_const
              (hcont.intervalIntegrable _ _) fun t ht =>
                hg_anti (le_trans (by positivity) ht.1) ht.2
    · calc ∫ t in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g t
          ≤ ∫ _ in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g ((n : ℝ) / (K : ℝ)) :=
            intervalIntegral.integral_mono_on ha (hcont.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht => hg_anti (by positivity) ht.1
        _ = (1 / (K : ℝ)) * g ((n : ℝ) / (K : ℝ)) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
  have hsum_int :
      ∑ n ∈ Finset.range K, ∫ t in ((n : ℝ) / (K : ℝ))..(((n + 1 : ℕ) : ℝ) / (K : ℝ)), g t =
        Real.pi / 4 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun n _ => hcont.intervalIntegrable _ _)]
    rw [show ((0 : ℕ) : ℝ) / (K : ℝ) = 0 by simp,
      show ((K : ℕ) : ℝ) / (K : ℝ) = 1 by exact div_self hKpos.ne',
      integral_inv_one_add_sq_zero_one]
  have hlower : (1 / (K : ℝ)) * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ≤
      Real.pi / 4 := by
    rw [Finset.mul_sum, ← hsum_int]
    exact Finset.sum_le_sum fun n hn => (hstep n (Finset.mem_range.mp hn)).1
  have hupper : Real.pi / 4 ≤ (1 / (K : ℝ)) * ∑ n ∈ Finset.range K, g ((n : ℝ) / (K : ℝ)) := by
    rw [Finset.mul_sum, ← hsum_int]
    exact Finset.sum_le_sum fun n hn => (hstep n (Finset.mem_range.mp hn)).2
  have hshift : ∑ n ∈ Finset.range K, g ((n : ℝ) / (K : ℝ)) =
      ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) + 1 / 2 := by
    have htele := Finset.sum_range_sub' (fun n : ℕ => g ((n : ℝ) / (K : ℝ))) K
    rw [Finset.sum_sub_distrib, show g ((0 : ℕ) / (K : ℝ)) = 1 by simp [g],
      show g ((K : ℕ) / (K : ℝ)) = 1 / 2 by simp [g, div_self hKpos.ne']; norm_num] at htele
    linarith
  have hsym : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), g ((k : ℝ) / (K : ℝ)) =
      1 + 2 * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) := by
    have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
        Finset.Icc (-(K : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc 1 (K : ℤ)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Icc (-(K : ℤ)) (-1)) ({0} ∪ Finset.Icc 1 (K : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Icc, Finset.mem_union,
        Finset.mem_singleton] at hx ⊢; omega
    have hd2 : Disjoint ({0} : Finset ℤ) (Finset.Icc 1 (K : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
      omega
    have hneg_eq : ∑ k ∈ Finset.Icc (-(K : ℤ)) (-1), g ((k : ℝ) / (K : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (K : ℤ), g ((k : ℝ) / (K : ℝ)) := by
      refine Finset.sum_nbij' (fun k => -k) (fun k => -k)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k _ => neg_neg k) (fun k _ => neg_neg k)
        (fun k _ => by dsimp only [g]; rw [Int.cast_neg, neg_div, neg_sq])
    have hpos_eq : ∑ k ∈ Finset.Icc 1 (K : ℤ), g ((k : ℝ) / (K : ℝ)) =
        ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      refine Finset.sum_nbij' (fun k => (k - 1).toNat) (fun n => (n : ℤ) + 1)
        (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
        (fun k hk => by simp only [Finset.mem_Icc] at hk; omega)
        (fun n _ => by omega)
        (fun k hk => by
          simp only [Finset.mem_Icc] at hk
          congr 2; have : (((k - 1).toNat + 1 : ℕ) : ℤ) = k := by omega
          exact_mod_cast this.symm)
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hneg_eq, hpos_eq,
      show g ((0 : ℤ) / (K : ℝ)) = 1 by simp [g]]
    ring
  rw [hsym]
  have h1 : (1 / (K : ℝ)) * (1 + 2 * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) -
      Real.pi / 2 ≤ 2 / (K : ℝ) := by
    have h2k : 1 / (K : ℝ) ≤ 2 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) hKpos.le
    linarith [show (1 / (K : ℝ)) * (1 + 2 * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) =
      1 / (K : ℝ) + 2 * ((1 / (K : ℝ)) * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) by ring]
  have h2 : -(2 / (K : ℝ)) ≤
      (1 / (K : ℝ)) * (1 + 2 * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) -
      Real.pi / 2 := by
    rw [hshift] at hupper
    linarith [show (1 / (K : ℝ)) * (1 + 2 * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) =
      1 / (K : ℝ) + 2 * ((1 / (K : ℝ)) * ∑ n ∈ Finset.range K, g (((n + 1 : ℕ) : ℝ) / (K : ℝ))) by ring]
  exact abs_le.mpr ⟨h2, h1⟩

theorem tendsto_riemannSum_inv_one_add_sq :
    Tendsto (fun K : ℕ => (1 / (K : ℝ)) *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹)
      atTop (nhds (Real.pi / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKN : 2 / ε < (K : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hK)
  rw [Real.dist_eq]
  exact (abs_riemannSum_inv_one_add_sq_sub_pi_div_two hK1).trans_lt ((div_lt_iff₀ hKpos).mpr
    (by have := (div_lt_iff₀ hε).mp hKN; linarith))

/-! ### 2. Complex Momentum & Unified Boundary-Strip Asymptotics -/

/-- Complex antiperiodic momentum `pC k = (2π k₁ - π) + i (2π k₂)`. -/
def pC (k : ℤ × ℤ) : ℂ :=
  (diracMomentum antiperiodicTwist k 0 : ℂ) + Complex.I * (diracMomentum antiperiodicTwist k 1 : ℂ)

/-- Complex momentum transfer `qC m = 2π m₁ + i (2π m₂)`. -/
def qC (m : ℤ × ℤ) : ℂ :=
  (2 * Real.pi * (m.1 : ℝ) : ℂ) + Complex.I * (2 * Real.pi * (m.2 : ℝ) : ℂ)

theorem pC_ne_zero (k : ℤ × ℤ) : pC k ≠ 0 := by
  intro h
  have hre : 2 * Real.pi * (k.1 : ℝ) - Real.pi = 0 := by
    have := congrArg Complex.re h; simpa [pC, diracMomentum, antiperiodicTwist] using this
  have h3 : (2 * k.1 - 1 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp (show (2 * (k.1 : ℝ) - 1) * Real.pi = 0 by linarith)).resolve_right Real.pi_ne_zero
  omega

theorem qC_ne_zero {m : ℤ × ℤ} (hm : m ≠ (0, 0)) : qC m ≠ 0 := by
  intro h
  have hq : qC m = ((2 * Real.pi * (m.1 : ℝ) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (m.2 : ℝ) : ℝ) : ℂ) := by
    simp [qC]
  have hre : 2 * Real.pi * (m.1 : ℝ) = 0 := by have := congrArg Complex.re (hq.symm.trans h); simpa using this
  have him : 2 * Real.pi * (m.2 : ℝ) = 0 := by have := congrArg Complex.im (hq.symm.trans h); simpa using this
  exact hm (Prod.ext (by exact_mod_cast (show (m.1 : ℝ) = 0 by nlinarith [Real.pi_pos]))
    (by exact_mod_cast (show (m.2 : ℝ) = 0 by nlinarith [Real.pi_pos])))

theorem pC_sub_eq_qC (k m : ℤ × ℤ) : pC k - pC (k - m) = qC m := by
  simp only [pC, qC, diracMomentum, antiperiodicTwist, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma inv_diff_approx_generic (a₁ a₂ b₁ b₂ : ℝ) (K : ℕ) (hK : 1 ≤ K) (k : ℤ)
    (habs : |a₁| + |a₂| ≤ (K : ℝ) / 2) :
    ‖(((2 * Real.pi * (-(K : ℝ) + a₁) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((k : ℝ) + b₁) : ℝ) : ℂ))⁻¹ -
      (((2 * Real.pi * ((K : ℝ) + a₂) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((k : ℝ) + b₂) : ℝ) : ℂ))⁻¹ -
      ((-(1 / Real.pi) * (1 / (K : ℝ)) * (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤
      (|a₁| + |b₁| + |a₂| + |b₂|) / (Real.pi * (K : ℝ) ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let z₁ : ℂ := ((2 * Real.pi * (-(K : ℝ) + a₁) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((k : ℝ) + b₁) : ℝ) : ℂ)
  let z₂ : ℂ := ((2 * Real.pi * ((K : ℝ) + a₂) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((k : ℝ) + b₂) : ℝ) : ℂ)
  let w₁ : ℂ := ((2 * Real.pi * (-(K : ℝ)) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)
  let w₂ : ℂ := ((2 * Real.pi * (K : ℝ) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)
  have hre_le : ∀ (u v : ℝ), |u| ≤ ‖(u : ℂ) + Complex.I * (v : ℂ)‖ := fun u v => by
    calc |u| = |((u : ℂ) + Complex.I * (v : ℂ)).re| := by simp
      _ ≤ ‖(u : ℂ) + Complex.I * (v : ℂ)‖ := Complex.abs_re_le_norm _
  have hz1_ge : Real.pi * (K : ℝ) ≤ ‖z₁‖ :=
    (show Real.pi * (K : ℝ) ≤ |2 * Real.pi * (-(K : ℝ) + a₁)| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_neg (by linarith [le_abs_self a₁, abs_nonneg a₂])]
      nlinarith [Real.pi_pos, le_abs_self a₁, abs_nonneg a₂]).trans (hre_le _ _)
  have hz2_ge : Real.pi * (K : ℝ) ≤ ‖z₂‖ :=
    (show Real.pi * (K : ℝ) ≤ |2 * Real.pi * ((K : ℝ) + a₂)| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos (by linarith [neg_abs_le a₂, abs_nonneg a₁])]
      nlinarith [Real.pi_pos, neg_abs_le a₂, abs_nonneg a₁]).trans (hre_le _ _)
  have hw1_ge : 2 * Real.pi * (K : ℝ) ≤ ‖w₁‖ :=
    (show 2 * Real.pi * (K : ℝ) ≤ |2 * Real.pi * (-(K : ℝ))| by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hKpos]).trans (hre_le _ _)
  have hw2_ge : 2 * Real.pi * (K : ℝ) ≤ ‖w₂‖ :=
    (show 2 * Real.pi * (K : ℝ) ≤ |2 * Real.pi * (K : ℝ)| by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * (K : ℝ))]).trans (hre_le _ _)
  have hz1_ne : z₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz1_ge)
  have hz2_ne : z₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz2_ge)
  have hw1_ne : w₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw1_ge)
  have hw2_ne : w₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw2_ge)
  have hw_diff : w₁⁻¹ - w₂⁻¹ =
      ((-(1 / Real.pi) * (1 / (K : ℝ)) * (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hdenomR : (2 * Real.pi * (K : ℝ)) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 ≠ 0 := by positivity
    have hprod : w₁ * w₂ = ((-((2 * Real.pi * (K : ℝ)) ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ) := by
      dsimp only [w₁, w₂]; push_cast
      linear_combination ((2 * Real.pi * (k : ℝ) : ℂ) ^ 2) * Complex.I_sq
    rw [inv_sub_inv hw1_ne hw2_ne, hprod,
      show w₂ - w₁ = ((4 * Real.pi * (K : ℝ) : ℝ) : ℂ) by dsimp only [w₁, w₂]; push_cast; ring,
      ← Complex.ofReal_div]
    congr 1
    have h1k : 1 + ((k : ℝ) / (K : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp [hdenomR, Real.pi_ne_zero, hKpos.ne', h1k]; ring
  rw [← hw_diff, show z₁⁻¹ - z₂⁻¹ - (w₁⁻¹ - w₂⁻¹) = (z₁⁻¹ - w₁⁻¹) - (z₂⁻¹ - w₂⁻¹) by ring]
  have hb : ∀ (z w : ℂ) (a b : ℝ), z ≠ 0 → w ≠ 0 → Real.pi * (K : ℝ) ≤ ‖z‖ →
      2 * Real.pi * (K : ℝ) ≤ ‖w‖ →
      w - z = ((-(2 * Real.pi * a) : ℝ) : ℂ) + Complex.I * ((-(2 * Real.pi * b) : ℝ) : ℂ) →
      ‖z⁻¹ - w⁻¹‖ ≤ (|a| + |b|) / (Real.pi * (K : ℝ) ^ 2) := fun z w a b hz hw hzg hwg hdiff => by
    rw [inv_sub_inv hz hw, norm_div, norm_mul]
    have hnd : ‖w - z‖ ≤ 2 * Real.pi * (|a| + |b|) := by
      rw [hdiff]
      have h1 := norm_add_le ((-(2 * Real.pi * a) : ℝ) : ℂ) (Complex.I * ((-(2 * Real.pi * b) : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
      linarith
    calc ‖w - z‖ / (‖z‖ * ‖w‖)
        ≤ 2 * Real.pi * (|a| + |b|) / ((Real.pi * (K : ℝ)) * (2 * Real.pi * (K : ℝ))) :=
          div_le_div₀ (by positivity) hnd (by positivity)
            (mul_le_mul hzg hwg (by positivity) (by positivity))
      _ = (|a| + |b|) / (Real.pi * (K : ℝ) ^ 2) := by field_simp [Real.pi_ne_zero, hKpos.ne']
  have hb1 := hb z₁ w₁ a₁ b₁ hz1_ne hw1_ne hz1_ge hw1_ge (by dsimp only [w₁, z₁]; push_cast; ring)
  have hb2 := hb z₂ w₂ a₂ b₂ hz2_ne hw2_ne hz2_ge hw2_ge (by dsimp only [w₂, z₂]; push_cast; ring)
  have hsum := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
  linarith [show (|a₁| + |b₁|) / (Real.pi * (K : ℝ) ^ 2) + (|a₂| + |b₂|) / (Real.pi * (K : ℝ) ^ 2) =
    (|a₁| + |b₁| + |a₂| + |b₂|) / (Real.pi * (K : ℝ) ^ 2) by ring]

private lemma tendsto_strip_generic (u : ℂ) (hu : ‖u‖ = 1) (m : ℤ) (D : ℝ) (hD : 0 ≤ D)
    (K₀ : ℕ) (f : ℕ → ℤ → ℂ)
    (hbd : ∀ (K : ℕ), K₀ ≤ K → 1 ≤ K → ∀ k : ℤ,
      ‖f K k - u * (((-(1 / Real.pi) * (1 / (K : ℝ)) * (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ))‖ ≤
        D / (Real.pi * (K : ℝ) ^ 2)) :
    Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m)) (min (K : ℤ) ((K : ℤ) + m)), f K k)
      atTop (nhds (u * (-(1 / 2 : ℂ)))) := by
  let Rsum : ℕ → ℂ := fun K =>
    u * (((-(1 / Real.pi) * ((1 / (K : ℝ)) *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹) : ℝ) : ℂ))
  have hbase : Tendsto Rsum atTop (nhds (u * (-(1 / 2 : ℂ)))) := by
    have hr := tendsto_riemannSum_inv_one_add_sq.const_mul (-(1 / Real.pi))
    have hval : -(1 / Real.pi) * (Real.pi / 2) = -(1 / 2 : ℝ) := by field_simp [Real.pi_ne_zero]
    rw [hval] at hr
    have hc := ((Complex.continuous_ofReal.tendsto (-(1 / 2 : ℝ))).comp hr).const_mul u
    have hlim : u * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = u * (-(1 / 2 : ℂ)) := by push_cast; rfl
    rwa [hlim] at hc
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hzero : Tendsto (fun K : ℕ => ‖Rsum K - u * (-(1 / 2 : ℂ))‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hbase
  have hdiff_zero : Tendsto (fun K : ℕ =>
      ‖(∑ k ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m)) (min (K : ℤ) ((K : ℤ) + m)), f K k) -
        Rsum K‖) atTop (nhds 0) := by
    let C : ℝ := (3 * D + (m.natAbs : ℝ)) / Real.pi
    have hC0 : Tendsto (fun K : ℕ => C / (K : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC0
    filter_upwards [eventually_ge_atTop (max K₀ (m.natAbs + 1))] with K hK
    have hK₀ : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hKm : m.natAbs + 1 ≤ K := le_trans (le_max_right _ _) hK
    have hK1 : 1 ≤ K := by omega
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    let I_sub := Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m)) (min (K : ℤ) ((K : ℤ) + m))
    let I_full := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hsub : I_sub ⊆ I_full := fun x hx => by
      simp only [I_sub, I_full, Finset.mem_Icc] at hx ⊢; omega
    let gC : ℤ → ℂ := fun k =>
      u * (((-(1 / Real.pi) * (1 / (K : ℝ)) * (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ))
    have hfull_eq : Rsum K = ∑ k ∈ I_full, gC k := by
      simp only [Rsum, gC, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hfull_eq, ← Finset.sum_sdiff hsub,
      show (∑ k ∈ I_sub, f K k) - (∑ k ∈ I_full \ I_sub, gC k + ∑ k ∈ I_sub, gC k) =
        (∑ k ∈ I_sub, (f K k - gC k)) - ∑ k ∈ I_full \ I_sub, gC k by
          rw [Finset.sum_sub_distrib]; abel]
    have hcard_sub : (I_sub.card : ℝ) ≤ 3 * (K : ℝ) := by
      have h1 : I_sub.card ≤ I_full.card := Finset.card_le_card hsub
      have h2 : I_full.card = 2 * K + 1 := by simp [I_full]; omega
      have h3 : (I_sub.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast h1.trans_eq h2
      linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1]
    have hcard_sdiff : ((I_full \ I_sub).card : ℝ) ≤ (m.natAbs : ℝ) := by
      have hsd : (I_full \ I_sub).card ≤ m.natAbs := by
        have h1 : I_full \ I_sub =
            if 0 ≤ m then Finset.Icc (-(K : ℤ)) (-(K : ℤ) + m - 1)
            else Finset.Icc ((K : ℤ) + m + 1) (K : ℤ) := by
          ext x; simp only [Finset.mem_sdiff, I_full, I_sub, Finset.mem_Icc]
          split_ifs <;> simp only [Finset.mem_Icc] <;> omega
        rw [h1]; split_ifs with hm
        · rw [Int.card_Icc]; omega
        · rw [Int.card_Icc]; omega
      exact_mod_cast hsd
    have hterm1 : ‖∑ k ∈ I_sub, (f K k - gC k)‖ ≤ 3 * D / (Real.pi * (K : ℝ)) := by
      calc _ ≤ ∑ k ∈ I_sub, D / (Real.pi * (K : ℝ) ^ 2) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hbd K hK₀ hK1 k)
        _ = (I_sub.card : ℝ) * (D / (Real.pi * (K : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (K : ℝ)) * (D / (Real.pi * (K : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_sub (by positivity)
        _ = 3 * D / (Real.pi * (K : ℝ)) := by field_simp [Real.pi_ne_zero, hKpos.ne']
    have hterm2 : ‖∑ k ∈ I_full \ I_sub, gC k‖ ≤ (m.natAbs : ℝ) / (Real.pi * (K : ℝ)) := by
      calc _ ≤ ∑ _k ∈ I_full \ I_sub, (1 / (Real.pi * (K : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
              simp only [gC, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
                abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ)),
                abs_of_pos (by positivity : (0 : ℝ) < (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹)]
              have hle1 : (1 + ((k : ℝ) / (K : ℝ)) ^ 2)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k : ℝ) / (K : ℝ))])
              have := mul_le_mul_of_nonneg_left hle1
                (by positivity : 0 ≤ (1 / Real.pi) * (1 / (K : ℝ)))
              linarith [show (1 / Real.pi) * (1 / (K : ℝ)) * 1 = 1 / (Real.pi * (K : ℝ)) by ring])
        _ = ((I_full \ I_sub).card : ℝ) * (1 / (Real.pi * (K : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m.natAbs : ℝ) * (1 / (Real.pi * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_sdiff (by positivity)
        _ = (m.natAbs : ℝ) / (Real.pi * (K : ℝ)) := by ring
    exact (norm_sub_le _ _).trans (by
      have := add_le_add hterm1 hterm2
      dsimp only [C]
      linarith [show 3 * D / (Real.pi * (K : ℝ)) + (m.natAbs : ℝ) / (Real.pi * (K : ℝ)) =
        (3 * D + (m.natAbs : ℝ)) / Real.pi / (K : ℝ) by ring])
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) (by simpa using hdiff_zero.add hzero)
  have htri := norm_add_le
    ((∑ k ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m)) (min (K : ℤ) ((K : ℤ) + m)), f K k) - Rsum K)
    (Rsum K - u * (-(1 / 2 : ℂ)))
  rw [sub_add_sub_cancel] at htri
  simpa [mul_neg, sub_neg_eq_add, one_div] using htri

private lemma sum_Icc_shift_nonneg {f : ℤ → ℂ} {a b d : ℤ} (hd : 0 ≤ d) (h2 : a + d ≤ b - d) :
    ∑ k ∈ Finset.Icc (a + d) b, (f (k - d) - f k) =
      ∑ r ∈ Finset.range d.toNat, (f (a + r) - f (b - r)) := by
  have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.Icc (a + d) b, f (k - d) = ∑ j ∈ Finset.Icc a (b - d), f j :=
    Finset.sum_nbij' (fun k => k - d) (fun j => j + d)
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun k _ => by omega) (fun j _ => by omega) (fun _ _ => rfl)
  rw [h1]
  have hU1 : Finset.Icc a (b - d) = Finset.Icc a (a + d - 1) ∪ Finset.Icc (a + d) (b - d) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hD1 : Disjoint (Finset.Icc a (a + d - 1)) (Finset.Icc (a + d) (b - d)) :=
    Finset.disjoint_left.mpr fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega
  have hU2 : Finset.Icc (a + d) b = Finset.Icc (a + d) (b - d) ∪ Finset.Icc (b - d + 1) b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hD2 : Disjoint (Finset.Icc (a + d) (b - d)) (Finset.Icc (b - d + 1) b) :=
    Finset.disjoint_left.mpr fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega
  rw [hU1, Finset.sum_union hD1, hU2, Finset.sum_union hD2, show ∀ x y z : ℂ, (x + y) - (y + z) = x - z by intros; ring]
  congr 1
  · exact Finset.sum_nbij' (fun j => (j - a).toNat) (fun r => a + r)
      (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; omega) (fun _ _ => by omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; congr 1; omega)
  · exact Finset.sum_nbij' (fun j => (b - j).toNat) (fun r => b - r)
      (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; omega) (fun _ _ => by omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; congr 1; omega)

private lemma sum_Icc_shift_any {f : ℤ → ℂ} {K : ℕ} {d : ℤ} (hK : d.natAbs + 1 ≤ K) :
    ∑ k ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + d)) (min (K : ℤ) ((K : ℤ) + d)),
      (f (k - d) - f k) =
    (if 0 ≤ d then (1 : ℂ) else -1) *
      ∑ r ∈ Finset.range d.natAbs, (f (-(K : ℤ) + r) - f ((K : ℤ) - r)) := by
  by_cases hd : 0 ≤ d
  · rw [if_pos hd, one_mul,
      show max (-(K : ℤ)) (-(K : ℤ) + d) = -(K : ℤ) + d from max_eq_right (by omega),
      show min (K : ℤ) ((K : ℤ) + d) = (K : ℤ) from min_eq_left (by omega),
      sum_Icc_shift_nonneg hd (by omega), show d.toNat = d.natAbs by omega]
  · rw [if_neg hd, neg_one_mul,
      show max (-(K : ℤ)) (-(K : ℤ) + d) = -(K : ℤ) from max_eq_left (by omega),
      show min (K : ℤ) ((K : ℤ) + d) = (K : ℤ) + d from min_eq_right (by omega)]
    have hshift : ∑ k ∈ Finset.Icc (-(K : ℤ)) ((K : ℤ) + d), (f (k - d) - f k) =
        -(∑ j ∈ Finset.Icc (-(K : ℤ) + (-d)) (K : ℤ), (f (j - (-d)) - f j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun k => k - d) (fun j => j + d)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k _ => by omega) (fun j _ => by omega)
        (fun k _ => by rw [show k - d - -d = k by omega]; ring)
    rw [hshift, sum_Icc_shift_nonneg (by omega : 0 ≤ -d) (by omega),
      show (-d).toNat = d.natAbs by omega]

private lemma tendsto_strip_horiz (c₁ c₂ : ℝ) (m₂ : ℤ) :
    Tendsto (fun K : ℕ =>
      ∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m₂)) (min (K : ℤ) ((K : ℤ) + m₂)),
        ((((2 * Real.pi * (-(K : ℝ) + c₁) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹ -
         (((2 * Real.pi * ((K : ℝ) + c₂) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹))
      atTop (nhds (-(1 / 2 : ℂ))) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (|c₁| + |c₂|))
  have h := tendsto_strip_generic 1 norm_one m₂ (|c₁| + |c₂|) (by positivity) K₀
    (fun K k₂ =>
      (((2 * Real.pi * (-(K : ℝ) + c₁) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹ -
      (((2 * Real.pi * ((K : ℝ) + c₂) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹)
    fun K hKK hK1 k₂ => by
      have habs : |c₁| + |c₂| ≤ (K : ℝ) / 2 := by
        have : 2 * (|c₁| + |c₂|) < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hKK)
        linarith
      simpa using inv_diff_approx_generic c₁ c₂ 0 0 K hK1 k₂ habs
  simpa using h

private lemma tendsto_strip_vert (c₁ c₂ : ℝ) (m₁ : ℤ) :
    Tendsto (fun K : ℕ =>
      ∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m₁)) (min (K : ℤ) ((K : ℤ) + m₁)),
        ((((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (-(K : ℝ) + c₁) : ℝ) : ℂ))⁻¹ -
         (((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((K : ℝ) + c₂) : ℝ) : ℂ))⁻¹))
      atTop (nhds (Complex.I * (1 / 2 : ℂ))) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (|c₁| + |c₂|))
  have h := tendsto_strip_generic (-Complex.I) (by simp) m₁ (|c₁| + |c₂| + 1) (by positivity) K₀
    (fun K k₁ =>
      (((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * (-(K : ℝ) + c₁) : ℝ) : ℂ))⁻¹ -
      (((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * ((K : ℝ) + c₂) : ℝ) : ℂ))⁻¹)
    fun K hKK hK1 k₁ => by
      have habs : |c₁| + |c₂| ≤ (K : ℝ) / 2 := by
        have : 2 * (|c₁| + |c₂|) < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hKK)
        linarith
      have hrot : ∀ (a b : ℝ), ((a : ℂ) + Complex.I * (b : ℂ))⁻¹ =
          (-Complex.I) * ((b : ℂ) + Complex.I * ((-a : ℝ) : ℂ))⁻¹ := fun a b => by
        rw [show (a : ℂ) + Complex.I * (b : ℂ) = Complex.I * ((b : ℂ) + Complex.I * ((-a : ℝ) : ℂ)) by
          push_cast; ring_nf; rw [Complex.I_sq]; ring, mul_inv, Complex.inv_I]
      have harg : (-(2 * Real.pi * (k₁ : ℝ) - Real.pi)) =
          2 * Real.pi * (((-k₁ : ℤ) : ℝ) + 1 / 2) := by push_cast; ring
      have hsq : (((-k₁ : ℤ) : ℝ) / (K : ℝ)) ^ 2 = ((k₁ : ℝ) / (K : ℝ)) ^ 2 := by
        rw [Int.cast_neg, neg_div, neg_sq]
      rw [hrot (2 * Real.pi * (k₁ : ℝ) - Real.pi) (2 * Real.pi * (-(K : ℝ) + c₁)),
        hrot (2 * Real.pi * (k₁ : ℝ) - Real.pi) (2 * Real.pi * ((K : ℝ) + c₂)),
        harg, ← hsq, ← mul_sub, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hbd' := inv_diff_approx_generic c₁ c₂ (1 / 2) (1 / 2) K hK1 (-k₁) habs
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hbd'
      exact hbd'.trans_eq (by ring)
  simpa using h

/-! ### 3. Exact `K → ∞` Chiral Loop Sum Theorem on `box2D K` -/

/-- **Exact 2D Complex Loop-Sum Convergence on `box2D K` (Rotational Invariance Restored):**
for every nonzero momentum transfer `m ∈ ℤ² \ {(0, 0)}`,
`∑_{k ∈ box2D K, k - m ∈ box2D K} (pC k * pC (k - m))⁻¹ → -conj (qC m) / (4π qC m)` as `K → ∞`. -/
theorem tendsto_box2D_chiral_loop_sum {m : ℤ × ℤ} (hm : m ≠ (0, 0)) :
    Tendsto (fun K : ℕ =>
      ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), (pC k * pC (k - m))⁻¹)
      atTop (nhds (-(conj (qC m) / (4 * Real.pi * qC m)))) := by
  have hq : qC m ≠ 0 := qC_ne_zero hm
  have hpf : ∀ K : ℕ,
      ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), (pC k * pC (k - m))⁻¹ =
        (qC m)⁻¹ * ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K),
          ((pC (k - m))⁻¹ - (pC k)⁻¹) := fun K => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inv_sub_inv (pC_ne_zero (k - m)) (pC_ne_zero k), pC_sub_eq_qC]
    field_simp [hq, pC_ne_zero k, pC_ne_zero (k - m)]
  simp_rw [hpf]
  suffices htele : Tendsto (fun K : ℕ =>
      ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), ((pC (k - m))⁻¹ - (pC k)⁻¹))
      atTop (nhds (-conj (qC m) / (4 * Real.pi))) by
    have hmul := htele.const_mul (qC m)⁻¹
    rwa [show (qC m)⁻¹ * (-conj (qC m) / (4 * Real.pi)) =
        -(conj (qC m) / (4 * Real.pi * qC m)) by field_simp [hq, Real.pi_ne_zero]] at hmul
  have hrect : ∀ K : ℕ,
      (box2D K).filter (fun k => k - m ∈ box2D K) =
        Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)) ×ˢ
        Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)) := fun K => by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub,
      Prod.snd_sub]
    omega
  have hsplit : ∀ K : ℕ,
      ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), ((pC (k - m))⁻¹ - (pC k)⁻¹) =
        (∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)),
          ∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
            ((pC (k₁ - m.1, k₂ - m.2))⁻¹ - (pC (k₁, k₂ - m.2))⁻¹)) +
        (∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
          ∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)),
            ((pC (k₁, k₂ - m.2))⁻¹ - (pC (k₁, k₂))⁻¹)) := fun K => by
    rw [hrect K, Finset.sum_product,
      Finset.sum_comm (s := Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => by
      change (pC (k₁ - m.1, k₂ - m.2))⁻¹ - (pC (k₁, k₂))⁻¹ = _; ring
  simp_rw [hsplit]
  have hlim_eq : (-(m.1 : ℂ) / 2) + (Complex.I * ((m.2 : ℂ) / 2)) =
      -conj (qC m) / (4 * Real.pi) := by
    simp only [qC, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [← hlim_eq]
  have hsign_cast : ∀ d : ℤ, (if 0 ≤ d then (1 : ℂ) else -1) * (d.natAbs : ℂ) = (d : ℂ) := fun d => by
    split_ifs with hd
    · rw [one_mul]
      have h1 : ((d.natAbs : ℤ) : ℂ) = (d : ℂ) := by exact_mod_cast Int.natAbs_of_nonneg hd
      simpa using h1
    · rw [neg_one_mul]
      have h1 : ((d.natAbs : ℤ) : ℂ) = ((-d : ℤ) : ℂ) := by
        exact_mod_cast Int.ofNat_natAbs_of_nonpos (by omega)
      simp only [Int.cast_natCast, Int.cast_neg] at h1
      rw [h1, neg_neg]
  refine Tendsto.add ?_ ?_
  · have hev : ∀ᶠ K : ℕ in atTop,
        (∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)),
          ∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
            ((pC (k₁ - m.1, k₂ - m.2))⁻¹ - (pC (k₁, k₂ - m.2))⁻¹)) =
        (if 0 ≤ m.1 then (1 : ℂ) else -1) * ∑ r ∈ Finset.range m.1.natAbs,
          ∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + (-m.2))) (min (K : ℤ) ((K : ℤ) + (-m.2))),
            ((((2 * Real.pi * (-(K : ℝ) + ((r : ℝ) - 1 / 2)) : ℝ) : ℂ) +
                Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹ -
             (((2 * Real.pi * ((K : ℝ) + (-(r : ℝ) - 1 / 2)) : ℝ) : ℂ) +
                Complex.I * ((2 * Real.pi * (k₂ : ℝ) : ℝ) : ℂ))⁻¹) := by
      filter_upwards [eventually_ge_atTop (m.1.natAbs + 1)] with K hK
      simp_rw [show ∀ k₂ : ℤ,
          ∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
            ((pC (k₁ - m.1, k₂ - m.2))⁻¹ - (pC (k₁, k₂ - m.2))⁻¹) =
          (if 0 ≤ m.1 then (1 : ℂ) else -1) * ∑ r ∈ Finset.range m.1.natAbs,
            ((pC (-(K : ℤ) + r, k₂ - m.2))⁻¹ - (pC ((K : ℤ) - r, k₂ - m.2))⁻¹) from
        fun k₂ => sum_Icc_shift_any (f := fun k₁ => (pC (k₁, k₂ - m.2))⁻¹) hK,
        ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_nbij' (fun k₂ => k₂ - m.2) (fun j => j + m.2)
        (fun k₂ hk₂ => by simp only [Finset.mem_Icc] at hk₂ ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k₂ _ => by omega) (fun j _ => by omega)
        (fun k₂ _ => by
          simp only [pC, diracMomentum, antiperiodicTwist]
          congr 1 <;> (congr 1; push_cast; ring))
    refine (tendsto_congr' hev).mpr ?_
    have hsum := (tendsto_finsetSum (Finset.range m.1.natAbs) fun r _ =>
      tendsto_strip_horiz ((r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) (-m.2)).const_mul
        (if 0 ≤ m.1 then (1 : ℂ) else -1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hsign_cast m.1,
      show (m.1 : ℂ) * -(1 / 2 : ℂ) = -(m.1 : ℂ) / 2 by ring] at hsum
    exact hsum
  · have hev : ∀ᶠ K : ℕ in atTop,
        (∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
          ∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)),
            ((pC (k₁, k₂ - m.2))⁻¹ - (pC (k₁, k₂))⁻¹)) =
        (if 0 ≤ m.2 then (1 : ℂ) else -1) * ∑ r ∈ Finset.range m.2.natAbs,
          ∑ k₁ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.1)) (min (K : ℤ) ((K : ℤ) + m.1)),
            ((((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) +
                Complex.I * ((2 * Real.pi * (-(K : ℝ) + (r : ℝ)) : ℝ) : ℂ))⁻¹ -
             (((2 * Real.pi * (k₁ : ℝ) - Real.pi : ℝ) : ℂ) +
                Complex.I * ((2 * Real.pi * ((K : ℝ) + (-(r : ℝ))) : ℝ) : ℂ))⁻¹) := by
      filter_upwards [eventually_ge_atTop (m.2.natAbs + 1)] with K hK
      simp_rw [show ∀ k₁ : ℤ,
          ∑ k₂ ∈ Finset.Icc (max (-(K : ℤ)) (-(K : ℤ) + m.2)) (min (K : ℤ) ((K : ℤ) + m.2)),
            ((pC (k₁, k₂ - m.2))⁻¹ - (pC (k₁, k₂))⁻¹) =
          (if 0 ≤ m.2 then (1 : ℂ) else -1) * ∑ r ∈ Finset.range m.2.natAbs,
            ((pC (k₁, -(K : ℤ) + r))⁻¹ - (pC (k₁, (K : ℤ) - r))⁻¹) from
        fun k₁ => sum_Icc_shift_any (f := fun k₂ => (pC (k₁, k₂))⁻¹) hK,
        ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k₁ _ => by
        simp only [pC, diracMomentum, antiperiodicTwist]
        congr 1 <;> (congr 1; push_cast; ring)
    refine (tendsto_congr' hev).mpr ?_
    have hsum := (tendsto_finsetSum (Finset.range m.2.natAbs) fun r _ =>
      tendsto_strip_vert (r : ℝ) (-(r : ℝ)) m.1).const_mul
        (if 0 ≤ m.2 then (1 : ℂ) else -1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hsign_cast m.2,
      show (m.2 : ℂ) * (Complex.I * (1 / 2 : ℂ)) = Complex.I * ((m.2 : ℂ) / 2) by ring] at hsum
    exact hsum

end

end SymmetryPhysics.QFT2D.Schwinger2D
