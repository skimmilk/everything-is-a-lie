/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Finite `q`-Binomial Theorem & Jacobi's Triple Product Identity

Derives Jacobi's triple product identity from first principles via the finite Gaussian `q`-binomial
theorem and dominated convergence for `tsum`:

1. **Gaussian `q`-Binomial Theorem (`qFact`, `qBinom`, `qBinom_mul_qFact`, `qBinom_prod`):**
   proves `∏_{m=0}^{n-1} (1 + x^m t) = ∑_{k=0}^n x^{k(k-1)/2} [n, k]_x t^k` and the exact
   `q`-factorial identity `[n, k]_x (x; x)_k (x; x)_{n-k} = (x; x)_n`.
2. **Finite Jacobi Triple Product (`finite_jacobi_triple_product`):** proves
   `∏_{m=0}^{N-1} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹) = ∑_{k=-N}^N q^{k²} [2N, N+k]_{q²} w^k`
   for all `q, w ∈ ℂˣ` and `N : ℕ`.
3. **Jacobi's Triple Product Identity (`jacobi_triple_product`):** proves
   `(∏'_{m : ℕ} (1 - q^{2(m+1)})) * (∏'_{m : ℕ} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹)) =
    ∑' k : ℤ, q^{k²} w^k` for all `0 < q < 1` and `w ∈ ℂˣ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators
open Filter _root_.Topology

noncomputable section

/-! ### 1. Finite `q`-Binomial Theorem & Finite Jacobi Triple Product -/

/-- `q`-factorial `∏_{j=0}^{n-1} (1 - x^{j+1})`. -/
def qFact (x : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - x ^ (j + 1))

/-- Gaussian `q`-binomial coefficient defined by the `q`-Pascal recurrence
`[n+1, k]_x = [n, k]_x + x^{n+1-k} [n, k-1]_x`. -/
def qBinom (x : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom x n (k + 1) + x ^ (n - k) * qBinom x n k

lemma qBinom_eq_zero_of_lt (x : ℂ) : ∀ {n k : ℕ}, n < k → qBinom x n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k + 1 := by omega
    have h2 : n < k := by omega
    simp [qBinom, qBinom_eq_zero_of_lt x h1, qBinom_eq_zero_of_lt x h2]

lemma qBinom_self (x : ℂ) : ∀ n : ℕ, qBinom x n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [qBinom, qBinom_eq_zero_of_lt x (Nat.lt_succ_self n), qBinom_self x n]

lemma qBinom_zero (x : ℂ) : ∀ n : ℕ, qBinom x n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

lemma qFact_succ (x : ℂ) (n : ℕ) : qFact x (n + 1) = qFact x n * (1 - x ^ (n + 1)) :=
  Finset.prod_range_succ _ n

lemma qBinom_mul_qFact (x : ℂ) : ∀ (n k : ℕ), k ≤ n →
    qBinom x n k * qFact x k * qFact x (n - k) = qFact x n
  | 0, 0, _ => by simp [qBinom, qFact]
  | n + 1, 0, _ => by simp [qBinom, qFact]
  | n + 1, k + 1, h => by
    rcases eq_or_lt_of_le h with heq | hlt
    · have hkn : k = n := by omega
      subst hkn; simp [qBinom_self, qFact]
    · have hk_le : k + 1 ≤ n := by omega
      have hk_le' : k ≤ n := by omega
      have h1 := qBinom_mul_qFact x n (k + 1) hk_le
      have h2 := qBinom_mul_qFact x n k hk_le'
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, qBinom, add_mul, add_mul]
      have ht1 : qBinom x n (k + 1) * qFact x (k + 1) * qFact x (n - k) =
          qFact x n * (1 - x ^ (n - k)) := by
        rw [hsub2, qFact_succ x (n - (k + 1)), ← mul_assoc, h1, ← hsub2]
      have ht2 : x ^ (n - k) * qBinom x n k * qFact x (k + 1) * qFact x (n - k) =
          qFact x n * (x ^ (n - k) * (1 - x ^ (k + 1))) := by
        rw [qFact_succ x k]
        calc x ^ (n - k) * qBinom x n k * (qFact x k * (1 - x ^ (k + 1))) * qFact x (n - k)
            = (qBinom x n k * qFact x k * qFact x (n - k)) * (x ^ (n - k) * (1 - x ^ (k + 1))) := by ring
          _ = qFact x n * (x ^ (n - k) * (1 - x ^ (k + 1))) := by rw [h2]
      rw [ht1, ht2, qFact_succ]
      have hexp : x ^ (n - k) * x ^ (k + 1) = x ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination -qFact x n * hexp

/-- Finite `q`-binomial theorem: `∏_{m=0}^{n-1} (1 + x^m t) = ∑_{k=0}^n x^{k(k-1)/2} [n, k]_x t^k`. -/
theorem qBinom_prod (x t : ℂ) : ∀ n : ℕ,
    ∏ m ∈ Finset.range n, (1 + x ^ m * t) =
      ∑ k ∈ Finset.range (n + 1), x ^ (k * (k - 1) / 2) * qBinom x n k * t ^ k
  | 0 => by simp [qBinom]
  | n + 1 => by
    rw [Finset.prod_range_succ, qBinom_prod x t n, mul_add, mul_one, Finset.sum_mul,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, qBinom, qBinom_zero, mul_one,
      Nat.add_sub_cancel]
    have h1 : (∑ k ∈ Finset.range (n + 1), x ^ ((k + 1) * k / 2) *
        (qBinom x n (k + 1) + x ^ (n - k) * qBinom x n k) * t ^ (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), x ^ ((k + 1) * k / 2) * qBinom x n (k + 1) * t ^ (k + 1)) +
      (∑ k ∈ Finset.range (n + 1), x ^ ((k + 1) * k / 2) * x ^ (n - k) * qBinom x n k * t ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k ∈ Finset.range (n + 1), x ^ ((k + 1) * k / 2) * qBinom x n (k + 1) * t ^ (k + 1) =
        ∑ k ∈ Finset.range n, x ^ ((k + 1) * k / 2) * qBinom x n (k + 1) * t ^ (k + 1) := by
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt x (Nat.lt_succ_self n), mul_zero, zero_mul, add_zero]
    have h3 : ∑ k ∈ Finset.range (n + 1),
        x ^ ((k + 1) * k / 2) * x ^ (n - k) * qBinom x n k * t ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 1), x ^ (k * (k - 1) / 2) * qBinom x n k * t ^ k * (x ^ n * t) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : (k + 1) * k / 2 + (n - k) = k * (k - 1) / 2 + n := by
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          cases k with
          | zero => simp
          | succ m =>
            have hdiv : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [hdiv, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]; simp
        omega
      calc x ^ ((k + 1) * k / 2) * x ^ (n - k) * qBinom x n k * t ^ (k + 1)
          = x ^ ((k + 1) * k / 2 + (n - k)) * qBinom x n k * (t ^ k * t) := by
            rw [pow_add x ((k + 1) * k / 2) (n - k), pow_succ t k]
        _ = x ^ (k * (k - 1) / 2 + n) * qBinom x n k * (t ^ k * t) := by rw [hexp]
        _ = x ^ (k * (k - 1) / 2) * qBinom x n k * t ^ k * (x ^ n * t) := by rw [pow_add]; ring
    rw [h1, h2, h3]; ring

private lemma prod_zpow_neg_odd {q : ℂ} (hq : q ≠ 0) : ∀ N : ℕ,
    ∏ r ∈ Finset.range N, q ^ (-(2 * (r : ℤ) + 1)) = q ^ (-(N : ℤ) ^ 2)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_zpow_neg_odd hq n, ← zpow_add₀ hq]
    congr 1; push_cast; ring

/-- **Exact Finite Jacobi Triple Product Identity:**
for all `q, w ∈ ℂ` with `q ≠ 0, w ≠ 0` and all `N : ℕ`,
`∏_{m=0}^{N-1} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹) = ∑_{k=-N}^N q^{k²} [2N, N+k]_{q²} w^k`. -/
theorem finite_jacobi_triple_product {q w : ℂ} (hq : q ≠ 0) (hw : w ≠ 0) (N : ℕ) :
    ∏ m ∈ Finset.range N, ((1 + q ^ (2 * m + 1) * w) * (1 + q ^ (2 * m + 1) * w⁻¹)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        q ^ (k.natAbs ^ 2) * qBinom (q ^ 2) (2 * N) (k + N).toNat * w ^ k := by
  have hqb := qBinom_prod (q ^ 2) (q ^ (1 - 2 * (N : ℤ)) * w) (2 * N)
  have hlhs : ∏ m ∈ Finset.range (2 * N), (1 + (q ^ 2) ^ m * (q ^ (1 - 2 * (N : ℤ)) * w)) =
      q ^ (-(N : ℤ) ^ 2) * w ^ (N : ℤ) *
        ∏ m ∈ Finset.range N, ((1 + q ^ (2 * m + 1) * w) * (1 + q ^ (2 * m + 1) * w⁻¹)) := by
    rw [show 2 * N = N + N by ring, Finset.prod_range_add, Finset.prod_mul_distrib]
    have hupper : ∏ m ∈ Finset.range N, (1 + (q ^ 2) ^ (N + m) * (q ^ (1 - 2 * (N : ℤ)) * w)) =
        ∏ m ∈ Finset.range N, (1 + q ^ (2 * m + 1) * w) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      have hexp : (q ^ 2) ^ (N + m) * q ^ (1 - 2 * (N : ℤ)) = q ^ (2 * m + 1) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq, ← zpow_natCast]
        congr 1; push_cast; ring
      rw [← mul_assoc, hexp]
    have hlower : ∏ m ∈ Finset.range N, (1 + (q ^ 2) ^ m * (q ^ (1 - 2 * (N : ℤ)) * w)) =
        q ^ (-(N : ℤ) ^ 2) * w ^ (N : ℤ) * ∏ m ∈ Finset.range N, (1 + q ^ (2 * m + 1) * w⁻¹) := by
      have hrev : ∏ m ∈ Finset.range N, (1 + (q ^ 2) ^ m * (q ^ (1 - 2 * (N : ℤ)) * w)) =
          ∏ r ∈ Finset.range N, (1 + (q ^ 2) ^ (N - 1 - r) * (q ^ (1 - 2 * (N : ℤ)) * w)) := by
        refine Finset.prod_bij (fun m _ => N - 1 - m) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ h => ?_)
          (fun r hr => ⟨N - 1 - r, ?_, ?_⟩) (fun m hm => ?_)
        · simp only [Finset.mem_range] at hm ⊢; omega
        · simp only [Finset.mem_range] at hm₁ hm₂; omega
        · simp only [Finset.mem_range] at hr ⊢; omega
        · simp only [Finset.mem_range] at hr; omega
        · simp only [Finset.mem_range] at hm; congr 3; omega
      rw [hrev]
      have hfac : ∀ r ∈ Finset.range N,
          1 + (q ^ 2) ^ (N - 1 - r) * (q ^ (1 - 2 * (N : ℤ)) * w) =
            (q ^ (-(2 * (r : ℤ) + 1)) * w) * (1 + q ^ (2 * r + 1) * w⁻¹) := fun r hr => by
        have hrN : r < N := Finset.mem_range.mp hr
        have hexp : (q ^ 2) ^ (N - 1 - r) * q ^ (1 - 2 * (N : ℤ)) = q ^ (-(2 * (r : ℤ) + 1)) := by
          rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq]
          congr 1; have : ((2 * (N - 1 - r) : ℕ) : ℤ) = 2 * (N : ℤ) - 2 - 2 * (r : ℤ) := by omega
          omega
        have hinv : (q ^ (-(2 * (r : ℤ) + 1)) * w) * (q ^ (2 * r + 1) * w⁻¹) = 1 := by
          have hq1 : q ^ (-(2 * (r : ℤ) + 1)) * q ^ (2 * r + 1) = 1 := by
            rw [← zpow_natCast q (2 * r + 1), ← zpow_add₀ hq]
            have : -(2 * (r : ℤ) + 1) + ((2 * r + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
            rw [this, zpow_zero]
          calc (q ^ (-(2 * (r : ℤ) + 1)) * w) * (q ^ (2 * r + 1) * w⁻¹)
              = (q ^ (-(2 * (r : ℤ) + 1)) * q ^ (2 * r + 1)) * (w * w⁻¹) := by ring
            _ = 1 := by rw [hq1, mul_inv_cancel₀ hw, mul_one]
        rw [← mul_assoc, hexp, mul_add, mul_one, hinv, add_comm]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        prod_zpow_neg_odd hq N, Finset.prod_const, Finset.card_range, zpow_natCast]
    rw [hupper, hlower]; ring
  have hrhs : ∑ j ∈ Finset.range (2 * N + 1),
        (q ^ 2) ^ (j * (j - 1) / 2) * qBinom (q ^ 2) (2 * N) j * (q ^ (1 - 2 * (N : ℤ)) * w) ^ j =
      q ^ (-(N : ℤ) ^ 2) * w ^ (N : ℤ) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          q ^ (k.natAbs ^ 2) * qBinom (q ^ 2) (2 * N) (k + N).toNat * w ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (j : ℤ) - N) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
      (fun k hk => ⟨(k + N).toNat, ?_, ?_⟩) (fun j hj => ?_)
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · omega
    · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk; omega
    · have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have htoNat : ((j : ℤ) - N + N).toNat = j := by omega
      rw [htoNat]
      have hmul_w : w ^ (N : ℤ) * w ^ ((j : ℤ) - N) = w ^ j := by
        rw [← zpow_add₀ hw, add_sub_cancel, zpow_natCast]
      have hmul_q : q ^ (-(N : ℤ) ^ 2) * q ^ (((j : ℤ) - N).natAbs ^ 2) =
          (q ^ 2) ^ (j * (j - 1) / 2) * (q ^ (1 - 2 * (N : ℤ))) ^ j := by
        have h2j : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
          have hev : Even (j * (j - 1)) := Nat.even_mul_pred_self j
          rcases hev with ⟨r, hr⟩; omega
        rw [← pow_mul, h2j, ← zpow_natCast q (((j : ℤ) - N).natAbs ^ 2),
          ← zpow_natCast q (j * (j - 1)), ← zpow_natCast (q ^ (1 - 2 * (N : ℤ))) j,
          ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have hsq : ((((j : ℤ) - N).natAbs ^ 2 : ℕ) : ℤ) = ((j : ℤ) - N) ^ 2 := by
          push_cast; exact sq_abs ((j : ℤ) - N)
        rw [hsq]
        cases j with
        | zero => simp
        | succ m => push_cast; ring
      rw [mul_pow, ← hmul_w]
      calc (q ^ 2) ^ (j * (j - 1) / 2) * qBinom (q ^ 2) (2 * N) j *
            ((q ^ (1 - 2 * (N : ℤ))) ^ j * (w ^ (N : ℤ) * w ^ ((j : ℤ) - N)))
          = ((q ^ 2) ^ (j * (j - 1) / 2) * (q ^ (1 - 2 * (N : ℤ))) ^ j) *
            qBinom (q ^ 2) (2 * N) j * (w ^ (N : ℤ) * w ^ ((j : ℤ) - N)) := by ring
        _ = (q ^ (-(N : ℤ) ^ 2) * q ^ (((j : ℤ) - N).natAbs ^ 2)) *
            qBinom (q ^ 2) (2 * N) j * (w ^ (N : ℤ) * w ^ ((j : ℤ) - N)) := by rw [← hmul_q]
        _ = q ^ (-(N : ℤ) ^ 2) * w ^ (N : ℤ) *
            (q ^ (((j : ℤ) - N).natAbs ^ 2) * qBinom (q ^ 2) (2 * N) j * w ^ ((j : ℤ) - N)) := by ring
  have hne : q ^ (-(N : ℤ) ^ 2) * w ^ (N : ℤ) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq) (zpow_ne_zero _ hw)
  exact mul_left_cancel₀ hne (by rw [← hlhs, hqb, hrhs])

/-! ### 2. Jacobi's Triple Product Identity (`0 < q < 1`, `w ∈ ℂˣ`) -/

private lemma qFact_real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < ∏ j ∈ Finset.range n, (1 - q ^ (2 * (j + 1))) :=
  Finset.prod_pos fun j _ => sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))

private lemma qFact_real_antitone {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.range b, (1 - q ^ (2 * (j + 1))) ≤
      ∏ j ∈ Finset.range a, (1 - q ^ (2 * (j + 1))) := by
  have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (qFact_real_pos hq0 hq1 a).le ?_
  exact Finset.prod_le_one (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
    (fun j _ => by linarith [pow_pos hq0 (2 * (j + 1))])

lemma multipliable_one_add_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℂ) :
    Multipliable (fun m : ℕ => 1 + c * ((q : ℂ) ^ (2 * m + 1))) := by
  refine multipliable_one_add_of_summable ?_
  have hq2 : q ^ 2 < 1 := by nlinarith
  refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (‖c‖ * q)).congr fun m => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, pow_succ q (2 * m),
    pow_mul q 2 m]; ring

lemma multipliable_one_sub_qsq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Multipliable (fun m : ℕ => (1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1)))) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h := ModularForm.multipliable_one_sub_pow (q := ((q ^ 2 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg q)]; exact hq2)
  refine h.congr fun m => ?_
  push_cast; rw [← pow_mul]

lemma tprod_one_sub_qsq_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1))))) ≠ 0 := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  refine tprod_one_add_ne_zero_of_summable (f := fun m : ℕ => -((q : ℂ) ^ (2 * (m + 1)))) ?_ ?_
  · intro m
    have hlt : q ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    intro h0
    have h1 : ((1 - q ^ (2 * (m + 1)) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h0
    have := Complex.ofReal_eq_zero.mp h1
    linarith
  · refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (q ^ 2)).congr fun m => ?_
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, pow_mul]

lemma summable_q_sq_mul_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    Summable (fun k : ℤ => q ^ (k.natAbs ^ 2) * ‖w‖ ^ k) := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnat : ∀ R : ℝ, 0 < R → Summable (fun n : ℕ => q ^ (n ^ 2) * R ^ n) := fun R hR => by
    have hlim : Tendsto (fun n : ℕ => (q ^ n) * R) atTop (nhds 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const R
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N₀))
    have hle : q ^ (m + N₀) * R ≤ 1 / 2 := by
      have hd := hN₀ (m + N₀) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd; exact hd.le
    calc q ^ ((m + N₀) ^ 2) * R ^ (m + N₀)
        = (q ^ (m + N₀) * R) ^ (m + N₀) := by rw [mul_pow, ← pow_mul, sq]
      _ ≤ (1 / 2) ^ (m + N₀) := pow_le_pow_left₀ (by positivity) hle _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(hnat ‖w‖ hwpos).congr fun n => by simp,
    (hnat ‖w‖⁻¹ (inv_pos.mpr hwpos)).congr fun n => ?_⟩
  simp [zpow_neg, inv_pow]

/-- **Jacobi's Triple Product Identity:**
for every `0 < q < 1` and every `w ∈ ℂ` with `w ≠ 0`,
`(∏'_{m : ℕ} (1 - q^{2(m+1)})) * (∏'_{m : ℕ} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹)) = ∑'_{k : ℤ} q^{k²} w^k`. -/
theorem jacobi_triple_product {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    (∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1))))) *
      (∏' m : ℕ, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹))) =
    ∑' k : ℤ, ((q : ℂ) ^ (k.natAbs ^ 2)) * w ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set P : ℂ := ∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1))))
  have hP_ne : P ≠ 0 := tprod_one_sub_qsq_ne_zero hq0 hq1
  have hqfact_lim : Tendsto (fun N : ℕ => qFact ((q : ℂ) ^ 2) N) atTop (nhds P) := by
    have h := (multipliable_one_sub_qsq hq0 hq1).hasProd.tendsto_prod_nat
    refine h.congr fun N => Finset.prod_congr rfl fun j _ => by rw [← pow_mul]
  have hprod_mul : Multipliable (fun m : ℕ =>
      (1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹)) := by
    have h1 : Multipliable (fun m : ℕ => 1 + ((q : ℂ) ^ (2 * m + 1)) * w) :=
      (multipliable_one_add_geom hq0 hq1 w).congr fun m => by ring
    have h2 : Multipliable (fun m : ℕ => 1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹) :=
      (multipliable_one_add_geom hq0 hq1 w⁻¹).congr fun m => by ring
    exact h1.mul h2
  have hlhs_lim : Tendsto (fun N : ℕ => qFact ((q : ℂ) ^ 2) N *
      ∏ m ∈ Finset.range N, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹)))
      atTop (nhds (P * ∏' m : ℕ, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹)))) :=
    hqfact_lim.mul hprod_mul.hasProd.tendsto_prod_nat
  let term : ℕ → ℤ → ℂ := fun N k =>
    if -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) then
      qFact ((q : ℂ) ^ 2) N * ((q : ℂ) ^ (k.natAbs ^ 2) * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat * w ^ k)
    else 0
  have htsum_eq : ∀ N : ℕ,
      qFact ((q : ℂ) ^ 2) N *
        ∏ m ∈ Finset.range N, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹)) =
      ∑' k : ℤ, term N k := fun N => by
    rw [finite_jacobi_triple_product hqC hw N, Finset.mul_sum,
      tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k hk => by
        simp only [Finset.mem_Icc] at hk; exact if_neg hk)]
    exact Finset.sum_congr rfl fun k hk => (if_pos (Finset.mem_Icc.mp hk)).symm
  have hcoe : ∀ n : ℕ, qFact ((q : ℂ) ^ 2) n = ((∏ j ∈ Finset.range n, (1 - q ^ (2 * (j + 1))) : ℝ) : ℂ) := fun n => by
    unfold qFact; push_cast; refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul]
  have hcoeff_real : ∀ (N : ℕ) (k : ℤ), -(N : ℤ) ≤ k → k ≤ (N : ℤ) →
      qFact ((q : ℂ) ^ 2) N * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat =
        ((∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1)))) *
          (∏ j ∈ Finset.range (2 * N), (1 - q ^ (2 * (j + 1)))) /
          ((∏ j ∈ Finset.range (k + N).toNat, (1 - q ^ (2 * (j + 1)))) *
            (∏ j ∈ Finset.range (2 * N - (k + N).toNat), (1 - q ^ (2 * (j + 1))))) : ℝ) := fun N k hk1 hk2 => by
    have hle : (k + N).toNat ≤ 2 * N := by omega
    have hmul := qBinom_mul_qFact ((q : ℂ) ^ 2) (2 * N) (k + N).toNat hle
    have hne1 : qFact ((q : ℂ) ^ 2) (k + N).toNat ≠ 0 := by
      rw [hcoe]; exact Complex.ofReal_ne_zero.mpr (qFact_real_pos hq0 hq1 _).ne'
    have hne2 : qFact ((q : ℂ) ^ 2) (2 * N - (k + N).toNat) ≠ 0 := by
      rw [hcoe]; exact Complex.ofReal_ne_zero.mpr (qFact_real_pos hq0 hq1 _).ne'
    have hqb_eq : qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat =
        qFact ((q : ℂ) ^ 2) (2 * N) / (qFact ((q : ℂ) ^ 2) (k + N).toNat * qFact ((q : ℂ) ^ 2) (2 * N - (k + N).toNat)) := by
      field_simp [hne1, hne2]; linear_combination hmul
    rw [hqb_eq, hcoe, hcoe, hcoe, hcoe]; push_cast; ring
  have hrhs_lim : Tendsto (fun N : ℕ => ∑' k : ℤ, term N k) atTop
      (nhds (∑' k : ℤ, ((q : ℂ) ^ (k.natAbs ^ 2)) * w ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_q_sq_mul_zpow hq0 hq1 hw) (fun k => ?_) ?_
    · have hlim_coeff : Tendsto (fun N : ℕ =>
          qFact ((q : ℂ) ^ 2) N * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat) atTop (nhds 1) := by
        have h1 : Tendsto (fun N : ℕ => qFact ((q : ℂ) ^ 2) (2 * N)) atTop (nhds P) :=
          hqfact_lim.comp (tendsto_id.const_mul_atTop' zero_lt_two)
        have h2 : Tendsto (fun N : ℕ => qFact ((q : ℂ) ^ 2) (k + N).toNat) atTop (nhds P) := by
          refine hqfact_lim.comp ?_
          rw [tendsto_atTop_atTop]; intro b; exact ⟨b + k.natAbs, fun N hN => by omega⟩
        have h3 : Tendsto (fun N : ℕ => qFact ((q : ℂ) ^ 2) (2 * N - (k + N).toNat)) atTop (nhds P) := by
          refine hqfact_lim.comp ?_
          rw [tendsto_atTop_atTop]; intro b; exact ⟨b + k.natAbs, fun N hN => by omega⟩
        have hquot := (hqfact_lim.mul h1).div (h2.mul h3) (mul_ne_zero hP_ne hP_ne)
        rw [div_self (mul_ne_zero hP_ne hP_ne)] at hquot
        refine hquot.congr' (eventually_atTop.mpr ⟨k.natAbs, fun N hN => ?_⟩)
        have hle : (k + N).toNat ≤ 2 * N := by omega
        have hmul := qBinom_mul_qFact ((q : ℂ) ^ 2) (2 * N) (k + N).toNat hle
        have hne1 : qFact ((q : ℂ) ^ 2) (k + N).toNat ≠ 0 := by
          rw [hcoe]; exact Complex.ofReal_ne_zero.mpr (qFact_real_pos hq0 hq1 _).ne'
        have hne2 : qFact ((q : ℂ) ^ 2) (2 * N - (k + N).toNat) ≠ 0 := by
          rw [hcoe]; exact Complex.ofReal_ne_zero.mpr (qFact_real_pos hq0 hq1 _).ne'
        change (qFact ((q : ℂ) ^ 2) N * qFact ((q : ℂ) ^ 2) (2 * N)) /
            (qFact ((q : ℂ) ^ 2) (k + N).toNat * qFact ((q : ℂ) ^ 2) (2 * N - (k + N).toNat)) =
          qFact ((q : ℂ) ^ 2) N * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat
        rw [div_eq_iff (mul_ne_zero hne1 hne2)]
        linear_combination -qFact ((q : ℂ) ^ 2) N * hmul
      have hmul_lim := hlim_coeff.mul_const (((q : ℂ) ^ (k.natAbs ^ 2)) * w ^ k)
      rw [one_mul] at hmul_lim
      refine hmul_lim.congr' (eventually_atTop.mpr ⟨k.natAbs, fun N hN => ?_⟩)
      dsimp only [term]
      rw [if_pos ⟨by omega, by omega⟩]; ring
    · refine eventually_atTop.mpr ⟨0, fun N _ k => ?_⟩
      dsimp only [term]
      split_ifs with hk
      · have hrew : qFact ((q : ℂ) ^ 2) N * ((q : ℂ) ^ (k.natAbs ^ 2) * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat * w ^ k) =
            (qFact ((q : ℂ) ^ 2) N * qBinom ((q : ℂ) ^ 2) (2 * N) (k + N).toNat) * ((q : ℂ) ^ (k.natAbs ^ 2) * w ^ k) := by ring
        rw [hrew, hcoeff_real N k hk.1 hk.2, norm_mul, norm_mul, norm_pow, norm_zpow,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have hpos_num : 0 < (∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1)))) *
            (∏ j ∈ Finset.range (2 * N), (1 - q ^ (2 * (j + 1)))) :=
          mul_pos (qFact_real_pos hq0 hq1 _) (qFact_real_pos hq0 hq1 _)
        have hpos_den : 0 < (∏ j ∈ Finset.range (k + N).toNat, (1 - q ^ (2 * (j + 1)))) *
            (∏ j ∈ Finset.range (2 * N - (k + N).toNat), (1 - q ^ (2 * (j + 1)))) :=
          mul_pos (qFact_real_pos hq0 hq1 _) (qFact_real_pos hq0 hq1 _)
        rw [Real.norm_of_nonneg (div_nonneg hpos_num.le hpos_den.le)]
        refine mul_le_of_le_one_left (by positivity) ((div_le_one hpos_den).mpr ?_)
        rcases le_or_gt 0 k with hk0 | hk0
        · have h1 : 2 * N - (k + N).toNat ≤ N := by omega
          have h2 : (k + N).toNat ≤ 2 * N := by omega
          calc (∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1)))) *
                (∏ j ∈ Finset.range (2 * N), (1 - q ^ (2 * (j + 1))))
              ≤ (∏ j ∈ Finset.range (2 * N - (k + N).toNat), (1 - q ^ (2 * (j + 1)))) *
                (∏ j ∈ Finset.range (k + N).toNat, (1 - q ^ (2 * (j + 1)))) :=
                mul_le_mul (qFact_real_antitone hq0 hq1 h1) (qFact_real_antitone hq0 hq1 h2)
                  (qFact_real_pos hq0 hq1 _).le (qFact_real_pos hq0 hq1 _).le
            _ = _ := mul_comm _ _
        · have h1 : (k + N).toNat ≤ N := by omega
          have h2 : 2 * N - (k + N).toNat ≤ 2 * N := by omega
          exact mul_le_mul (qFact_real_antitone hq0 hq1 h1) (qFact_real_antitone hq0 hq1 h2)
            (qFact_real_pos hq0 hq1 _).le (qFact_real_pos hq0 hq1 _).le
      · rw [norm_zero]; positivity
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun N => (htsum_eq N).symm)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
