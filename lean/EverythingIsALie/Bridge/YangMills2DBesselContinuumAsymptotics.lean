/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DU1Wilson
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Modified Bessel Log-Concavity, Amos Bounds, and 2D Wilson Continuum Asymptotics

Analytic modified Bessel inequalities and large-coupling asymptotic expansions for the 2D
Wilson-lattice-to-continuum limit in `U(1)` and `SU(2)`:
1. Exact Chu–Vandermonde strict log-concavity (`besselI_log_concave`).
2. Bessel recurrence (`besselI_recurrence`), exact Amos upper/lower bounds (`besselI_ratio_lt_amos`,
   `besselI_ratio_gt_amos`), and uniform-in-`P` factorial dominating tails
   (`u1_wilson_ratio_pow_le_factorial`, `summable_u1_wilson_dom`, `su2_charRatio_pow_le_factorial`,
   `summable_su2_wilson_dom`).
3. Large-`β` asymptotic expansions (`besselI_ratio_asymp`, `charRatio_asymp`).
4. Pointwise continuum limits (`tendsto_u1_wilson_ratio_continuum`,
   `tendsto_su2_wilson_ratio_continuum`) and concrete `n = 0, 1, 2` benchmarks.
-/

namespace EverythingIsALie.Bridge.YangMills2DBesselContinuumAsymptotics

open scoped Real BigOperators
open MeasureTheory Filter Topology
open EverythingIsALie.Bridge.SU2Temporal EverythingIsALie.Bridge.LatticeSU2CharacterExpansion
  EverythingIsALie.Bridge.YangMills2DU1Wilson

noncomputable section

private lemma ii_cont {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

/-! ### 1. Exact Chu–Vandermonde Strict Log-Concavity of Modified Bessel Functions -/

private lemma sum_choose_mul_choose_shift (N m r : ℕ) :
    ∑ p ∈ Finset.range (N + 1), Nat.choose N p * Nat.choose (N + m + r) (p + m) = Nat.choose (2 * N + m + r) (N + m) := by
  have hv := Nat.add_choose_eq N (N + m + r) (N + m)
  rw [show N + (N + m + r) = 2 * N + m + r by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose N a * Nat.choose (N + m + r) b)] at hv
  rw [hv, show ∑ i ∈ Finset.range (N + m + 1), Nat.choose N i * Nat.choose (N + m + r) (N + m - i) =
      ∑ i ∈ Finset.range (N + 1), Nat.choose N i * Nat.choose (N + m + r) (N + m - i) from by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    simp only [Finset.mem_range, not_lt] at hi; rw [Nat.choose_eq_zero_of_lt (by omega : N < i), zero_mul],
    ← Finset.sum_range_reflect (fun i => Nat.choose N i * Nat.choose (N + m + r) (N + m - i)) (N + 1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [show N + 1 - 1 - p = N - p by omega, Nat.choose_symm hp', show N + m - (N - p) = p + m by omega]

private def antidiagEquiv : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.1, x.1 - x.2.1)
  invFun pq := ⟨pq.1 + pq.2, ⟨pq.1, Nat.lt_succ_of_le (Nat.le_add_right pq.1 pq.2)⟩⟩
  left_inv := fun ⟨N, ⟨p, hp⟩⟩ =>
    have hle : p ≤ N := Nat.lt_succ_iff.mp hp
    Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by dsimp; omega)

/-- Exact Cauchy product expansion of `I_m(β) * I_r(β)` via Chu–Vandermonde. -/
theorem hasSum_besselI_mul (m r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (fun N : ℕ => (β / 2) ^ (2 * N + m + r) / ((N.factorial : ℝ) * ((N + m + r).factorial : ℝ)) *
        (Nat.choose (2 * N + m + r) (N + m) : ℝ)) (besselI m β * besselI r β) := by
  let f : ℕ → ℝ := fun p => (β / 2) ^ (2 * p + m) / ((p.factorial : ℝ) * ((p + m).factorial : ℝ))
  let g : ℕ → ℝ := fun q => (β / 2) ^ (2 * q + r) / ((q.factorial : ℝ) * ((q + r).factorial : ℝ))
  have hf : HasSum f (besselI m β) := (summable_besselI_term m β).hasSum
  have hg : HasSum g (besselI r β) := (summable_besselI_term r β).hasSum
  have hsum_pq : Summable (fun pq : ℕ × ℕ => f pq.1 * g pq.2) :=
    hf.summable.mul_of_nonneg hg.summable (fun _ => by dsimp only [f]; positivity) (fun _ => by dsimp only [g]; positivity)
  have hN : HasSum (fun N : ℕ => ∑ p : Fin (N + 1), f p.1 * g (N - p.1)) (besselI m β * besselI r β) :=
    (antidiagEquiv.hasSum_iff.mpr (hf.mul hg hsum_pq)).sigma (fun _ => hasSum_fintype _)
  refine hN.congr_fun fun N => ?_
  rw [Fin.sum_univ_eq_sum_range (fun p => f p * g (N - p)) (N + 1)]
  have hterm : ∀ p ∈ Finset.range (N + 1), f p * g (N - p) =
      (β / 2) ^ (2 * N + m + r) / ((N.factorial : ℝ) * ((N + m + r).factorial : ℝ)) *
        ((Nat.choose N p * Nat.choose (N + m + r) (p + m) : ℕ) : ℝ) := fun p hp => by
    have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hc1 : ((Nat.choose N p : ℕ) : ℝ) * (p.factorial : ℝ) * ((N - p).factorial : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp'
    have hc2 : ((Nat.choose (N + m + r) (p + m) : ℕ) : ℝ) * ((p + m).factorial : ℝ) * ((N - p + r).factorial : ℝ) =
        ((N + m + r).factorial : ℝ) := by
      rw [show N - p + r = N + m + r - (p + m) by omega]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : p + m ≤ N + m + r)
    have hpow : (β / 2) ^ (2 * p + m) * (β / 2) ^ (2 * (N - p) + r) = (β / 2) ^ (2 * N + m + r) := by rw [← pow_add]; congr 1; omega
    have hne : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [f, g]; rw [Nat.cast_mul]
    field_simp [hne p, hne (N - p), hne (p + m), hne (N - p + r), hne N, hne (N + m + r)]; rw [hpow, ← hc1, ← hc2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, sum_choose_mul_choose_shift]

/-- Strict log-concavity `I_k(β) I_{k+2}(β) < I_{k+1}(β)²` for every `k : ℕ` and `β > 0`. -/
theorem besselI_log_concave_succ (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    besselI k β * besselI (k + 2) β < besselI (k + 1) β ^ 2 := by
  have hdiff : HasSum (fun N : ℕ =>
      (β / 2) ^ (2 * (N + k + 1)) / ((N.factorial : ℝ) * ((N + 2 * k + 2).factorial : ℝ)) *
        ((Nat.choose (2 * (N + k + 1)) (N + k + 1) : ℝ) - (Nat.choose (2 * (N + k + 1)) (N + k) : ℝ)))
      (besselI (k + 1) β ^ 2 - besselI k β * besselI (k + 2) β) := by
    rw [sq]
    exact ((hasSum_besselI_mul (k + 1) (k + 1) hβ.le).sub (hasSum_besselI_mul k (k + 2) hβ.le)).congr_fun fun N => by
      rw [show 2 * N + (k + 1) + (k + 1) = 2 * (N + k + 1) by omega, show 2 * N + k + (k + 2) = 2 * (N + k + 1) by omega,
        show N + (k + 1) + (k + 1) = N + 2 * k + 2 by omega, show N + k + (k + 2) = N + 2 * k + 2 by omega,
        show N + (k + 1) = N + k + 1 by omega]; ring
  have hpos : ∀ N : ℕ, 0 < (β / 2) ^ (2 * (N + k + 1)) / ((N.factorial : ℝ) * ((N + 2 * k + 2).factorial : ℝ)) *
      ((Nat.choose (2 * (N + k + 1)) (N + k + 1) : ℝ) - (Nat.choose (2 * (N + k + 1)) (N + k) : ℝ)) := fun N => by
    have hrel := Nat.choose_succ_right_eq (2 * (N + k + 1)) (N + k)
    rw [show 2 * (N + k + 1) - (N + k) = N + k + 2 by omega] at hrel
    have hlt : Nat.choose (2 * (N + k + 1)) (N + k) < Nat.choose (2 * (N + k + 1)) (N + k + 1) := by
      nlinarith [Nat.choose_pos (show N + k ≤ 2 * (N + k + 1) by omega)]
    have hsub : (0 : ℝ) < (Nat.choose (2 * (N + k + 1)) (N + k + 1) : ℝ) - (Nat.choose (2 * (N + k + 1)) (N + k) : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    have hf1 : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hf2 : (0 : ℝ) < ((N + 2 * k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hle := hdiff.summable.le_tsum 0 fun N _ => (hpos N).le; rw [hdiff.tsum_eq] at hle; linarith [hpos 0]

/-- Exact Chu–Vandermonde strict log-concavity `I_{k-1}(β) I_{k+1}(β) < I_k(β)²` for `k ≥ 1`, `β > 0`. -/
theorem besselI_log_concave {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    besselI (k - 1) β * besselI (k + 1) β < besselI k β ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simpa using besselI_log_concave_succ m hβ

/-! ### 2. Exact Bessel Recurrence, Amos Bounds, and Uniform-in-`P` Dominating Tails -/

/-- Exact modified Bessel three-term recurrence `I_k(β) - I_{k+2}(β) = (2(k+1)/β) I_{k+1}(β)`. -/
theorem besselI_recurrence_succ (k : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    besselI k β - besselI (k + 2) β = (2 * ((k : ℝ) + 1) / β) * besselI (k + 1) β := by
  rw [← plaqCharCoeff_eq_besselI_sub, plaqCharCoeff_eq_besselI_of_ne_zero k hβ]

/-- Exact modified Bessel recurrence `I_{k-1}(β) - I_{k+1}(β) = (2k/β) I_k(β)` for `k ≥ 1`, `β ≠ 0`. -/
theorem besselI_recurrence {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : β ≠ 0) :
    besselI (k - 1) β - besselI (k + 1) β = (2 * (k : ℝ) / β) * besselI k β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simpa [Nat.cast_succ] using besselI_recurrence_succ m hβ

/-- Strict monotonicity of consecutive Bessel ratios `I_{k+1}(β) / I_k(β) < I_k(β) / I_{k-1}(β)`. -/
theorem besselI_ratio_strict_anti {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    besselI (k + 1) β / besselI k β < besselI k β / besselI (k - 1) β := by
  rw [div_lt_div_iff₀ (besselI_pos k hβ) (besselI_pos (k - 1) hβ)]
  linarith [besselI_log_concave hk hβ, show besselI k β ^ 2 = besselI k β * besselI k β by ring]

private lemma quad_root_lt {a β r : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (hr : 0 < r)
    (hquad : β * r ^ 2 + 2 * a * r - β < 0) : r < β / (a + Real.sqrt (a ^ 2 + β ^ 2)) := by
  set s := Real.sqrt (a ^ 2 + β ^ 2); have hs_sq : s ^ 2 = a ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity); have hden : 0 < a + s := by positivity
  have hfac : ((β * r + a) - s) * ((β * r + a) + s) = β * (β * r ^ 2 + 2 * a * r - β) := by nlinarith [hs_sq]
  have hminus : β * r + a - s < 0 := by
    by_contra hge; push Not at hge; nlinarith [mul_nonneg hge (show 0 ≤ (β * r + a) + s by positivity)]
  rw [lt_div_iff₀ hden]; nlinarith [mul_lt_mul_of_pos_right (show β * r < s - a by linarith) hden, hs_sq]

private lemma quad_root_gt {a β r : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (hr : 0 < r)
    (hquad : 0 < β * r ^ 2 + 2 * a * r - β) : β / (a + Real.sqrt (a ^ 2 + β ^ 2)) < r := by
  set s := Real.sqrt (a ^ 2 + β ^ 2); have hs_sq : s ^ 2 = a ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity); have hden : 0 < a + s := by positivity
  have hfac : ((β * r + a) - s) * ((β * r + a) + s) = β * (β * r ^ 2 + 2 * a * r - β) := by nlinarith [hs_sq]
  have hminus : 0 < β * r + a - s := by
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ (β * r + a) + s by positivity)]
  rw [div_lt_iff₀ hden]; nlinarith [mul_lt_mul_of_pos_right (show s - a < β * r by linarith) hden, hs_sq]

/-- Exact Amos upper bound `I_{k+1}(β) / I_k(β) < β / (k + √(k² + β²))` for every `k : ℕ`, `β > 0`. -/
theorem besselI_ratio_lt_amos (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    besselI (k + 1) β / besselI k β < β / ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + β ^ 2)) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hβ.le, div_self hβ.ne']
    rw [div_lt_one (besselI_pos 0 hβ)]; simpa [besselIZ] using besselIZ_lt_zero (n := 1) one_ne_zero β
  | succ m =>
    set k := m + 1; set r := besselI (k + 1) β / besselI k β
    have hr : 0 < r := div_pos (besselI_pos (k + 1) hβ) (besselI_pos k hβ)
    have hinv_lt : besselI (k - 1) β / besselI k β < 1 / r := by
      rw [show besselI (k - 1) β / besselI k β = (besselI k β / besselI (k - 1) β)⁻¹ by
        field_simp [(besselI_pos k hβ).ne', (besselI_pos (k - 1) hβ).ne'], one_div]
      exact inv_strictAnti₀ hr (besselI_ratio_strict_anti (by omega) hβ)
    have hrec_div : besselI (k - 1) β / besselI k β - r = 2 * (k : ℝ) / β := by
      dsimp only [r]; rw [← sub_div, besselI_recurrence (by omega) hβ.ne', mul_div_cancel_right₀ _ (besselI_pos k hβ).ne']
    refine quad_root_lt (Nat.cast_nonneg k) hβ hr ?_
    have h2 := mul_lt_mul_of_pos_left (show 2 * (k : ℝ) / β < 1 / r - r by linarith) (mul_pos hβ hr)
    rw [show β * r * (2 * (k : ℝ) / β) = 2 * (k : ℝ) * r by field_simp [hβ.ne'],
      show β * r * (1 / r - r) = β - β * r ^ 2 by field_simp [hr.ne']] at h2; linarith

/-- Exact Amos lower bound `β / (k + √(k² + β²)) < I_k(β) / I_{k-1}(β)` for all `k ≥ 1`, `β > 0`. -/
theorem besselI_ratio_gt_amos {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    β / ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + β ^ 2)) < besselI k β / besselI (k - 1) β := by
  set r := besselI k β / besselI (k - 1) β; have hr : 0 < r := div_pos (besselI_pos k hβ) (besselI_pos (k - 1) hβ)
  have hmono := besselI_ratio_strict_anti hk hβ
  have hrec_div : 1 / r - besselI (k + 1) β / besselI k β = 2 * (k : ℝ) / β := by
    rw [show 1 / r = besselI (k - 1) β / besselI k β by dsimp only [r]; field_simp [(besselI_pos k hβ).ne', (besselI_pos (k - 1) hβ).ne'],
      ← sub_div, besselI_recurrence hk hβ.ne', mul_div_cancel_right₀ _ (besselI_pos k hβ).ne']
  refine quad_root_gt (Nat.cast_nonneg k) hβ hr ?_
  have h2 := mul_lt_mul_of_pos_left (show 1 / r - r < 2 * (k : ℝ) / β by linarith) (mul_pos hβ hr)
  rw [show β * r * (1 / r - r) = β - β * r ^ 2 by field_simp [hr.ne'],
    show β * r * (2 * (k : ℝ) / β) = 2 * (k : ℝ) * r by field_simp [hβ.ne']] at h2; linarith

/-- Elementary corollary of Amos's upper bound: `I_{k+1}(β) / I_k(β) ≤ 1 / (1 + k / β)`. -/
lemma besselI_ratio_le_inv_one_add (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    besselI (k + 1) β / besselI k β ≤ 1 / (1 + (k : ℝ) / β) := by
  have hsqrt : β ≤ Real.sqrt ((k : ℝ) ^ 2 + β ^ 2) :=
    (Real.sqrt_sq hβ.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)]))
  linarith [(besselI_ratio_lt_amos k hβ).le, div_le_div_of_nonneg_left hβ.le (by positivity : (0 : ℝ) < (k : ℝ) + β)
    (show (k : ℝ) + β ≤ (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + β ^ 2) by linarith),
    show β / ((k : ℝ) + β) = 1 / (1 + (k : ℝ) / β) by field_simp [hβ.ne']; ring]

/-- Uniform-in-`P ≥ 1` factorial dominating bound `(I_{n+1}(P / c) / I_1(P / c)) ^ P ≤ (1 / c) ^ n / n!`. -/
theorem besselI_succ_div_one_pow_le (n : ℕ) {P : ℕ} (hP : 1 ≤ P) {c : ℝ} (hc : 0 < c) :
    (besselI (n + 1) ((P : ℝ) / c) / besselI 1 ((P : ℝ) / c)) ^ P ≤ (1 / c) ^ n / (n.factorial : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hβ : 0 < (P : ℝ) / c := div_pos hP_pos hc
  induction n with
  | zero => simp [div_self (besselI_pos 1 hβ).ne']
  | succ m ih =>
    rw [show besselI (m + 2) ((P : ℝ) / c) / besselI 1 ((P : ℝ) / c) =
        (besselI (m + 2) ((P : ℝ) / c) / besselI (m + 1) ((P : ℝ) / c)) *
          (besselI (m + 1) ((P : ℝ) / c) / besselI 1 ((P : ℝ) / c)) by field_simp [(besselI_pos (m + 1) hβ).ne'], mul_pow]
    have hstep1 : besselI (m + 2) ((P : ℝ) / c) / besselI (m + 1) ((P : ℝ) / c) ≤ 1 / (1 + ((m + 1 : ℕ) : ℝ) * c / (P : ℝ)) := by
      have h := besselI_ratio_le_inv_one_add (m + 1) hβ
      rwa [show ((m + 1 : ℕ) : ℝ) / ((P : ℝ) / c) = ((m + 1 : ℕ) : ℝ) * c / (P : ℝ) by field_simp [hc.ne', hP_pos.ne']] at h
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * c ≤ (1 + ((m + 1 : ℕ) : ℝ) * c / (P : ℝ)) ^ P := by
      have h := one_add_mul_le_pow (a := ((m + 1 : ℕ) : ℝ) * c / (P : ℝ))
        (by linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * c / (P : ℝ) by positivity]) P
      rwa [show (P : ℝ) * (((m + 1 : ℕ) : ℝ) * c / (P : ℝ)) = ((m + 1 : ℕ) : ℝ) * c by field_simp [hP_pos.ne']] at h
    have hstepP : (besselI (m + 2) ((P : ℝ) / c) / besselI (m + 1) ((P : ℝ) / c)) ^ P ≤ 1 / (((m + 1 : ℕ) : ℝ) * c) := by
      have hpow := pow_le_pow_left₀ (div_pos (besselI_pos (m + 2) hβ) (besselI_pos (m + 1) hβ)).le hstep1 P
      rw [one_div_pow] at hpow; exact hpow.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    refine (mul_le_mul hstepP ih (pow_nonneg (div_pos (besselI_pos (m + 1) hβ) (besselI_pos 1 hβ)).le P) (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ, pow_succ]; push_cast
    field_simp [hc.ne', (by positivity : ((m : ℝ) + 1) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

/-- Uniform-in-`P ≥ 1` factorial dominating bound for 2D `U(1)` Wilson plaquette powers. -/
theorem u1_wilson_ratio_pow_le_factorial (n : ℤ) {P : ℕ} (hP : 1 ≤ P) {A : ℝ} (hA : 0 < A) :
    (besselIZ n ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P ≤ (1 / A) ^ (n.natAbs - 1) / (((n.natAbs - 1).factorial : ℝ)) := by
  have hβ : 0 < (P : ℝ) / A := div_pos (by exact_mod_cast (by omega : 0 < P)) hA; rw [besselIZ]
  cases hn : n.natAbs with
  | zero => simp [div_self (besselI_pos 0 hβ).ne']
  | succ m =>
    rw [show besselI (m + 1) ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A) =
        (besselI 1 ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) * (besselI (m + 1) ((P : ℝ) / A) / besselI 1 ((P : ℝ) / A)) by
      field_simp [(besselI_pos 1 hβ).ne'], mul_pow, Nat.add_sub_cancel]
    have h10 : besselI 1 ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A) ≤ 1 := (div_le_one (besselI_pos 0 hβ)).mpr
      (show besselI 1 ((P : ℝ) / A) < besselI 0 ((P : ℝ) / A) by simpa [besselIZ] using besselIZ_lt_zero (n := 1) one_ne_zero ((P : ℝ) / A)).le
    simpa [one_mul] using mul_le_mul (pow_le_one₀ (div_pos (besselI_pos 1 hβ) (besselI_pos 0 hβ)).le h10)
      (besselI_succ_div_one_pow_le m hP hA) (pow_nonneg (div_pos (besselI_pos (m + 1) hβ) (besselI_pos 1 hβ)).le P) zero_le_one

/-- Uniform-in-`P ≥ 1` factorial dominating bound for 2D `SU(2)` Wilson character-ratio powers. -/
theorem su2_charRatio_pow_le_factorial (n : ℕ) {P : ℕ} (hP : 1 ≤ P) {A : ℝ} (hA : 0 < A) :
    (charRatio n (2 * (P : ℝ) / A)) ^ P ≤ (2 / A) ^ n / (n.factorial : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  rw [charRatio_eq_besselI_div n (by positivity), show 2 * (P : ℝ) / A = (P : ℝ) / (A / 2) by field_simp [hA.ne'],
    show 2 / A = 1 / (A / 2) by field_simp [hA.ne']]
  exact besselI_succ_div_one_pow_le n hP (half_pos hA)

/-- Summability of `∑_{n : ℕ} (n + 1)² * (C ^ n / n!)` for every `C : ℝ`. -/
theorem summable_sq_weight_factorial_tail (C : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (C ^ n / (n.factorial : ℝ))) := by
  have h0 : Summable (fun n : ℕ => C ^ n / (n.factorial : ℝ)) := (hasSum_real_exp C).summable
  have h1 : Summable (fun n : ℕ => (n : ℝ) * (C ^ n / (n.factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]; exact (h0.mul_left C).congr fun n => by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have h2 : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) * (C ^ n / (n.factorial : ℝ)))) := by
    rw [← summable_nat_add_iff 1]; exact ((h1.add h0).mul_left C).congr fun n => by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  exact ((h2.add (h1.mul_left 2)).add h0).congr fun n => by ring
/-- Summability over `ℤ` of the `((|n| + 1)²)`-weighted uniform `U(1)` dominating tail. -/
theorem summable_u1_wilson_dom {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => ((n.natAbs : ℝ) + 1) ^ 2 * ((1 / A) ^ (n.natAbs - 1) / (((n.natAbs - 1).factorial : ℝ)))) := by
  have hN : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * ((1 / A) ^ (m - 1) / (((m - 1).factorial : ℝ)))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) ((summable_sq_weight_factorial_tail (1 / A)).mul_left 4)
    have hsq : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [Nat.add_sub_cancel, mul_assoc] using mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ (1 / A) ^ m / (m.factorial : ℝ) by positivity)
  rw [summable_int_iff_summable_nat_and_neg]; exact ⟨by simpa using hN, by simpa using hN⟩
/-- Summability over `ℤ` of the unweighted uniform `U(1)` dominating tail. -/
theorem summable_u1_wilson_dom_unweighted {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => (1 / A) ^ (n.natAbs - 1) / (((n.natAbs - 1).factorial : ℝ))) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
    have h1 : (1 : ℝ) ≤ ((n.natAbs : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n.natAbs]
    nlinarith [show (0 : ℝ) ≤ (1 / A) ^ (n.natAbs - 1) / (((n.natAbs - 1).factorial : ℝ)) by positivity]) (summable_u1_wilson_dom hA)
/-- Summability over `ℕ` of the `((n + 1)²)`-weighted uniform `SU(2)` dominating tail. -/
theorem summable_su2_wilson_dom {A : ℝ} (_hA : 0 < A) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ((2 / A) ^ n / (n.factorial : ℝ))) :=
  summable_sq_weight_factorial_tail (2 / A)

/-! ### 3. Exact `β → ∞` Asymptotic Expansions of Modified Bessel Ratios -/

private lemma integral_exp_cos_sin_sq {β : ℝ} (hβ : β ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 = (1 / β) * (Real.pi * besselI 1 β) := by
  have h0 := integral_exp_cos_sin_mul_sin 0 hβ
  simp only [Nat.cast_zero, zero_add, one_mul, besselInt_eq_pi_mul_besselI] at h0
  rw [← h0]; exact intervalIntegral.integral_congr fun _ _ => by ring

private lemma integral_exp_cos_sin_pow_four_le {β : ℝ} (hβ : 0 < β) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 ≤ (3 / β ^ 2) * (Real.pi * besselI 0 β) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := Real.pi)
    (u := fun θ => -(Real.exp (β * Real.cos θ) / β)) (u' := fun θ => Real.exp (β * Real.cos θ) * Real.sin θ)
    (v := fun θ => Real.sin θ ^ 3) (v' := fun θ => 3 * Real.sin θ ^ 2 * Real.cos θ)
    (fun θ _ => ((((Real.hasDerivAt_cos θ).const_mul β).exp).div_const β).neg.congr_deriv (by field_simp [hβ.ne']))
    (fun θ _ => ((Real.hasDerivAt_sin θ).pow 3).congr_deriv (by ring)) (ii_cont (by fun_prop)) (ii_cont (by fun_prop))
  simp only [Real.sin_pi, Real.sin_zero, zero_pow three_ne_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hrew : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 =
      (3 / β) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 * Real.cos θ := by
    have hL : ∫ θ in (0 : ℝ)..Real.pi, -(Real.exp (β * Real.cos θ) / β) * (3 * Real.sin θ ^ 2 * Real.cos θ) =
        -((3 / β) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 * Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ => by ring
    have hR : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ * Real.sin θ ^ 3 =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 := intervalIntegral.integral_congr fun _ _ => by ring
    rw [hL, hR] at hibp; linarith
  have hcos_le : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 * Real.cos θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 :=
    intervalIntegral.integral_mono_on Real.pi_pos.le (ii_cont (by fun_prop)) (ii_cont (by fun_prop))
      fun θ _ => mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
  have hI1_le : besselI 1 β ≤ besselI 0 β := (show besselI 1 β < besselI 0 β by simpa [besselIZ] using besselIZ_lt_zero (n := 1) one_ne_zero β).le
  rw [hrew]
  calc (3 / β) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 * Real.cos θ
      ≤ (3 / β) * ((1 / β) * (Real.pi * besselI 1 β)) := by rw [← integral_exp_cos_sin_sq hβ.ne']; exact mul_le_mul_of_nonneg_left hcos_le (by positivity)
    _ ≤ (3 / β) * ((1 / β) * (Real.pi * besselI 0 β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI1_le Real.pi_pos.le) (by positivity)) (by positivity)
    _ = (3 / β ^ 2) * (Real.pi * besselI 0 β) := by ring

private lemma integral_exp_cos_one_sub_cos_sq_le {β : ℝ} (hβ : 0 < β) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤
      (51 / β ^ 2) * (Real.pi * besselI 0 β) := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)
    (c := Real.pi) (f := fun θ => Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2)
    (ii_cont (by fun_prop)) (ii_cont (by fun_prop))).symm
  have hpart1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 := by
    have hle1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 :=
      intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le (ii_cont (by fun_prop)) (ii_cont (by fun_prop))
        fun θ hθ => by
          have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          have h1sub : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
          have hsq : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
          exact mul_le_mul_of_nonneg_left (by nlinarith : (1 - Real.cos θ) ^ 2 ≤ Real.sin θ ^ 4) (Real.exp_pos _).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)
      (c := Real.pi) (f := fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 4)
      (ii_cont (by fun_prop)) (ii_cont (by fun_prop))
    have htail : 0 ≤ ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 4 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => by positivity
    linarith
  have hpart2 : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤ 2 * Real.pi := by
    have hle : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 ≤ ∫ _θ in (Real.pi / 2)..Real.pi, (4 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (ii_cont (by fun_prop)) intervalIntegrable_const fun θ hθ => by
        have hcos_np : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hexp_le : Real.exp (β * Real.cos θ) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hcos_np)
        nlinarith [Real.exp_pos (β * Real.cos θ), Real.neg_one_le_cos θ, hcos_np]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hI0_lower : Real.pi * β ^ 2 / 24 ≤ Real.pi * besselI 0 β := by
    rw [← besselInt_eq_pi_mul_besselI, besselInt]; simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 3)
      (c := Real.pi) (f := fun θ => Real.exp (β * Real.cos θ)) (ii_cont (by fun_prop)) (ii_cont (by fun_prop))
    have htail : 0 ≤ ∫ θ in (Real.pi / 3)..Real.pi, Real.exp (β * Real.cos θ) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le
    have hhead : (Real.pi / 3) * Real.exp (β / 2) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 3), Real.exp (β * Real.cos θ) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := Real.pi / 3) (by positivity) intervalIntegrable_const
          (ii_cont (by fun_prop)) (f := fun _ => Real.exp (β / 2)) (g := fun θ => Real.exp (β * Real.cos θ)) fun θ hθ =>
            Real.exp_le_exp.mpr <| by
              have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
                rw [← Real.cos_pi_div_three]; exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
                  ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
              nlinarith
    have hexp_quad : β ^ 2 / 8 ≤ Real.exp (β / 2) := by
      have h := Real.sum_le_exp_of_nonneg (x := β / 2) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at h; nlinarith
    nlinarith [Real.pi_pos]
  have h2pi_le : 2 * Real.pi ≤ (48 / β ^ 2) * (Real.pi * besselI 0 β) := by
    have hmul := mul_le_mul_of_nonneg_left hI0_lower (by positivity : (0 : ℝ) ≤ 48 / β ^ 2)
    rwa [show (48 / β ^ 2) * (Real.pi * β ^ 2 / 24) = 2 * Real.pi by field_simp [hβ.ne']; ring] at hmul
  linarith [hsplit, hpart1.trans (integral_exp_cos_sin_pow_four_le hβ),
    show (3 / β ^ 2) * (Real.pi * besselI 0 β) + (48 / β ^ 2) * (Real.pi * besselI 0 β) =
      (51 / β ^ 2) * (Real.pi * besselI 0 β) by ring]

/-- Exact `O(1 / β²)` asymptotic bound `|I_1(β) / I_0(β) - (1 - 1 / (2 β))| ≤ 26 / β²` for all `β > 0`. -/
theorem besselI_one_div_zero_asymp {β : ℝ} (hβ : 0 < β) :
    |besselI 1 β / besselI 0 β - (1 - 1 / (2 * β))| ≤ 26 / β ^ 2 := by
  have hI0 : 0 < besselI 0 β := besselI_pos 0 hβ; have hpiI0 : 0 < Real.pi * besselI 0 β := mul_pos Real.pi_pos hI0
  have hdiff_int : Real.pi * (besselI 0 β - besselI 1 β) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) := by
    rw [mul_sub, ← besselInt_eq_pi_mul_besselI, ← besselInt_eq_pi_mul_besselI, besselInt, besselInt,
      ← intervalIntegral.integral_sub (ii_cont (by fun_prop)) (ii_cont (by fun_prop))]
    exact intervalIntegral.integral_congr fun θ _ => by simp [mul_sub]
  have htrig : ∀ θ : ℝ, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) =
      (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) +
        (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2) := fun θ =>
    (congr_arg (Real.exp (β * Real.cos θ) * ·)
      (show 1 - Real.cos θ = (1 / 2 : ℝ) * Real.sin θ ^ 2 + (1 / 2 : ℝ) * (1 - Real.cos θ) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ])).trans (by ring)
  have hdecomp : Real.pi * (besselI 0 β - besselI 1 β) = (1 / 2 : ℝ) * ((1 / β) * (Real.pi * besselI 1 β)) +
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2 := by
    rw [hdiff_int, intervalIntegral.integral_congr fun θ _ => htrig θ,
      intervalIntegral.integral_add (ii_cont (by fun_prop)) (ii_cont (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_exp_cos_sin_sq hβ.ne']
  set r := besselI 1 β / besselI 0 β
  set E := (1 / (2 * (Real.pi * besselI 0 β))) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity)
  have hE_le : E ≤ 51 / (2 * β ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (integral_exp_cos_one_sub_cos_sq_le hβ) (by positivity : (0 : ℝ) ≤ 1 / (2 * (Real.pi * besselI 0 β)))
    rwa [show 1 / (2 * (Real.pi * besselI 0 β)) * ((51 / β ^ 2) * (Real.pi * besselI 0 β)) = 51 / (2 * β ^ 2) by field_simp [hpiI0.ne', hβ.ne']] at h
  have hrel : 1 - r = r / (2 * β) + E := by
    have hdiv := congrArg (fun x => x / (Real.pi * besselI 0 β)) hdecomp
    rwa [show Real.pi * (besselI 0 β - besselI 1 β) / (Real.pi * besselI 0 β) = 1 - r by dsimp only [r]; field_simp [Real.pi_ne_zero, hI0.ne'],
      show ((1 / 2 : ℝ) * ((1 / β) * (Real.pi * besselI 1 β)) +
          (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (1 - Real.cos θ) ^ 2) /
          (Real.pi * besselI 0 β) = r / (2 * β) + E by dsimp only [r, E]; field_simp [Real.pi_ne_zero, hI0.ne', hβ.ne']] at hdiv
  have halg : (r - (1 - 1 / (2 * β))) * (1 + 1 / (2 * β)) = 1 / (4 * β ^ 2) - E := by
    linarith [show r * (1 + 1 / (2 * β)) = r + r / (2 * β) by ring,
      show (1 - 1 / (2 * β)) * (1 + 1 / (2 * β)) = 1 - 1 / (4 * β ^ 2) by field_simp [hβ.ne']; ring]
  have hden_ge : (1 : ℝ) ≤ 1 + 1 / (2 * β) := by linarith [div_pos one_pos (mul_pos two_pos hβ)]
  have hnum_abs : |1 / (4 * β ^ 2) - E| ≤ 26 / β ^ 2 := by
    have hinv : (0 : ℝ) < 1 / β ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith [show 51 / (2 * β ^ 2) = (51 / 2) * (1 / β ^ 2) by ring,
      show 1 / (4 * β ^ 2) = (1 / 4) * (1 / β ^ 2) by ring, show 26 / β ^ 2 = 26 * (1 / β ^ 2) by ring]
  rw [eq_div_of_mul_eq (by linarith : (1 + 1 / (2 * β)) ≠ 0) halg, abs_div, abs_of_pos (show 0 < 1 + 1 / (2 * β) by linarith)]
  exact (div_le_self (abs_nonneg _) hden_ge).trans hnum_abs

/-- Exact `β → ∞` asymptotic expansion for `I_n(β) / I_0(β)`: for every `n : ℕ`, there exists
`C > 0` such that `|I_n(β) / I_0(β) - (1 - n² / (2 β))| ≤ C / β²` for all `β ≥ 1`. -/
theorem besselI_ratio_asymp (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β →
      |besselI n β / besselI 0 β - (1 - (n : ℝ) ^ 2 / (2 * β))| ≤ C / β ^ 2 := by
  have hpair : ∀ m : ℕ,
      (∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β → |besselI m β / besselI 0 β - (1 - (m : ℝ) ^ 2 / (2 * β))| ≤ C / β ^ 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β →
        |besselI (m + 1) β / besselI 0 β - (1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β))| ≤ C / β ^ 2) := by
    intro m; induction m with
    | zero =>
      refine ⟨⟨1, one_pos, fun {β} hβ => by simp [div_self (besselI_pos 0 (by linarith)).ne']; positivity⟩,
        ⟨26, by norm_num, fun {β} hβ => by simpa using besselI_one_div_zero_asymp (by linarith : 0 < β)⟩⟩
    | succ m ih =>
      rcases ih with ⟨⟨C0, hC0_pos, hC0⟩, ⟨C1, hC1_pos, hC1⟩⟩
      refine ⟨⟨C1, hC1_pos, hC1⟩,
        ⟨C0 + 2 * ((m : ℝ) + 1) * (C1 + ((m : ℝ) + 1) ^ 2 / 2), by positivity, fun {β} hβ => ?_⟩⟩
      have hβ_pos : 0 < β := by linarith
      have hrec := besselI_recurrence_succ m hβ_pos.ne'
      have hr2 : besselI (m + 2) β / besselI 0 β =
          besselI m β / besselI 0 β - (2 * ((m : ℝ) + 1) / β) * (besselI (m + 1) β / besselI 0 β) := by
        rw [show besselI (m + 2) β = besselI m β - (2 * ((m : ℝ) + 1) / β) * besselI (m + 1) β by linarith,
          sub_div, mul_div_assoc]
      have halg : besselI (m + 2) β / besselI 0 β - (1 - ((m + 2 : ℕ) : ℝ) ^ 2 / (2 * β)) =
          (besselI m β / besselI 0 β - (1 - (m : ℝ) ^ 2 / (2 * β))) -
            (2 * ((m : ℝ) + 1) / β) * (besselI (m + 1) β / besselI 0 β - 1) := by
        rw [hr2]; push_cast; field_simp [hβ_pos.ne']; ring
      have hr1_sub : |besselI (m + 1) β / besselI 0 β - 1| ≤ (C1 + ((m : ℝ) + 1) ^ 2 / 2) / β := by
        rw [show besselI (m + 1) β / besselI 0 β - 1 = (besselI (m + 1) β / besselI 0 β -
            (1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β))) - ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β) by ring]
        have htri := abs_sub (besselI (m + 1) β / besselI 0 β - (1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β)))
          (((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β))
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β))] at htri
        linarith [hC1 hβ, div_le_div_of_nonneg_left hC1_pos.le hβ_pos (show β ≤ β ^ 2 by nlinarith),
          show C1 / β + ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * β) = (C1 + ((m : ℝ) + 1) ^ 2 / 2) / β by
            push_cast; field_simp [hβ_pos.ne']]
      rw [halg]
      have htri := abs_sub (besselI m β / besselI 0 β - (1 - (m : ℝ) ^ 2 / (2 * β)))
        ((2 * ((m : ℝ) + 1) / β) * (besselI (m + 1) β / besselI 0 β - 1))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) / β)] at htri
      have hprod := mul_le_mul_of_nonneg_left hr1_sub (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) / β)
      rw [show 2 * ((m : ℝ) + 1) / β * ((C1 + ((m : ℝ) + 1) ^ 2 / 2) / β) =
        2 * ((m : ℝ) + 1) * (C1 + ((m : ℝ) + 1) ^ 2 / 2) / β ^ 2 by field_simp [hβ_pos.ne']] at hprod
      linarith [hC0 hβ, show C0 / β ^ 2 + 2 * ((m : ℝ) + 1) * (C1 + ((m : ℝ) + 1) ^ 2 / 2) / β ^ 2 =
          (C0 + 2 * ((m : ℝ) + 1) * (C1 + ((m : ℝ) + 1) ^ 2 / 2)) / β ^ 2 by ring]
  exact (hpair n).1

/-- Exact `β → ∞` asymptotic expansion for `I_{n+1}(β) / I_1(β)`:
`|I_{n+1}(β) / I_1(β) - (1 - n (n + 2) / (2 β))| ≤ C / β²` for all `β ≥ 1`. -/
theorem besselI_su2_ratio_asymp (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β →
      |besselI (n + 1) β / besselI 1 β - (1 - (n : ℝ) * ((n : ℝ) + 2) / (2 * β))| ≤ C / β ^ 2 := by
  obtain ⟨C1, hC1_pos, hC1⟩ := besselI_ratio_asymp (n + 1)
  let c : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  refine ⟨3 * (C1 + (1 + c / 2) * 26 + c / 4), by positivity, fun {β} hβ => ?_⟩
  have hβ_pos : 0 < β := by linarith
  set r1 := besselI 1 β / besselI 0 β; set rn := besselI (n + 1) β / besselI 0 β
  have hr1_lower : (1 / 3 : ℝ) < r1 := by
    have hamos := besselI_ratio_gt_amos (k := 1) le_rfl hβ_pos; simp only [Nat.cast_one, one_pow, Nat.sub_self] at hamos
    have hsqrt : Real.sqrt (1 + β ^ 2) ≤ 1 + β := (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    have hdiv := div_le_div_of_nonneg_left hβ_pos.le (by positivity) (show 1 + Real.sqrt (1 + β ^ 2) ≤ 3 * β by linarith)
    rw [show β / (3 * β) = 1 / 3 by field_simp [hβ_pos.ne']] at hdiv; linarith
  have hr1_pos : 0 < r1 := by linarith
  have hquot : besselI (n + 1) β / besselI 1 β - (1 - c / (2 * β)) = (rn - (1 - c / (2 * β)) * r1) / r1 := by
    dsimp only [r1, rn]; field_simp [(besselI_pos 0 hβ_pos).ne', (besselI_pos 1 hβ_pos).ne']
  set e1 := r1 - (1 - 1 / (2 * β)); set en := rn - (1 - ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * β))
  have hnum_eq : rn - (1 - c / (2 * β)) * r1 = en - (1 - c / (2 * β)) * e1 - c / (4 * β ^ 2) := by
    dsimp only [e1, en, c]; push_cast; field_simp [hβ_pos.ne']; ring
  have hcoef : |1 - c / (2 * β)| ≤ 1 + c / 2 := by
    rw [abs_le]; constructor <;> linarith [show 0 ≤ c / (2 * β) by positivity,
      div_le_div_of_nonneg_left (show 0 ≤ c by positivity) two_pos (show (2 : ℝ) ≤ 2 * β by linarith)]
  have hnum_abs : |rn - (1 - c / (2 * β)) * r1| ≤ (C1 + (1 + c / 2) * 26 + c / 4) / β ^ 2 := by
    rw [hnum_eq]
    have h1 := abs_sub (en - (1 - c / (2 * β)) * e1) (c / (4 * β ^ 2))
    have h2 := abs_sub en ((1 - c / (2 * β)) * e1); rw [abs_mul] at h2
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / (4 * β ^ 2))] at h1
    linarith [hC1 hβ, mul_le_mul hcoef (besselI_one_div_zero_asymp hβ_pos) (abs_nonneg _) (by positivity),
      show C1 / β ^ 2 + (1 + c / 2) * (26 / β ^ 2) + c / (4 * β ^ 2) = (C1 + (1 + c / 2) * 26 + c / 4) / β ^ 2 by ring]
  rw [hquot, abs_div, abs_of_pos hr1_pos]
  exact ((div_le_div_of_nonneg_right hnum_abs hr1_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hr1_lower.le)).trans_eq (by ring)

/-- Exact `β → ∞` asymptotic expansion for `charRatio n β`:
`|charRatio n β - (1 - n (n + 2) / (2 β))| ≤ C / β²` for all `β ≥ 1`. -/
theorem charRatio_asymp (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β →
      |charRatio n β - (1 - (n : ℝ) * ((n : ℝ) + 2) / (2 * β))| ≤ C / β ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := besselI_su2_ratio_asymp n
  exact ⟨C, hC_pos, fun {β} hβ => by rw [charRatio_eq_besselI_div n (by linarith)]; exact hC hβ⟩

/-! ### 4. Exact Pointwise 2D Wilson-to-Continuum Limits for `U(1)` and `SU(2)` -/

private lemma tendsto_pow_exp_of_asymp {f : ℕ → ℝ} {c M : ℝ}
    (hasymp : ∀ᶠ P : ℕ in atTop, |f P - (1 - c / (P : ℝ))| ≤ M / (P : ℝ) ^ 2) :
    Tendsto (fun P : ℕ => (f P) ^ P) atTop (nhds (Real.exp (-c))) := by
  have hinv : Tendsto (fun P : ℕ => (1 : ℝ) / (P : ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hP_err : Tendsto (fun P : ℕ => (P : ℝ) * (f P - (1 - c / (P : ℝ)))) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hinv.const_mul M)
    filter_upwards [hasymp, eventually_ge_atTop 1] with P hP hP1
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hP_pos]
    exact (mul_le_mul_of_nonneg_left hP hP_pos.le).trans_eq (by field_simp [hP_pos.ne'])
  have hP_sub : Tendsto (fun P : ℕ => (P : ℝ) * (f P - 1)) atTop (nhds (-c)) :=
    (by simpa using hP_err.const_add (-c) : Tendsto (fun P : ℕ => -c + (P : ℝ) * (f P - (1 - c / (P : ℝ)))) atTop (nhds (-c))).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with P hP1
      have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
      field_simp [hP_ne]; ring
  have hf_lim : Tendsto f atTop (nhds 1) :=
    (by simpa using (hinv.mul hP_sub).const_add 1 : Tendsto (fun P : ℕ => 1 + (1 / (P : ℝ)) * ((P : ℝ) * (f P - 1))) atTop (nhds 1)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with P hP1
      have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
      field_simp [hP_ne]; ring
  have hf_pos : ∀ᶠ P : ℕ in atTop, 0 < f P := hf_lim.eventually (Ioi_mem_nhds one_pos)
  have hlog_lim : Tendsto (fun P : ℕ => (P : ℝ) * Real.log (f P)) atTop (nhds (-c)) := by
    have hlower : Tendsto (fun P : ℕ => (P : ℝ) * (f P - 1) / f P) atTop (nhds (-c)) := by
      have hd := hP_sub.div hf_lim one_ne_zero; rwa [div_one] at hd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hP_sub
      (hf_pos.mono fun P hP => by
        rw [show (P : ℝ) * (f P - 1) / f P = (P : ℝ) * (1 - (f P)⁻¹) by field_simp [hP.ne']]
        exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hP) (Nat.cast_nonneg P))
      (hf_pos.mono fun P hP => mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hP) (Nat.cast_nonneg P))
  exact ((Real.continuous_exp.tendsto (-c)).comp hlog_lim).congr'
    (hf_pos.mono fun P hP => by dsimp only [Function.comp_apply]; rw [Real.exp_nat_mul, Real.exp_log hP])

/-- Exact 2D `U(1)` pointwise Wilson-to-continuum limit:
`(I_n(P / A) / I_0(P / A)) ^ P → exp(-A n² / 2)` as `P → ∞`, for every `n : ℤ` and `A > 0`. -/
theorem tendsto_u1_wilson_ratio_continuum (n : ℤ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => (besselIZ n ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P)
      atTop (nhds (Real.exp (-A * (n : ℝ) ^ 2 / 2))) := by
  obtain ⟨C, _, hC⟩ := besselI_ratio_asymp n.natAbs
  have hcast : ((n.natAbs : ℝ) ^ 2) = (n : ℝ) ^ 2 := by rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [show -A * (n : ℝ) ^ 2 / 2 = -(A * (n : ℝ) ^ 2 / 2) by ring]
  refine tendsto_pow_exp_of_asymp (c := A * (n : ℝ) ^ 2 / 2) (M := C * A ^ 2) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil A + 1)] with P hP
  have hA_le_P : A ≤ (P : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast (by omega : Nat.ceil A ≤ P))
  have hP_ne : (P : ℝ) ≠ 0 := by linarith
  have hb := hC ((one_le_div hA).mpr hA_le_P); rw [besselIZ]; rw [hcast] at hb
  rwa [show (n : ℝ) ^ 2 / (2 * ((P : ℝ) / A)) = (A * (n : ℝ) ^ 2 / 2) / (P : ℝ) by field_simp [hA.ne', hP_ne],
    show C / ((P : ℝ) / A) ^ 2 = C * A ^ 2 / (P : ℝ) ^ 2 by field_simp [hA.ne', hP_ne]] at hb

/-- Exact 2D `SU(2)` pointwise Wilson-to-continuum limit:
`(a_n(2 P / A)) ^ P → exp(-A n (n + 2) / 4)` as `P → ∞`, for every `n : ℕ` and `A > 0`. -/
theorem tendsto_su2_wilson_ratio_continuum (n : ℕ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => (charRatio n (2 * (P : ℝ) / A)) ^ P)
      atTop (nhds (Real.exp (-A * ((n : ℝ) * ((n : ℝ) + 2) / 4)))) := by
  obtain ⟨C, _, hC⟩ := charRatio_asymp n
  rw [show -A * ((n : ℝ) * ((n : ℝ) + 2) / 4) = -(A * ((n : ℝ) * ((n : ℝ) + 2) / 4)) by ring]
  refine tendsto_pow_exp_of_asymp (c := A * ((n : ℝ) * ((n : ℝ) + 2) / 4)) (M := C * A ^ 2 / 4) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil A + 1)] with P hP
  have hA_le_P : A ≤ (P : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast (by omega : Nat.ceil A ≤ P))
  have hP_ne : (P : ℝ) ≠ 0 := by linarith
  have hb := hC ((one_le_div hA).mpr (by linarith : A ≤ 2 * (P : ℝ)))
  rwa [show (n : ℝ) * ((n : ℝ) + 2) / (2 * (2 * (P : ℝ) / A)) =
      (A * ((n : ℝ) * ((n : ℝ) + 2) / 4)) / (P : ℝ) by field_simp [hA.ne', hP_ne]; ring,
    show C / (2 * (P : ℝ) / A) ^ 2 = C * A ^ 2 / 4 / (P : ℝ) ^ 2 by field_simp [hA.ne', hP_ne]; ring] at hb

/-! ### 5. Concrete Non-Vacuity Benchmarks at `n = 0, 1, 2` -/

/-- Concrete benchmark verifying strict log-concavity, Amos bounds, and explicit continuum
exponents at `n = 0, 1, 2` for both `U(1)` and `SU(2)`. -/
theorem continuum_asymptotics_benchmarks {A : ℝ} (hA : 0 < A) :
    (besselI 0 1 * besselI 2 1 < besselI 1 1 ^ 2) ∧
    (1 / (1 + Real.sqrt 2) < besselI 1 1 / besselI 0 1 ∧ besselI 2 1 / besselI 1 1 < 1 / (1 + Real.sqrt 2)) ∧
    Tendsto (fun P : ℕ => (besselIZ 0 ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P) atTop (nhds 1) ∧
    Tendsto (fun P : ℕ => (besselIZ 1 ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P) atTop (nhds (Real.exp (-A / 2))) ∧
    Tendsto (fun P : ℕ => (besselIZ 2 ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P) atTop (nhds (Real.exp (-2 * A))) ∧
    Tendsto (fun P : ℕ => (charRatio 0 (2 * (P : ℝ) / A)) ^ P) atTop (nhds 1) ∧
    Tendsto (fun P : ℕ => (charRatio 1 (2 * (P : ℝ) / A)) ^ P) atTop (nhds (Real.exp (-3 * A / 4))) ∧
    Tendsto (fun P : ℕ => (charRatio 2 (2 * (P : ℝ) / A)) ^ P) atTop (nhds (Real.exp (-2 * A))) := by
  refine ⟨besselI_log_concave le_rfl one_pos, ⟨?_, ?_⟩, by simpa using tendsto_u1_wilson_ratio_continuum 0 hA, ?_, ?_,
    by simpa using tendsto_su2_wilson_ratio_continuum 0 hA, ?_, ?_⟩
  · have h := besselI_ratio_gt_amos (k := 1) le_rfl one_pos; norm_num at h ⊢; exact h
  · have h := besselI_ratio_lt_amos 1 one_pos; norm_num at h ⊢; exact h
  · have h := tendsto_u1_wilson_ratio_continuum 1 hA; push_cast at h; rwa [show -A * (1 : ℝ) ^ 2 / 2 = -A / 2 by ring] at h
  · have h := tendsto_u1_wilson_ratio_continuum 2 hA; push_cast at h; rwa [show -A * (2 : ℝ) ^ 2 / 2 = -2 * A by ring] at h
  · have h := tendsto_su2_wilson_ratio_continuum 1 hA; push_cast at h; rwa [show -A * (1 * (1 + 2) / 4) = -3 * A / 4 by ring] at h
  · have h := tendsto_su2_wilson_ratio_continuum 2 hA; push_cast at h; rwa [show -A * (2 * (2 + 2) / 4) = -2 * A by ring] at h

end

end EverythingIsALie.Bridge.YangMills2DBesselContinuumAsymptotics
