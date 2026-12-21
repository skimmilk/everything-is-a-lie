/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.CubicAnomalyClassification

/-!
# Nilpotent Exponentials & Chevalley `sl₂`-Triple Weyl Action

Truncated nilpotent exponentials (`nilpExp`, Hadamard identity `nilpExp_conj_eq_sum_adIter`,
invertibility `nilpExp_mul_neg`, cubic Hadamard `nilpExp_conj_of_ad3`), the Chevalley
`sl₂`-triple Weyl element `sl2WeylElem := exp(E) exp(-F) exp(E)` (`sl2_weyl_element_mul_inv`,
`sl2_weyl_element_conj_H`, `sl2_weyl_element_conj_comm`), and simple-type Cartan helpers
(`cartanDim`, `CartanTraceCond`, `simpleReflectionSet`).
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
/-! ### 1. Truncated Nilpotent Exponential & Hadamard Identity in Any `ℚ`-Algebra -/

/-- Iterated commutator `ad_X^n(Y)` in a ring `A`. -/
def adIter {A : Type*} [Ring A] (X : A) : ℕ → A → A
  | 0, Y => Y | n + 1, Y => X * adIter X n Y - adIter X n Y * X

/-- Truncated exponential `∑_{k < N} (k!)⁻¹ • X^k` in any `ℚ`-algebra `A`. -/
def nilpExp {A : Type*} [Ring A] [Algebra ℚ A] (N : ℕ) (X : A) : A :=
  ∑ k ∈ Finset.range N, ((Nat.factorial k : ℚ)⁻¹) • X ^ k

private lemma pow_eq_zero_of_le {A : Type*} [Ring A] {N : ℕ} {X : A} (hX : X ^ N = 0) {k : ℕ} (hk : N ≤ k) : X ^ k = 0 := by
  rw [show k = N + (k - N) by omega, pow_add, hX, zero_mul]

private lemma adIter_zero_of_eq_zero {A : Type*} [Ring A] {X Y : A} {n : ℕ} (hn : adIter X n Y = 0) :
    ∀ m, n ≤ m → adIter X m Y = 0 := by
  intro m hm; induction m with
  | zero => exact (show n = 0 by omega) ▸ hn
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact hn
    · simp [adIter, ih (by omega)]

private lemma adIter_eq_sum {A : Type*} [Ring A] [Algebra ℚ A] (X Y : A) (m : ℕ) :
    adIter X m Y = ∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (m - k) * (Nat.choose m k : ℚ)) • (X ^ k * Y * X ^ (m - k)) := by
  let c (n k : ℕ) : ℚ := (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)
  let T (k r : ℕ) : A := X ^ k * Y * X ^ r
  change adIter X m Y = ∑ k ∈ Finset.range (m + 1), c m k • T k (m - k)
  induction m with
  | zero => simp [adIter, c, T]
  | succ m ih =>
    have hL : X * adIter X m Y = (∑ k ∈ Finset.range m, c m k • T (k + 1) (m - k)) + (1 : ℚ) • T (m + 1) 0 := by
      rw [ih, Finset.mul_sum, Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun k _ => by simp only [T, Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ']
      · simp [c, T, ← mul_assoc, ← pow_succ']
    have hR : adIter X m Y * X = (∑ k ∈ Finset.range m, c m (k + 1) • T (k + 1) (m - k)) + ((-1 : ℚ) ^ m) • T 0 (m + 1) := by
      rw [ih, Finset.sum_mul, Finset.sum_range_succ']; congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        simp only [T, Algebra.smul_mul_assoc, mul_assoc (X ^ (k + 1) * Y), ← pow_succ, show m - (k + 1) + 1 = m - k by omega]
      · rw [Algebra.smul_mul_assoc]; simp only [c, T, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, mul_assoc, ← pow_succ]
    have hRHS : ∑ k ∈ Finset.range (m + 2), c (m + 1) k • T k (m + 1 - k) =
        ((∑ k ∈ Finset.range m, c (m + 1) (k + 1) • T (k + 1) (m - k)) + ((-1 : ℚ) ^ (m + 1)) • T 0 (m + 1)) + (1 : ℚ) • T (m + 1) 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [c, Nat.succ_sub_succ_eq_sub]
    have hmid : (∑ k ∈ Finset.range m, c m k • T (k + 1) (m - k)) - (∑ k ∈ Finset.range m, c m (k + 1) • T (k + 1) (m - k)) =
        ∑ k ∈ Finset.range m, c (m + 1) (k + 1) • T (k + 1) (m - k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      rw [← sub_smul]; congr 1
      have hpow : (-1 : ℚ) ^ (m - k) = -((-1 : ℚ) ^ (m - (k + 1))) := by rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]; ring
      simp only [c, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, hpow]; ring
    calc adIter X (m + 1) Y = X * adIter X m Y - adIter X m Y * X := rfl
      _ = ((∑ k ∈ Finset.range m, c m k • T (k + 1) (m - k)) - (∑ k ∈ Finset.range m, c m (k + 1) • T (k + 1) (m - k))) +
          ((-1 : ℚ) ^ (m + 1)) • T 0 (m + 1) + (1 : ℚ) • T (m + 1) 0 := by rw [hL, hR, pow_succ, mul_neg_one, neg_smul]; abel
      _ = _ := by rw [hmid, hRHS]

private lemma sum_range_pair_eq_sum_diag {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → ℕ → A)
    (hL : ∀ i j, N ≤ i → f i j = 0) (hR : ∀ i j, N ≤ j → f i j = 0) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j =
      ∑ m ∈ Finset.range (2 * N), ∑ k ∈ Finset.range (m + 1), f k (m - k) := by
  rw [← Finset.sum_product',
    ← Finset.sum_sigma (Finset.range (2 * N)) (fun m => Finset.range (m + 1)) (fun s => f s.2 (s.1 - s.2))]
  have hfilt : ∑ s ∈ (Finset.range (2 * N)).sigma (fun m => Finset.range (m + 1)), f s.2 (s.1 - s.2) =
      ∑ s ∈ ((Finset.range (2 * N)).sigma (fun m => Finset.range (m + 1))).filter
        (fun s => s.2 < N ∧ s.1 - s.2 < N), f s.2 (s.1 - s.2) := by
    symm; exact Finset.sum_filter_of_ne fun s _ hne =>
      ⟨by by_contra h; exact hne (hL _ _ (Nat.le_of_not_lt h)),
       by by_contra h; exact hne (hR _ _ (Nat.le_of_not_lt h))⟩
  rw [hfilt]; refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ (fun _ _ => by simp)
  · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_range] at h1 h2
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro p₁ _ p₂ _ hEq
    have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd hEq
    have hs : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by simpa using congrArg Sigma.fst hEq
    exact Prod.ext h1 (by omega)
  · rintro ⟨m, k⟩ hs; simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
    exact ⟨(k, m - k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs.2.1, Finset.mem_range.mpr hs.2.2⟩,
      Sigma.ext (by dsimp; omega) (by simp)⟩

/-- **Exact Nilpotent Hadamard Identity:** if `X ^ N = 0`, then
`nilpExp N X * Y * nilpExp N (-X) = ∑_{m < 2N} (m!)⁻¹ • ad_X^m(Y)`. -/
theorem nilpExp_conj_eq_sum_adIter {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {X : A}
    (hX : X ^ N = 0) (Y : A) :
    nilpExp N X * Y * nilpExp N (-X) =
      ∑ m ∈ Finset.range (2 * N), ((Nat.factorial m : ℚ)⁻¹) • adIter X m Y := by
  have hnegPow : ∀ j : ℕ, (-X) ^ j = ((-1 : ℚ) ^ j) • X ^ j := fun j => by
    rw [show -X = (-1 : ℚ) • X by simp, smul_pow]
  have hexp : nilpExp N X * Y * nilpExp N (-X) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (((Nat.factorial i : ℚ)⁻¹ * ((Nat.factorial j : ℚ)⁻¹ * (-1 : ℚ) ^ j)) • (X ^ i * Y * X ^ j)) := by
    unfold nilpExp; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnegPow j, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, smul_smul, smul_smul]; congr 1; ring
  rw [hexp, sum_range_pair_eq_sum_diag N _
    (fun _ _ hi => by rw [pow_eq_zero_of_le hX hi, zero_mul, zero_mul, smul_zero])
    (fun _ _ hj => by rw [pow_eq_zero_of_le hX hj, mul_zero, smul_zero])]
  refine Finset.sum_congr rfl fun m _ => ?_; rw [adIter_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [smul_smul]; congr 1
  have hfac : (Nat.choose m k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (m - k) : ℚ) =
      (Nat.factorial m : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have h1 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : (Nat.factorial (m - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hc : (Nat.choose m k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  rw [← hfac]; field_simp [h1, h2, hc]

/-- If `K` commutes with nilpotent `X`, then conjugation by `nilpExp N X` fixes `K`. -/
theorem nilpExp_conj_of_comm {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {X K : A}
    (hX : X ^ N = 0) (hcomm : X * K = K * X) : nilpExp N X * K * nilpExp N (-X) = K := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h10 : (1 : A) = 0 := by simpa using hX
    simp [nilpExp, show K = 0 by rw [← mul_one K, h10, mul_zero]]
  · rw [nilpExp_conj_eq_sum_adIter hX K, Finset.sum_eq_single 0]
    · simp [adIter]
    · intro m _ hm0
      rw [adIter_zero_of_eq_zero (n := 1) (by simp [adIter, hcomm]) m (Nat.one_le_iff_ne_zero.mpr hm0), smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- **Invertibility of `nilpExp`:** if `X ^ N = 0`, `nilpExp N X` and `nilpExp N (-X)` are inverses. -/
theorem nilpExp_mul_neg {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {X : A} (hX : X ^ N = 0) :
    nilpExp N X * nilpExp N (-X) = 1 ∧ nilpExp N (-X) * nilpExp N X = 1 := by
  have hneg : (-X) ^ N = 0 := by rw [show -X = (-1 : ℚ) • X by simp, smul_pow, hX, smul_zero]
  exact ⟨by simpa using nilpExp_conj_of_comm (K := (1 : A)) hX (by simp),
    by simpa using nilpExp_conj_of_comm (K := (1 : A)) hneg (by simp)⟩

/-- **Cubic-nilpotent Hadamard Lemma:** if `X ^ N = 0` and `ad_X^3(Y) = 0`, then
`nilpExp N X * Y * nilpExp N (-X) = Y + [X, Y] + (1/2) • [X, [X, Y]]`. -/
theorem nilpExp_conj_of_ad3 {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {X Y : A}
    (hX : X ^ N = 0) (had3 : adIter X 3 Y = 0) :
    nilpExp N X * Y * nilpExp N (-X) = Y + adIter X 1 Y + (1 / 2 : ℚ) • adIter X 2 Y := by
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · interval_cases N
    · have hz : ∀ a : A, a = 0 := fun a => by rw [← mul_one a, (by simpa using hX : (1 : A) = 0), mul_zero]
      rw [hz (nilpExp 0 X * Y * nilpExp 0 (-X)), hz (Y + adIter X 1 Y + (1 / 2 : ℚ) • adIter X 2 Y)]
    · have hX0 : X = 0 := by simpa using hX
      subst hX0; simp [nilpExp, adIter]
  · rw [nilpExp_conj_eq_sum_adIter hX Y]
    have hsplit : Finset.range (2 * N) = Finset.range 3 ∪ (Finset.range (2 * N)).filter (fun m => 3 ≤ m) := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint (Finset.range 3) ((Finset.range (2 * N)).filter (fun m => 3 ≤ m)) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 => by
        simp only [Finset.mem_range] at hm1; simp only [Finset.mem_filter] at hm2; omega
    have htail : ∑ m ∈ (Finset.range (2 * N)).filter (fun m => 3 ≤ m), ((Nat.factorial m : ℚ)⁻¹) • adIter X m Y = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [adIter_zero_of_eq_zero had3 m (Finset.mem_filter.mp hm).2, smul_zero]
    rw [hsplit, Finset.sum_union hdisj, htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, Nat.cast_mul, mul_one, adIter]
    rw [show ((Nat.succ 1 : ℚ)⁻¹) = (1 / 2 : ℚ) by norm_num]

/-! ### 2. Chevalley `sl₂`-Triple Weyl Reflection Element `w = exp(E) exp(-F) exp(E)` -/

/-- Chevalley Weyl reflection element `w = exp(E) exp(-F) exp(E)` for a nilpotent `sl₂`-triple. -/
def sl2WeylElem {A : Type*} [Ring A] [Algebra ℚ A] (N : ℕ) (E F : A) : A :=
  nilpExp N E * nilpExp N (-F) * nilpExp N E

/-- Explicit inverse `w⁻¹ = exp(-E) exp(F) exp(-E)` of `sl2WeylElem`. -/
def sl2WeylElemInv {A : Type*} [Ring A] [Algebra ℚ A] (N : ℕ) (E F : A) : A :=
  nilpExp N (-E) * nilpExp N F * nilpExp N (-E)

theorem sl2_weyl_element_mul_inv {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {E F : A}
    (hE : E ^ N = 0) (hF : F ^ N = 0) :
    sl2WeylElem N E F * sl2WeylElemInv N E F = 1 ∧ sl2WeylElemInv N E F * sl2WeylElem N E F = 1 := by
  have hEE := nilpExp_mul_neg hE; have hFF := nilpExp_mul_neg hF
  unfold sl2WeylElem sl2WeylElemInv; refine ⟨?_, ?_⟩
  · calc _ = nilpExp N E * (nilpExp N (-F) * ((nilpExp N E * nilpExp N (-E)) * nilpExp N F)) * nilpExp N (-E) := by simp only [mul_assoc]
      _ = 1 := by rw [hEE.1, one_mul, hFF.2, mul_one, hEE.1]
  · calc _ = nilpExp N (-E) * (nilpExp N F * ((nilpExp N (-E) * nilpExp N E) * nilpExp N (-F))) * nilpExp N E := by simp only [mul_assoc]
      _ = 1 := by rw [hEE.2, one_mul, hFF.1, mul_one, hEE.2]

/-- **`sl₂` Weyl Reflection Negates `H`:** `w * H * w⁻¹ = -H` in any `ℚ`-algebra `A`. -/
theorem sl2_weyl_element_conj_H {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {H E F : A}
    (hHE : H * E - E * H = (2 : ℚ) • E) (hHF : H * F - F * H = -(2 : ℚ) • F)
    (hEF : E * F - F * E = H) (hEN : E ^ N = 0) (hFN : F ^ N = 0) :
    sl2WeylElem N E F * H * sl2WeylElemInv N E F = -H := by
  have hnegF : (-F) ^ N = 0 := by rw [show -F = (-1 : ℚ) • F by simp, smul_pow, hFN, smul_zero]
  have hE1H : adIter E 1 H = -(2 : ℚ) • E := by simpa [adIter, neg_sub] using congrArg Neg.neg hHE
  have hE2H : adIter E 2 H = 0 := by
    change E * adIter E 1 H - adIter E 1 H * E = 0; rw [hE1H]; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hStep1 : nilpExp N E * H * nilpExp N (-E) = H - (2 : ℚ) • E := by
    rw [nilpExp_conj_of_ad3 hEN (adIter_zero_of_eq_zero hE2H 3 (by omega)), hE1H, hE2H, smul_zero, add_zero, neg_smul, sub_eq_add_neg]
  have hF1H : adIter (-F) 1 H = -(2 : ℚ) • F := by simpa [adIter, neg_mul, mul_neg, sub_eq_add_neg, add_comm] using hHF
  have hF2H : adIter (-F) 2 H = 0 := by
    change (-F) * adIter (-F) 1 H - adIter (-F) 1 H * (-F) = 0; rw [hF1H]; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hConjFH : nilpExp N (-F) * H * nilpExp N F = H - (2 : ℚ) • F := by
    have h := nilpExp_conj_of_ad3 hnegF (adIter_zero_of_eq_zero hF2H 3 (by omega))
    rwa [neg_neg, hF1H, hF2H, smul_zero, add_zero, neg_smul, ← sub_eq_add_neg] at h
  have hF1E : adIter (-F) 1 E = H := by simpa [adIter, neg_mul, mul_neg, sub_eq_add_neg, add_comm] using hEF
  have hF2E : adIter (-F) 2 E = -(2 : ℚ) • F := by change (-F) * adIter (-F) 1 E - adIter (-F) 1 E * (-F) = _; rw [hF1E]; exact hF1H
  have hF3E : adIter (-F) 3 E = 0 := by
    change (-F) * adIter (-F) 2 E - adIter (-F) 2 E * (-F) = 0; rw [hF2E]; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hConjFE : nilpExp N (-F) * E * nilpExp N F = E + H - F := by
    have h := nilpExp_conj_of_ad3 hnegF hF3E
    rwa [neg_neg, hF1E, hF2E, smul_smul, show (1 / 2 : ℚ) * -(2 : ℚ) = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg] at h
  have hStep2 : nilpExp N (-F) * (H - (2 : ℚ) • E) * nilpExp N F = -H - (2 : ℚ) • E := by
    rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hConjFH, hConjFE]; module
  have hStep3 : nilpExp N E * (-H - (2 : ℚ) • E) * nilpExp N (-E) = -H := by
    rw [mul_sub, sub_mul, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hStep1, nilpExp_conj_of_comm hEN rfl]; module
  unfold sl2WeylElem sl2WeylElemInv
  calc _ = nilpExp N E * (nilpExp N (-F) * (nilpExp N E * H * nilpExp N (-E)) * nilpExp N F) * nilpExp N (-E) := by simp only [mul_assoc]
    _ = -H := by rw [hStep1, hStep2, hStep3]

/-- Any `K` commuting with `E` and `F` is fixed by conjugation with `sl2WeylElem`. -/
theorem sl2_weyl_element_conj_comm {A : Type*} [Ring A] [Algebra ℚ A] {N : ℕ} {E F K : A}
    (hEN : E ^ N = 0) (hFN : F ^ N = 0) (hKE : K * E = E * K) (hKF : K * F = F * K) :
    sl2WeylElem N E F * K * sl2WeylElemInv N E F = K := by
  have hnegF : (-F) ^ N = 0 := by rw [show -F = (-1 : ℚ) • F by simp, smul_pow, hFN, smul_zero]
  have h1 : nilpExp N E * K * nilpExp N (-E) = K := nilpExp_conj_of_comm hEN hKE.symm
  have h2 : nilpExp N (-F) * K * nilpExp N F = K := by simpa using nilpExp_conj_of_comm hnegF (by simp [hKF.symm])
  unfold sl2WeylElem sl2WeylElemInv
  calc _ = nilpExp N E * (nilpExp N (-F) * (nilpExp N E * K * nilpExp N (-E)) * nilpExp N F) * nilpExp N (-E) := by simp only [mul_assoc]
    _ = K := by rw [h1, h2, h1]

/-! ### 3. Simple-Type Cartan Coordinates & Simple-Reflection Sets -/

/-- Ambient coordinate dimension of the Cartan representation for each `SimpleLieType`. -/
def cartanDim : SimpleLieType → ℕ
  | .A n _ => n + 1 | .B n _ => n | .C n _ => n | .D n _ => n
  | .G2 => 2 | .F4 => 4 | .E6 => 6 | .E7 => 7 | .E8 => 8

/-- Tracelessness condition on the ambient Cartan coordinates (`∑ h_j = 0` for `A_n`, `True` otherwise). -/
def CartanTraceCond : (g : SimpleLieType) → (Fin (cartanDim g) → ℚ) → Prop
  | .A _ _, h => ∑ j, h j = 0
  | _, _ => True

/-- Simple Weyl reflection generators on `Fin (cartanDim g) → ℚ` for each `SimpleLieType`. -/
def simpleReflectionSet : (g : SimpleLieType) → Set ((Fin (cartanDim g) → ℚ) → (Fin (cartanDim g) → ℚ))
  | .A n _ => anSimples n | .B n hn => bnSimples n (by omega) | .C n hn => cnSimples n (by omega)
  | .D n hn => dnSimples n (by omega) | .G2 => g2Simples | .F4 => f4Simples
  | .E6 => e6Simples | .E7 => e7Simples | .E8 => e8Simples

end EverythingIsALie.Lie.Representations