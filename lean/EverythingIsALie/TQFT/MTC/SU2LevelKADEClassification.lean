/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SU2LevelKADEExceptionals

/-!
# Exact Low-Level CIZ Classification (`k = 1..6`) & `SU(2)_k` ADE Master Theorem

Proves exact completeness of the Cappelli–Itzykson–Zuber (1987) modular-invariant classification
for all low levels `k = 1, 2, 3, 4, 5, 6` and assembles the master theorem combining:

1. **Exact Low-Level Uniqueness & Completeness (`k = 1..6`):**
   - `k = 1`: `A₂` unique (`ciz_classify_k1`)
   - `k = 2`: `A₃` unique (`ciz_classify_k2`)
   - `k = 3`: `A₄` unique (`ciz_classify_k3`)
   - `k = 4`: `{A₅, D₄}` exact (`ciz_classify_k4`)
   - `k = 5`: `A₆` unique (`ciz_classify_k5`)
   - `k = 6`: `{A₇, D₅}` exact (`ciz_classify_k6`)
2. **Master Summary Theorem (`su2_level_k_ciz_ade_master`):** Aggregates the infinite `A_{k+1}` and
   `D`-series families, all three exceptionals `E₆, E₇, E₈`, all six low-level exact
   classifications, and the doubled `SU(2)_k ⊠ SU(2)_k̄` SymTFT bosonic boundary bridge.
-/

namespace EverythingIsALie.TQFT.SU2LevelK

open scoped Matrix BigOperators

/-! ### 1. Diagonal Uniqueness & Distinct-Twist Levels (`k = 1, 2, 3, 5`) -/

/-- Any diagonal physical CIZ modular invariant at level `k ≥ 1` equals `cizA k`. -/
theorem ciz_eq_A_of_diag {k : ℕ} (hk : 1 ≤ k) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (hM : IsCIZModularInvariant k M) (hdiag : ∀ a b : Fin (k + 1), a ≠ b → M a b = 0) :
    M = cizA k := by
  rcases hM with ⟨h00, hS, _⟩
  ext a b
  by_cases hab : a = b
  · subst hab
    have h0a := congrFun (congrFun hS 0) a
    simp only [Matrix.mul_apply, Matrix.map_apply] at h0a
    rw [Finset.sum_eq_single (0 : Fin (k + 1))
        (fun x _ hx => by simp [hdiag 0 x hx.symm]) (by simp),
      Finset.sum_eq_single a
        (fun x _ hx => by simp [hdiag x a hx]) (by simp)] at h0a
    rw [h00, Nat.cast_one, one_mul] at h0a
    have hMa : (M a a : ℂ) = 1 :=
      mul_left_cancel₀ (su2kS_zero_ne_zero hk a) (by linear_combination -h0a)
    have hMaN : M a a = 1 := by exact_mod_cast hMa
    simp [cizA, hMaN]
  · simp [cizA, hab, hdiag a b hab]

private lemma ciz_unique_of_distinct_twists {k : ℕ} (hk : 1 ≤ k)
    (hinj : ∀ a b : Fin (k + 1),
      ((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2)) % (4 * ((k : ℤ) + 2)) = 0 →
        a = b)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    IsCIZModularInvariant k M ↔ M = cizA k := by
  constructor
  · intro hM
    refine ciz_eq_A_of_diag hk hM fun a b hab => ?_
    by_contra hne
    have hdvd := (comm_su2kT_iff_dvd k M).mp hM.2.2 a b hne
    exact hab (hinj a b (Int.dvd_iff_emod_eq_zero.mp hdvd))
  · rintro rfl; exact isCIZModularInvariant_A hk

/-- **Exact `k = 1` Classification:** `A₂` is the unique modular invariant of `SU(2)₁`. -/
theorem ciz_classify_k1 (M : Matrix (Fin 2) (Fin 2) ℕ) :
    IsCIZModularInvariant 1 M ↔ M = cizA 1 :=
  ciz_unique_of_distinct_twists (by omega) (by decide) M

/-- **Exact `k = 2` Classification:** `A₃` is the unique modular invariant of `SU(2)₂`. -/
theorem ciz_classify_k2 (M : Matrix (Fin 3) (Fin 3) ℕ) :
    IsCIZModularInvariant 2 M ↔ M = cizA 2 :=
  ciz_unique_of_distinct_twists (by omega) (by decide) M

/-- **Exact `k = 3` Classification:** `A₄` is the unique modular invariant of `SU(2)₃`. -/
theorem ciz_classify_k3 (M : Matrix (Fin 4) (Fin 4) ℕ) :
    IsCIZModularInvariant 3 M ↔ M = cizA 3 :=
  ciz_unique_of_distinct_twists (by omega) (by decide) M

/-- **Exact `k = 5` Classification:** `A₆` is the unique modular invariant of `SU(2)₅`. -/
theorem ciz_classify_k5 (M : Matrix (Fin 6) (Fin 6) ℕ) :
    IsCIZModularInvariant 5 M ↔ M = cizA 5 :=
  ciz_unique_of_distinct_twists (by omega) (by decide) M

/-! ### 2. Exact Two-Invariant Levels (`k = 4`: `{A₅, D₄}` and `k = 6`: `{A₇, D₅}`) -/

/-- **Exact `k = 4` Classification:** `A₅` and `D₄` are the exact two modular invariants of `SU(2)₄`. -/
theorem ciz_classify_k4 (M : Matrix (Fin 5) (Fin 5) ℕ) :
    IsCIZModularInvariant 4 M ↔ M = cizA 4 ∨ M = cizDEven 1 := by
  constructor
  · intro hM
    rcases hM with ⟨h00, hS, hT⟩
    have hT_supp : ∀ a b : Fin 5,
        ((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2)) % (4 * ((4 : ℤ) + 2)) = 0 →
          a = b ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) := by decide
    have hzero : ∀ a b : Fin 5, a ≠ b → ¬ (a = 0 ∧ b = 4) → ¬ (a = 4 ∧ b = 0) → M a b = 0 := by
      intro a b h1 h2 h3
      by_contra hne
      have hmod := Int.dvd_iff_emod_eq_zero.mp ((comm_su2kT_iff_dvd 4 M).mp hT a b hne)
      rcases hT_supp a b hmod with rfl | h04 | h40
      · exact h1 rfl
      · exact h2 h04
      · exact h3 h40
    have h4flip : su2kFlip 4 0 = 4 := by decide
    have hS4 : ∀ b : Fin 5, su2kS 4 4 b = (-1 : ℂ) ^ b.1 * su2kS 4 0 b := fun b => by
      rw [← h4flip, su2kS_flip_left]
    have hS_4 : ∀ a : Fin 5, su2kS 4 a 4 = (-1 : ℂ) ^ a.1 * su2kS 4 a 0 := fun a => by
      rw [← h4flip, su2kS_flip_right]
    have hsym : ∀ a : Fin 5, su2kS 4 a 0 = su2kS 4 0 a := fun a => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm 4) 0) a
    have hrow0 : ∀ b : Fin 5, (M.map (Nat.cast : ℕ → ℂ) * su2kS 4) 0 b =
        (1 + (-1 : ℂ) ^ b.1 * (M 0 4 : ℂ)) * su2kS 4 0 b := by
      intro b
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [Fin.sum_univ_five]
      have h01 := hzero 0 1 (by decide) (by decide) (by decide)
      have h02 := hzero 0 2 (by decide) (by decide) (by decide)
      have h03 := hzero 0 3 (by decide) (by decide) (by decide)
      rw [h00, h01, h02, h03, hS4 b]; push_cast; ring
    have heq01 : M 0 4 + M 1 1 = 1 := by
      have h := congrFun (congrFun hS 0) 1
      rw [hrow0 1] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_five] at h
      simp only [hzero 0 1 (by decide) (by decide) (by decide),
        hzero 2 1 (by decide) (by decide) (by decide),
        hzero 3 1 (by decide) (by decide) (by decide),
        hzero 4 1 (by decide) (by decide) (by decide)] at h
      have hC : ((M 0 4 + M 1 1 : ℕ) : ℂ) = 1 := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 4) (by omega) 1) ?_
        push_cast; norm_num at h; linear_combination -h
      exact_mod_cast hC
    have heq02 : 1 + M 0 4 = M 2 2 := by
      have h := congrFun (congrFun hS 0) 2
      rw [hrow0 2] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_five] at h
      simp only [hzero 0 2 (by decide) (by decide) (by decide),
        hzero 1 2 (by decide) (by decide) (by decide),
        hzero 3 2 (by decide) (by decide) (by decide),
        hzero 4 2 (by decide) (by decide) (by decide)] at h
      have hC : ((1 + M 0 4 : ℕ) : ℂ) = (M 2 2 : ℂ) := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 4) (by omega) 2) ?_
        push_cast; norm_num at h; linear_combination h
      exact_mod_cast hC
    have heq03 : M 0 4 + M 3 3 = 1 := by
      have h := congrFun (congrFun hS 0) 3
      rw [hrow0 3] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_five] at h
      simp only [hzero 0 3 (by decide) (by decide) (by decide),
        hzero 1 3 (by decide) (by decide) (by decide),
        hzero 2 3 (by decide) (by decide) (by decide),
        hzero 4 3 (by decide) (by decide) (by decide)] at h
      have hC : ((M 0 4 + M 3 3 : ℕ) : ℂ) = 1 := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 4) (by omega) 3) ?_
        push_cast; norm_num at h; linear_combination -h
      exact_mod_cast hC
    have heq04 : M 4 4 = 1 := by
      have h := congrFun (congrFun hS 0) 4
      rw [hrow0 4] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_five] at h
      simp only [hzero 1 4 (by decide) (by decide) (by decide),
        hzero 2 4 (by decide) (by decide) (by decide),
        hzero 3 4 (by decide) (by decide) (by decide)] at h
      have hS04 : su2kS 4 0 4 = su2kS 4 0 0 := by simpa using hS_4 0
      rw [hS04] at h
      have hC : (M 4 4 : ℂ) = 1 := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 4) (by omega) 0) ?_
        norm_num at h; linear_combination -h
      exact_mod_cast hC
    have heq10 : M 1 1 + M 4 0 = 1 := by
      have h := congrFun (congrFun hS 1) 0
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
      simp only [hzero 1 0 (by decide) (by decide) (by decide),
        hzero 1 2 (by decide) (by decide) (by decide),
        hzero 1 3 (by decide) (by decide) (by decide),
        hzero 1 4 (by decide) (by decide) (by decide),
        hzero 2 0 (by decide) (by decide) (by decide),
        hzero 3 0 (by decide) (by decide) (by decide), h00, hS_4 1, hsym 1] at h
      have hC : ((M 1 1 + M 4 0 : ℕ) : ℂ) = 1 := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 4) (by omega) 1) ?_
        push_cast; norm_num at h; linear_combination h
      exact_mod_cast hC
    have hfin5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    have hp : M 0 4 = 0 ∨ M 0 4 = 1 := by omega
    rcases hp with hp0 | hp1
    · left; ext a b
      rcases hfin5 a with rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin5 b with rfl | rfl | rfl | rfl | rfl <;>
        first
        | (rw [hzero _ _ (by decide) (by decide) (by decide)]; decide)
        | (simp [cizA]; omega)
    · right; ext a b
      rcases hfin5 a with rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin5 b with rfl | rfl | rfl | rfl | rfl <;>
        first
        | (rw [hzero _ _ (by decide) (by decide) (by decide)]; decide)
        | (norm_num [cizDEven, Fin.ext_iff]; omega)
  · rintro (rfl | rfl)
    · exact isCIZModularInvariant_A (by omega)
    · exact isCIZModularInvariant_DEven (r := 1) (by omega)

/-- **Exact `k = 6` Classification:** `A₇` and `D₅` are the exact two modular invariants of `SU(2)₆`. -/
theorem ciz_classify_k6 (M : Matrix (Fin 7) (Fin 7) ℕ) :
    IsCIZModularInvariant 6 M ↔ M = cizA 6 ∨ M = cizDOdd 1 := by
  constructor
  · intro hM
    rcases hM with ⟨h00, hS, hT⟩
    have hT_supp : ∀ a b : Fin 7,
        ((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2)) % (4 * ((6 : ℤ) + 2)) = 0 →
          a = b ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := by decide
    have hzero : ∀ a b : Fin 7, a ≠ b → ¬ (a = 1 ∧ b = 5) → ¬ (a = 5 ∧ b = 1) → M a b = 0 := by
      intro a b h1 h2 h3
      by_contra hne
      have hmod := Int.dvd_iff_emod_eq_zero.mp ((comm_su2kT_iff_dvd 6 M).mp hT a b hne)
      rcases hT_supp a b hmod with rfl | h15 | h51
      · exact h1 rfl
      · exact h2 h15
      · exact h3 h51
    have h5flip : su2kFlip 6 1 = 5 := by decide
    have hS10 : su2kS 6 1 0 = su2kS 6 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm 6) 0) 1
    have hS05 : su2kS 6 0 5 = su2kS 6 0 1 := by
      rw [← h5flip, su2kS_flip_right]; simp
    have hS50 : su2kS 6 5 0 = su2kS 6 0 1 := by
      rw [← h5flip, su2kS_flip_left]; simp [hS10]
    have hrow0 : ∀ b : Fin 7, (M.map (Nat.cast : ℕ → ℂ) * su2kS 6) 0 b = su2kS 6 0 b := by
      intro b
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_eq_single (0 : Fin 7)
          (fun x _ hx => by
            have hz : M 0 x = 0 :=
              hzero 0 x hx.symm (fun h => absurd h.1 (by decide)) (fun h => absurd h.1 (by decide))
            simp [hz]) (by simp),
        h00, Nat.cast_one, one_mul]
    have hdiag_other : ∀ b : Fin 7, b ≠ 1 → b ≠ 5 → M b b = 1 := by
      intro b hb1 hb5
      have h := congrFun (congrFun hS 0) b
      rw [hrow0 b] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Finset.sum_eq_single b
          (fun x _ hx => by
            have hz : M x b = 0 := hzero x b hx (fun ⟨_, h5⟩ => hb5 h5) (fun ⟨_, h1⟩ => hb1 h1)
            simp [hz]) (by simp)] at h
      have hC : (M b b : ℂ) = 1 :=
        mul_left_cancel₀ (su2kS_zero_ne_zero (k := 6) (by omega) b) (by linear_combination -h)
      exact_mod_cast hC
    have heq01 : M 1 1 + M 5 1 = 1 := by
      have h := congrFun (congrFun hS 0) 1
      rw [hrow0 1] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_seven] at h
      simp only [hzero 0 1 (by decide) (by decide) (by decide),
        hzero 2 1 (by decide) (by decide) (by decide),
        hzero 3 1 (by decide) (by decide) (by decide),
        hzero 4 1 (by decide) (by decide) (by decide),
        hzero 6 1 (by decide) (by decide) (by decide), hS05] at h
      have hC : ((M 1 1 + M 5 1 : ℕ) : ℂ) = 1 := by
        refine mul_left_cancel₀ (su2kS_zero_ne_zero (k := 6) (by omega) 1) ?_
        push_cast; norm_num at h; linear_combination -h
      exact_mod_cast hC
    have heq05 : M 1 5 + M 5 5 = 1 := by
      have h := congrFun (congrFun hS 0) 5
      rw [hrow0 5] at h
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_seven] at h
      simp only [hzero 0 5 (by decide) (by decide) (by decide),
        hzero 2 5 (by decide) (by decide) (by decide),
        hzero 3 5 (by decide) (by decide) (by decide),
        hzero 4 5 (by decide) (by decide) (by decide),
        hzero 6 5 (by decide) (by decide) (by decide), hS05] at h
      have hC : ((M 1 5 + M 5 5 : ℕ) : ℂ) = 1 := by
        refine mul_left_cancel₀ (su2kS_zero_ne_zero (k := 6) (by omega) 1) ?_
        push_cast; norm_num at h; linear_combination -h
      exact_mod_cast hC
    have heq10 : M 1 1 + M 1 5 = 1 := by
      have h := congrFun (congrFun hS 1) 0
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      rw [Fin.sum_univ_seven, Fin.sum_univ_seven] at h
      simp only [hzero 1 0 (by decide) (by decide) (by decide),
        hzero 1 2 (by decide) (by decide) (by decide),
        hzero 1 3 (by decide) (by decide) (by decide),
        hzero 1 4 (by decide) (by decide) (by decide),
        hzero 1 6 (by decide) (by decide) (by decide),
        hzero 2 0 (by decide) (by decide) (by decide),
        hzero 3 0 (by decide) (by decide) (by decide),
        hzero 4 0 (by decide) (by decide) (by decide),
        hzero 5 0 (by decide) (by decide) (by decide),
        hzero 6 0 (by decide) (by decide) (by decide), h00, hS50, hS10] at h
      have hC : ((M 1 1 + M 1 5 : ℕ) : ℂ) = 1 := by
        refine mul_right_cancel₀ (su2kS_zero_ne_zero (k := 6) (by omega) 1) ?_
        push_cast; norm_num at h; linear_combination h
      exact_mod_cast hC
    have h22 := hdiag_other 2 (by decide) (by decide)
    have h33 := hdiag_other 3 (by decide) (by decide)
    have h44 := hdiag_other 4 (by decide) (by decide)
    have h66 := hdiag_other 6 (by decide) (by decide)
    have hfin7 : ∀ x : Fin 7,
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide
    have hp : M 1 5 = 0 ∨ M 1 5 = 1 := by omega
    rcases hp with hp0 | hp1
    · left; ext a b
      rcases hfin7 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin7 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (rw [hzero _ _ (by decide) (by decide) (by decide)]; decide)
        | (simp [cizA]; omega)
    · right; ext a b
      rcases hfin7 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin7 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (rw [hzero _ _ (by decide) (by decide) (by decide)]; decide)
        | (norm_num [cizDOdd]; omega)
  · rintro (rfl | rfl)
    · exact isCIZModularInvariant_A (by omega)
    · exact isCIZModularInvariant_DOdd (r := 1) (by omega)

/-! ### 3. Master Summary Theorem -/

/-- **Master Theorem for the Cappelli–Itzykson–Zuber (1987) ADE Modular Invariants of `SU(2)_k`:**
1. Infinite `A_{k+1}` diagonal series (`k ≥ 1`), infinite `D_{2r+2}` (`k = 4r`) and `D_{2r+3}`
   (`k = 4r + 2`) simple-current orbifold/automorphism series (`r ≥ 1`), distinct from `A`.
2. All three exceptionals `E₆ (k = 10)`, `E₇ (k = 16)`, `E₈ (k = 28)`, each distinct from both `A`
   and `D` at the same level.
3. Exact completeness of the classification for all low levels `k = 1, 2, 3, 4, 5, 6`.
4. Doubled `SU(2)_k ⊠ SU(2)_k̄` SymTFT bosonic boundary vector and quantum-dimension sum rule for
   every physical CIZ modular invariant. -/
theorem su2_level_k_ciz_ade_master :
    (∀ k ≥ 1, IsCIZModularInvariant k (cizA k)) ∧
    (∀ r ≥ 1, IsCIZModularInvariant (4 * r) (cizDEven r) ∧ cizDEven r ≠ cizA (4 * r)) ∧
    (∀ r ≥ 1, IsCIZModularInvariant (4 * r + 2) (cizDOdd r) ∧ cizDOdd r ≠ cizA (4 * r + 2)) ∧
    (IsCIZModularInvariant 10 cizE6 ∧ cizE6 ≠ cizA 10 ∧ cizE6 ≠ cizDOdd 2) ∧
    (IsCIZModularInvariant 16 cizE7 ∧ cizE7 ≠ cizA 16 ∧ cizE7 ≠ cizDEven 4) ∧
    (IsCIZModularInvariant 28 cizE8 ∧ cizE8 ≠ cizA 28 ∧ cizE8 ≠ cizDEven 7) ∧
    ((∀ M, IsCIZModularInvariant 1 M ↔ M = cizA 1) ∧
     (∀ M, IsCIZModularInvariant 2 M ↔ M = cizA 2) ∧
     (∀ M, IsCIZModularInvariant 3 M ↔ M = cizA 3) ∧
     (∀ M, IsCIZModularInvariant 4 M ↔ M = cizA 4 ∨ M = cizDEven 1) ∧
     (∀ M, IsCIZModularInvariant 5 M ↔ M = cizA 5) ∧
     (∀ M, IsCIZModularInvariant 6 M ↔ M = cizA 6 ∨ M = cizDOdd 1)) ∧
    (∀ k ≥ 1, ∀ M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ, IsCIZModularInvariant k M →
      cizBoundaryVec k M (0, 0) = 1 ∧
      (∀ a b, cizBoundaryVec k M (a, b) ≠ 0 → su2kTwist k a * star (su2kTwist k b) = 1) ∧
      (∀ a b, ∑ c, ∑ d, (su2kS k a c * star (su2kS k b d)) * (cizBoundaryVec k M (c, d) : ℂ) =
        (cizBoundaryVec k M (a, b) : ℂ)) ∧
      ∑ a, ∑ b, (cizBoundaryVec k M (a, b) : ℝ) * su2kDim k a * su2kDim k b = su2kTotalDimSq k) :=
  ⟨fun _ hk => isCIZModularInvariant_A hk,
   fun _ hr => ⟨isCIZModularInvariant_DEven hr, cizDEven_ne_A hr⟩,
   fun _ hr => ⟨isCIZModularInvariant_DOdd hr, cizDOdd_ne_A hr⟩,
   ⟨isCIZModularInvariant_E6, cizE6_ne_A, cizE6_ne_DOdd⟩,
   ⟨isCIZModularInvariant_E7, cizE7_ne_A, cizE7_ne_DEven⟩,
   ⟨isCIZModularInvariant_E8, cizE8_ne_A, cizE8_ne_DEven⟩,
   ⟨ciz_classify_k1, ciz_classify_k2, ciz_classify_k3,
    ciz_classify_k4, ciz_classify_k5, ciz_classify_k6⟩,
   fun _ hk _ hM => isCIZModularInvariant_gives_symtft_boundary hk hM⟩

end EverythingIsALie.TQFT.SU2LevelK
