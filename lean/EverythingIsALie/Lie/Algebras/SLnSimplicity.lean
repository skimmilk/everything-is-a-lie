/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.SLnIsKillingAndAnomalyContrast
import EverythingIsALie.Lie.Anomalies.IsKillingSimpleIdealReduction

/-!
# Simplicity of Mathlib's `SpecialLinear.sl (Fin m) K` (`m ≥ 2`), Exact Dimension `m² - 1`, and Exact Simple-Ideal Classification of `sl_m × sl_k`

Proves uniformly for ALL `m ≥ 2`:
1. **Double-Bracket Root Extraction (`§1`):** over any `[Field K] [CharZero K]`,
   - `sl_double_bracket_single`: `⁅E_{ba}, ⁅E_{ba}, A⁆⁆ = (-2 * A_{ab}) • E_{ba}`,
   - `sl_diag_bracket_single`: for diagonal `A`, `⁅A, E_{ab}⁆ = (A_{aa} - A_{bb}) • E_{ab}`,
   - `sl_exists_root_mem_ideal`: every nonzero ideal `I ≠ ⊥` of `sl (Fin m) K` contains some `E_{ab}` (`a ≠ b`).
2. **Transitive Root & Cartan Generation (`§2`):** from any single `E_{ab} ∈ I` (`a ≠ b`),
   `sl_all_roots_mem_of_one_root` generates all `E_{ij} ∈ I` (`i ≠ j`) and all diagonal Cartan
   elements `H_{ij} = ⁅E_{ij}, E_{ji}⁆ ∈ I`, forcing `I = ⊤` (`sl_ideal_eq_top_of_one_root`).
3. **Headline Theorems (`§3`):**
   - `sl_isSimple`: `LieAlgebra.IsSimple K (SpecialLinear.sl (Fin m) K)` for ALL `m ≥ 2` and `[Field K] [CharZero K]`.
   - `sl_finrank_eq` (from `slBasis`) and `sl_finrank_eq_field` (rank-nullity over any field `K`): `finrank = m² - 1`.
   - `sl_prod_simple_ideals_exact`: for ALL `m, k ≥ 2`, `sl (Fin m) ℚ × sl (Fin k) ℚ` carries
     `[LieAlgebra.IsKilling ℚ _]`, has `finrank = m² + k² - 2`, and has exact simple-ideal
     classification `∀ I, IsAtom I ↔ I = fstIdeal ∨ I = sndIdeal` (instantiated on `sl₃ × sl₂` [`11`],
     `sl₄ × sl₂` [`18`], `sl₅ × sl₃` [`32`]), plus exact two-factor cubic anomaly splitting.
-/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Double-Bracket Root Extraction in `SpecialLinear.sl (Fin m) K` -/
section SLRootExtraction
variable {K : Type*} [Field K] {m : ℕ}

private lemma sl_single_val_K (a b : Fin m) (hab : a ≠ b) (c : K) :
    (SpecialLinear.single a b hab c).val = Matrix.single a b c := rfl
private lemma sl_singleSubSingle_val_K (a b : Fin m) (c : K) :
    (SpecialLinear.singleSubSingle a b c).val = Matrix.single a a c - Matrix.single b b c := rfl
private lemma sl_trace_eq_zero_K (A : SpecialLinear.sl (Fin m) K) :
    ∑ a : Fin m, A.val a a = 0 := by
  simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp A.2
private lemma matrix_single_diag_off_K (k i j : Fin m) (hij : i ≠ j) (c : K) :
    Matrix.single k k c i j = 0 := by
  simp [Matrix.single]; intro h1 h2; exact absurd (h1.symm.trans h2) hij
private lemma matrix_single_mul_apply (a b i j : Fin m) (c : K) (M : Matrix (Fin m) (Fin m) K) :
    (Matrix.single a b c * M) i j = if a = i then c * M b j else 0 := by
  rw [Matrix.mul_apply]; by_cases hai : a = i
  · subst hai; rw [if_pos rfl, Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro k _ hkb; simp [Matrix.single, Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [if_neg hai]; exact Finset.sum_eq_zero fun k _ => by simp [Matrix.single, hai]
private lemma matrix_mul_single_apply (a b i j : Fin m) (c : K) (M : Matrix (Fin m) (Fin m) K) :
    (M * Matrix.single a b c) i j = if b = j then M i a * c else 0 := by
  rw [Matrix.mul_apply]; by_cases hbj : b = j
  · subst hbj; rw [if_pos rfl, Finset.sum_eq_single a]
    · simp [Matrix.single]
    · intro k _ hka; simp [Matrix.single, Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [if_neg hbj]; exact Finset.sum_eq_zero fun k _ => by simp [Matrix.single, hbj]

/-- **Double-Bracket Root Extraction Identity:** `⁅E_{ba}, ⁅E_{ba}, A⁆⁆ = (-2 * A_{ab}) • E_{ba}`. -/
theorem sl_double_bracket_single (a b : Fin m) (hab : a ≠ b) (A : SpecialLinear.sl (Fin m) K) :
    ⁅SpecialLinear.single b a hab.symm (1 : K),
      ⁅SpecialLinear.single b a hab.symm (1 : K), A⁆⁆ =
      (-2 * A.val a b) • SpecialLinear.single b a hab.symm (1 : K) := by
  apply Subtype.ext
  rw [SpecialLinear.sl_bracket, SpecialLinear.sl_bracket, SetLike.val_smul, sl_single_val_K]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    matrix_single_mul_apply, matrix_mul_single_apply]
  by_cases hbi : b = i <;> by_cases haj : a = j
  · subst hbi; subst haj; simp [Matrix.single, hab, hab.symm]; ring
  · subst hbi; simp [Matrix.single, haj, hab.symm]
  · subst haj; simp [Matrix.single, hbi, hab]
  · simp [Matrix.single, hbi, haj]

/-- **Diagonal Bracket on Root Vectors:** for diagonal `A`, `⁅A, E_{ab}⁆ = (A_{aa} - A_{bb}) • E_{ab}`. -/
theorem sl_diag_bracket_single (A : SpecialLinear.sl (Fin m) K)
    (hdiag : ∀ i j : Fin m, i ≠ j → A.val i j = 0) (a b : Fin m) (hab : a ≠ b) :
    ⁅A, SpecialLinear.single a b hab (1 : K)⁆ =
      (A.val a a - A.val b b) • SpecialLinear.single a b hab (1 : K) := by
  apply Subtype.ext
  rw [SpecialLinear.sl_bracket, SetLike.val_smul, sl_single_val_K]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    matrix_mul_single_apply, matrix_single_mul_apply]
  by_cases hai : a = i <;> by_cases hbj : b = j
  · subst hai; subst hbj; simp [Matrix.single]
  · subst hai; simp [Matrix.single, hbj, hdiag b j hbj]
  · subst hbj; simp [Matrix.single, hai, hdiag i a (Ne.symm hai)]
  · simp [Matrix.single, hai, hbj]

/-- **Every Nonzero Ideal Captures a Root Vector:** for `m ≥ 2` and `[CharZero K]`, every ideal
`I ≠ ⊥` of `SpecialLinear.sl (Fin m) K` contains `E_{ab}` for some `a ≠ b`. -/
theorem sl_exists_root_mem_ideal [CharZero K] (hm : 2 ≤ m)
    (I : LieIdeal K (SpecialLinear.sl (Fin m) K)) (hI : I ≠ ⊥) :
    ∃ (a b : Fin m) (hab : a ≠ b), SpecialLinear.single a b hab (1 : K) ∈ I := by
  obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by
    by_contra hall; push Not at hall; exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
  by_cases hoff : ∃ a b : Fin m, a ≠ b ∧ A.val a b ≠ 0
  · obtain ⟨a, b, hab, hnz⟩ := hoff
    have hmem : ⁅SpecialLinear.single b a hab.symm (1 : K),
        ⁅SpecialLinear.single b a hab.symm (1 : K), A⁆⁆ ∈ I :=
      lie_mem_right K _ I _ _ (lie_mem_right K _ I _ _ hAI)
    rw [sl_double_bracket_single a b hab A] at hmem
    have hunit := I.smul_mem ((-2 : K) * A.val a b)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hnz), one_smul] at hunit
    exact ⟨b, a, hab.symm, hunit⟩
  · push Not at hoff
    have hdiff : ∃ a b : Fin m, a ≠ b ∧ A.val a a ≠ A.val b b := by
      by_contra hsame; push Not at hsame
      let i0 : Fin m := ⟨0, by omega⟩
      have hconst : ∀ a : Fin m, A.val a a = A.val i0 i0 := fun a =>
        if ha : a = i0 then by rw [ha] else hsame a i0 ha
      have htr := sl_trace_eq_zero_K A
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
      have hc0 : A.val i0 i0 = 0 := (mul_eq_zero.mp htr).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      apply hA0; apply Subtype.ext; ext i j
      by_cases hij : i = j
      · subst hij; rw [hconst i, hc0]; rfl
      · exact hoff i j hij
    obtain ⟨a, b, hab, hneq⟩ := hdiff
    have hmem : ⁅A, SpecialLinear.single a b hab (1 : K)⁆ ∈ I := lie_mem_left K _ I A _ hAI
    rw [sl_diag_bracket_single A hoff a b hab] at hmem
    have hunit := I.smul_mem (A.val a a - A.val b b)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hneq), one_smul] at hunit
    exact ⟨a, b, hab, hunit⟩
end SLRootExtraction

/-! ### 2. Transitive Root & Cartan Generation (`I ≠ ⊥ → I = ⊤`) -/
section SLRootGeneration
variable {K : Type*} [Field K] {m : ℕ}

/-- Opposite root commutator: `⁅E_{ba}, E_{ab}⁆ = H_{ba} = E_{bb} - E_{aa}`. -/
theorem sl_single_bracket_opp (a b : Fin m) (hab : a ≠ b) :
    ⁅SpecialLinear.single b a hab.symm (1 : K), SpecialLinear.single a b hab (1 : K)⁆ =
      SpecialLinear.singleSubSingle b a (1 : K) := by
  apply Subtype.ext
  rw [SpecialLinear.sl_bracket, sl_single_val_K, sl_single_val_K, sl_singleSubSingle_val_K,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

/-- Cartan-root eigenvalue: `⁅H_{ba}, E_{ba}⁆ = 2 • E_{ba}` for `a ≠ b`. -/
theorem sl_cartan_bracket_single (a b : Fin m) (hab : a ≠ b) :
    ⁅SpecialLinear.singleSubSingle b a (1 : K), SpecialLinear.single b a hab.symm (1 : K)⁆ =
      (2 : K) • SpecialLinear.single b a hab.symm (1 : K) := by
  have hdiag : ∀ i j : Fin m, i ≠ j → (SpecialLinear.singleSubSingle b a (1 : K)).val i j = 0 :=
    fun i j hij => by
      rw [sl_singleSubSingle_val_K, Matrix.sub_apply,
        matrix_single_diag_off_K _ _ _ hij, matrix_single_diag_off_K _ _ _ hij, sub_self]
  rw [sl_diag_bracket_single _ hdiag b a hab.symm]
  have hval : (SpecialLinear.singleSubSingle b a (1 : K)).val b b -
      (SpecialLinear.singleSubSingle b a (1 : K)).val a a = 2 := by
    rw [sl_singleSubSingle_val_K]; simp [Matrix.single, hab, hab.symm]; ring
  rw [hval]

/-- Chain root commutator: `⁅E_{ab}, E_{bc}⁆ = E_{ac}` for pairwise distinct `a, b, c`. -/
theorem sl_single_bracket_chain (a b c : Fin m) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ⁅SpecialLinear.single a b hab (1 : K), SpecialLinear.single b c hbc (1 : K)⁆ =
      SpecialLinear.single a c hac (1 : K) := by
  apply Subtype.ext
  rw [SpecialLinear.sl_bracket, sl_single_val_K, sl_single_val_K, sl_single_val_K,
    Matrix.single_mul_single_same, mul_one]
  ext i j; rw [Matrix.sub_apply, matrix_single_mul_apply]
  by_cases hbi : b = i
  · simp [hbi, Matrix.single, hac]
  · simp [hbi]

/-- **Transitive Root Generation:** in `[CharZero K]`, if an ideal `I` of `sl (Fin m) K` contains
any single root vector `E_{ab}` (`a ≠ b`), then `I` contains `E_{ij}` for ALL `i ≠ j`. -/
theorem sl_all_roots_mem_of_one_root [CharZero K]
    (I : LieIdeal K (SpecialLinear.sl (Fin m) K))
    {a b : Fin m} (hab : a ≠ b) (hmem : SpecialLinear.single a b hab (1 : K) ∈ I) :
    ∀ (i j : Fin m) (hij : i ≠ j), SpecialLinear.single i j hij (1 : K) ∈ I := by
  have hswap : SpecialLinear.single b a hab.symm (1 : K) ∈ I := by
    have hH : SpecialLinear.singleSubSingle b a (1 : K) ∈ I := by
      rw [← sl_single_bracket_opp a b hab]; exact lie_mem_right K _ I _ _ hmem
    have h2 : (2 : K) • SpecialLinear.single b a hab.symm (1 : K) ∈ I := by
      rw [← sl_cartan_bracket_single a b hab]; exact lie_mem_left K _ I _ _ hH
    have h1 := I.smul_mem (2 : K)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1
  have hrow : ∀ (x y : Fin m) (hxy : x ≠ y), SpecialLinear.single x y hxy (1 : K) ∈ I →
      ∀ (z : Fin m) (hxz : x ≠ z), SpecialLinear.single x z hxz (1 : K) ∈ I := fun x y hxy hxyI z hxz =>
    if hyz : y = z then hyz ▸ hxyI
    else by rw [← sl_single_bracket_chain x y z hxy hyz hxz]; exact lie_mem_left K _ I _ _ hxyI
  have hcol : ∀ (x y : Fin m) (hxy : x ≠ y), SpecialLinear.single x y hxy (1 : K) ∈ I →
      ∀ (z : Fin m) (hzy : z ≠ y), SpecialLinear.single z y hzy (1 : K) ∈ I := fun x y hxy hxyI z hzy =>
    if hzx : z = x then hzx ▸ hxyI
    else by rw [← sl_single_bracket_chain z x y hzx hxy hzy]; exact lie_mem_right K _ I _ _ hxyI
  intro i j hij
  by_cases hib : i = b
  · subst i; exact hrow b a hab.symm hswap j hij
  · exact hrow i b hib (hcol a b hab hmem i hib) j hij

/-- From all root vectors `E_{ij} ∈ I` (`i ≠ j`), all diagonal Cartan generators `H_{ij}` lie in `I`. -/
theorem sl_all_cartan_mem_of_all_roots (I : LieIdeal K (SpecialLinear.sl (Fin m) K))
    (hroots : ∀ (i j : Fin m) (hij : i ≠ j), SpecialLinear.single i j hij (1 : K) ∈ I)
    (i j : Fin m) : SpecialLinear.singleSubSingle i j (1 : K) ∈ I := by
  by_cases hij : i = j
  · subst hij
    have h0 : SpecialLinear.singleSubSingle i i (1 : K) = 0 := by
      apply Subtype.ext; rw [sl_singleSubSingle_val_K, sub_self]; rfl
    rw [h0]; exact I.zero_mem
  · rw [← sl_single_bracket_opp j i (Ne.symm hij)]; exact lie_mem_left K _ I _ _ (hroots i j hij)

private lemma fin_sum_split_last_K (hm : 1 ≤ m) (f : Fin m → K) :
    ∑ a : Fin m, f a = (∑ i : Fin (m - 1), f ⟨i.1, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Fin.sum_univ_castSucc]; rfl

/-- Explicit Cartan + root spanning decomposition of any `A ∈ SpecialLinear.sl (Fin m) K` (`m ≥ 2`). -/
theorem sl_decomp_field (hm : 2 ≤ m) (A : SpecialLinear.sl (Fin m) K) :
    A = (∑ i : Fin (m - 1), A.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ •
          SpecialLinear.singleSubSingle ⟨i.1, by omega⟩ ⟨m - 1, by omega⟩ (1 : K)) +
        ∑ p : SLRootIdx m, A.val p.1.1 p.1.2 • SpecialLinear.single p.1.1 p.1.2 p.2 (1 : K) := by
  apply Subtype.ext; ext a b; rw [Submodule.coe_add, Matrix.add_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sl_singleSubSingle_val_K, sl_single_val_K, Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab
    have hR0 : ∑ p : SLRootIdx m, A.val p.1.1 p.1.2 * Matrix.single p.1.1 p.1.2 (1 : K) a a = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) p.2
    rw [hR0, add_zero]
    by_cases ha : a.1 < m - 1
    · have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin (m - 1))]
      · simp [Matrix.single, hne]
      · intro i _ hia
        have hine : (⟨i.1, by omega⟩ : Fin m) ≠ a := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
        simp [Matrix.single, hine, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ha_eq : (⟨m - 1, by omega⟩ : Fin m) = a := Fin.ext (show m - 1 = a.1 by omega)
      have hterm : ∀ i : Fin (m - 1),
          A.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ *
            (Matrix.single (⟨i.1, by omega⟩ : Fin m) ⟨i.1, by omega⟩ (1 : K) a a -
              Matrix.single (⟨m - 1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (1 : K) a a) =
            -A.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := fun i => by
        have hine : (⟨i.1, by omega⟩ : Fin m) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [Matrix.single, hine, ha_eq]
      simp only [hterm, Finset.sum_neg_distrib]
      have htr := sl_trace_eq_zero_K A; rw [fin_sum_split_last_K (by omega : 1 ≤ m), ha_eq] at htr
      exact eq_neg_of_add_eq_zero_right htr
  · have hC0 : ∑ i : Fin (m - 1), A.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ *
        (Matrix.single (⟨i.1, by omega⟩ : Fin m) ⟨i.1, by omega⟩ (1 : K) a b -
          Matrix.single (⟨m - 1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (1 : K) a b) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [matrix_single_diag_off_K _ _ _ hab, matrix_single_diag_off_K _ _ _ hab, sub_self, mul_zero]
    rw [hC0, zero_add, Finset.sum_eq_single (⟨(a, b), hab⟩ : SLRootIdx m)]
    · simp [Matrix.single]
    · intro p _ hp; simp [Matrix.single]; intro h1 h2; exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Any ideal containing a single root vector `E_{ab}` (`a ≠ b`) equals `⊤`. -/
theorem sl_ideal_eq_top_of_one_root [CharZero K] (hm : 2 ≤ m)
    (I : LieIdeal K (SpecialLinear.sl (Fin m) K))
    {a b : Fin m} (hab : a ≠ b) (hmem : SpecialLinear.single a b hab (1 : K) ∈ I) : I = ⊤ := by
  have hroots := sl_all_roots_mem_of_one_root I hab hmem
  have hcartan := sl_all_cartan_mem_of_all_roots I hroots
  rw [eq_top_iff]; intro A _; rw [sl_decomp_field hm A]
  exact I.add_mem
    (I.sum_mem fun i _ => I.smul_mem _ (hcartan ⟨i.1, by omega⟩ ⟨m - 1, by omega⟩))
    (I.sum_mem fun p _ => I.smul_mem _ (hroots p.1.1 p.1.2 p.2))
end SLRootGeneration

/-! ### 3. Headline Theorems: Simplicity, Exact Dimension `m² - 1`, and `sl_m × sl_k` Ideal Classification -/
section SLSimplicityHeadlines

/-- **Headline Theorem 1 (Uniform Simplicity of `sl (Fin m) K` for ALL `m ≥ 2` and `[CharZero K]`):** -/
theorem sl_isSimple {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin m) K) where
  non_abelian := fun hAb => by
    let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hbr : ⁅SpecialLinear.singleSubSingle i1 i0 (1 : K),
        SpecialLinear.single i1 i0 h01.symm (1 : K)⁆ = 0 := hAb.trivial _ _
    rw [sl_cartan_bracket_single i0 i1 h01] at hbr
    have hv := congrArg (fun M : SpecialLinear.sl (Fin m) K => M.val i1 i0) hbr
    change ((2 : K) • SpecialLinear.single i1 i0 h01.symm (1 : K)).val i1 i0 = 0 at hv
    rw [SetLike.val_smul, sl_single_val_K, Matrix.smul_apply, smul_eq_mul] at hv
    simp [Matrix.single] at hv
  eq_bot_or_eq_top := fun I => by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · obtain ⟨a, b, hab, hmem⟩ := sl_exists_root_mem_ideal hm I hI
      exact Or.inr (sl_ideal_eq_top_of_one_root hm I hab hmem)

/-- Exact root cardinality `|SLRootIdx m| = m * m - m`. -/
theorem card_slRootIdx (m : ℕ) : Fintype.card (SLRootIdx m) = m * m - m := by
  have heq : Fintype.card { p : Fin m × Fin m // p.1 = p.2 } = m :=
    (Fintype.card_congr
      (Equiv.mk (fun p : { p : Fin m × Fin m // p.1 = p.2 } => p.1.1)
        (fun a : Fin m => ⟨(a, a), rfl⟩)
        (fun ⟨⟨_, _⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab)) (fun _ => rfl))).trans
      (Fintype.card_fin m)
  have h := Fintype.card_subtype_compl (fun p : Fin m × Fin m => p.1 = p.2)
  simp only [Fintype.card_prod, Fintype.card_fin, heq] at h
  exact h

/-- **Headline Theorem 2 (Exact Dimension Formula over `ℚ` via `slBasis`):**
`Module.finrank ℚ (SpecialLinear.sl (Fin m) ℚ) = m ^ 2 - 1` for ALL `m ≥ 2` (`(m - 1) + m(m - 1)`). -/
theorem sl_finrank_eq (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℚ (SpecialLinear.sl (Fin m) ℚ) = m ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (slBasis m hm), Fintype.card_sum, Fintype.card_fin, card_slRootIdx]
  have h1 : m ≤ m * m := by nlinarith
  have h2 : 1 ≤ m ^ 2 := by nlinarith
  zify [show 1 ≤ m by omega, h1, h2]; ring

/-- **Field-General Dimension Formula:** `Module.finrank K (SpecialLinear.sl (Fin m) K) = m ^ 2 - 1`
over ANY field `K` and any `m ≥ 1`, via rank-nullity on `Matrix.traceLinearMap`. -/
theorem sl_finrank_eq_field {K : Type*} [Field K] (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (SpecialLinear.sl (Fin m) K) = m ^ 2 - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin m) K K) := fun c => by
    refine ⟨Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ c, ?_⟩
    change ∑ a : Fin m, Matrix.single (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩ c a a = c
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp [Matrix.single]
    · intro a _ ha; simp [Matrix.single, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin m) K K)
  have hrg : LinearMap.range (Matrix.traceLinearMap (Fin m) K K) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrg, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrk
  change Module.finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin m) K K)) = m ^ 2 - 1
  have hsq : m ^ 2 = m * m := sq m
  omega

/-- **Headline Theorem 3 (Exact Simple-Ideal Classification of `sl_m × sl_k` for ALL `m, k ≥ 2`):** -/
theorem sl_prod_simple_ideals_exact (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let L₁ := SpecialLinear.sl (Fin m) ℚ
    let L₂ := SpecialLinear.sl (Fin k) ℚ
    let L := L₁ × L₂
    let I₁ := fstIdeal ℚ L₁ L₂
    let I₂ := sndIdeal ℚ L₁ L₂
    LieAlgebra.IsKilling ℚ L ∧ Module.finrank ℚ L = m ^ 2 + k ^ 2 - 2 ∧
    killingOrthIdeal I₁ = I₂ ∧ IsCompl I₁ I₂ ∧ IsAtom I₁ ∧ IsAtom I₂ ∧
    LieAlgebra.IsSimple ℚ I₁ ∧ LieAlgebra.IsSimple ℚ I₂ ∧
    LieAlgebra.IsKilling ℚ I₁ ∧ LieAlgebra.IsKilling ℚ I₂ ∧
    (∀ I : LieIdeal ℚ L, IsAtom I ↔ I = I₁ ∨ I = I₂) := by
  intro L₁ L₂ L I₁ I₂
  have : LieAlgebra.IsKilling ℚ L₁ := sl_isKilling m hm
  have : LieAlgebra.IsKilling ℚ L₂ := sl_isKilling k hk
  have : LieAlgebra.IsSimple ℚ L₁ := sl_isSimple m hm
  have : LieAlgebra.IsSimple ℚ L₂ := sl_isSimple k hk
  have hKill : LieAlgebra.IsKilling ℚ L := prod_isKilling
  have hAtom1 : IsAtom I₁ := isAtom_fstIdeal_of_isSimple
  have hAtom2 : IsAtom I₂ := isAtom_sndIdeal_of_isSimple
  have hOrth : killingOrthIdeal I₁ = I₂ := killingOrthIdeal_fstIdeal
  have hClass : ∀ I : LieIdeal ℚ L, IsAtom I ↔ I = I₁ ∨ I = I₂ := fun I => by
    refine ⟨fun hI => ?_, fun h => h.elim (fun h1 => h1 ▸ hAtom1) (fun h2 => h2 ▸ hAtom2)⟩
    by_cases h1 : I = I₁
    · exact Or.inl h1
    · right
      have hle : I ≤ I₂ := by
        rw [← hOrth]; exact isKilling_simpleIdeal_le_killingOrthIdeal (I := ⟨I₁, hAtom1⟩)
          (J := ⟨I, hI⟩) (fun hEq => h1 (congrArg Subtype.val hEq).symm)
      exact (hAtom2.le_iff.mp hle).resolve_left hI.1
  have hDim : Module.finrank ℚ L = m ^ 2 + k ^ 2 - 2 := by
    rw [Module.finrank_prod, sl_finrank_eq m hm, sl_finrank_eq k hk]
    have hm1 : 1 ≤ m ^ 2 := by nlinarith
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    omega
  exact ⟨hKill, hDim, hOrth, isCompl_fstIdeal_sndIdeal, hAtom1, hAtom2,
    (isAtom_ideal_isSimple_and_isKilling I₁ hAtom1).1,
    (isAtom_ideal_isSimple_and_isKilling I₂ hAtom2).1,
    ideal_isKilling I₁, ideal_isKilling I₂, hClass⟩

/-- **Exact Cubic Anomaly Splitting for Any Representation of `sl_m × sl_k` (`m, k ≥ 2`):** -/
theorem sl_prod_cubic_anomaly_eq_zero_iff_factors (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : (SpecialLinear.sl (Fin m) ℚ × SpecialLinear.sl (Fin k) ℚ) →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ↔
      (∀ x y z : fstIdeal ℚ (SpecialLinear.sl (Fin m) ℚ) (SpecialLinear.sl (Fin k) ℚ),
        repSymCubicTraceK ℚ (ρ.comp (fstIdeal ℚ _ _).incl) x y z = 0) ∧
      (∀ x y z : sndIdeal ℚ (SpecialLinear.sl (Fin m) ℚ) (SpecialLinear.sl (Fin k) ℚ),
        repSymCubicTraceK ℚ (ρ.comp (sndIdeal ℚ _ _).incl) x y z = 0) := by
  have hspec := sl_prod_simple_ideals_exact m k hm hk
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ × SpecialLinear.sl (Fin k) ℚ) := hspec.1
  rw [isKilling_cubic_anomaly_eq_zero_iff_simple_ideals ρ]
  refine ⟨fun h => ⟨h ⟨_, hspec.2.2.2.2.1⟩, h ⟨_, hspec.2.2.2.2.2.1⟩⟩, fun ⟨h1, h2⟩ I => ?_⟩
  rcases (hspec.2.2.2.2.2.2.2.2.2.2 I.1).mp I.2 with hEq | hEq
  · intro x y z; exact h1 ⟨x.1, hEq ▸ x.2⟩ ⟨y.1, hEq ▸ y.2⟩ ⟨z.1, hEq ▸ z.2⟩
  · intro x y z; exact h2 ⟨x.1, hEq ▸ x.2⟩ ⟨y.1, hEq ▸ y.2⟩ ⟨z.1, hEq ▸ z.2⟩

/-- Concrete dimension table (`3, 8, 15, 24`) and gauge-product simple-ideal witnesses
(`SU(3)×SU(2)` [`11`], `SU(4)×SU(2)` [`18`], `SU(5)×SU(3)` [`32`]). -/
theorem sl_finrank_values_2_3_4_5 :
    Module.finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) = 3 ∧
    Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 ∧
    Module.finrank ℚ (SpecialLinear.sl (Fin 4) ℚ) = 15 ∧
    Module.finrank ℚ (SpecialLinear.sl (Fin 5) ℚ) = 24 :=
  ⟨sl_finrank_eq 2 (by decide), sl_finrank_eq 3 (by decide),
    sl_finrank_eq 4 (by decide), sl_finrank_eq 5 (by decide)⟩

theorem sl_prod_concrete_gauge_witnesses :
    (Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ × SpecialLinear.sl (Fin 2) ℚ) = 11 ∧
      ∀ I : LieIdeal ℚ (SpecialLinear.sl (Fin 3) ℚ × SpecialLinear.sl (Fin 2) ℚ),
        IsAtom I ↔ I = fstIdeal ℚ _ _ ∨ I = sndIdeal ℚ _ _) ∧
    (Module.finrank ℚ (SpecialLinear.sl (Fin 4) ℚ × SpecialLinear.sl (Fin 2) ℚ) = 18 ∧
      ∀ I : LieIdeal ℚ (SpecialLinear.sl (Fin 4) ℚ × SpecialLinear.sl (Fin 2) ℚ),
        IsAtom I ↔ I = fstIdeal ℚ _ _ ∨ I = sndIdeal ℚ _ _) ∧
    (Module.finrank ℚ (SpecialLinear.sl (Fin 5) ℚ × SpecialLinear.sl (Fin 3) ℚ) = 32 ∧
      ∀ I : LieIdeal ℚ (SpecialLinear.sl (Fin 5) ℚ × SpecialLinear.sl (Fin 3) ℚ),
        IsAtom I ↔ I = fstIdeal ℚ _ _ ∨ I = sndIdeal ℚ _ _) := by
  have h32 := sl_prod_simple_ideals_exact 3 2 (by decide) (by decide)
  have h42 := sl_prod_simple_ideals_exact 4 2 (by decide) (by decide)
  have h53 := sl_prod_simple_ideals_exact 5 3 (by decide) (by decide)
  exact ⟨⟨h32.2.1, h32.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h42.2.1, h42.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h53.2.1, h53.2.2.2.2.2.2.2.2.2.2⟩⟩

end SLSimplicityHeadlines
end EverythingIsALie.Lie.Algebras