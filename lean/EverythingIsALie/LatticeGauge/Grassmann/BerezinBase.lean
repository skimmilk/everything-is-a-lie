/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Grassmann Algebra: Base Construction

Constructs the finite-dimensional complex Grassmann (exterior) algebra
`Grassmann n := Finset (Fin n) → ℂ` on `n` anticommuting generators:

1. **Carrier & linear structure:** Subset-indexed basis `Finset (Fin n) → ℂ` with
   `AddCommGroup (Grassmann n)` and `Module ℂ (Grassmann n)`.
2. **Signed inversion parity (`invCount`, `wedgeSign`):** Exact cocycle identity
   `invCount_assoc` and swap identity `invCount_add_comm` for disjoint subsets.
3. **Exterior algebra structure:** Multiplication
   `(a * b) U = ∑ S ∈ U.powerset, wedgeSign S (U \ S) * a S * b (U \ S)`,
   `Ring (Grassmann n)`, and `Algebra ℂ (Grassmann n)`.
4. **Canonical basis & generators:** `monomial S`, `gen i`, ordered products `finProd`,
   `gen_mul_self`, `gen_mul_comm`, and `list_prod_gen_sort`.
-/

namespace EverythingIsALie.LatticeGauge.Grassmann

open scoped BigOperators

/-! ### 1. Carrier type, additive group, and complex vector space -/

set_option linter.dupNamespace false in
/-- The finite-dimensional complex Grassmann algebra on `n` generators, represented by its
coefficients on the canonical subset-indexed basis `Finset (Fin n)`. -/
def Grassmann (n : ℕ) : Type := Finset (Fin n) → ℂ

section Linear

variable {n : ℕ}

instance : AddCommGroup (Grassmann n) := Pi.addCommGroup

instance : Module ℂ (Grassmann n) := Pi.module _ _ _

@[ext]
theorem grassmann_ext {a b : Grassmann n} (h : ∀ S, a S = b S) : a = b := funext h

@[simp] theorem zero_apply (S : Finset (Fin n)) : (0 : Grassmann n) S = 0 := rfl
@[simp] theorem add_apply (a b : Grassmann n) (S : Finset (Fin n)) : (a + b) S = a S + b S := rfl
@[simp] theorem neg_apply (a : Grassmann n) (S : Finset (Fin n)) : (-a) S = -(a S) := rfl
@[simp] theorem sub_apply (a b : Grassmann n) (S : Finset (Fin n)) : (a - b) S = a S - b S := rfl
@[simp] theorem smul_apply (c : ℂ) (a : Grassmann n) (S : Finset (Fin n)) :
    (c • a) S = c * a S := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Grassmann n) (S : Finset (Fin n)) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Linear

/-! ### 2. Inversion count and exterior wedge sign -/

/-- Number of inverted pairs `(i, j) ∈ S × T` with `j < i`. -/
def invCount {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  S.sum fun i => (T.filter (· < i)).card

/-- Exterior multiplication sign `(-1)^{invCount S T}`. -/
def wedgeSign {n : ℕ} (S T : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ invCount S T

section WedgeSign

variable {n : ℕ}

@[simp]
theorem invCount_empty_left (T : Finset (Fin n)) : invCount ∅ T = 0 := by
  simp [invCount]

@[simp]
theorem invCount_empty_right (S : Finset (Fin n)) : invCount S ∅ = 0 := by
  simp [invCount]

theorem invCount_union_left {S₁ S₂ T : Finset (Fin n)} (h : Disjoint S₁ S₂) :
    invCount (S₁ ∪ S₂) T = invCount S₁ T + invCount S₂ T := by
  simp [invCount, Finset.sum_union h]

theorem invCount_union_right {S T₁ T₂ : Finset (Fin n)} (h : Disjoint T₁ T₂) :
    invCount S (T₁ ∪ T₂) = invCount S T₁ + invCount S T₂ := by
  unfold invCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Exact cocycle identity for `invCount` on pairwise disjoint subsets. -/
theorem invCount_assoc {S T R : Finset (Fin n)}
    (hST : Disjoint S T) (hTR : Disjoint T R) :
    invCount S T + invCount (S ∪ T) R = invCount S (T ∪ R) + invCount T R := by
  rw [invCount_union_left hST, invCount_union_right hTR]
  omega

/-- Double-counting swap identity for disjoint subsets. -/
theorem invCount_add_comm {S T : Finset (Fin n)} (hST : Disjoint S T) :
    invCount S T + invCount T S = S.card * T.card := by
  have hflip : invCount T S = S.sum fun i => (T.filter (i < ·)).card := by
    unfold invCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hflip]
  unfold invCount
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i ∈ S, (T.filter (· < i)).card + (T.filter (i < ·)).card = T.card := by
    intro i hi
    have hiT : i ∉ T := Finset.disjoint_left.mp hST hi
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        have hne : j ≠ i := fun h => hiT (h ▸ hj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hgt⟩
    · rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter] at hj₁ hj₂
      exact lt_asymm hj₁.2 hj₂.2
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]

@[simp]
theorem wedgeSign_empty_left (T : Finset (Fin n)) : wedgeSign ∅ T = 1 := by
  simp [wedgeSign]

@[simp]
theorem wedgeSign_empty_right (S : Finset (Fin n)) : wedgeSign S ∅ = 1 := by
  simp [wedgeSign]

@[simp]
theorem wedgeSign_mul_self (S T : Finset (Fin n)) : wedgeSign S T * wedgeSign S T = 1 := by
  rw [wedgeSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem wedgeSign_assoc {S T R : Finset (Fin n)}
    (hST : Disjoint S T) (hTR : Disjoint T R) :
    wedgeSign S T * wedgeSign (S ∪ T) R = wedgeSign S (T ∪ R) * wedgeSign T R := by
  simp only [wedgeSign, ← pow_add, invCount_assoc hST hTR]

theorem wedgeSign_comm {S T : Finset (Fin n)} (hST : Disjoint S T) :
    wedgeSign T S = (-1 : ℂ) ^ (S.card * T.card) * wedgeSign S T := by
  have h1 : wedgeSign S T * wedgeSign T S = (-1 : ℂ) ^ (S.card * T.card) := by
    rw [wedgeSign, wedgeSign, ← pow_add, invCount_add_comm hST]
  calc
    wedgeSign T S = (wedgeSign S T * wedgeSign S T) * wedgeSign T S := by
      rw [wedgeSign_mul_self, one_mul]
    _ = (wedgeSign S T * wedgeSign T S) * wedgeSign S T := by ring
    _ = (-1 : ℂ) ^ (S.card * T.card) * wedgeSign S T := by rw [h1]

end WedgeSign

/-! ### 3. Exterior multiplication, `Ring`, and `Algebra ℂ` -/

section AlgebraStruct

variable {n : ℕ}

instance : One (Grassmann n) where
  one := fun S => if S = ∅ then 1 else 0

instance : Mul (Grassmann n) where
  mul a b := fun U => ∑ S ∈ U.powerset, wedgeSign S (U \ S) * a S * b (U \ S)

theorem one_apply (S : Finset (Fin n)) :
    (1 : Grassmann n) S = if S = ∅ then 1 else 0 := rfl

@[simp] theorem one_apply_empty : (1 : Grassmann n) ∅ = 1 := rfl

@[simp]
theorem one_apply_ne {S : Finset (Fin n)} (h : S ≠ ∅) : (1 : Grassmann n) S = 0 := by
  simp [one_apply, h]

theorem mul_apply (a b : Grassmann n) (U : Finset (Fin n)) :
    (a * b) U = ∑ S ∈ U.powerset, wedgeSign S (U \ S) * a S * b (U \ S) := rfl

private theorem mul_assoc_aux (a b c : Grassmann n) : (a * b) * c = a * (b * c) := by
  ext U
  simp only [mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with | mk W₁ S₁ =>
    cases p₂ with | mk W₂ S₂ =>
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsdiff⟩
    have hW : W₁ = W₂ := by
      rw [← Finset.union_sdiff_of_subset hp₁.2, hsdiff, Finset.union_sdiff_of_subset hp₂.2]
    subst hW
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 :=
        disjoint_sdiff_self_right.mono_right hq.2
      simp [Finset.union_sdiff_cancel_left hdisj]
  · intro p hp
    rcases p with ⟨W, S⟩
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hSW : S ⊆ W := hp.2
    have hWU : W ⊆ U := hp.1
    have hdisjST : Disjoint S (W \ S) := Finset.disjoint_sdiff
    have hdisjTR : Disjoint (W \ S) (U \ W) :=
      Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
    have hST : S ∪ (W \ S) = W := Finset.union_sdiff_of_subset hSW
    have hR : (U \ S) \ (W \ S) = U \ W := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxU, hxS⟩, hnot⟩
        exact ⟨hxU, fun hxW => hnot ⟨hxW, hxS⟩⟩
      · rintro ⟨hxU, hxW⟩
        exact ⟨⟨hxU, fun hxS => hxW (hSW hxS)⟩, fun ⟨h, _⟩ => hxW h⟩
    have hTR : (W \ S) ∪ (U \ W) = U \ S := by
      rw [← hR]
      exact Finset.union_sdiff_of_subset (Finset.sdiff_subset_sdiff hWU subset_rfl)
    have hsign := wedgeSign_assoc hdisjST hdisjTR
    rw [hST, hTR] at hsign
    dsimp only
    rw [hR]
    calc
      wedgeSign W (U \ W) * (wedgeSign S (W \ S) * a S * b (W \ S)) * c (U \ W)
          = (wedgeSign S (W \ S) * wedgeSign W (U \ W)) * a S * b (W \ S) * c (U \ W) := by ring
      _ = (wedgeSign S (U \ S) * wedgeSign (W \ S) (U \ W)) * a S * b (W \ S) * c (U \ W) := by
            rw [hsign]
      _ = wedgeSign S (U \ S) * a S * (wedgeSign (W \ S) (U \ W) * b (W \ S) * c (U \ W)) := by
            ring

private theorem one_mul_aux (a : Grassmann n) : 1 * a = a := by
  ext U
  rw [mul_apply, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [hS]
  · intro h; exact absurd (Finset.empty_mem_powerset U) h

private theorem mul_one_aux (a : Grassmann n) : a * 1 = a := by
  ext U
  rw [mul_apply, Finset.sum_eq_single U]
  · simp [one_apply]
  · intro S hS hne
    have hsdiff : U \ S ≠ ∅ := by
      intro hempty
      have hUS : U ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hUS)
    simp [hsdiff]
  · intro h; exact absurd (Finset.mem_powerset_self U) h

instance : Ring (Grassmann n) where
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  left_distrib a b c := by
    ext U; simp only [mul_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  right_distrib a b c := by
    ext U; simp only [mul_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  zero_mul a := by ext U; simp [mul_apply]
  mul_zero a := by ext U; simp [mul_apply]

instance : Algebra ℂ (Grassmann n) :=
  Algebra.ofModule
    (fun c a b => by
      ext U; simp only [mul_apply, smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring)
    (fun c a b => by
      ext U; simp only [mul_apply, smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring)

@[simp]
theorem algebraMap_apply (c : ℂ) (S : Finset (Fin n)) :
    (algebraMap ℂ (Grassmann n) c) S = if S = ∅ then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]
  split_ifs <;> simp

end AlgebraStruct

/-! ### 4. Canonical monomials, generators, and ordered products -/

/-- Canonical basis monomial `θ_{i₁} ∧ ⋯ ∧ θ_{i_k}` indexed by `S : Finset (Fin n)`. -/
def monomial {n : ℕ} (S : Finset (Fin n)) : Grassmann n :=
  fun T => if T = S then 1 else 0

/-- The `i`-th Grassmann generator `θ_i`. -/
def gen {n : ℕ} (i : Fin n) : Grassmann n :=
  monomial {i}

/-- Ordered product `f 0 * f 1 * ⋯ * f (k - 1)` in any monoid. -/
def finProd {R : Type*} [Monoid R] {k : ℕ} (f : Fin k → R) : R :=
  ((List.finRange k).map f).prod

section Monomials

variable {n : ℕ}

@[simp]
theorem monomial_apply (S T : Finset (Fin n)) :
    monomial S T = if T = S then 1 else 0 := rfl

@[simp]
theorem monomial_empty : monomial (∅ : Finset (Fin n)) = 1 := by
  ext T; rfl

theorem eq_sum_monomial (a : Grassmann n) :
    a = ∑ S : Finset (Fin n), a S • monomial S := by
  ext U
  simp only [sum_apply, smul_apply, monomial_apply]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S _ hS; simp [Ne.symm hS]
  · intro h; simp at h

theorem monomial_mul_monomial (S T : Finset (Fin n)) :
    monomial S * monomial T =
      if Disjoint S T then wedgeSign S T • monomial (S ∪ T) else 0 := by
  ext U
  rw [mul_apply]
  by_cases hST : Disjoint S T
  · simp only [hST, ↓reduceIte, smul_apply, monomial_apply]
    by_cases hU : U = S ∪ T
    · subst hU
      rw [Finset.sum_eq_single S]
      · simp [Finset.union_sdiff_cancel_left hST]
      · intro A _ hA; simp [hA]
      · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h
    · simp only [hU, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun A hA => ?_
      by_cases hAS : A = S
      · subst hAS
        have hne : U \ A ≠ T := by
          intro hEq
          apply hU
          rw [← hEq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)]
        simp [hne]
      · simp [hAS]
  · simp only [hST, ↓reduceIte, zero_apply]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAS : A = S
    · subst hAS
      have hne : U \ A ≠ T := by
        intro hEq
        exact hST (hEq ▸ Finset.disjoint_sdiff)
      simp [hne]
    · simp [hAS]

@[simp]
theorem gen_mul_self (i : Fin n) : gen i * gen i = 0 := by
  simp [gen, monomial_mul_monomial]

theorem gen_mul_comm (i j : Fin n) : gen i * gen j = -(gen j * gen i) := by
  by_cases hij : i = j
  · subst hij; simp
  · have hdisj : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hij
    have hdisj' : Disjoint ({j} : Finset (Fin n)) {i} := hdisj.symm
    simp only [gen, monomial_mul_monomial, hdisj, hdisj', ↓reduceIte]
    rw [Finset.union_comm {j} {i}, wedgeSign_comm hdisj]
    simp

@[simp]
theorem gen_apply_empty (i : Fin n) : gen i ∅ = 0 := by
  simp [gen, monomial_apply]

theorem list_prod_gen_of_pairwise_lt :
    ∀ (L : List (Fin n)), L.Pairwise (· < ·) → (L.map gen).prod = monomial L.toFinset
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rcases h with ⟨ha, hl⟩
    simp only [List.map_cons, List.prod_cons, list_prod_gen_of_pairwise_lt l hl]
    have hnotmem : a ∉ l.toFinset := by
      intro hm
      exact lt_irrefl a (ha a (List.mem_toFinset.mp hm))
    have hdisj : Disjoint ({a} : Finset (Fin n)) l.toFinset :=
      Finset.disjoint_singleton_left.mpr hnotmem
    have hinv : invCount {a} l.toFinset = 0 := by
      simp only [invCount, Finset.sum_singleton, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      exact not_lt.mpr (le_of_lt (ha x (List.mem_toFinset.mp hx)))
    rw [gen, monomial_mul_monomial, if_pos hdisj, wedgeSign, hinv, pow_zero, one_smul]
    congr 1
    ext x
    simp

/-- Ordered product of generators over a subset equals its canonical basis monomial. -/
theorem list_prod_gen_sort (S : Finset (Fin n)) :
    ((S.sort (· ≤ ·)).map gen).prod = monomial S := by
  have hlt : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  rw [list_prod_gen_of_pairwise_lt _ hlt]
  congr 1
  ext x
  simp

theorem finProd_gen : finProd (gen : Fin n → Grassmann n) = monomial Finset.univ := by
  have hlt : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_lt_finRange n
  rw [finProd, list_prod_gen_of_pairwise_lt _ hlt]
  congr 1
  ext x
  simp

end Monomials

end EverythingIsALie.LatticeGauge.Grassmann
