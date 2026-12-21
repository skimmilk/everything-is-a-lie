/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.BerezinBase
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Grassmann Grading, Even Centrality, Nilpotency, and Exponential

Builds on `GrassmannBerezinBase.lean` to establish:

1. **Parity grading & centrality:** `IsEven`, `IsOdd`, centrality of the even subalgebra
   (`IsEven.mul_comm`), and anticommutativity/square-zero for odd elements.
2. **Degree bounds & exact nilpotency:** `HasMaxDeg`, `pow_apply_eq_zero_of_card_lt`, and
   `pow_succ_eq_zero_of_empty : x ∅ = 0 → x ^ (n + 1) = 0`.
3. **Grassmann exponential (`gExp`):** `gExp_zero`, `gExp_of_sq_zero`, `gExp_add` for commuting
   zero-constant elements, `gExp_list_sum_even`, and `map_gExp`.
4. **Ordered-product identities:** `finProd_one_add`, `finProd_one_add_ite`, and the odd
   interleaving formula `finProd_mul_interleave`.
-/

namespace EverythingIsALie.LatticeGauge.Grassmann

open scoped BigOperators

/-! ### 1. Parity, even centrality, and odd anticommutativity -/

/-- Homogeneous even elements of `Grassmann n` (zero on all odd-cardinality subsets). -/
def IsEven {n : ℕ} (a : Grassmann n) : Prop :=
  ∀ S : Finset (Fin n), Odd S.card → a S = 0

/-- Homogeneous odd elements of `Grassmann n` (zero on all even-cardinality subsets). -/
def IsOdd {n : ℕ} (a : Grassmann n) : Prop :=
  ∀ S : Finset (Fin n), Even S.card → a S = 0

/-- Maximum degree bound: `a` is supported on subsets of cardinality at most `d`. -/
def HasMaxDeg {n : ℕ} (d : ℕ) (a : Grassmann n) : Prop :=
  ∀ U : Finset (Fin n), d < U.card → a U = 0

section Grading

variable {n : ℕ}

theorem isEven_zero : IsEven (0 : Grassmann n) := fun _ _ => rfl

theorem isEven_one : IsEven (1 : Grassmann n) := by
  intro S hS
  have hne : S ≠ ∅ := by
    rintro rfl
    exact Nat.not_odd_iff_even.mpr Even.zero hS
  simp [hne]

theorem IsEven.add {a b : Grassmann n} (ha : IsEven a) (hb : IsEven b) : IsEven (a + b) :=
  fun S hS => by simp [ha S hS, hb S hS]

theorem IsEven.neg {a : Grassmann n} (ha : IsEven a) : IsEven (-a) :=
  fun S hS => by simp [ha S hS]

theorem IsEven.smul {a : Grassmann n} (c : ℂ) (ha : IsEven a) : IsEven (c • a) :=
  fun S hS => by simp [ha S hS]

theorem IsEven.sum {ι : Type*} {s : Finset ι} {f : ι → Grassmann n}
    (hf : ∀ i ∈ s, IsEven (f i)) : IsEven (∑ i ∈ s, f i) := by
  intro S hS
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S hS

/-- **Even-subalgebra centrality:** every even element commutes with every element of `Grassmann n`. -/
theorem IsEven.mul_comm {a : Grassmann n} (ha : IsEven a) (b : Grassmann n) :
    a * b = b * a := by
  ext U
  simp only [mul_apply]
  refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁), hEq,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)]
  · intro T hT
    exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro S hS
    have hSU := Finset.mem_powerset.mp hS
    rw [Finset.sdiff_sdiff_eq_self hSU]
    by_cases haS : a S = 0
    · simp [haS]
    · have hev : Even S.card := by
        by_contra h
        exact haS (ha S (Nat.not_even_iff_odd.mp h))
      rw [wedgeSign_comm Finset.disjoint_sdiff, (hev.mul_right _).neg_one_pow, one_mul]
      ring

theorem IsEven.commute {a : Grassmann n} (ha : IsEven a) (b : Grassmann n) :
    Commute a b := ha.mul_comm b

theorem isOdd_gen (i : Fin n) : IsOdd (gen i) := by
  intro S hS
  by_cases h : S = {i}
  · subst h; simp at hS
  · simp [gen, monomial_apply, h]

theorem IsOdd.add {a b : Grassmann n} (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a + b) :=
  fun S hS => by simp [ha S hS, hb S hS]

theorem IsOdd.sub {a b : Grassmann n} (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a - b) :=
  fun S hS => by simp [ha S hS, hb S hS]

theorem IsOdd.neg {a : Grassmann n} (ha : IsOdd a) : IsOdd (-a) :=
  fun S hS => by simp [ha S hS]

theorem IsOdd.smul {a : Grassmann n} (c : ℂ) (ha : IsOdd a) : IsOdd (c • a) :=
  fun S hS => by simp [ha S hS]

theorem IsOdd.sum {ι : Type*} {s : Finset ι} {f : ι → Grassmann n}
    (hf : ∀ i ∈ s, IsOdd (f i)) : IsOdd (∑ i ∈ s, f i) := by
  intro S hS
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S hS

theorem IsOdd.mul_comm_neg {a b : Grassmann n} (ha : IsOdd a) (hb : IsOdd b) :
    a * b = -(b * a) := by
  ext U
  simp only [mul_apply, neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
  · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁), hEq,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)]
  · intro T hT
    exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro S hS
    have hSU := Finset.mem_powerset.mp hS
    rw [Finset.sdiff_sdiff_eq_self hSU]
    by_cases haS : a S = 0
    · simp [haS]
    · by_cases hbT : b (U \ S) = 0
      · simp [hbT]
      · have hoddA : Odd S.card := Nat.not_even_iff_odd.mp fun h => haS (ha S h)
        have hoddB : Odd (U \ S).card := Nat.not_even_iff_odd.mp fun h => hbT (hb (U \ S) h)
        rw [wedgeSign_comm Finset.disjoint_sdiff, (hoddA.mul hoddB).neg_one_pow]
        ring

theorem IsOdd.mul_self_eq_zero {a : Grassmann n} (ha : IsOdd a) : a * a = 0 := by
  have h := ha.mul_comm_neg ha
  ext U
  have hU := congr_fun h U
  simp only [neg_apply, zero_apply] at hU ⊢
  have h2 : (2 : ℂ) * (a * a) U = 0 := by
    calc (2 : ℂ) * (a * a) U = (a * a) U + (a * a) U := by ring
      _ = -(a * a) U + (a * a) U := by rw [← hU]
      _ = 0 := by ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem IsOdd.mul_isOdd_isEven {a b : Grassmann n} (ha : IsOdd a) (hb : IsOdd b) :
    IsEven (a * b) := by
  intro U hU
  rw [mul_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card + (U \ S).card = U.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rcases Nat.even_or_odd S.card with hSe | hSo
  · simp [ha S hSe]
  · have hTe : Even (U \ S).card := by
      rcases hU with ⟨k, hk⟩
      rcases hSo with ⟨j, hj⟩
      refine ⟨k - j, ?_⟩
      omega
    simp [hb (U \ S) hTe]

theorem isEven_gen_mul_gen (i j : Fin n) : IsEven (gen i * gen j) :=
  (isOdd_gen i).mul_isOdd_isEven (isOdd_gen j)

theorem IsOdd.apply_empty {a : Grassmann n} (ha : IsOdd a) : a ∅ = 0 :=
  ha ∅ Even.zero

theorem mul_apply_empty {a b : Grassmann n} (ha : a ∅ = 0) : (a * b) ∅ = 0 := by
  simp [mul_apply, ha]

theorem mul_apply_empty_right {a b : Grassmann n} (hb : b ∅ = 0) : (a * b) ∅ = 0 := by
  simp [mul_apply, hb]

/-! ### 2. Degree bounds and exact nilpotency -/

theorem hasMaxDeg_one : HasMaxDeg 0 (1 : Grassmann n) := by
  intro U hU
  have hne : U ≠ ∅ := by rintro rfl; simp at hU
  simp [hne]

theorem hasMaxDeg_gen (i : Fin n) : HasMaxDeg 1 (gen i) := by
  intro U hU
  have hne : U ≠ {i} := by rintro rfl; simp at hU
  simp [gen, monomial_apply, hne]

theorem HasMaxDeg.add {d : ℕ} {a b : Grassmann n} (ha : HasMaxDeg d a) (hb : HasMaxDeg d b) :
    HasMaxDeg d (a + b) := fun U hU => by simp [ha U hU, hb U hU]

theorem HasMaxDeg.sub {d : ℕ} {a b : Grassmann n} (ha : HasMaxDeg d a) (hb : HasMaxDeg d b) :
    HasMaxDeg d (a - b) := fun U hU => by simp [ha U hU, hb U hU]

theorem HasMaxDeg.smul {d : ℕ} {a : Grassmann n} (c : ℂ) (ha : HasMaxDeg d a) :
    HasMaxDeg d (c • a) := fun U hU => by simp [ha U hU]

theorem HasMaxDeg.sum {ι : Type*} {s : Finset ι} {d : ℕ} {f : ι → Grassmann n}
    (hf : ∀ i ∈ s, HasMaxDeg d (f i)) : HasMaxDeg d (∑ i ∈ s, f i) := by
  intro U hU
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi U hU

theorem HasMaxDeg.mul {d₁ d₂ : ℕ} {a b : Grassmann n}
    (ha : HasMaxDeg d₁ a) (hb : HasMaxDeg d₂ b) : HasMaxDeg (d₁ + d₂) (a * b) := by
  intro U hU
  rw [mul_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card + (U \ S).card = U.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  by_cases h1 : d₁ < S.card
  · simp [ha S h1]
  · have h2 : d₂ < (U \ S).card := by omega
    simp [hb (U \ S) h2]

theorem hasMaxDeg_list_prod {d : ℕ} :
    ∀ (L : List (Grassmann n)), (∀ x ∈ L, HasMaxDeg d x) → HasMaxDeg (L.length * d) L.prod
  | [], _ => by simpa using hasMaxDeg_one
  | x :: l, h => by
    simp only [List.length_cons, List.prod_cons]
    have hx := h x (List.mem_cons_self ..)
    have hl := hasMaxDeg_list_prod l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hmul := hx.mul hl
    have hlen : d + l.length * d = (l.length + 1) * d := by ring
    rwa [hlen] at hmul

/-- Degree lower bound for powers of zero-constant elements. -/
theorem pow_apply_eq_zero_of_card_lt {x : Grassmann n} (hx : x ∅ = 0) :
    ∀ k (U : Finset (Fin n)), U.card < k → (x ^ k) U = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, U, h => by
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hSU : S = U
    · subst hSU; simp [hx]
    · have hss : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hSU⟩
      have hlt : S.card < k := by
        have := Finset.card_lt_card hss
        omega
      simp [pow_apply_eq_zero_of_card_lt hx k S hlt]

/-- **Exact nilpotency:** every zero-constant element of `Grassmann n` satisfies `x ^ (n + 1) = 0`. -/
theorem pow_succ_eq_zero_of_empty {x : Grassmann n} (hx : x ∅ = 0) :
    x ^ (n + 1) = 0 := by
  ext U
  have hlt : U.card < n + 1 :=
    Nat.lt_succ_of_le (le_trans (Finset.card_le_univ U) (by simp))
  exact pow_apply_eq_zero_of_card_lt hx (n + 1) U hlt

theorem pow_eq_zero_of_gt {x : Grassmann n} (hx : x ∅ = 0) {k : ℕ} (hk : n < k) :
    x ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_succ_eq_zero_of_empty hx, zero_mul]

theorem pow_mul_pow_eq_zero {x y : Grassmann n} (hx : x ∅ = 0) (hy : y ∅ = 0)
    {j l : ℕ} (hjl : n < j + l) : x ^ j * y ^ l = 0 := by
  ext U
  rw [mul_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card + (U \ S).card = U.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  have hU : U.card ≤ n := le_trans (Finset.card_le_univ U) (by simp)
  by_cases h1 : S.card < j
  · simp [pow_apply_eq_zero_of_card_lt hx j S h1]
  · have h2 : (U \ S).card < l := by omega
    simp [pow_apply_eq_zero_of_card_lt hy l (U \ S) h2]

end Grading

/-! ### 3. Grassmann exponential `gExp` -/

/-- Exact finite-order exponential on `Grassmann n`. -/
noncomputable def gExp {n : ℕ} (x : Grassmann n) : Grassmann n :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • x ^ k

section GExp

variable {n : ℕ}

@[simp]
theorem gExp_zero : gExp (0 : Grassmann n) = 1 := by
  rw [gExp, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; simp at h

theorem gExp_of_sq_zero {x : Grassmann n} (hsq : x * x = 0) : gExp x = 1 + x := by
  have hx0 : x ∅ = 0 := by
    have h0 := congr_fun hsq ∅
    simp [mul_apply] at h0
    exact h0
  rcases n with _ | m
  · have hx : x = 0 := by
      ext S
      have : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst this; exact hx0
    subst hx; simp
  · rw [gExp, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∀ k ∈ Finset.range m,
        (((k + 1 + 1).factorial : ℂ)⁻¹) • x ^ (k + 1 + 1) = 0 := by
      intro k _
      have hpow : x ^ (k + 1 + 1) = 0 := by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add, pow_two, hsq, mul_zero]
      simp [hpow]
    rw [Finset.sum_eq_zero hrest]
    simp [add_comm]

/-- **Exponential addition law** for commuting zero-constant elements of `Grassmann n`. -/
theorem gExp_add {x y : Grassmann n} (hx : x ∅ = 0) (hy : y ∅ = 0) (hcomm : x * y = y * x) :
    gExp (x + y) = gExp x * gExp y := by
  have hc : Commute x y := hcomm
  have hlhs : gExp (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (k + 1),
          ((j.factorial : ℂ)⁻¹ • x ^ j) * (((k - j).factorial : ℂ)⁻¹ • y ^ (k - j)) := by
    rw [gExp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Commute.add_pow hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfac : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkjf : ((k - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hcoeff : ((k.factorial : ℂ)⁻¹) * (k.choose j : ℂ) =
        (j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹ := by
      field_simp
      rw [← hfac]
    rw [smul_mul_smul_comm, ← hcoeff, mul_smul]
    have hnat : (x ^ j * y ^ (k - j)) * ↑(k.choose j) = (k.choose j : ℂ) • (x ^ j * y ^ (k - j)) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
    rw [hnat]
  rw [hlhs, gExp, gExp, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    cases p₁ with | mk k₁ j₁ =>
    cases p₂ with | mk k₂ j₂ =>
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  · intro q hq hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hsum : q.1 + q.2 < n + 1 := by
      by_contra hgt
      push Not at hgt
      apply hne
      rw [smul_mul_smul_comm, pow_mul_pow_eq_zero hx hy hgt, smul_zero]
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simpa [Nat.add_sub_cancel_left] using hne
    · simp
  · intro p _ _
    rfl

theorem gExp_list_sum_even :
    ∀ (L : List (Grassmann n)), (∀ x ∈ L, IsEven x ∧ x ∅ = 0) →
      gExp L.sum = (L.map gExp).prod
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have hl : ∀ y ∈ l, IsEven y ∧ y ∅ = 0 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hlsum0 : l.sum ∅ = 0 := by
      clear hx h
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.sum_cons, add_apply]
        rw [(hl a (List.mem_cons_self ..)).2, ih fun y hy => hl y (List.mem_cons_of_mem _ hy),
          add_zero]
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    rw [gExp_add hx.2 hlsum0 (hx.1.mul_comm _), gExp_list_sum_even l hl]

theorem gExp_sum_even {k : ℕ} (f : Fin k → Grassmann n)
    (hf : ∀ i, IsEven (f i) ∧ f i ∅ = 0) :
    gExp (∑ i : Fin k, f i) = finProd (fun i => gExp (f i)) := by
  have hsum : (∑ i : Fin k, f i) = ((List.finRange k).map f).sum := by
    have huniv : (List.finRange k).toFinset = Finset.univ := by ext x; simp
    rw [← huniv, List.sum_toFinset _ (List.nodup_finRange k)]
  have hpred : ∀ x ∈ (List.finRange k).map f, IsEven x ∧ x ∅ = 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact hf i
  rw [hsum, gExp_list_sum_even _ hpred]
  simp [finProd, List.map_map, Function.comp_def]

theorem map_gExp {m : ℕ} (hmn : m ≤ n) (φ : Grassmann m →ₐ[ℂ] Grassmann n)
    {x : Grassmann m} (hx : x ∅ = 0) :
    φ (gExp x) = gExp (φ x) := by
  rw [gExp, gExp, map_sum]
  simp_rw [map_smul, map_pow]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hk => ?_
  have hgt : m < k := by
    simp only [Finset.mem_range, not_lt] at hk
    exact hk
  rw [← map_pow, pow_eq_zero_of_gt hx hgt, map_zero, smul_zero]

end GExp

/-! ### 4. Ordered-product expansions and odd interleaving -/

private theorem list_prod_one_add {R : Type*} [Ring R] {α : Type*} [DecidableEq α] (f : α → R) :
    ∀ (L : List α), L.Nodup →
      (L.map fun i => 1 + f i).prod =
        ∑ S ∈ L.toFinset.powerset, ((L.filter (· ∈ S)).map f).prod
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ t.toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.prod_cons, list_prod_one_add f t hnd.2, List.toFinset_cons]
    rw [add_mul, one_mul, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha_not (Finset.mem_powerset.mp hS h)
        simp [haS]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hfilt : t.filter (· ∈ insert a S) = t.filter (· ∈ S) := by
            refine List.filter_congr fun x hx => ?_
            have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
            simp [hxa]
          rw [List.filter_cons, if_pos (by simp), hfilt, List.map_cons, List.prod_cons]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h => ha_not (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha_not (Finset.mem_powerset.mp hS₂ h)
          have := congr_arg (fun U => U.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      rcases Finset.mem_image.mp hU₂ with ⟨S, _, rfl⟩
      exact ha_not (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a S))

theorem finRange_filter_eq_sort {k : ℕ} (S : Finset (Fin k)) :
    (List.finRange k).filter (· ∈ S) = S.sort (· ≤ ·) := by
  have hp : ((List.finRange k).filter (· ∈ S)).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange k).imp le_of_lt).filter _
  have hnd : ((List.finRange k).filter (· ∈ S)).Nodup :=
    (List.nodup_finRange k).filter _
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hp (S.pairwise_sort (· ≤ ·))
    ((List.perm_ext_iff_of_nodup hnd (S.sort_nodup (· ≤ ·))).mpr fun x => by simp)

/-- Expansion of `∏_{i < k} (1 + f i)` as a sum over all subsets `S ⊆ Fin k`. -/
theorem finProd_one_add {R : Type*} [Ring R] {k : ℕ} (f : Fin k → R) :
    finProd (fun i : Fin k => 1 + f i) =
      ∑ S : Finset (Fin k), ((S.sort (· ≤ ·)).map f).prod := by
  rw [finProd, list_prod_one_add f (List.finRange k) (List.nodup_finRange k)]
  have huniv : (List.finRange k).toFinset.powerset = Finset.univ := by
    ext S; simp
  rw [huniv]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [finRange_filter_eq_sort]

/-- Subset-masked expansion of `∏_{i ∈ T} (1 + f i)` in any ring. -/
theorem finProd_one_add_ite {R : Type*} [Ring R] {k : ℕ} (f : Fin k → R) (T : Finset (Fin k)) :
    finProd (fun i : Fin k => if i ∈ T then 1 + f i else 1) =
      ∑ S ∈ T.powerset, ((S.sort (· ≤ ·)).map f).prod := by
  have hfn : (fun i : Fin k => if i ∈ T then 1 + f i else 1) =
      fun i : Fin k => 1 + (if i ∈ T then f i else 0) := by
    ext i; split_ifs <;> simp
  rw [hfn, finProd_one_add]
  trans ∑ S ∈ T.powerset, ((S.sort (· ≤ ·)).map fun i => if i ∈ T then f i else 0).prod
  · symm
    refine Finset.sum_subset (Finset.subset_univ T.powerset) fun S _ hS => ?_
    have hnot : ¬ S ⊆ T := by simpa [Finset.mem_powerset] using hS
    obtain ⟨a, haS, haT⟩ := Finset.not_subset.mp hnot
    have hzero : (0 : R) ∈ (S.sort (· ≤ ·)).map (fun i => if i ∈ T then f i else 0) :=
      List.mem_map.mpr ⟨a, by simpa using haS, by simp [haT]⟩
    exact List.prod_eq_zero hzero
  · refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hiT : i ∈ T := Finset.mem_powerset.mp hS (by simpa using hi)
    simp [hiT]

private theorem odd_mul_list_prod {n : ℕ} {a : Grassmann n} (ha : IsOdd a) :
    ∀ (L : List (Grassmann n)), (∀ x ∈ L, IsOdd x) →
      L.prod * a = (-1 : ℂ) ^ L.length • (a * L.prod)
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have hl := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.prod_cons, List.length_cons]
    rw [mul_assoc, odd_mul_list_prod ha l hl, mul_smul_comm, ← mul_assoc,
      hx.mul_comm_neg ha, neg_mul, mul_assoc, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Interleaving identity for paired odd elements:
`∏_{i < N} (a_i * b_i) = (-1)^{N(N-1)/2} • (∏_i a_i) * (∏_i b_i)`. -/
theorem finProd_mul_interleave {n : ℕ} :
    ∀ (N : ℕ) (a b : Fin N → Grassmann n), (∀ i, IsOdd (a i)) → (∀ i, IsOdd (b i)) →
      finProd (fun i => a i * b i) =
        (-1 : ℂ) ^ (N * (N - 1) / 2) • (finProd a * finProd b)
  | 0, _, _, _, _ => by simp [finProd]
  | k + 1, a, b, ha, hb => by
    have hfin : ∀ (f : Fin (k + 1) → Grassmann n),
        finProd f = f 0 * finProd (fun i : Fin k => f i.succ) := fun f => by
      simp [finProd, List.finRange_succ, List.map_map, Function.comp_def]
    rw [hfin (fun i => a i * b i), hfin a, hfin b]
    rw [finProd_mul_interleave k (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ)]
    have hswap : b 0 * finProd (fun i : Fin k => a i.succ) =
        (-1 : ℂ) ^ k • (finProd (fun i : Fin k => a i.succ) * b 0) := by
      have h := odd_mul_list_prod (hb 0) ((List.finRange k).map fun i => a i.succ)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact ha i.succ)
      have hlen : ((List.finRange k).map fun i => a i.succ).length = k := by simp
      rw [hlen] at h
      change (finProd fun i : Fin k => a i.succ) * b 0 =
        (-1 : ℂ) ^ k • (b 0 * finProd fun i : Fin k => a i.succ) at h
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        b 0 * finProd (fun i : Fin k => a i.succ)
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) • (b 0 * finProd (fun i : Fin k => a i.succ)) := by
              rw [hsq, one_smul]
        _ = (-1 : ℂ) ^ k • ((-1 : ℂ) ^ k • (b 0 * finProd (fun i : Fin k => a i.succ))) := by
              rw [mul_smul]
        _ = (-1 : ℂ) ^ k • (finProd (fun i : Fin k => a i.succ) * b 0) := by
              rw [← h]
    have hexp : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      rcases k with _ | m
      · rfl
      · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub]
        have h1 : (m + 1) * m = 2 * ((m + 1) * m / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd).symm
        have h2 : (m + 1 + 1) * (m + 1) = 2 * ((m + 1 + 1) * (m + 1) / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1 + 1)).two_dvd).symm
        have h3 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        omega
    calc
      (a 0 * b 0) * ((-1 : ℂ) ^ (k * (k - 1) / 2) •
          (finProd (fun i => a i.succ) * finProd (fun i => b i.succ)))
          = (-1 : ℂ) ^ (k * (k - 1) / 2) •
              (a 0 * ((b 0 * finProd (fun i => a i.succ)) * finProd (fun i => b i.succ))) := by
            rw [mul_smul_comm]; simp [mul_assoc]
      _ = (-1 : ℂ) ^ (k * (k - 1) / 2) •
            ((-1 : ℂ) ^ k •
              (a 0 * (finProd (fun i => a i.succ) * (b 0 * finProd (fun i => b i.succ))))) := by
            rw [hswap, smul_mul_assoc, mul_smul_comm]; simp [mul_assoc]
      _ = (-1 : ℂ) ^ ((k + 1) * k / 2) •
            ((a 0 * finProd (fun i => a i.succ)) * (b 0 * finProd (fun i => b i.succ))) := by
            rw [smul_smul, ← pow_add, hexp]; simp [mul_assoc]

end EverythingIsALie.LatticeGauge.Grassmann
