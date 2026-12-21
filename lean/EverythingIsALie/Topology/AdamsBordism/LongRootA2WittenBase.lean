/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Killing–Cartan Root Systems, Weyl Reflections, and the Long-Root `A₂` Dichotomy

Proves from first principles across the entire Killing–Cartan classification
(`A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`):

- Constructs the Killing–Cartan Cartan matrix `cartanEntry g i j`, root-length normalization
  `simpleRootNormSq g i`, symmetric Gram form `rootInner g`, simple Weyl reflections
  `simpleRefl g k`, and the Weyl orbit of long simple roots `IsLongRoot g`.
- Defines `HasLongRootA2 g` as the existence of two long roots `α, β` with
  `2 ⟨α, β⟩ = -‖long‖²` (equivalently `⟨α, β^∨⟩ = -1` and `⟨β, α^∨⟩ = -1`), forming an `A₂`
  root subsystem of Dynkin embedding index `1`.
- Witnesses `HasLongRootA2 g` via adjacent long simple roots for
  `A_{n ≥ 2}, B_{n ≥ 3}, D_{n ≥ 4}, F₄, E₆, E₇, E₈`, and via `α₂` and `s₁(α₂) = 3α₁ + α₂` for `G₂`.
- Proves `¬ HasLongRootA2 g` for `A₁ = SU(2)`, `B₂ = Spin(5) ≅ Sp(2)`, and `C_n = Sp(n)` (`n ≥ 3`)
  via explicit Euclidean isometries sending every long root to `±2 e_m` (or `±e_0`).
-/

namespace EverythingIsALie.Topology
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
/-- Adjacency predicate for the `D_n` Dynkin diagram (`n ≥ 4`) on `0, ..., n - 1`,
with the fork at node `n - 3` connected to `n - 2` and `n - 1`. -/
def dynkinAdjD (n a b : ℕ) : Bool :=
  decide ((a + 1 = b ∧ b + 1 < n) ∨ (b + 1 = a ∧ a + 1 < n) ∨
    (a + 3 = n ∧ b + 1 = n) ∨ (b + 3 = n ∧ a + 1 = n))

/-- Adjacency predicate for the Bourbaki `E_r` Dynkin diagram (`r ∈ {6, 7, 8}`) on `0, ..., r - 1`:
`0 - 2 - 3 - 4 - 5 (- 6 - 7)` with branch `1 - 3`. -/
def dynkinAdjE (a b : ℕ) : Bool :=
  decide ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
    (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a))

/-- Half of the squared length `‖α_i‖² / 2` of the `i`-th simple root (`‖α_i‖² ∈ {2, 4, 6}`):
`1` for simply-laced `A, D, E`; `2` (long) and `1` (short) for `B_n, C_n, F_4`;
`3` (long `α₁`) and `1` (short `α₀`) for `G_2`. -/
def simpleRootHalfNormSq : (g : SimpleLieType) → Fin g.rank → ℕ
  | .A _ _, _ => 1
  | .B n _, i => if i.val + 1 = n then 1 else 2
  | .C n _, i => if i.val + 1 = n then 2 else 1
  | .D _ _, _ => 1
  | .G2, i => if i.val = 0 then 1 else 3
  | .F4, i => if i.val < 2 then 2 else 1
  | .E6, _ | .E7, _ | .E8, _ => 1

/-- Squared length `‖α_i‖²` of the `i`-th simple root. -/
def simpleRootNormSq (g : SimpleLieType) (i : Fin g.rank) : ℕ :=
  2 * simpleRootHalfNormSq g i

/-- Squared length `‖α_long‖²` of a long root of `g`. -/
def maxRootNormSq : SimpleLieType → ℕ
  | .A _ _ | .D _ _ | .E6 | .E7 | .E8 => 2
  | .B _ _ | .C _ _ | .F4 => 4
  | .G2 => 6

/-- Whether simple root `α_i` is a long root (`‖α_i‖² = ‖α_long‖²`). -/
def isLongSimpleRoot (g : SimpleLieType) (i : Fin g.rank) : Bool :=
  decide (simpleRootNormSq g i = maxRootNormSq g)

/-- Killing–Cartan Cartan matrix entry `A_{ij} = 2 ⟨α_i, α_j⟩ / ‖α_i‖² = ⟨α_j, α_i^∨⟩`.
For `G₂` (`α₀` short, `α₁` long), `A = [[2, -3], [-1, 2]]`. -/
def cartanEntry : (g : SimpleLieType) → Fin g.rank → Fin g.rank → ℤ
  | .A _ _, i, j =>
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
  | .B n _, i, j =>
    if i = j then 2 else if i.val + 1 = j.val then -1
    else if j.val + 1 = i.val then (if i.val + 1 = n then -2 else -1) else 0
  | .C n _, i, j =>
    if i = j then 2 else if i.val + 1 = j.val then (if j.val + 1 = n then -2 else -1)
    else if j.val + 1 = i.val then -1 else 0
  | .D n _, i, j => if i = j then 2 else if dynkinAdjD n i.val j.val then -1 else 0
  | .G2, i, j =>
    if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -3
    else if i.val = 1 ∧ j.val = 0 then -1 else 0
  | .F4, i, j =>
    if i = j then 2 else if i.val = 1 ∧ j.val = 2 then -1
    else if i.val = 2 ∧ j.val = 1 then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
  | .E6, i, j | .E7, i, j | .E8, i, j =>
    if i = j then 2 else if dynkinAdjE i.val j.val then -1 else 0

/-- Symmetrized Gram matrix entry `⟨α_i, α_j⟩ = (‖α_i‖² / 2) · A_{ij}` on the root lattice. -/
def gramEntry (g : SimpleLieType) (i j : Fin g.rank) : ℤ :=
  (simpleRootHalfNormSq g i : ℤ) * cartanEntry g i j

theorem gramEntry_symm (g : SimpleLieType) (i j : Fin g.rank) :
    gramEntry g i j = gramEntry g j i := by
  cases g with
  | A n hn =>
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, or_comm]
  | B n hn =>
    have hilt : i.val < n := i.isLt
    have hjlt : j.val < n := j.isLt
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  | C n hn =>
    have hilt : i.val < n := i.isLt
    have hjlt : j.val < n := j.isLt
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  | D n hn =>
    unfold gramEntry simpleRootHalfNormSq cartanEntry dynkinAdjD
    by_cases h : i = j
    · subst h; rfl
    · have hadj : (((i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
            (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)) ↔
          ((j.val + 1 = i.val ∧ i.val + 1 < n) ∨ (i.val + 1 = j.val ∧ j.val + 1 < n) ∨
            (j.val + 3 = n ∧ i.val + 1 = n) ∨ (i.val + 3 = n ∧ j.val + 1 = n))) := by tauto
      simp [h, Ne.symm h, hadj]
  | G2 | F4 | E6 | E7 | E8 => revert i j; decide

theorem gramEntry_diag (g : SimpleLieType) (i : Fin g.rank) :
    gramEntry g i i = (simpleRootNormSq g i : ℤ) := by
  unfold gramEntry simpleRootNormSq; cases g <;> simp [cartanEntry] <;> ring

/-- Exact symmetric bilinear pairing `⟨u, v⟩` on the root lattice `ℤ^{rank g}`. -/
def rootInner (g : SimpleLieType) (u v : Fin g.rank → ℤ) : ℤ :=
  ∑ i : Fin g.rank, ∑ j : Fin g.rank, u i * v j * gramEntry g i j

/-- Squared length `‖u‖² = ⟨u, u⟩` on the root lattice. -/
def rootNormSq (g : SimpleLieType) (u : Fin g.rank → ℤ) : ℤ := rootInner g u u

theorem rootInner_symm (g : SimpleLieType) (u v : Fin g.rank → ℤ) :
    rootInner g u v = rootInner g v u := by
  unfold rootInner; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [gramEntry_symm]; ring

theorem rootInner_single (g : SimpleLieType) (i j : Fin g.rank) :
    rootInner g (Pi.single i 1) (Pi.single j 1) = gramEntry g i j := by
  unfold rootInner; simp [Pi.single_apply]

theorem rootNormSq_single (g : SimpleLieType) (i : Fin g.rank) :
    rootNormSq g (Pi.single i 1) = (simpleRootNormSq g i : ℤ) := by
  rw [rootNormSq, rootInner_single, gramEntry_diag]

/-- Simple Weyl reflection `s_k(v) = v - ⟨v, α_k^∨⟩ α_k` on simple-root coordinates,
where `⟨α_i, α_k^∨⟩ = 2 ⟨α_i, α_k⟩ / ‖α_k‖² = A_{k, i}`. -/
def simpleRefl (g : SimpleLieType) (k : Fin g.rank) (v : Fin g.rank → ℤ) : Fin g.rank → ℤ :=
  fun j => v j - if j = k then ∑ i : Fin g.rank, v i * cartanEntry g k i else 0

theorem rootInner_simpleRefl (g : SimpleLieType) (k : Fin g.rank) (u v : Fin g.rank → ℤ) :
    rootInner g (simpleRefl g k u) (simpleRefl g k v) = rootInner g u v := by
  set cu : ℤ := ∑ i : Fin g.rank, u i * cartanEntry g k i
  set cv : ℤ := ∑ j : Fin g.rank, v j * cartanEntry g k j
  have hgu : ∑ i : Fin g.rank, u i * gramEntry g i k = (simpleRootHalfNormSq g k : ℤ) * cu := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [gramEntry_symm, gramEntry]; ring
  have hgv : ∑ j : Fin g.rank, v j * gramEntry g k j = (simpleRootHalfNormSq g k : ℤ) * cv := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [gramEntry]; ring
  have hkk : gramEntry g k k = 2 * (simpleRootHalfNormSq g k : ℤ) := by
    rw [gramEntry_diag, simpleRootNormSq]; push_cast; ring
  have hexp : ∀ i j : Fin g.rank,
      simpleRefl g k u i * simpleRefl g k v j * gramEntry g i j =
        u i * v j * gramEntry g i j
        - (if j = k then cv * (u i * gramEntry g i k) else 0)
        - (if i = k then cu * (v j * gramEntry g k j) else 0)
        + (if i = k ∧ j = k then cu * cv * gramEntry g k k else 0) := by
    intro i j; unfold simpleRefl
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp only [↓reduceIte, and_self]; ring
    · subst hi; simp only [hj, ↓reduceIte, and_false, sub_zero]; ring
    · subst hj; simp only [hi, ↓reduceIte, false_and, sub_zero]; ring
    · simp only [hi, hj, ↓reduceIte, false_and, sub_zero, add_zero]
  unfold rootInner; simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : (∑ i : Fin g.rank, ∑ j : Fin g.rank,
      if j = k then cv * (u i * gramEntry g i k) else 0) =
      cv * (simpleRootHalfNormSq g k : ℤ) * cu := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hgu]; ring
  have s2 : (∑ i : Fin g.rank, ∑ j : Fin g.rank,
      if i = k then cu * (v j * gramEntry g k j) else 0) =
      cu * (simpleRootHalfNormSq g k : ℤ) * cv := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hgv]; ring
  have s3 : (∑ i : Fin g.rank, ∑ j : Fin g.rank,
      if i = k ∧ j = k then cu * cv * gramEntry g k k else 0) =
      cu * cv * (2 * (simpleRootHalfNormSq g k : ℤ)) := by
    have hite : ∀ i j : Fin g.rank,
        (if i = k ∧ j = k then cu * cv * gramEntry g k k else 0) =
          if j = k then (if i = k then cu * cv * gramEntry g k k else 0) else 0 := by
      intro i j; by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
    simp_rw [hite]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkk]
  rw [s1, s2, s3]; ring

/-- The set of long roots `Φ_long(g)` of `g`, generated as the Weyl-group orbit of the
long simple roots under the simple reflections `simpleRefl g k`. -/
inductive IsLongRoot (g : SimpleLieType) : (Fin g.rank → ℤ) → Prop
  | simple (i : Fin g.rank) (hi : isLongSimpleRoot g i = true) :
      IsLongRoot g (Pi.single i 1)
  | refl (k : Fin g.rank) {v : Fin g.rank → ℤ} (hv : IsLongRoot g v) :
      IsLongRoot g (simpleRefl g k v)

theorem IsLongRoot.normSq_eq {g : SimpleLieType} {α : Fin g.rank → ℤ} (hα : IsLongRoot g α) :
    rootNormSq g α = (maxRootNormSq g : ℤ) := by
  induction hα with
  | simple i hi =>
    rw [rootNormSq_single]; exact_mod_cast (of_decide_eq_true hi)
  | refl k _ ih => rw [rootNormSq, rootInner_simpleRefl, ← rootNormSq, ih]

/-- First-principles root-system criterion `HasLongRootA2 g`: `g` contains two long roots `α, β`
with `⟨α, β^∨⟩ = -1` and `⟨β, α^∨⟩ = -1` (equivalently `2 ⟨α, β⟩ = -‖α_long‖²`), spanning an
`A₂` root subsystem of Dynkin embedding index `1`. -/
def HasLongRootA2 (g : SimpleLieType) : Prop :=
  ∃ α β : Fin g.rank → ℤ,
    IsLongRoot g α ∧ IsLongRoot g β ∧ 2 * rootInner g α β = -(maxRootNormSq g : ℤ)

/-- Two adjacent long simple roots with `A_{ij} = -1` directly witness `HasLongRootA2 g`. -/
theorem hasLongRootA2_of_adj_long_simple {g : SimpleLieType} (i j : Fin g.rank)
    (hi : isLongSimpleRoot g i = true) (hj : isLongSimpleRoot g j = true)
    (hA : cartanEntry g i j = -1) : HasLongRootA2 g := by
  refine ⟨Pi.single i 1, Pi.single j 1, .simple i hi, .simple j hj, ?_⟩
  rw [rootInner_single, gramEntry, hA, ← of_decide_eq_true hi, simpleRootNormSq]; push_cast; ring

/-- Explicit `G₂` long-root `A₂` witness: the long simple root `α₂` (`![0, 1]`) and the long
non-simple root `β = s₁(α₂) = 3α₁ + α₂` (`![3, 1]`) satisfy `‖α₂‖² = ‖β‖² = 6` and
`⟨α₂, β⟩ = -3`, so `2 ⟨α₂, β⟩ / ‖β‖² = -1` and `2 ⟨β, α₂⟩ / ‖α₂‖² = -1`. -/
theorem g2_long_root_a2_witness :
    let α : Fin SimpleLieType.G2.rank → ℤ := Pi.single (1 : Fin 2) 1
    let β : Fin SimpleLieType.G2.rank → ℤ := simpleRefl .G2 (0 : Fin 2) α
    β = ![3, 1] ∧ rootNormSq .G2 α = 6 ∧ rootNormSq .G2 β = 6 ∧ rootInner .G2 α β = -3 ∧
    IsLongRoot .G2 α ∧ IsLongRoot .G2 β ∧ HasLongRootA2 .G2 := by
  let α : Fin SimpleLieType.G2.rank → ℤ := Pi.single (1 : Fin 2) 1
  let β : Fin SimpleLieType.G2.rank → ℤ := simpleRefl .G2 (0 : Fin 2) α
  have hβ : β = ![3, 1] := by funext i; fin_cases i <;> decide
  have hin : rootInner .G2 α β = -3 := by decide
  have hαL : IsLongRoot .G2 α := IsLongRoot.simple (g := .G2) (1 : Fin 2) (by decide)
  have hβL : IsLongRoot .G2 β := IsLongRoot.refl (g := .G2) (0 : Fin 2) hαL
  exact ⟨hβ, by decide, by decide, hin, hαL, hβL, ⟨α, β, hαL, hβL, by rw [hin]; decide⟩⟩

/-! ### Non-existence of Long-Root `A₂` in `A₁ = SU(2)`, `B₂ = Spin(5)`, and `C_n = Sp(n)` -/

theorem not_hasLongRootA2_A1 (hn : 1 ≤ 1) : ¬ HasLongRootA2 (.A 1 hn) := by
  let z0 : Fin (SimpleLieType.A 1 hn).rank := ⟨0, by simp [SimpleLieType.rank]⟩
  have hsum1 : ∀ f : Fin (SimpleLieType.A 1 hn).rank → ℤ, (∑ i, f i) = f z0 := Fin.sum_univ_one
  have hlong : ∀ α, IsLongRoot (.A 1 hn) α → α z0 = 1 ∨ α z0 = -1 := by
    intro α hα; induction hα with
    | simple i _ =>
      have hi : i = z0 := Fin.ext (by have := i.isLt; simp [SimpleLieType.rank] at this; omega)
      subst hi; left; simp
    | @refl k v _ ih =>
      have hk : k = z0 := Fin.ext (by have := k.isLt; simp [SimpleLieType.rank] at this; omega)
      subst hk
      have hs : simpleRefl (.A 1 hn) z0 v z0 = -v z0 := by
        unfold simpleRefl; rw [hsum1]; simp [cartanEntry]; ring
      rw [hs]; rcases ih with h | h <;> simp [h]
  rintro ⟨α, β, hα, hβ, hinner⟩
  have hval : rootInner (.A 1 hn) α β = 2 * (α z0 * β z0) := by
    unfold rootInner; rw [hsum1, hsum1]; simp [gramEntry, simpleRootHalfNormSq, cartanEntry]; ring
  rw [hval, maxRootNormSq] at hinner
  rcases hlong α hα with ha | ha <;> rcases hlong β hβ with hb | hb <;> omega

/-- Euclidean embedding of the `B₂` root lattice into `ℤ²` (`α₀ ↦ 2 e₀`, `α₁ ↦ -e₀ + e₁`). -/
def toC2 (v : Fin 2 → ℤ) : Fin 2 → ℤ := ![2 * v 0 - v 1, v 1]

theorem not_hasLongRootA2_B2 (hn : 2 ≤ 2) : ¬ HasLongRootA2 (.B 2 hn) := by
  let b0 : Fin (SimpleLieType.B 2 hn).rank := ⟨0, by simp [SimpleLieType.rank]⟩
  let b1 : Fin (SimpleLieType.B 2 hn).rank := ⟨1, by simp [SimpleLieType.rank]⟩
  have hsum2 : ∀ f : Fin (SimpleLieType.B 2 hn).rank → ℤ, (∑ i, f i) = f b0 + f b1 :=
    Fin.sum_univ_two
  have hb01 : b0 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
  have hfin2 : ∀ i : Fin (SimpleLieType.B 2 hn).rank, i = b0 ∨ i = b1 := fun i => by
    have hlt : i.val < 2 := i.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · exact Or.inl (Fin.ext (by dsimp [b0]; omega))
    · exact Or.inr (Fin.ext (by dsimp [b1]; exact h1))
  have hiso : ∀ u v : Fin (SimpleLieType.B 2 hn).rank → ℤ,
      rootInner (.B 2 hn) u v = toC2 u 0 * toC2 v 0 + toC2 u 1 * toC2 v 1 := by
    intro u v; unfold rootInner; simp_rw [hsum2]
    have hg00 : gramEntry (.B 2 hn) b0 b0 = 4 := by
      simp [gramEntry, simpleRootHalfNormSq, cartanEntry, b0]
    have hg01 : gramEntry (.B 2 hn) b0 b1 = -2 := by
      simp [gramEntry, simpleRootHalfNormSq, cartanEntry, b0, b1, hb01]
    have hg10 : gramEntry (.B 2 hn) b1 b0 = -2 := by
      simp [gramEntry, simpleRootHalfNormSq, cartanEntry, b0, b1, hb01.symm]
    have hg11 : gramEntry (.B 2 hn) b1 b1 = 2 := by
      simp [gramEntry, simpleRootHalfNormSq, cartanEntry, b1]
    rw [hg00, hg01, hg10, hg11]
    change (u b0 * v b0 * 4 + u b0 * v b1 * -2) + (u b1 * v b0 * -2 + u b1 * v b1 * 2) =
      (2 * u b0 - u b1) * (2 * v b0 - v b1) + u b1 * v b1
    ring
  have hlong : ∀ α, IsLongRoot (.B 2 hn) α →
      (toC2 α 0 = 2 ∧ toC2 α 1 = 0) ∨ (toC2 α 0 = -2 ∧ toC2 α 1 = 0) ∨
      (toC2 α 0 = 0 ∧ toC2 α 1 = 2) ∨ (toC2 α 0 = 0 ∧ toC2 α 1 = -2) := by
    intro α hα; induction hα with
    | simple i hi =>
      rcases hfin2 i with rfl | rfl
      · left
        have h0 : (Pi.single b0 (1 : ℤ) : Fin (SimpleLieType.B 2 hn).rank → ℤ) b0 = 1 := by simp
        have h1 : (Pi.single b0 (1 : ℤ) : Fin (SimpleLieType.B 2 hn).rank → ℤ) b1 = 0 := by
          simp [hb01.symm]
        change 2 * (Pi.single b0 (1 : ℤ) : Fin (SimpleLieType.B 2 hn).rank → ℤ) b0 -
            (Pi.single b0 (1 : ℤ) : Fin (SimpleLieType.B 2 hn).rank → ℤ) b1 = 2 ∧
          (Pi.single b0 (1 : ℤ) : Fin (SimpleLieType.B 2 hn).rank → ℤ) b1 = 0
        rw [h0, h1]; norm_num
      · exfalso
        have hf : isLongSimpleRoot (.B 2 hn) b1 = false := by
          simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq, b1]
        rw [hf] at hi; exact absurd hi (by decide)
    | @refl k v _ ih =>
      rcases hfin2 k with rfl | rfl
      · have hs0 : toC2 (simpleRefl (.B 2 hn) b0 v) 0 = -toC2 v 0 ∧
            toC2 (simpleRefl (.B 2 hn) b0 v) 1 = toC2 v 1 := by
          have hc00 : cartanEntry (.B 2 hn) b0 b0 = 2 := by simp [cartanEntry, b0]
          have hc01 : cartanEntry (.B 2 hn) b0 b1 = -1 := by simp [cartanEntry, b0, b1, hb01]
          exact ⟨by
            change 2 * simpleRefl (.B 2 hn) b0 v b0 - simpleRefl (.B 2 hn) b0 v b1 = -(2 * v b0 - v b1)
            unfold simpleRefl; rw [hsum2, hc00, hc01]; simp only [↓reduceIte, hb01.symm, sub_zero]; ring,
            by change simpleRefl (.B 2 hn) b0 v b1 = v b1; unfold simpleRefl; simp [hb01.symm]⟩
        rw [hs0.1, hs0.2]; omega
      · have hs1 : toC2 (simpleRefl (.B 2 hn) b1 v) 0 = toC2 v 1 ∧
            toC2 (simpleRefl (.B 2 hn) b1 v) 1 = toC2 v 0 := by
          have hc10 : cartanEntry (.B 2 hn) b1 b0 = -2 := by simp [cartanEntry, b0, b1, hb01.symm]
          have hc11 : cartanEntry (.B 2 hn) b1 b1 = 2 := by simp [cartanEntry, b1]
          exact ⟨by
            change 2 * simpleRefl (.B 2 hn) b1 v b0 - simpleRefl (.B 2 hn) b1 v b1 = v b1
            unfold simpleRefl; rw [hsum2, hc10, hc11]; simp only [↓reduceIte, hb01, sub_zero]; ring,
            by change simpleRefl (.B 2 hn) b1 v b1 = 2 * v b0 - v b1
               unfold simpleRefl; rw [hsum2, hc10, hc11]; simp only [↓reduceIte]; ring⟩
        rw [hs1.1, hs1.2]; omega
  rintro ⟨α, β, hα, hβ, hinner⟩; rw [hiso, maxRootNormSq] at hinner
  rcases hlong α hα with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
    rcases hlong β hβ with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
    · rw [ha0, ha1, hb0, hb1] at hinner; omega

/-- Concrete Euclidean realization `toCn n : ℤⁿ → ℤⁿ` of the `C_n` root lattice, mapping
`α_i ↦ e_i - e_{i+1}` (`i < n - 1`) and `α_{n-1} ↦ 2 e_{n-1}`. -/
def toCn (n : ℕ) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun m => (if m.val + 1 = n then 2 * v m else v m) -
    (if h : 0 < m.val then v ⟨m.val - 1, by omega⟩ else 0)

private lemma sum_mul_single {n : ℕ} (f : Fin n → ℤ) (a : Fin n) (x : ℤ) :
    (∑ r : Fin n, f r * (Pi.single a x : Fin n → ℤ) r) = f a * x := by
  have : ∀ r : Fin n, f r * (Pi.single a x : Fin n → ℤ) r = if r = a then f a * x else 0 := by
    intro r; by_cases hr : r = a <;> simp [hr]
  simp_rw [this]; simp

lemma toCn_single_last (n : ℕ) (i : Fin n) (hi : i.val + 1 = n) :
    toCn n (Pi.single i 1) = Pi.single i 2 := by
  ext m; unfold toCn; simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma toCn_single_init (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    toCn n (Pi.single i 1) = Pi.single i 1 - Pi.single ⟨i.val + 1, hi⟩ 1 := by
  ext m; unfold toCn; simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma toCn_dot_single (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) :
    (∑ m : Fin n, toCn n (Pi.single i 1) m * toCn n (Pi.single j 1) m) =
      gramEntry (.C n hn) i j := by
  have hdot : ∀ (a b : Fin n) (x y : ℤ),
      (∑ m : Fin n, Pi.single a x m * Pi.single b y m) = if a = b then x * y else 0 := by
    intro a b x y; by_cases hab : a = b
    · subst hab; simp [Pi.single_apply]
    · simp [Pi.single_apply, hab, Ne.symm hab]
  have hilt_n : i.val < n := i.isLt
  have hjlt_n : j.val < n := j.isLt
  by_cases hi : i.val + 1 = n <;> by_cases hj : j.val + 1 = n
  · have hij : i = j := Fin.ext (by omega)
    subst hij; rw [toCn_single_last n i hi, hdot]
    unfold gramEntry simpleRootHalfNormSq cartanEntry; dsimp only; split_ifs <;> first | rfl | omega
  · have hjlt : j.val + 1 < n := by omega
    rw [toCn_single_last n i hi, toCn_single_init n j hjlt]
    simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hdot]
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · have hilt : i.val + 1 < n := by omega
    rw [toCn_single_init n i hilt, toCn_single_last n j hj]
    simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot]
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · have hilt : i.val + 1 < n := by omega
    have hjlt : j.val + 1 < n := by omega
    rw [toCn_single_init n i hilt, toCn_single_init n j hjlt]
    simp_rw [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, hdot]
    unfold gramEntry simpleRootHalfNormSq cartanEntry
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega

lemma toCn_eq_sum (n : ℕ) (v : Fin n → ℤ) (m : Fin n) :
    toCn n v m = ∑ i : Fin n, v i * toCn n (Pi.single i 1) m := by
  unfold toCn; simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
  · by_cases hm : m.val + 1 = n <;> simp [hm, Pi.single_apply]; ring
  · by_cases h0 : 0 < m.val <;> simp [h0, Pi.single_apply]

theorem toCn_isometry (n : ℕ) (hn : 3 ≤ n) (u v : Fin n → ℤ) :
    (∑ m : Fin n, toCn n u m * toCn n v m) = rootInner (.C n hn) u v := by
  calc
    ∑ m : Fin n, toCn n u m * toCn n v m
        = ∑ m : Fin n, (∑ i : Fin n, u i * toCn n (Pi.single i 1) m) *
            (∑ j : Fin n, v j * toCn n (Pi.single j 1) m) :=
          Finset.sum_congr rfl fun m _ => by rw [toCn_eq_sum n u m, toCn_eq_sum n v m]
    _ = ∑ i : Fin n, ∑ j : Fin n, u i * v j *
          (∑ m : Fin n, toCn n (Pi.single i 1) m * toCn n (Pi.single j 1) m) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
    _ = rootInner (.C n hn) u v :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [toCn_dot_single n hn i j]

/-- Every long root of `C_n` (`n ≥ 3`) maps under `toCn` to a signed basis vector `±2 e_m`. -/
theorem toCn_isLongRoot (n : ℕ) (hn : 3 ≤ n) {α : Fin (SimpleLieType.C n hn).rank → ℤ}
    (hα : IsLongRoot (.C n hn) α) :
    ∃ (m : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ toCn n α = Pi.single m (2 * s) := by
  induction hα with
  | simple i hi =>
    let i0 : Fin n := i
    have hlast : i0.val + 1 = n := by
      have hsq : simpleRootNormSq (.C n hn) i = 4 := of_decide_eq_true hi
      unfold simpleRootNormSq simpleRootHalfNormSq at hsq
      by_cases h : i.val + 1 = n
      · exact h
      · simp [h] at hsq
    refine ⟨i0, 1, Or.inl rfl, ?_⟩
    change toCn n (Pi.single i0 1) = Pi.single i0 (2 * 1)
    simpa using toCn_single_last n i0 hlast
  | @refl k v _ ih =>
    rcases ih with ⟨m, s, hs, hw⟩
    let k0 : Fin n := k
    let v0 : Fin n → ℤ := v
    set c : ℤ := ∑ i : Fin n, v0 i * cartanEntry (.C n hn) k0 i
    have hlin : ∀ r : Fin n,
        toCn n (simpleRefl (.C n hn) k0 v0) r = toCn n v0 r - c * toCn n (Pi.single k0 1) r := by
      intro r
      rw [toCn_eq_sum n (simpleRefl (.C n hn) k0 v0) r, toCn_eq_sum n v0 r]
      have hterm : ∀ i : Fin n,
          simpleRefl (.C n hn) k0 v0 i * toCn n (Pi.single i 1) r =
            v0 i * toCn n (Pi.single i 1) r -
              (if i = k0 then c * toCn n (Pi.single k0 1) r else 0) := by
        intro i; change (v0 i - if i = k0 then c else 0) * toCn n (Pi.single i 1) r = _
        by_cases hik : i = k0
        · rw [if_pos hik, if_pos hik, hik]; ring
        · rw [if_neg hik, if_neg hik, sub_zero, sub_zero]
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hc_eq : (simpleRootHalfNormSq (.C n hn) k0 : ℤ) * c =
        ∑ r : Fin n, toCn n v0 r * toCn n (Pi.single k0 1) r := by
      rw [toCn_isometry n hn v0 (Pi.single k0 1)]; unfold rootInner
      have hsum_j : ∀ i : Fin n,
          (∑ j : Fin n, v0 i * (Pi.single k0 (1 : ℤ) : Fin n → ℤ) j * gramEntry (.C n hn) i j) =
            v0 i * gramEntry (.C n hn) i k0 := fun i => by
        have : ∀ j : Fin n, v0 i * (Pi.single k0 (1 : ℤ) : Fin n → ℤ) j * gramEntry (.C n hn) i j =
            if j = k0 then v0 i * gramEntry (.C n hn) i k0 else 0 := fun j => by
          by_cases hj : j = k0 <;> simp [hj]
        simp_rw [this]; simp
      change (simpleRootHalfNormSq (.C n hn) k0 : ℤ) * c =
        ∑ i : Fin n, ∑ j : Fin n,
          v0 i * (Pi.single k0 (1 : ℤ) : Fin n → ℤ) j * gramEntry (.C n hn) i j
      simp_rw [hsum_j]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg : gramEntry (.C n hn) i k =
          (simpleRootHalfNormSq (.C n hn) k : ℤ) * cartanEntry (.C n hn) k i := by
        let i' : Fin (SimpleLieType.C n hn).rank := i; exact gramEntry_symm (.C n hn) i' k
      change (simpleRootHalfNormSq (.C n hn) k : ℤ) * (v0 i * cartanEntry (.C n hn) k i) =
        v0 i * gramEntry (.C n hn) i k
      rw [hg]; ring
    by_cases hk : k0.val + 1 = n
    · have hcval : c = toCn n v0 k0 := by
        have hhalf : (simpleRootHalfNormSq (.C n hn) k0 : ℤ) = 2 := by simp [simpleRootHalfNormSq, hk]
        rw [hhalf, toCn_single_last n k0 hk, sum_mul_single] at hc_eq; omega
      refine ⟨m, if m = k0 then -s else s, ?_, ?_⟩
      · by_cases hmk : m = k0 <;> rcases hs with rfl | rfl <;> simp [hmk]
      · ext r; change toCn n (simpleRefl (.C n hn) k0 v0) r = _
        rw [hlin r, hcval, toCn_single_last n k0 hk, hw]
        simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
    · have hklt : k0.val + 1 < n := by have := k0.isLt; omega
      let k' : Fin n := ⟨k0.val + 1, hklt⟩
      have hcval : c = toCn n v0 k0 - toCn n v0 k' := by
        have hhalf : (simpleRootHalfNormSq (.C n hn) k0 : ℤ) = 1 := by simp [simpleRootHalfNormSq, hk]
        rw [hhalf, one_mul, toCn_single_init n k0 hklt] at hc_eq
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sum_mul_single, mul_one] at hc_eq
        exact hc_eq
      refine ⟨Equiv.swap k0 k' m, s, hs, ?_⟩
      ext r; change toCn n (simpleRefl (.C n hn) k0 v0) r = _
      rw [hlin r, hcval, toCn_single_init n k0 hklt, hw]
      simp only [Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def, Fin.ext_iff]
      dsimp only [k']; split_ifs <;> omega

theorem not_hasLongRootA2_Cn (n : ℕ) (hn : 3 ≤ n) : ¬ HasLongRootA2 (.C n hn) := by
  rintro ⟨α, β, hα, hβ, hinner⟩
  rcases toCn_isLongRoot n hn hα with ⟨m1, s1, hs1, h1⟩
  rcases toCn_isLongRoot n hn hβ with ⟨m2, s2, hs2, h2⟩
  rw [← toCn_isometry n hn α β, h1, h2, maxRootNormSq] at hinner
  have hsum : (∑ m : Fin n, Pi.single m1 (2 * s1) m * Pi.single m2 (2 * s2) m) =
      if m1 = m2 then 4 * s1 * s2 else 0 := by
    by_cases hm : m1 = m2
    · subst hm; simp [Pi.single_apply]; ring
    · simp [Pi.single_apply, hm, Ne.symm hm]
  rw [hsum] at hinner
  by_cases hm : m1 = m2
  · simp only [hm, ↓reduceIte] at hinner
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
  · simp [hm] at hinner

end EverythingIsALie.Topology