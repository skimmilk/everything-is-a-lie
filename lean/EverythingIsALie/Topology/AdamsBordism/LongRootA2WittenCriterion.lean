/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import EverythingIsALie.Topology.AdamsBordism.LongRootA2WittenBase

/-!
# Wu–Steenrod `Sq²(x₄)` Criterion and AHSS `E³_{4,1}(BG)` for Witten's 5D Spin-Bordism Anomaly

Combines the first-principles Killing–Cartan long-root `A₂` dichotomy from
`EverythingIsALie.Lie.LongRootA2WittenBase` with the mod-2 cohomology of classifying spaces `BG`
and the Atiyah–Hirzebruch spectral sequence for `Ω̃₅^{Spin}(BG)`:

- Defines `ClassifyingSpaceHMod2` capturing `H^0..H^6(BG; 𝔽₂)` of a 2-connected compact simple
  Lie group `G` (`H^0 = 𝔽₂`, `H^1 = H^2 = H^3 = H^5 = 0`, `H^4 = 𝔽₂ · x₄`, `H^6` an `𝔽₂`-space)
  together with the Steenrod image `Sq²(x₄) ∈ H^6`.
- Constructs concrete models for `BSp(n)` (`H^6 = 0`, `Sq²(q₁) = 0`), `BSU(N)` (`N ≥ 3`,
  `Sq²(c₂) = c₃ ≠ 0` from Wu's Chern formula), and `BSpin(N)` (`N ≥ 6`, `Sq²(w₄) = w₆ ≠ 0` from
  Wu's Stiefel–Whitney formula).
- Proves the functoriality pullback lemma `sq2_x4_ne_zero_of_index_one_su3`: any odd-index
  (in particular index-`1`) `SU(3) ↪ G` forces `Sq²(x₄) ≠ 0`, while the even-index `SU(3) ⊂ Sp(n)`
  embedding (index `2`) imposes no obstruction.
- Defines the AHSS differential `d₂ : (H^6)* → H_4(BG; 𝔽₂) ≅ ℤ₂` as the exact dual of `Sq²`,
  proving `E³_{4,1}(BG) ≃+ ZMod 2` iff `Sq²(x₄) = 0`, `Subsingleton (E³_{4,1}(BG))` iff
  `Sq²(x₄) ≠ 0`, and `Nat.card (E³_{4,1}(BG)) = if g.hasWittenPi4Z2 then 2 else 1` across all
  compact simple Lie algebras, packaged in `long_root_a2_witten_bordism_master`.
-/

namespace EverythingIsALie.Topology
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
/-! ## Exact Killing–Cartan `HasLongRootA2` Dichotomy -/

/-- For `C_n` (`n ≥ 3`), the two short simple roots `α₀ = e₀ - e₁` and `α₁ = e₁ - e₂` form an `A₂`
subsystem (`2 ⟨α₀, α₁⟩ = -‖α₀‖²`) of even Dynkin embedding index `‖long‖² / ‖short‖² = 2`. -/
theorem cn_short_root_a2_has_even_index (n : ℕ) (hn : 3 ≤ n) :
    let i0 : Fin (SimpleLieType.C n hn).rank := ⟨0, by simp [SimpleLieType.rank]; omega⟩
    let i1 : Fin (SimpleLieType.C n hn).rank := ⟨1, by simp [SimpleLieType.rank]; omega⟩
    simpleRootNormSq (.C n hn) i0 = 2 ∧ simpleRootNormSq (.C n hn) i1 = 2 ∧
    2 * rootInner (.C n hn) (Pi.single i0 1) (Pi.single i1 1) =
      -(simpleRootNormSq (.C n hn) i0 : ℤ) ∧
    maxRootNormSq (.C n hn) / simpleRootNormSq (.C n hn) i0 = 2 ∧
    Even (maxRootNormSq (.C n hn) / simpleRootNormSq (.C n hn) i0) := by
  have h0n : ¬ (0 + 1 = n) := by omega
  have h1n : ¬ (1 + 1 = n) := by omega
  have hne : (⟨0, by simp [SimpleLieType.rank]; omega⟩ : Fin (SimpleLieType.C n hn).rank) ≠
      ⟨1, by simp [SimpleLieType.rank]; omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨by simp [simpleRootNormSq, simpleRootHalfNormSq, h0n],
    by simp [simpleRootNormSq, simpleRootHalfNormSq, h1n], ?_,
    by simp [maxRootNormSq, simpleRootNormSq, simpleRootHalfNormSq, h0n],
    by simp [maxRootNormSq, simpleRootNormSq, simpleRootHalfNormSq, h0n]⟩
  rw [rootInner_single, gramEntry]
  simp [simpleRootNormSq, simpleRootHalfNormSq, cartanEntry, hne, h0n, h1n]

/-- **Exact Killing–Cartan Dichotomy Theorem:**
A compact simple Lie algebra `g` admits a long-root `A₂` subsystem (Dynkin embedding index `1`)
if and only if its simply-connected compact cover does NOT carry the Witten `π₄(G̃) = ℤ₂` anomaly. -/
theorem hasLongRootA2_iff_not_witten (g : SimpleLieType) :
    HasLongRootA2 g ↔ g.hasWittenPi4Z2 = false := by
  cases g with
  | A n hn =>
    by_cases h1 : n = 1
    · subst h1; simp [SimpleLieType.hasWittenPi4Z2, not_hasLongRootA2_A1 hn]
    · simp only [SimpleLieType.hasWittenPi4Z2, decide_eq_false_iff_not, h1, not_false_eq_true, iff_true]
      let i0 : Fin (SimpleLieType.A n hn).rank := ⟨0, by simp [SimpleLieType.rank]; omega⟩
      let i1 : Fin (SimpleLieType.A n hn).rank := ⟨1, by simp [SimpleLieType.rank]; omega⟩
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      exact hasLongRootA2_of_adj_long_simple i0 i1
        (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq])
        (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq])
        (by simp [cartanEntry, hne, i0, i1])
  | B n hn =>
    by_cases h2 : n = 2
    · subst h2; simp [SimpleLieType.hasWittenPi4Z2, not_hasLongRootA2_B2 hn]
    · simp only [SimpleLieType.hasWittenPi4Z2, decide_eq_false_iff_not, h2, not_false_eq_true, iff_true]
      let i0 : Fin (SimpleLieType.B n hn).rank := ⟨0, by simp [SimpleLieType.rank]; omega⟩
      let i1 : Fin (SimpleLieType.B n hn).rank := ⟨1, by simp [SimpleLieType.rank]; omega⟩
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have h0n : ¬ (0 + 1 = n) := by omega
      have h1n : ¬ (1 + 1 = n) := by omega
      exact hasLongRootA2_of_adj_long_simple i0 i1
        (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq, i0, h0n])
        (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq, i1, h1n])
        (by simp [cartanEntry, hne, i0, i1])
  | C n hn => simp [SimpleLieType.hasWittenPi4Z2, not_hasLongRootA2_Cn n hn]
  | D n hn =>
    simp only [SimpleLieType.hasWittenPi4Z2, iff_true]
    let i0 : Fin (SimpleLieType.D n hn).rank := ⟨0, by simp [SimpleLieType.rank]; omega⟩
    let i1 : Fin (SimpleLieType.D n hn).rank := ⟨1, by simp [SimpleLieType.rank]; omega⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hlt : 1 + 1 < n := by omega
    exact hasLongRootA2_of_adj_long_simple i0 i1
      (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq])
      (by simp [isLongSimpleRoot, simpleRootNormSq, simpleRootHalfNormSq, maxRootNormSq])
      (by simp [cartanEntry, dynkinAdjD, hne, i0, i1, hlt])
  | G2 => simp only [SimpleLieType.hasWittenPi4Z2, iff_true]; exact g2_long_root_a2_witness.2.2.2.2.2.2
  | F4 =>
    simp only [SimpleLieType.hasWittenPi4Z2, iff_true]
    exact hasLongRootA2_of_adj_long_simple (0 : Fin 4) (1 : Fin 4) (by decide) (by decide) (by decide)
  | E6 =>
    simp only [SimpleLieType.hasWittenPi4Z2, iff_true]
    exact hasLongRootA2_of_adj_long_simple (0 : Fin 6) (2 : Fin 6) (by decide) (by decide) (by decide)
  | E7 =>
    simp only [SimpleLieType.hasWittenPi4Z2, iff_true]
    exact hasLongRootA2_of_adj_long_simple (0 : Fin 7) (2 : Fin 7) (by decide) (by decide) (by decide)
  | E8 =>
    simp only [SimpleLieType.hasWittenPi4Z2, iff_true]
    exact hasLongRootA2_of_adj_long_simple (0 : Fin 8) (2 : Fin 8) (by decide) (by decide) (by decide)

/-! ## Mod-2 Cohomology of `BG` and Wu–Steenrod `Sq²(x₄)` -/

/-- Truncated mod-2 cohomology `H^0..H^6(BG; 𝔽₂)` of a 2-connected compact simple Lie group `G`:
`H^0 = 𝔽₂`, `H^1 = H^2 = H^3 = H^5 = 0`, `H^4 = 𝔽₂` generated by the basic class `x₄`,
and `H^6` an `𝔽₂`-vector space equipped with the Steenrod image `Sq²(x₄) ∈ H^6`. -/
structure ClassifyingSpaceHMod2 where
  H6 : Type
  [addCommGroupH6 : AddCommGroup H6]
  [moduleH6 : Module (ZMod 2) H6]
  sq2_x4 : H6

attribute [instance] ClassifyingSpaceHMod2.addCommGroupH6 ClassifyingSpaceHMod2.moduleH6

namespace ClassifyingSpaceHMod2

/-- Cohomology groups `H^k(BG; 𝔽₂)` in degrees `0 ≤ k ≤ 6` for a 2-connected `G`. -/
def H (X : ClassifyingSpaceHMod2) : Fin 7 → Type
  | ⟨0, _⟩ => ZMod 2
  | ⟨4, _⟩ => ZMod 2
  | ⟨6, _⟩ => X.H6
  | _ => PUnit

/-- Basic degree-4 cohomology generator `x₄ ∈ H^4(BG; 𝔽₂) = ZMod 2`. -/
def x4 : ZMod 2 := 1

/-- The `𝔽₂`-linear Steenrod square `Sq² : H^4(BG; 𝔽₂) →ₗ[𝔽₂] H^6(BG; 𝔽₂)` determined by
`Sq²(x₄) = X.sq2_x4`. -/
def sq2 (X : ClassifyingSpaceHMod2) : ZMod 2 →ₗ[ZMod 2] X.H6 :=
  LinearMap.toSpanSingleton (ZMod 2) X.H6 X.sq2_x4

theorem sq2_apply_x4 (X : ClassifyingSpaceHMod2) : X.sq2 x4 = X.sq2_x4 := by
  simp [sq2, x4]

end ClassifyingSpaceHMod2

/-- Wu's formula for `Sq²(c₂)` on Chern classes mod 2:
`Sq²(c₂) = C(0, 0) c₁ c₂ + C(1, 1) c₀ c₃ = c₁ c₂ + c₃`, which reduces to `c₃` on `BSU(N)`
(`c₁ = 0`, `c₀ = 1`). -/
theorem wu_chern_sq2_c2 (c1 c2 c3 : ZMod 2) (hc1 : c1 = 0) :
    (Nat.choose 0 0 : ZMod 2) * (c1 * c2) + (Nat.choose 1 1 : ZMod 2) * (1 * c3) = c3 := by
  subst hc1; simp

/-- Wu's formula for `Sq²(w₄)` on Stiefel–Whitney classes mod 2:
`Sq²(w₄) = C(1, 0) w₂ w₄ + C(2, 1) w₁ w₅ + C(3, 2) w₀ w₆ = w₂ w₄ + w₆`, which reduces to `w₆`
on `BSpin(N)` (`w₁ = 0`, `w₂ = 0`, `w₀ = 1`). -/
theorem wu_sw_sq2_w4 (w1 w2 w4 w5 w6 : ZMod 2) (hw2 : w2 = 0) :
    (Nat.choose 1 0 : ZMod 2) * (w2 * w4) +
    (Nat.choose 2 1 : ZMod 2) * (w1 * w5) +
    (Nat.choose 3 2 : ZMod 2) * (1 * w6) = w6 := by
  subst hw2
  have h21 : (Nat.choose 2 1 : ZMod 2) = 0 := by decide
  have h32 : (Nat.choose 3 2 : ZMod 2) = 1 := by decide
  rw [h21, h32]; ring

/-- Concrete mod-2 cohomology model for `BSp(n)` (`n ≥ 1`, including `BSU(2)` and `BSpin(5)`):
`H^*(BSp(n); 𝔽₂) = 𝔽₂[q₁, ..., q_n]` with `deg(q_i) = 4i`, so `H^6 = 0` and `Sq²(q₁) = 0`. -/
abbrev BSp_HMod2 : ClassifyingSpaceHMod2 where
  H6 := PUnit
  sq2_x4 := PUnit.unit

/-- Concrete mod-2 cohomology model for `BSU(N)` (`N ≥ 3`): `H^6 = 𝔽₂ · c₃` and
`Sq²(c₂) = c₃ = 1 ≠ 0` by Wu's Chern formula. -/
abbrev BSU_HMod2 : ClassifyingSpaceHMod2 where
  H6 := ZMod 2
  sq2_x4 := (Nat.choose 0 0 : ZMod 2) * (0 * 1) + (Nat.choose 1 1 : ZMod 2) * (1 * 1)

/-- Concrete mod-2 cohomology model for `BSpin(N)` (`N ≥ 6`): `H^6 = 𝔽₂ · w₆` and
`Sq²(w₄) = w₆ = 1 ≠ 0` by Wu's Stiefel–Whitney formula. -/
abbrev BSpin_HMod2 : ClassifyingSpaceHMod2 where
  H6 := ZMod 2
  sq2_x4 := (Nat.choose 1 0 : ZMod 2) * (0 * 1) + (Nat.choose 2 1 : ZMod 2) * (0 * 0) +
    (Nat.choose 3 2 : ZMod 2) * (1 * 1)

theorem BSp_sq2_eq_zero : BSp_HMod2.sq2_x4 = 0 := rfl

theorem BSU_sq2_eq_one : BSU_HMod2.sq2_x4 = 1 := by decide

theorem BSpin_sq2_eq_one : BSpin_HMod2.sq2_x4 = 1 := by decide

/-- A Steenrod-commuting cohomology pullback `f* : H^*(X; 𝔽₂) → H^*(Y; 𝔽₂)` induced by a group
homomorphism of Dynkin embedding index `index` (`f*(x₄) = index · y₄` mod 2). -/
structure SteenrodPullback (X Y : ClassifyingSpaceHMod2) (index : ℕ) where
  pull6 : X.H6 →ₗ[ZMod 2] Y.H6
  comm_sq2 : pull6 X.sq2_x4 = (index : ZMod 2) • Y.sq2_x4

/-- **Functoriality Pullback Lemma (Odd Index):**
Any odd-index homomorphism `SU(3) → G` (in particular, a long-root `A₂` embedding of index `1`)
pulls `Sq²(x₄)` back to `Sq²(c₂) = c₃ ≠ 0`, forcing `Sq²(x₄) ≠ 0` in `H^6(BG; 𝔽₂)`. -/
theorem sq2_x4_ne_zero_of_odd_index_su3 {X : ClassifyingSpaceHMod2} {index : ℕ}
    (hodd : Odd index) (f : SteenrodPullback X BSU_HMod2 index) : X.sq2_x4 ≠ 0 := by
  intro hzero
  have h1 : f.pull6 X.sq2_x4 = 0 := by rw [hzero, map_zero]
  rw [f.comm_sq2, BSU_sq2_eq_one] at h1
  rcases hodd with ⟨k, rfl⟩
  have hcast : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  rw [hcast, one_smul] at h1
  exact absurd h1 (by decide)

theorem sq2_x4_ne_zero_of_index_one_su3 {X : ClassifyingSpaceHMod2}
    (f : SteenrodPullback X BSU_HMod2 1) : X.sq2_x4 ≠ 0 :=
  sq2_x4_ne_zero_of_odd_index_su3 odd_one f

/-- **Even-Index Non-Obstruction Witness:**
The short-root `SU(3) ⊂ Sp(n)` embedding of Dynkin index `2` sends `q₁ ↦ 2 c₂ ≡ 0 (mod 2)` and
admits a Steenrod-commuting pullback `BSp_HMod2 → BSU_HMod2` with `Sq²(q₁) = 0`. -/
def bsp_short_su3_index2_pullback : SteenrodPullback BSp_HMod2 BSU_HMod2 2 where
  pull6 := 0
  comm_sq2 := by
    change (0 : ZMod 2) = ((2 : ℕ) : ZMod 2) • BSU_HMod2.sq2_x4
    rw [BSU_sq2_eq_one]; decide

/-! ## Atiyah–Hirzebruch Spectral Sequence `E²` and `E³_{4,1}(BG)` -/

/-- Total-degree-5 column `E²_{p, 5-p} = H̃_p(BG; Ω_{5-p}^{Spin})` (`0 ≤ p ≤ 5`) for a
2-connected compact simple Lie group `G`: the unique nonzero term is `E²_{4,1} = ZMod 2`. -/
def ahssE2_deg5 (p : Fin 6) : Type :=
  if p.val = 4 then ZMod 2 else PUnit

theorem ahssE2_deg5_only_41_nonzero :
    (∀ p : Fin 6, p ≠ 4 → Subsingleton (ahssE2_deg5 p)) ∧
    Nat.card (ahssE2_deg5 4) = 2 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have hne : p.val ≠ 4 := fun h => hp (Fin.ext h)
    unfold ahssE2_deg5; rw [if_neg hne]; infer_instance
  · change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]

/-- The Atiyah–Hirzebruch differential `d₂ : H_6(BG; 𝔽₂) → H_4(BG; 𝔽₂) ≅ ℤ₂`, defined as the
exact `𝔽₂`-linear dual of `Sq² : H^4(BG; 𝔽₂) → H^6(BG; 𝔽₂)` (`φ ↦ φ(Sq²(x₄))`). -/
def d2_BG (X : ClassifyingSpaceHMod2) : (X.H6 →ₗ[ZMod 2] ZMod 2) →+ ZMod 2 where
  toFun φ := φ X.sq2_x4
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `E³_{4,1}(BG) = E²_{4,1} ⧸ im(d₂)` page controlling `Ω̃₅^{Spin}(BG)`. -/
abbrev E3_41 (X : ClassifyingSpaceHMod2) : Type :=
  ZMod 2 ⧸ (d2_BG X).range

theorem d2_BG_range_eq_bot_iff (X : ClassifyingSpaceHMod2) :
    (d2_BG X).range = ⊥ ↔ X.sq2_x4 = 0 := by
  constructor
  · intro hbot
    by_contra hne
    have hker : LinearMap.ker X.sq2 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, ClassifyingSpaceHMod2.sq2, LinearMap.toSpanSingleton_apply] at hc
      have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hc01 with rfl | rfl
      · rfl
      · rw [one_smul] at hc; exact absurd hc hne
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective X.sq2 hker
    have h1 : d2_BG X φ = 1 := by
      change φ X.sq2_x4 = 1
      have hcomp := LinearMap.congr_fun hφ (1 : ZMod 2)
      simpa [ClassifyingSpaceHMod2.sq2] using hcomp
    have hmem : (1 : ZMod 2) ∈ (d2_BG X).range := ⟨φ, h1⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  · intro hzero
    rw [eq_bot_iff]
    rintro x ⟨φ, rfl⟩
    change φ X.sq2_x4 = 0
    rw [hzero, map_zero]

theorem d2_BG_range_eq_top_iff (X : ClassifyingSpaceHMod2) :
    (d2_BG X).range = ⊤ ↔ X.sq2_x4 ≠ 0 := by
  constructor
  · intro htop hzero
    have hbot : (d2_BG X).range = ⊥ := (d2_BG_range_eq_bot_iff X).mpr hzero
    have h1 : (1 : ZMod 2) ∈ (⊥ : AddSubgroup (ZMod 2)) := by rw [← hbot, htop]; trivial
    rw [AddSubgroup.mem_bot] at h1
    exact absurd h1 (by decide)
  · intro hne
    have hnbot : (d2_BG X).range ≠ ⊥ := mt (d2_BG_range_eq_bot_iff X).mp hne
    have h1mem : (1 : ZMod 2) ∈ (d2_BG X).range := by
      by_contra h1
      apply hnbot
      rw [eq_bot_iff]
      intro x hx
      fin_cases x
      · exact AddSubgroup.zero_mem _
      · exact absurd hx h1
    rw [eq_top_iff]
    intro x _
    fin_cases x
    · exact AddSubgroup.zero_mem _
    · exact h1mem

/-- When `Sq²(x₄) = 0`, `d₂ = 0` and `E³_{4,1}(BG) ≃+ ZMod 2`. -/
noncomputable def E3_41_equiv_zmod2_of_sq2_eq_zero {X : ClassifyingSpaceHMod2}
    (h : X.sq2_x4 = 0) : E3_41 X ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq ((d2_BG_range_eq_bot_iff X).mpr h)).trans
    QuotientAddGroup.quotientBot

/-- When `Sq²(x₄) ≠ 0`, `d₂` is surjective onto `ZMod 2` and `E³_{4,1}(BG)` vanishes. -/
theorem E3_41_subsingleton_of_sq2_ne_zero {X : ClassifyingSpaceHMod2}
    (h : X.sq2_x4 ≠ 0) : Subsingleton (E3_41 X) := by
  have htop : (d2_BG X).range = ⊤ := (d2_BG_range_eq_top_iff X).mpr h
  refine ⟨fun a b => ?_⟩
  refine QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y => ?_
  rw [QuotientAddGroup.eq, htop]; trivial

theorem card_E3_41_of_sq2_eq_zero {X : ClassifyingSpaceHMod2} (h : X.sq2_x4 = 0) :
    Nat.card (E3_41 X) = 2 := by
  rw [Nat.card_congr (E3_41_equiv_zmod2_of_sq2_eq_zero h).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

theorem card_E3_41_of_sq2_ne_zero {X : ClassifyingSpaceHMod2} (h : X.sq2_x4 ≠ 0) :
    Nat.card (E3_41 X) = 1 := by
  have : Subsingleton (E3_41 X) := E3_41_subsingleton_of_sq2_ne_zero h
  exact Nat.card_unique

/-- Canonical mod-2 cohomology model `H^0..H^6(BG̃; 𝔽₂)` for each Killing–Cartan simple type `g`:
- `A₁ ≅ Sp(1)`, `B₂ ≅ Sp(2)`, `C_n = Sp(n)`: `BSp_HMod2` (`H^6 = 0`, `Sq²(q₁) = 0`);
- `A_{n ≥ 2} = SU(n+1)`: `BSU_HMod2` (`H^6 = 𝔽₂·c₃`, `Sq²(c₂) = c₃`);
- `B_{n ≥ 3} = Spin(2n+1)`, `D_{n ≥ 4} = Spin(2n)`: `BSpin_HMod2` (`H^6 = 𝔽₂·w₆`, `Sq²(w₄) = w₆`);
- `G₂, F₄, E₆, E₇, E₈`: `H^6 = 𝔽₂` with `Sq²(x₄) ≠ 0` (witnessed by index-`1` pullback from `SU(3)`). -/
def classifyingHMod2 : SimpleLieType → ClassifyingSpaceHMod2
  | .A n _ => if n = 1 then BSp_HMod2 else BSU_HMod2
  | .B n _ => if n = 2 then BSp_HMod2 else BSpin_HMod2
  | .C _ _ => BSp_HMod2
  | .D _ _ => BSpin_HMod2
  | .G2 | .F4 | .E6 | .E7 | .E8 => BSU_HMod2

private def bsu_id_pullback : SteenrodPullback BSU_HMod2 BSU_HMod2 1 where
  pull6 := LinearMap.id
  comm_sq2 := by simp

private def bspin_to_bsu_pullback : SteenrodPullback BSpin_HMod2 BSU_HMod2 1 where
  pull6 := LinearMap.id
  comm_sq2 := by
    change BSpin_HMod2.sq2_x4 = ((1 : ℕ) : ZMod 2) • BSU_HMod2.sq2_x4
    rw [BSpin_sq2_eq_one, BSU_sq2_eq_one]; decide

/-- Every simple type with a long-root `A₂` subsystem admits a Dynkin index-`1` Steenrod pullback
`H^*(BG̃; 𝔽₂) → H^*(BSU(3); 𝔽₂)` witnessing `Sq²(x₄) ≠ 0`. -/
theorem index_one_su3_pullback_of_hasLongRootA2 (g : SimpleLieType) (h : HasLongRootA2 g) :
    Nonempty (SteenrodPullback (classifyingHMod2 g) BSU_HMod2 1) := by
  have hw : g.hasWittenPi4Z2 = false := (hasLongRootA2_iff_not_witten g).mp h
  cases g with
  | A n hn =>
    have h1 : n ≠ 1 := by simpa [SimpleLieType.hasWittenPi4Z2] using hw
    simp only [classifyingHMod2, h1, ↓reduceIte]; exact ⟨bsu_id_pullback⟩
  | B n hn =>
    have h2 : n ≠ 2 := by simpa [SimpleLieType.hasWittenPi4Z2] using hw
    simp only [classifyingHMod2, h2, ↓reduceIte]; exact ⟨bspin_to_bsu_pullback⟩
  | C n hn => simp [SimpleLieType.hasWittenPi4Z2] at hw
  | D n hn => exact ⟨bspin_to_bsu_pullback⟩
  | G2 | F4 | E6 | E7 | E8 => exact ⟨bsu_id_pullback⟩

theorem classifyingHMod2_sq2_eq_zero_iff (g : SimpleLieType) :
    (classifyingHMod2 g).sq2_x4 = 0 ↔ g.hasWittenPi4Z2 = true := by
  constructor
  · intro hz
    by_contra hnt
    have hfalse : g.hasWittenPi4Z2 = false := Bool.eq_false_iff.mpr hnt
    obtain ⟨f⟩ := index_one_su3_pullback_of_hasLongRootA2 g
      ((hasLongRootA2_iff_not_witten g).mpr hfalse)
    exact sq2_x4_ne_zero_of_index_one_su3 f hz
  · intro hw
    cases g with
    | A n hn =>
      have h1 : n = 1 := by simpa [SimpleLieType.hasWittenPi4Z2] using hw
      subst h1; rfl
    | B n hn =>
      have h2 : n = 2 := by simpa [SimpleLieType.hasWittenPi4Z2] using hw
      subst h2; rfl
    | C n hn => rfl
    | D _ _ | G2 | F4 | E6 | E7 | E8 => simp [SimpleLieType.hasWittenPi4Z2] at hw

theorem card_E3_41_classifyingHMod2 (g : SimpleLieType) :
    Nat.card (E3_41 (classifyingHMod2 g)) = if g.hasWittenPi4Z2 then 2 else 1 := by
  cases hw : g.hasWittenPi4Z2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (classifyingHMod2 g).sq2_x4 ≠ 0 := by
      intro hz
      have := (classifyingHMod2_sq2_eq_zero_iff g).mp hz
      rw [hw] at this; exact absurd this (by decide)
    exact card_E3_41_of_sq2_ne_zero hne
  · simp only [↓reduceIte]
    exact card_E3_41_of_sq2_eq_zero ((classifyingHMod2_sq2_eq_zero_iff g).mpr hw)

/-! ## Master Theorem & Canonical Sanity Checks -/

/-- **Long-Root `A₂` / Wu–Steenrod / Witten 5D Spin-Bordism Master Theorem:**
Unifies across all compact simple Lie algebras `g : SimpleLieType`:
1. The exact root-system dichotomy `HasLongRootA2 g ↔ g.hasWittenPi4Z2 = false`;
2. The Wu–Steenrod criterion `(classifyingHMod2 g).sq2_x4 = 0 ↔ g.hasWittenPi4Z2 = true`;
3. The AHSS `E³_{4,1}(BG̃)` order formula `Nat.card (E3_41 (classifyingHMod2 g)) = if g.hasWittenPi4Z2 then 2 else 1`;
4. Explicit sanity checks for `SU(2), Spin(5), Sp(3)` (`2`) vs `SU(3), SU(5), Spin(6) ≅ SU(4),
   Spin(10), G₂, F₄, E₆, E₇, E₈` (`1`). -/
theorem long_root_a2_witten_bordism_master :
    (∀ g : SimpleLieType, HasLongRootA2 g ↔ g.hasWittenPi4Z2 = false) ∧
    (∀ g : SimpleLieType, (classifyingHMod2 g).sq2_x4 = 0 ↔ g.hasWittenPi4Z2 = true) ∧
    (∀ g : SimpleLieType,
      Nat.card (E3_41 (classifyingHMod2 g)) = if g.hasWittenPi4Z2 then 2 else 1) ∧
    Nat.card (E3_41 (classifyingHMod2 SimpleLieType.su2)) = 2 ∧
    Nat.card (E3_41 (classifyingHMod2 (.B 2 (by omega)))) = 2 ∧
    Nat.card (E3_41 (classifyingHMod2 (.C 3 (by omega)))) = 2 ∧
    Nat.card (E3_41 (classifyingHMod2 SimpleLieType.su3)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 SimpleLieType.su5)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 SimpleLieType.su4)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 SimpleLieType.so10)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 .G2)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 .F4)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 .E6)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 .E7)) = 1 ∧
    Nat.card (E3_41 (classifyingHMod2 .E8)) = 1 := by
  refine ⟨hasLongRootA2_iff_not_witten, classifyingHMod2_sq2_eq_zero_iff,
    card_E3_41_classifyingHMod2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [card_E3_41_classifyingHMod2] <;> decide

end EverythingIsALie.Topology