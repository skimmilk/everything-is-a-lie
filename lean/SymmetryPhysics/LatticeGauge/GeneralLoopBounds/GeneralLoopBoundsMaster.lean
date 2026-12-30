/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2GeneralAreaLaw
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralAreaLaw
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2GeneralLengthBound
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralCoulombBound
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1SingleLinkDecay
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1PackedBlockEnergy

/-!
# General Closed-Loop Bounds for 4D Pure `ℤ₂` and Compact `U(1)` Villain LGT: Master Module

Packages all five components of general-loop Wilson-loop bounds in four-dimensional pure `ℤ₂`
and compact `U(1)` Villain lattice gauge theory, together with explicit non-planar 3D/4D
bent cube-corner loop benchmarks and rectangular comparisons:

1. **Discrete Minimal Spanning-Surface Area & Small-`β` General-Loop Area Laws:**
   - `minSpanAreaZ2` (`ℤ₂`) and `minSpanAreaZ4` (`U(1)` with integer multiplicity), agreeing
     with `R * T` and `|q| * R * T` on planar rectangles (`RectAreaBenchmarks.lean`).
   - `z2BulkWilson_general_area_law` (`0 < β ≤ 2⁻⁵⁰`) and `u1BulkWilson_general_area_law`
     (`0 < β ≤ 1/210`) for EVERY finite closed chain/current.
2. **Large-`β` General-Loop Length Bound for 4D Pure `ℤ₂`:**
   - `z2BulkWilson_general_length_bound` (`2^34 * exp(-2β) < 1`): one constant `z2LengthCoeff β → 0`
     controls EVERY finite closed mod-2 1-chain `J` (including non-planar and multi-component chains).
3. **Large-`β` General-Loop Coulomb-Energy Lower Bound for 4D Compact `U(1)` Villain:**
   - `coulombEnergy4D J` (quadratic form, `E_Coul(q • J) = q² E_Coul(J)`, bounded by
     `(27/4) q² (2R + 2T)` on rectangles) and `u1BulkWilson_general_coulomb_lower_bound` (`β ≥ 170`).
4. **No Universal Linear-Length Lower Bound in `U(1)` Villain (`∀ β > 0`):**
   - Actual expectation upper bound `u1BulkWilson_le_singleLink_charge_decay` and strict counterexample
     `u1BulkWilson_no_universal_linear_length_bound` (`∀ β > 0, ∀ c, ∃ J, u1BulkWilson β J < exp(-c ‖J‖₁)`).
   - Tightly packed unit-charge `{0, ±1}` block family `packedParallelLoops k` with
     `coulombEnergy4D / ‖J‖₁ → ∞` (`tendsto_coulombEnergy4D_div_l1Norm_atTop`).
5. **Non-Planar Bent Cube-Corner Witnesses & Master Theorem (`general_loop_bounds_master`).**
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Explicit Non-Planar 6-Link Bent Cube-Corner Loop Witnesses -/

/-- The `(0, 1)` unit plaquette at the origin `0 ∈ ℤ⁴`. -/
def bentPlaq01 : PlaqZ4 := (⟨(0, 1), by decide⟩, 0)

/-- The `(0, 2)` unit plaquette at the origin `0 ∈ ℤ⁴` (orthogonal to `bentPlaq01`, sharing edge `(0, 0)`). -/
def bentPlaq02 : PlaqZ4 := (⟨(0, 2), by decide⟩, 0)

/-- Explicit non-planar 6-link bent cube-corner `ℤ₂` closed 1-chain spanning directions `0, 1, 2`. -/
def bentCornerChainZ2 : ClosedChainZ2 :=
  plaqChainZ2 bentPlaq01 + plaqChainZ2 bentPlaq02

/-- Explicit non-planar 6-link bent cube-corner `U(1)` closed 1-current of charge `q : ℤ`. -/
def bentCornerCurrentZ4 (q : ℤ) : ClosedCurrentZ4 :=
  q • (plaqCurrentZ4 bentPlaq01 - plaqCurrentZ4 bentPlaq02)

/-- The 6 distinct links of the bent cube-corner loop. -/
private def bentCornerLinks : Finset LinkZ4 :=
  {(0, stepZ4 0 1), (1, 0), (1, stepZ4 0 0), (0, stepZ4 0 2), (2, 0), (2, stepZ4 0 0)}

private lemma card_bentCornerLinks : bentCornerLinks.card = 6 := by
  have hS0 : stepZ4 0 0 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 0
  have hS12 : stepZ4 0 1 ≠ stepZ4 0 2 := fun h => by have := congrFun h 1; simp [stepZ4] at this
  unfold bentCornerLinks
  rw [Finset.card_insert_of_notMem (by simp [hS12]),
      Finset.card_insert_of_notMem (by simp [hS0.symm]),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp [hS0.symm]),
      Finset.card_singleton]

private lemma bentCornerChainZ2_support : bentCornerChainZ2.1.support = bentCornerLinks := by
  have hVal : bentCornerChainZ2.1 = plaqChainZ2Raw bentPlaq01 + plaqChainZ2Raw bentPlaq02 := rfl
  have hS0 : stepZ4 0 0 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 0
  have hS1 : stepZ4 0 1 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 1
  have hS2 : stepZ4 0 2 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 2
  have hS12 : stepZ4 0 1 ≠ stepZ4 0 2 := fun h => by have := congrFun h 1; simp [stepZ4] at this
  ext e
  rw [Finsupp.mem_support_iff, hVal]
  unfold plaqChainZ2Raw bentPlaq01 bentPlaq02 bentCornerLinks
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  rcases e with ⟨μ, v⟩
  by_cases h1 : (0, 0) = (μ, v)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    have h00 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hS1, hS1.symm, hS2, hS2.symm, h00]
  · by_cases h2 : (0, stepZ4 0 1) = (μ, v)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp [hS1.symm, hS12.symm]
    · by_cases h3 : (1, 0) = (μ, v)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        simp [hS0]
      · by_cases h4 : (1, stepZ4 0 0) = (μ, v)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
          simp [hS0.symm]
        · by_cases h5 : (0, stepZ4 0 2) = (μ, v)
          · rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩
            simp [hS2.symm, hS12]
          · by_cases h6 : (2, 0) = (μ, v)
            · rcases Prod.mk.inj h6 with ⟨rfl, rfl⟩
              simp [hS0]
            · by_cases h7 : (2, stepZ4 0 0) = (μ, v)
              · rcases Prod.mk.inj h7 with ⟨rfl, rfl⟩
                simp [hS0.symm]
              · simp [h1, h2, h3, h4, h5, h6, h7, Ne.symm h2, Ne.symm h3, Ne.symm h4,
                  Ne.symm h5, Ne.symm h6, Ne.symm h7]

theorem card_support_bentCornerChainZ2 : bentCornerChainZ2.1.support.card = 6 := by
  rw [bentCornerChainZ2_support, card_bentCornerLinks]

theorem bentCornerChainZ2_nonplanar (α β : Fin 4) :
    ∃ e ∈ bentCornerChainZ2.1.support, e.1 ≠ α ∧ e.1 ≠ β := by
  rw [bentCornerChainZ2_support]
  by_cases h0 : (0 : Fin 4) ≠ α ∧ (0 : Fin 4) ≠ β
  · exact ⟨(0, stepZ4 0 1), by simp [bentCornerLinks], h0⟩
  · by_cases h1 : (1 : Fin 4) ≠ α ∧ (1 : Fin 4) ≠ β
    · exact ⟨(1, 0), by simp [bentCornerLinks], h1⟩
    · refine ⟨(2, 0), by simp [bentCornerLinks], ?_⟩
      fin_cases α <;> fin_cases β <;> simp_all

private lemma boundaryZ4_singleton_eq_plaqChainZ2Raw (p : PlaqZ4) (e : LinkZ4) :
    boundaryZ4 {p} e = plaqChainZ2Raw p e := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩; rcases e with ⟨α, v⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  have hSμ : stepZ4 w μ ≠ w := stepZ4_ne_self w μ
  have hSν : stepZ4 w ν ≠ w := stepZ4_ne_self w ν
  unfold boundaryZ4 plaqEdgesZ4 plaqChainZ2Raw
  simp only [Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Finsupp.add_apply,
    Finsupp.single_apply, Prod.mk.injEq]
  by_cases h1 : α = μ ∧ v = w
  · rcases h1 with ⟨rfl, rfl⟩; simp [hμν.symm, hSν]
  · by_cases h2 : α = ν ∧ v = stepZ4 w μ
    · rcases h2 with ⟨rfl, rfl⟩; simp [hμν, hSμ.symm]
    · by_cases h3 : α = μ ∧ v = stepZ4 w ν
      · rcases h3 with ⟨rfl, rfl⟩; simp [hμν.symm, hSν.symm]
      · by_cases h4 : α = ν ∧ v = w
        · rcases h4 with ⟨rfl, rfl⟩; simp [hμν, hSμ]
        · have h1' : ¬(μ = α ∧ w = v) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
          have h2' : ¬(ν = α ∧ stepZ4 w μ = v) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
          have h3' : ¬(μ = α ∧ stepZ4 w ν = v) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
          have h4' : ¬(ν = α ∧ w = v) := fun h => h4 ⟨h.1.symm, h.2.symm⟩
          simp [h1, h2, h3, h4, h1', h2', h3', h4']

theorem minSpanAreaZ2_bentCornerChainZ2 : minSpanAreaZ2 bentCornerChainZ2 = 2 := by
  have hNe : bentPlaq01 ≠ bentPlaq02 := fun h => by
    have := congrArg (fun p : PlaqZ4 => p.1.1.2) h; simp [bentPlaq01, bentPlaq02] at this
  have hLe : minSpanAreaZ2 bentCornerChainZ2 ≤ 2 := by
    have hB : ∀ e : LinkZ4, boundaryZ4 {bentPlaq01, bentPlaq02} e = bentCornerChainZ2.1 e := fun e => by
      have hPair : boundaryZ4 {bentPlaq01, bentPlaq02} e =
          boundaryZ4 {bentPlaq01} e + boundaryZ4 {bentPlaq02} e := by
        unfold boundaryZ4; rw [Finset.sum_pair hNe, Finset.sum_singleton, Finset.sum_singleton]
      rw [hPair, boundaryZ4_singleton_eq_plaqChainZ2Raw, boundaryZ4_singleton_eq_plaqChainZ2Raw]; rfl
    calc minSpanAreaZ2 bentCornerChainZ2 ≤ ({bentPlaq01, bentPlaq02} : Finset PlaqZ4).card := minSpanAreaZ2_le hB
      _ = 2 := by simp [hNe]
  have hGe : 2 ≤ minSpanAreaZ2 bentCornerChainZ2 := by
    have h4 := card_support_le_four_mul_minSpanAreaZ2 bentCornerChainZ2
    rw [card_support_bentCornerChainZ2] at h4; omega
  omega

private lemma bentCornerCurrentZ4_one_apply (e : LinkZ4) :
    (bentCornerCurrentZ4 1).1 e =
      if e = (0, stepZ4 0 1) then -1
      else if e = (1, 0) then -1
      else if e = (1, stepZ4 0 0) then 1
      else if e = (0, stepZ4 0 2) then 1
      else if e = (2, 0) then 1
      else if e = (2, stepZ4 0 0) then -1
      else 0 := by
  have hVal : (bentCornerCurrentZ4 1).1 = plaqCurrentRaw bentPlaq01 - plaqCurrentRaw bentPlaq02 := by
    unfold bentCornerCurrentZ4; rw [one_smul]; rfl
  rw [hVal]; unfold plaqCurrentRaw bentPlaq01 bentPlaq02
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hS0 : stepZ4 0 0 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 0
  have hS1 : stepZ4 0 1 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 1
  have hS2 : stepZ4 0 2 ≠ (0 : SiteZ4) := stepZ4_ne_self 0 2
  have hS12 : stepZ4 0 1 ≠ stepZ4 0 2 := fun h => by have := congrFun h 1; simp [stepZ4] at this
  rcases e with ⟨μ, v⟩
  by_cases h1 : (0, 0) = (μ, v)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    simp [hS1, hS1.symm, hS2, hS2.symm]
  · by_cases h2 : (0, stepZ4 0 1) = (μ, v)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [hS1.symm, hS12.symm]
    · by_cases h3 : (1, 0) = (μ, v)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; simp [hS0]
      · by_cases h4 : (1, stepZ4 0 0) = (μ, v)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; simp [hS0, hS0.symm]
        · by_cases h5 : (0, stepZ4 0 2) = (μ, v)
          · rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩; simp [hS2.symm, hS12, hS12.symm]
          · by_cases h6 : (2, 0) = (μ, v)
            · rcases Prod.mk.inj h6 with ⟨rfl, rfl⟩; simp [hS0]
            · by_cases h7 : (2, stepZ4 0 0) = (μ, v)
              · rcases Prod.mk.inj h7 with ⟨rfl, rfl⟩; simp [hS0, hS0.symm]
              · simp [h1, h2, h3, h4, h5, h6, h7, Ne.symm h2, Ne.symm h3, Ne.symm h4,
                  Ne.symm h5, Ne.symm h6, Ne.symm h7]

theorem l1NormCurrent_bentCornerCurrentZ4 (q : ℤ) :
    l1NormCurrent (bentCornerCurrentZ4 q).1 = 6 * q.natAbs := by
  have hScale : (bentCornerCurrentZ4 q).1 = q • (bentCornerCurrentZ4 1).1 := by
    unfold bentCornerCurrentZ4; rw [one_smul]; rfl
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hScale, l1NormCurrent]
  have hSupp : (bentCornerCurrentZ4 q).1.support = bentCornerLinks := by
    ext e; rw [Finsupp.mem_support_iff, hScale, Finsupp.smul_apply, smul_eq_mul,
      bentCornerCurrentZ4_one_apply]
    simp only [bentCornerLinks, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  unfold l1NormCurrent; rw [hSupp]
  have hEach : ∀ e ∈ bentCornerLinks, ((bentCornerCurrentZ4 q).1 e).natAbs = q.natAbs := fun e he => by
    rw [hScale, Finsupp.smul_apply, smul_eq_mul, bentCornerCurrentZ4_one_apply]
    simp only [bentCornerLinks, Finset.mem_insert, Finset.mem_singleton] at he
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, card_bentCornerLinks, smul_eq_mul]

theorem bentCornerCurrentZ4_nonplanar {q : ℤ} (hq : q ≠ 0) (α β : Fin 4) :
    ∃ e ∈ (bentCornerCurrentZ4 q).1.support, e.1 ≠ α ∧ e.1 ≠ β := by
  have hScale : (bentCornerCurrentZ4 q).1 = q • (bentCornerCurrentZ4 1).1 := by
    unfold bentCornerCurrentZ4; rw [one_smul]; rfl
  have hSupp : (bentCornerCurrentZ4 q).1.support = bentCornerLinks := by
    ext e; rw [Finsupp.mem_support_iff, hScale, Finsupp.smul_apply, smul_eq_mul,
      bentCornerCurrentZ4_one_apply]
    simp only [bentCornerLinks, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  rw [hSupp]
  by_cases h0 : (0 : Fin 4) ≠ α ∧ (0 : Fin 4) ≠ β
  · exact ⟨(0, stepZ4 0 1), by simp [bentCornerLinks], h0⟩
  · by_cases h1 : (1 : Fin 4) ≠ α ∧ (1 : Fin 4) ≠ β
    · exact ⟨(1, 0), by simp [bentCornerLinks], h1⟩
    · refine ⟨(2, 0), by simp [bentCornerLinks], ?_⟩
      fin_cases α <;> fin_cases β <;> simp_all

theorem minSpanAreaZ4_bentCornerCurrentZ4 (q : ℤ) :
    minSpanAreaZ4 (bentCornerCurrentZ4 q) = 2 * q.natAbs := by
  have hScale : (bentCornerCurrentZ4 q).1 = q • (bentCornerCurrentZ4 1).1 := by
    unfold bentCornerCurrentZ4; rw [one_smul]; rfl
  have hLe : minSpanAreaZ4 (bentCornerCurrentZ4 q) ≤ 2 * q.natAbs := by
    let S : Current2Z4 := Finsupp.single bentPlaq01 q - Finsupp.single bentPlaq02 q
    have hB : boundaryCurrent2Z4 S = (bentCornerCurrentZ4 q).1 := by
      dsimp only [S]; rw [map_sub, boundaryCurrent2Z4_single, boundaryCurrent2Z4_single, ← smul_sub]; rfl
    refine (minSpanAreaZ4_le hB).trans ?_
    have hSub : S.support ⊆ {bentPlaq01, bentPlaq02} :=
      Finsupp.support_sub.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp)) (Finsupp.support_single_subset.trans (by simp)))
    have hNe : bentPlaq01 ≠ bentPlaq02 := fun h => by
      have := congrArg (fun p : PlaqZ4 => p.1.1.2) h; simp [bentPlaq01, bentPlaq02] at this
    calc l1AreaCurrent2 S ≤ ∑ p ∈ ({bentPlaq01, bentPlaq02} : Finset PlaqZ4), (S p).natAbs :=
          Finset.sum_le_sum_of_subset hSub
      _ = (S bentPlaq01).natAbs + (S bentPlaq02).natAbs := by rw [Finset.sum_pair hNe]
      _ = 2 * q.natAbs := by simp [S, hNe, hNe.symm]; omega
  -- Lower bound: no plaquette `p` touches both `(0, stepZ4 0 1)` and `(0, stepZ4 0 2)`.
  have hGe : 2 * q.natAbs ≤ minSpanAreaZ4 (bentCornerCurrentZ4 q) := by
    obtain ⟨S, hSB, hSA⟩ := exists_min_spanning_current2_Z4 (bentCornerCurrentZ4 q)
    rw [← hSA]
    let e1 : LinkZ4 := (0, stepZ4 0 1)
    let e2 : LinkZ4 := (0, stepZ4 0 2)
    let P1 := S.support.filter fun p => plaqCurrentRaw p e1 ≠ 0
    let P2 := S.support.filter fun p => plaqCurrentRaw p e2 ≠ 0
    have hDisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩
      have hCoord : ∀ (a : Fin 4), a = 1 ∨ a = 2 → plaqCurrentRaw (⟨(μ, ν), hlt⟩, w) (0, stepZ4 0 a) ≠ 0 →
          μ = 0 ∧ (w = stepZ4 0 a ∨ stepZ4 w ν = stepZ4 0 a) := fun a _ hne => by
        unfold plaqCurrentRaw at hne
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq] at hne
        have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
        by_cases hμ0 : μ = 0
        · refine ⟨hμ0, ?_⟩
          by_contra hNo; push Not at hNo
          simp [hμ0, hν0, hNo.1, hNo.2] at hne
        · exfalso; simp [hμ0, hν0] at hne
      obtain ⟨rfl, hw1⟩ := hCoord 1 (Or.inl rfl) hp1
      obtain ⟨_, hw2⟩ := hCoord 2 (Or.inr rfl) hp2
      rcases hw1 with rfl | hw1 <;> rcases hw2 with hEq | hw2
      · have := congrFun hEq 1; simp [stepZ4] at this
      · have h1c := congrFun hw2 1; have h2c := congrFun hw2 2
        fin_cases ν <;> simp [stepZ4] at hlt h1c h2c
      · rw [hEq] at hw1
        have h1c := congrFun hw1 1; have h2c := congrFun hw1 2
        fin_cases ν <;> simp [stepZ4] at hlt h1c h2c
      · have h1c := congrFun (hw1.symm.trans hw2) 1
        simp [stepZ4] at h1c
    have hLeSum : ∀ e : LinkZ4, ((bentCornerCurrentZ4 q).1 e).natAbs ≤
        ∑ p ∈ S.support.filter (fun p => plaqCurrentRaw p e ≠ 0), (S p).natAbs := fun e => by
      rw [← hSB, boundaryCurrent2Z4_apply]
      have hFilt : ∑ p ∈ S.support, S p * plaqCurrentRaw p e =
          ∑ p ∈ S.support.filter (fun p => plaqCurrentRaw p e ≠ 0), S p * plaqCurrentRaw p e := by
        rw [← Finset.sum_filter_add_sum_filter_not S.support (fun p => plaqCurrentRaw p e ≠ 0)]
        have hZ : ∑ p ∈ S.support.filter (fun p => ¬plaqCurrentRaw p e ≠ 0), S p * plaqCurrentRaw p e = 0 :=
          Finset.sum_eq_zero fun p hp => by have h0 : plaqCurrentRaw p e = 0 := not_not.mp (Finset.mem_filter.mp hp).2; simp [h0]
        omega
      rw [hFilt]
      have hAbs1 : ∀ p : PlaqZ4, (plaqCurrentRaw p e).natAbs ≤ 1 := fun p => by
        rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩; rcases e with ⟨α, v⟩; unfold plaqCurrentRaw
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
        have hμν : μ ≠ ν := ne_of_lt hlt
        have hSμ : stepZ4 w μ ≠ w := stepZ4_ne_self w μ
        have hSν : stepZ4 w ν ≠ w := stepZ4_ne_self w ν
        by_cases h1 : μ = α ∧ w = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [hμν.symm, hSν]
        · by_cases h2 : μ = α ∧ stepZ4 w ν = v
          · rcases h2 with ⟨rfl, rfl⟩; simp [hμν.symm, hSν.symm]
          · by_cases h3 : ν = α ∧ w = v
            · rcases h3 with ⟨rfl, rfl⟩; simp [hμν, hSμ]
            · by_cases h4 : ν = α ∧ stepZ4 w μ = v
              · rcases h4 with ⟨rfl, rfl⟩; simp [hμν, hSμ.symm]
              · simp [h1, h2, h3, h4]
      have hTri : ∀ (s : Finset PlaqZ4) (f : PlaqZ4 → ℤ), (∑ p ∈ s, f p).natAbs ≤ ∑ p ∈ s, (f p).natAbs := by
        intro s f; classical induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      calc (∑ p ∈ S.support.filter (fun p => plaqCurrentRaw p e ≠ 0), S p * plaqCurrentRaw p e).natAbs
          ≤ ∑ p ∈ S.support.filter (fun p => plaqCurrentRaw p e ≠ 0), (S p * plaqCurrentRaw p e).natAbs := hTri _ _
        _ ≤ ∑ p ∈ S.support.filter (fun p => plaqCurrentRaw p e ≠ 0), (S p).natAbs :=
            Finset.sum_le_sum fun p _ => by
              rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left _ (hAbs1 p)).trans_eq (mul_one _)
    have hV1 : ((bentCornerCurrentZ4 q).1 e1).natAbs = q.natAbs := by
      rw [hScale, Finsupp.smul_apply, smul_eq_mul, bentCornerCurrentZ4_one_apply]; simp [e1]
    have hV2 : ((bentCornerCurrentZ4 q).1 e2).natAbs = q.natAbs := by
      have h12 : stepZ4 0 2 ≠ stepZ4 0 1 := fun h => by have := congrFun h 1; simp [stepZ4] at this
      rw [hScale, Finsupp.smul_apply, smul_eq_mul, bentCornerCurrentZ4_one_apply]
      simp [e2, h12]
    have h1 : q.natAbs ≤ ∑ p ∈ P1, (S p).natAbs := by have := hLeSum e1; rw [hV1] at this; exact this
    have h2 : q.natAbs ≤ ∑ p ∈ P2, (S p).natAbs := by have := hLeSum e2; rw [hV2] at this; exact this
    have hSub : P1 ∪ P2 ⊆ S.support := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hUnion : (∑ p ∈ P1, (S p).natAbs) + (∑ p ∈ P2, (S p).natAbs) ≤ l1AreaCurrent2 S := by
      rw [← Finset.sum_union hDisj]; exact Finset.sum_le_sum_of_subset hSub
    omega
  omega

/-! ### 2. Concrete Non-Planar Benchmarks & Rectangular Comparisons -/

theorem z2BulkWilson_bentCorner_small_beta {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / (2 : ℝ) ^ 50) :
    0 ≤ z2BulkWilson β bentCornerChainZ2 ∧
    z2BulkWilson β bentCornerChainZ2 ≤ Real.exp (-z2AreaTension β * 2) := by
  obtain ⟨h0, hUp, _⟩ := z2BulkWilson_general_area_law hβ hSmall bentCornerChainZ2
  rw [minSpanAreaZ2_bentCornerChainZ2] at hUp
  exact ⟨h0, by simpa using hUp⟩

theorem z2BulkWilson_bentCorner_large_beta {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-z2LengthCoeff β * 6) ≤ z2BulkWilson β bentCornerChainZ2 ∧
    z2BulkWilson β bentCornerChainZ2 ≤ 1 := by
  have h := z2BulkWilson_general_length_bound hLarge bentCornerChainZ2
  rw [card_support_bentCornerChainZ2] at h; simpa using h

theorem u1BulkWilson_bentCorner_small_beta (q : ℤ) {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210) :
    0 < u1BulkWilson β (bentCornerCurrentZ4 q) ∧
    u1BulkWilson β (bentCornerCurrentZ4 q) ≤ Real.exp (-(1 / (8 * β)) * (2 * (q.natAbs : ℝ))) := by
  have h := u1BulkWilson_general_area_law hβ hSmall (bentCornerCurrentZ4 q)
  rw [minSpanAreaZ4_bentCornerCurrentZ4] at h
  simpa [Nat.cast_mul] using h

theorem u1BulkWilson_bentCorner_large_beta (q : ℤ) {β : ℝ} (hβ : 170 ≤ β) :
    Real.exp (-(16 * (1 / (2 * β) + 1)) * ((q : ℝ) ^ 2 * coulombEnergy4D (bentCornerCurrentZ4 1))) ≤
      u1BulkWilson β (bentCornerCurrentZ4 q) ∧
    u1BulkWilson β (bentCornerCurrentZ4 q) ≤ 1 := by
  have h := u1BulkWilson_general_coulomb_lower_bound hβ (bentCornerCurrentZ4 q)
  have hE : coulombEnergy4D (bentCornerCurrentZ4 q) = (q : ℝ) ^ 2 * coulombEnergy4D (bentCornerCurrentZ4 1) := by
    have hScale : bentCornerCurrentZ4 q = q • bentCornerCurrentZ4 1 := by unfold bentCornerCurrentZ4; rw [one_smul]
    rw [hScale, coulombEnergy4D_zsmul]
  rw [hE] at h; exact h

theorem z2BulkWilson_general_area_law_rect (v₀ : SiteZ4) (R T : ℕ)
    {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / (2 : ℝ) ^ 50) :
    0 ≤ z2BulkWilson β (rectChainZ2 v₀ R T) ∧
    z2BulkWilson β (rectChainZ2 v₀ R T) ≤ Real.exp (-z2AreaTension β * ((R : ℝ) * (T : ℝ))) := by
  obtain ⟨h0, hUp, _⟩ := z2BulkWilson_general_area_law hβ hSmall (rectChainZ2 v₀ R T)
  rw [minSpanAreaZ2_rectChainZ2 v₀ R T] at hUp
  exact ⟨h0, by simpa [Nat.cast_mul] using hUp⟩

theorem u1BulkWilson_general_area_law_rect (v₀ : SiteZ4) (q : ℤ) (R T : ℕ)
    {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210) :
    0 < u1BulkWilson β (rectCurrentZ4 v₀ q R T) ∧
    u1BulkWilson β (rectCurrentZ4 v₀ q R T) ≤
      Real.exp (-(1 / (8 * β)) * ((q.natAbs : ℝ) * (R : ℝ) * (T : ℝ))) := by
  have h := u1BulkWilson_general_area_law hβ hSmall (rectCurrentZ4 v₀ q R T)
  rw [minSpanAreaZ4_rectCurrentZ4 v₀ q R T] at h
  simpa [Nat.cast_mul, mul_assoc] using h

/-! ### 3. Master Theorem: General Closed-Loop Bounds for 4D `ℤ₂` and Compact `U(1)` Villain -/

/-- **General Closed-Loop Bounds Master Theorem for 4D Pure `ℤ₂` and Compact `U(1)` Villain LGT:**
1. Exact minimal spanning-surface areas on rectangles (`R * T`, `|q| * R * T`) and non-planar
   6-link bent cube-corner loops (`minSpanAreaZ2 = 2`, `minSpanAreaZ4 = 2 * |q|`).
2. Small-`β` general-loop area laws for EVERY closed `ℤ₂` 1-chain (`0 < β ≤ 2⁻⁵⁰`) and EVERY
   closed `U(1)` integer 1-current (`0 < β ≤ 1/210`).
3. Large-`β` general-loop length bound for EVERY closed `ℤ₂` 1-chain (`2^34 exp(-2β) < 1`) with
   a single length coefficient `z2LengthCoeff β → 0` as `β → ∞`.
4. Large-`β` general-loop Coulomb-energy lower bound for EVERY closed `U(1)` integer 1-current
   (`β ≥ 170`), where `coulombEnergy4D` is a nonnegative quadratic form recovering `O(q² (R + T))`
   on planar rectangles.
5. Strict disproof of any universal linear-length lower bound in 4D `U(1)` Villain at EVERY `β > 0`
   (via the actual single-link Gaussian charge-decay expectation upper bound), plus the tightly
   packed `{0, ±1}` unit-charge block family with `coulombEnergy4D / ‖J‖₁ → ∞`. -/
theorem general_loop_bounds_master :
    -- (1) Non-planar 6-link bent cube-corner benchmarks + rectangular exact areas:
    (bentCornerChainZ2.1.support.card = 6 ∧ minSpanAreaZ2 bentCornerChainZ2 = 2 ∧
      (∀ q : ℤ, l1NormCurrent (bentCornerCurrentZ4 q).1 = 6 * q.natAbs ∧
        minSpanAreaZ4 (bentCornerCurrentZ4 q) = 2 * q.natAbs) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        minSpanAreaZ2 (rectChainZ2 v₀ R T) = R * T ∧
        ∀ q : ℤ, minSpanAreaZ4 (rectCurrentZ4 v₀ q R T) = q.natAbs * R * T)) ∧
    -- (2) Small-β general-loop area laws for ℤ₂ and U(1) Villain:
    ((∀ (β : ℝ), 0 < β → β ≤ 1 / (2 : ℝ) ^ 50 → ∀ J : ClosedChainZ2,
        0 ≤ z2BulkWilson β J ∧ z2BulkWilson β J ≤ Real.exp (-z2AreaTension β * (minSpanAreaZ2 J : ℝ)) ∧
        0 < z2AreaTension β) ∧
      (∀ (β : ℝ), 0 < β → β ≤ 1 / 210 → ∀ J : ClosedCurrentZ4,
        0 < u1BulkWilson β J ∧ u1BulkWilson β J ≤ Real.exp (-(1 / (8 * β)) * (minSpanAreaZ4 J : ℝ)))) ∧
    -- (3) Large-β general-loop length bound for ℤ₂:
    ((∀ (β : ℝ), (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1 →
        0 < z2LengthCoeff β ∧ ∀ J : ClosedChainZ2,
          Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ)) ≤ z2BulkWilson β J ∧
          z2BulkWilson β J ≤ 1) ∧
      Tendsto z2LengthCoeff atTop (𝓝 0)) ∧
    -- (4) Large-β Coulomb-energy lower bound & universal free-photon upper bound for U(1) Villain:
    ((∀ J : ClosedCurrentZ4, 0 ≤ coulombEnergy4D J ∧
        ∀ q : ℤ, coulombEnergy4D (q • J) = (q : ℝ) ^ 2 * coulombEnergy4D J) ∧
      (∀ (v₀ : SiteZ4) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        coulombEnergy4D (rectCurrentZ4 v₀ q R T) ≤ (27 / 4 : ℝ) * (q : ℝ) ^ 2 * (2 * (R : ℝ) + 2 * (T : ℝ))) ∧
      (∀ (β : ℝ), 0 < β → ∀ J : ClosedCurrentZ4,
        u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J)) ∧
      (∀ (β : ℝ), 170 ≤ β → ∀ J : ClosedCurrentZ4,
        Real.exp (-(16 * (1 / (2 * β) + 1)) * coulombEnergy4D J) ≤ u1BulkWilson β J ∧
        u1BulkWilson β J ≤ 1)) ∧
    -- (5) Strict disproof of any universal linear-length lower bound in U(1) Villain (∀ β > 0),
    --     both for multi-charge currents and for unit-charge {0, ±1} blocks:
    ((∀ (β : ℝ), 0 < β → ∀ c : ℝ,
        ∃ J : ClosedCurrentZ4, u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))) ∧
      (∀ (β : ℝ), 0 < β → ∀ c : ℝ,
        ∃ J : ClosedCurrentZ4, (∀ e : LinkZ4, |J.1 e| ≤ 1) ∧
          u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))) ∧
      (∀ k : ℕ, (∀ e : LinkZ4, |(packedParallelLoops k).1 e| ≤ 1) ∧
        l1NormCurrent (packedParallelLoops k).1 = 4 * k ^ 3) ∧
      Tendsto (fun k : ℕ => coulombEnergy4D (packedParallelLoops k) /
        (l1NormCurrent (packedParallelLoops k).1 : ℝ)) atTop atTop) :=
  ⟨⟨card_support_bentCornerChainZ2, minSpanAreaZ2_bentCornerChainZ2,
    fun q => ⟨l1NormCurrent_bentCornerCurrentZ4 q, minSpanAreaZ4_bentCornerCurrentZ4 q⟩,
    fun v₀ R T _ _ => ⟨minSpanAreaZ2_rectChainZ2 v₀ R T,
      fun q => minSpanAreaZ4_rectCurrentZ4 v₀ q R T⟩⟩,
   ⟨fun _ hβ hS J => z2BulkWilson_general_area_law hβ hS J,
    fun _ hβ hS J => u1BulkWilson_general_area_law hβ hS J⟩,
   ⟨fun _ hL => ⟨z2LengthCoeff_pos hL, fun J => z2BulkWilson_general_length_bound hL J⟩,
    tendsto_z2LengthCoeff_zero⟩,
   ⟨fun J => ⟨coulombEnergy4D_nonneg J, fun q => coulombEnergy4D_zsmul q J⟩,
    fun v₀ q _ _ hR hT => coulombEnergy4D_rectCurrentZ4_le v₀ q hR hT,
    fun _ hβ J => u1BulkWilson_le_exp_neg_coulombEnergy hβ J,
    fun _ hβ J => u1BulkWilson_general_coulomb_lower_bound hβ J⟩,
   ⟨fun _ hβ c => u1BulkWilson_no_universal_linear_length_bound hβ c,
    fun _ hβ c => u1BulkWilson_no_universal_linear_length_bound_unit_charge hβ c,
    fun k => ⟨packedParallelLoops_unit_charge k, l1NormCurrent_packedParallelLoops k⟩,
    tendsto_coulombEnergy4D_div_l1Norm_atTop⟩⟩

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
