/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaTorusPolymer

/-!
# Periodic 4-Torus `T⁴(L)` Mod-2 Coboundaries, Flat Sectors & Small-Cluster Poincaré Lemma

Establishes the exact low-temperature coboundary representation of 4D pure `ℤ₂` Wilson LGT on the
periodic 4-torus `T⁴(L)` (`[NeZero L]`):

1. `torusPlaqZ2`, `torusExcitedPlaqs`, `torusImPlaqs`, and `torusGaugeKer`:
   the periodic partition function sums over **ALL** link configurations `U : TorusLink4D L → ZMod 2`,
   explicitly including **ALL** `2^4 = 16` flat holonomy sectors (nontrivial winding loops in
   `H¹(T⁴; ℤ₂)`) inside `torusGaugeKer L`. Every coboundary `ω ∈ torusImPlaqs L` has the exact same
   fiber cardinality `(torusGaugeKer L).card > 0`.
2. `z2LocalTorusExpect_eq_im_ratio`: rewrites `z2LocalTorusExpect L β (z2WilsonLoopObs J.1)`
   identically as a ratio of sums over `torusImPlaqs L` for any finite closed 1-chain `J` with
   spanning surface `S₀` embedded inside `Λ_{L - 2} ↪ T⁴(L)` (discrete mod-2 Stokes on `T⁴(L)`).
3. `mem_torusImPlaqs_of_small_cluster` & `biUnion_mem_torusImPlaqs_of_small`: every 3-cube-connected
   closed 2-cocycle `γ ∈ torusCocyclePolymers L` with `2 * γ.plaqs.card + 4 ≤ L` (`6 ≤ L`) is a
   coboundary on `T⁴(L)` (`γ.plaqs ∈ torusImPlaqs L`), proved by translating `γ` to the center of
   `T⁴(L)` and applying `exists_compact_potential_Z2`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

local instance instTopZMod2TorC : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2TorC : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2TorC : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Torus Mod-2 Plaquette Curl, Coboundary Image & Flat-Sector Kernel -/

/-- Mod-2 plaquette curl on `T⁴(L)`. -/
def torusPlaqZ2 (L : ℕ) (U : TorusLink4D L → ZMod 2) (p : TorusPlaq4D L) : ZMod 2 :=
  U (torusPlaqEdge1 p) + U (torusPlaqEdge2 p) + U (torusPlaqEdge3 p) + U (torusPlaqEdge4 p)

lemma torusPlaqZ2_add (L : ℕ) (U V : TorusLink4D L → ZMod 2) (p : TorusPlaq4D L) :
    torusPlaqZ2 L (fun e => U e + V e) p = torusPlaqZ2 L U p + torusPlaqZ2 L V p := by
  unfold torusPlaqZ2; ring

/-- Excited plaquette set of a `T⁴(L)` configuration `U`. -/
def torusExcitedPlaqs (L : ℕ) [NeZero L] (U : TorusLink4D L → ZMod 2) : Finset (TorusPlaq4D L) :=
  Finset.univ.filter fun p : TorusPlaq4D L => torusPlaqZ2 L U p = 1

/-- Exact image of `U ↦ torusExcitedPlaqs L U` (all homologically trivial mod-2 2-cocycles on `T⁴(L)`). -/
def torusImPlaqs (L : ℕ) [NeZero L] : Finset (Finset (TorusPlaq4D L)) :=
  Finset.univ.image (torusExcitedPlaqs L)

/-- Full flat-configuration kernel on `T⁴(L)` (includes ALL `2^4 = 16` flat holonomy sectors
with nontrivial Polyakov loops winding around `T⁴(L)`). -/
def torusGaugeKer (L : ℕ) [NeZero L] : Finset (TorusLink4D L → ZMod 2) :=
  Finset.univ.filter fun U => ∀ p : TorusPlaq4D L, torusPlaqZ2 L U p = 0

lemma torusGaugeKer_card_pos (L : ℕ) [NeZero L] : 0 < (torusGaugeKer L).card :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => by simp [torusPlaqZ2]⟩⟩

lemma torusExcitedPlaqs_eq_iff (L : ℕ) [NeZero L] (U : TorusLink4D L → ZMod 2)
    (ω : Finset (TorusPlaq4D L)) :
    torusExcitedPlaqs L U = ω ↔ ∀ p, torusPlaqZ2 L U p = if p ∈ ω then 1 else 0 := by
  constructor
  · rintro rfl p; unfold torusExcitedPlaqs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (torusPlaqZ2 L U p) with h | h <;> simp [h]
  · intro h; ext p; simp only [torusExcitedPlaqs, Finset.mem_filter, Finset.mem_univ, true_and, h p]
    by_cases hp : p ∈ ω <;> simp [hp]

lemma card_torusFiber (L : ℕ) [NeZero L] {ω : Finset (TorusPlaq4D L)} (hω : ω ∈ torusImPlaqs L) :
    (Finset.univ.filter fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω).card =
      (torusGaugeKer L).card := by
  rcases Finset.mem_image.mp hω with ⟨U₀, _, hU₀⟩
  have hU₀' := (torusExcitedPlaqs_eq_iff L U₀ ω).mp hU₀
  refine Finset.card_bij (fun U _ e => U e + U₀ e) ?_ ?_ ?_
  · intro U hU
    have hU' := (torusExcitedPlaqs_eq_iff L U ω).mp (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => ?_⟩
    rw [torusPlaqZ2_add, hU' p, hU₀' p, z2_add_self]
  · intro U₁ _ U₂ _ hEq; funext e
    have he := congrFun hEq e
    calc U₁ e = (U₁ e + U₀ e) + U₀ e := by rw [add_assoc, z2_add_self, add_zero]
      _ = (U₂ e + U₀ e) + U₀ e := by rw [he]
      _ = U₂ e := by rw [add_assoc, z2_add_self, add_zero]
  · intro V hV
    have hV0 := (Finset.mem_filter.mp hV).2
    refine ⟨fun e => V e + U₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (torusExcitedPlaqs_eq_iff L _ ω).mpr fun p => by rw [torusPlaqZ2_add, hV0 p, zero_add, hU₀' p]⟩,
      funext fun e => by rw [add_assoc, z2_add_self, add_zero]⟩

lemma torusPlaqZ2_bianchi (L : ℕ) (U : TorusLink4D L → ZMod 2) (c : TorusCube3 L) :
    (∑ p ∈ torusCube3Faces L c, torusPlaqZ2 L U p) = 0 := by
  rcases c with ⟨σ, v⟩
  have hStepComm : ∀ (x : TorusSite4D L) (a b : Fin 4),
      torusStep L (torusStep L x a) b = torusStep L (torusStep L x b) a := fun x a b =>
    funext fun ρ => by unfold torusStep; split_ifs <;> ring
  have hSix : ∀ {μ ν ρ : Fin 4} (h1 : μ < ν) (h2 : ν < ρ),
      let S : Finset (TorusPlaq4D L) := {(⟨(μ, ν), h1⟩, v), (⟨(μ, ν), h1⟩, torusStep L v ρ),
        (⟨(μ, ρ), lt_trans h1 h2⟩, v), (⟨(μ, ρ), lt_trans h1 h2⟩, torusStep L v ν),
        (⟨(ν, ρ), h2⟩, v), (⟨(ν, ρ), h2⟩, torusStep L v μ)}
      (∑ p ∈ S, torusPlaqZ2 L U p) = 0 := fun {μ ν ρ} h1 h2 => by
    -- If `L = 1`, `torusStep L v d = v`, so split `L = 1` vs `2 ≤ L`!
    by_cases hL1 : ∀ (d : Fin 4), torusStep L v d ≠ v
    · have hS : ∀ {a b : Fin 4} {hab : a < b} {d : Fin 4},
          ((⟨(a, b), hab⟩, v) : TorusPlaq4D L) ≠ (⟨(a, b), hab⟩, torusStep L v d) := fun hEq =>
        (hL1 _).symm (congrArg Prod.snd hEq)
      have hD : ∀ {a b c d : Fin 4} {hab : a < b} {hcd : c < d} {u w : TorusSite4D L},
          (a, b) ≠ (c, d) → ((⟨(a, b), hab⟩, u) : TorusPlaq4D L) ≠ (⟨(c, d), hcd⟩, w) := fun h hEq =>
        h (congrArg (fun p : TorusPlaq4D L => p.1.1) hEq)
      have hne1 : (μ, ν) ≠ (μ, ρ) := fun h => ne_of_lt h2 (Prod.mk.inj h).2
      have hne2 : (μ, ν) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
      have hne3 : (μ, ρ) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hS, hD hne1, hD hne2, hD hne3, or_self, not_false_eq_true]
      unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4
      dsimp only
      rw [hStepComm v ρ μ, hStepComm v ρ ν, hStepComm v ν μ]
      have h2z : ∀ a : ZMod 2, a + a = 0 := z2_add_self
      linear_combination h2z (U (μ, v)) + h2z (U (ν, v)) + h2z (U (ρ, v)) +
        h2z (U (μ, torusStep L v ν)) + h2z (U (μ, torusStep L v ρ)) + h2z (U (ν, torusStep L v μ)) +
        h2z (U (ν, torusStep L v ρ)) + h2z (U (ρ, torusStep L v μ)) + h2z (U (ρ, torusStep L v ν)) +
        h2z (U (μ, torusStep L (torusStep L v ν) ρ)) + h2z (U (ν, torusStep L (torusStep L v μ) ρ)) +
        h2z (U (ρ, torusStep L (torusStep L v μ) ν))
    · push Not at hL1; obtain ⟨d, hd⟩ := hL1
      have hOne0 : (1 : ZMod L) = 0 := by
        have := congrFun hd d; simp [torusStep] at this; exact this
      have hStepId : ∀ (x : TorusSite4D L) (α : Fin 4), torusStep L x α = x := fun x α =>
        funext fun τ => by unfold torusStep; split_ifs <;> simp [hOne0]
      refine Finset.sum_eq_zero fun p _ => ?_
      unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4
      rw [hStepId, hStepId]
      linear_combination z2_add_self (U (p.1.1.1, p.2)) + z2_add_self (U (p.1.1.2, p.2))
  fin_cases σ <;> (dsimp only [torusCube3Faces, cube3Dirs]; exact hSix (by decide) (by decide))

lemma torusImPlaqs_closed {L : ℕ} [NeZero L] {ω : Finset (TorusPlaq4D L)} (hω : ω ∈ torusImPlaqs L)
    (c : TorusCube3 L) : torusCoboundary L ω c = 0 := by
  rcases Finset.mem_image.mp hω with ⟨U, _, rfl⟩
  unfold torusCoboundary
  have hInd : ∀ p : TorusPlaq4D L, (if p ∈ torusExcitedPlaqs L U then (1 : ZMod 2) else 0) = torusPlaqZ2 L U p :=
    fun p => ((torusExcitedPlaqs_eq_iff L U (torusExcitedPlaqs L U)).mp rfl p).symm
  rw [Finset.sum_congr rfl fun p _ => hInd p]
  exact torusPlaqZ2_bianchi L U c

lemma torusImPlaqs_empty (L : ℕ) [NeZero L] : (∅ : Finset (TorusPlaq4D L)) ∈ torusImPlaqs L :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, (torusExcitedPlaqs_eq_iff L 0 ∅).mpr fun _ => by simp [torusPlaqZ2]⟩

lemma torusImPlaqs_union_disjoint {L : ℕ} [NeZero L] {A B : Finset (TorusPlaq4D L)}
    (hA : A ∈ torusImPlaqs L) (hB : B ∈ torusImPlaqs L) (hD : Disjoint A B) :
    A ∪ B ∈ torusImPlaqs L := by
  rcases Finset.mem_image.mp hA with ⟨U, _, hU⟩
  rcases Finset.mem_image.mp hB with ⟨V, _, hV⟩
  have hU' := (torusExcitedPlaqs_eq_iff L U A).mp hU
  have hV' := (torusExcitedPlaqs_eq_iff L V B).mp hV
  refine Finset.mem_image.mpr ⟨fun e => U e + V e, Finset.mem_univ _,
    (torusExcitedPlaqs_eq_iff L _ (A ∪ B)).mpr fun p => ?_⟩
  rw [torusPlaqZ2_add, hU' p, hV' p]
  by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
  · exact absurd hpB (Finset.disjoint_left.mp hD hpA)
  · simp [hpA, hpB]
  · simp [hpA, hpB]
  · simp [hpA, hpB]

/-! ### 2. Exact Torus Expectation Ratio Over `torusImPlaqs L` (All Flat Sectors Included) -/

/-- Canonical embedding of an interior box plaquette of `[torusCenterLo L, torusCenterLo L + torusInnerBoxL L]`
into `T⁴(L)`. -/
def embZ4PlaqToTorus (L : ℕ) (p : PlaqZ4) : TorusPlaq4D L :=
  (p.1, fun ρ => ((p.2 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L))

lemma embZ4PlaqToTorus_eq_embBoxPlaqTorus {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    (q : Z2D4.Plaq4D (torusInnerBoxL L)) :
    embZ4PlaqToTorus L (shiftedEmbedPlaq4D (torusCenterLo L) q) = embBoxPlaqTorus L hL q := by
  apply Prod.ext; · rfl
  funext ρ
  change (((((q.2.2.1 ρ).val : ℤ) + -((L / 2 : ℕ) : ℤ) + ((L / 2 : ℕ) : ℤ)) : ℤ) : ZMod L) =
    ((q.2.2.1 ρ).val : ZMod L)
  rw [neg_add_cancel_right, Int.cast_natCast]

/-- **Exact Torus Expectation Ratio Over `torusImPlaqs L` (Summing Over ALL Flat Holonomy Sectors):**
For any `4 ≤ L`, any closed chain `J : ClosedChainZ2` supported in `[torusCenterLo L, torusCenterLo L + torusInnerBoxL L]`,
and any spanning surface `S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L)` of `J`:
`z2LocalTorusExpect L β (z2WilsonLoopObs J.1)` equals the exact ratio over `torusImPlaqs L` with
spanning surface `S₀_T := S₀.image (embZ4PlaqToTorus L)`. -/
theorem z2LocalTorusExpect_eq_im_ratio {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {J : ClosedChainZ2}
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L))
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) (β : ℝ) :
    let S₀_T : Finset (TorusPlaq4D L) := S₀.image (embZ4PlaqToTorus L)
    z2LocalTorusExpect L β (z2WilsonLoopObs J.1) =
      (∑ ω ∈ torusImPlaqs L, z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card) := by
  classical
  intro S₀_T
  let a : TorusSite4D L := fun _ => ((L / 2 : ℕ) : ZMod L)
  -- Shift by `a` so `J` and `S₀` lie inside `embBoxLinkTorus L hL`
  have hShift : z2LocalTorusExpect L β (z2WilsonLoopObs J.1) =
      glExpect (torusPlaqLattice L) μZ2 (torusPlaqPerturbOf (z2PlaqPhi β))
        (fun U => (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a))) :=
    (glExpect_torus_translate (L := L) μZ2 a (torusPlaqPerturbOf_shift (z2PlaqPhi β) a)
      (fun U => (z2WilsonLoopObs J.1).fn (pullbackTorusG L U))).symm
  -- Injectivity of `embZ4PlaqToTorus L` on `S₀`
  have hS₀Inj : Set.InjOn (embZ4PlaqToTorus L) S₀ := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hp₁' := hS₀Sub hp₁; rw [shiftedBoxPlaqs_eq_map] at hp₁'
    have hp₂' := hS₀Sub hp₂; rw [shiftedBoxPlaqs_eq_map] at hp₂'
    rcases Finset.mem_map.mp hp₁' with ⟨q₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂' with ⟨q₂, _, rfl⟩
    rw [embZ4PlaqToTorus_eq_embBoxPlaqTorus hL q₁, embZ4PlaqToTorus_eq_embBoxPlaqTorus hL q₂] at hEq
    exact congrArg (shiftedEmbedPlaq4D (torusCenterLo L)) ((embBoxPlaqTorus L hL).injective hEq)
  -- Discrete mod-2 Stokes on `T⁴(L)` for EVERY `U` (including all nontrivial flat holonomy sectors!)
  have hObsEq : ∀ U : TorusLink4D L → ZMod 2,
      (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) =
        z2Spin (∑ _p ∈ torusExcitedPlaqs L U ∩ S₀_T, (1 : ZMod 2)) := fun U => by
    let U_Z4 : LinkZ4 → ZMod 2 := pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)
    have hStokes := sum_plaqZ2Z4_eq_boundary U_Z4 hS₀B
    dsimp only [z2WilsonLoopObs]
    rw [← z2Spin_sum, ← hStokes]; congr 1
    have hCurl : ∀ p ∈ S₀, plaqZ2Z4 U_Z4 p = torusPlaqZ2 L U (embZ4PlaqToTorus L p) := fun p hp => by
      rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
      rw [plaqZ2Z4_eq_four' U_Z4 μ ν hlt x]
      unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4 embZ4PlaqToTorus
      dsimp only [U_Z4, pullbackTorusG, Function.comp_apply, torusShiftLinkEquiv, a]
      have hCastStep : ∀ (α : Fin 4),
          (fun ρ : Fin 4 => ((stepZ4 x α ρ : ℤ) : ZMod L) + ((L / 2 : ℕ) : ZMod L)) =
          torusStep L (fun ρ => ((x ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) α := fun α => funext fun ρ => by
        unfold stepZ4 torusStep; by_cases h : ρ = α
        · subst h; simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]; ring
        · simp only [Function.update_of_ne h, if_neg h, Int.cast_add, Int.cast_natCast, add_zero]
      have hCast0 : (fun ρ : Fin 4 => ((x ρ : ℤ) : ZMod L) + ((L / 2 : ℕ) : ZMod L)) =
          (fun ρ => ((x ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) := funext fun ρ => by
        simp only [Int.cast_add, Int.cast_natCast]
      change U (μ, fun ρ => (x ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) +
        U (ν, fun ρ => (stepZ4 x μ ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) +
        U (μ, fun ρ => (stepZ4 x ν ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) +
        U (ν, fun ρ => (x ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) = _
      rw [hCast0, hCastStep μ, hCastStep ν]
    rw [Finset.sum_congr rfl hCurl, ← Finset.sum_image hS₀Inj]
    have hInd : ∀ q : TorusPlaq4D L, torusPlaqZ2 L U q = if q ∈ torusExcitedPlaqs L U then 1 else 0 :=
      (torusExcitedPlaqs_eq_iff L U (torusExcitedPlaqs L U)).mp rfl
    rw [Finset.sum_congr rfl fun q _ => hInd q, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext q; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm) fun _ _ => rfl
  -- Evaluate `glWeight` on `T⁴(L)`
  have hWTorus : ∀ U : TorusLink4D L → ZMod 2,
      glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U =
        ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (TorusPlaq4D L) *
          (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card := fun U => by
    unfold glWeight torusPlaqPerturbOf z2PlaqPhi
    change (∏ p : TorusPlaq4D L, (1 + Real.tanh β * z2Spin (torusPlaqZ2 L U p))) = _
    simp_rw [one_add_tanh_mul_z2Spin_eq β]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
  -- Cancel constants and sum fiberwise over `torusImPlaqs L`
  have hNumInt := integral_pi_μZ2_eq_sum (fun U : TorusLink4D L → ZMod 2 =>
    (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
      glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U)
  have hDenInt := integral_pi_μZ2_eq_sum (fun U : TorusLink4D L → ZMod 2 =>
    glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U)
  have hStep : glExpect (torusPlaqLattice L) μZ2 (torusPlaqPerturbOf (z2PlaqPhi β))
      (fun U => (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a))) =
      (((1 / 2 : ℝ) ^ Fintype.card (TorusLink4D L)) * ∑ U : TorusLink4D L → ZMod 2,
        (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
          glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) /
      (((1 / 2 : ℝ) ^ Fintype.card (TorusLink4D L)) * ∑ U : TorusLink4D L → ZMod 2,
        glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) := by
    unfold glExpect glZ μGLCfg; exact congrArg₂ (· / ·) hNumInt hDenInt
  rw [hShift, hStep]
  have hHalfNe : ((1 / 2 : ℝ) ^ Fintype.card (TorusLink4D L)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hHalfNe]
  set C : ℝ := ((torusGaugeKer L).card : ℝ) * ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (TorusPlaq4D L)
  have hCne : C ≠ 0 := ne_of_gt (mul_pos (Nat.cast_pos.mpr (torusGaugeKer_card_pos L))
    (pow_pos (mul_pos (inv_pos.mpr (Real.cosh_pos β)) (Real.exp_pos β)) _))
  have hMapIm : ∀ U ∈ (Finset.univ : Finset (TorusLink4D L → ZMod 2)), torusExcitedPlaqs L U ∈ torusImPlaqs L :=
    fun U _ => Finset.mem_image.mpr ⟨U, Finset.mem_univ _, rfl⟩
  have hNum : (∑ U : TorusLink4D L → ZMod 2,
      (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
        glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) =
      C * ∑ ω ∈ torusImPlaqs L, z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := torusExcitedPlaqs L) hMapIm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ U ∈ Finset.univ.filter (fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω),
        (z2WilsonLoopObs J.1).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
          glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U =
        ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (TorusPlaq4D L) *
          (z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) := fun U hU => by
      rw [hObsEq U, hWTorus U, (Finset.mem_filter.mp hU).2]; ring
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, card_torusFiber L hω]; simp only [C]; ring
  have hDen : (∑ U : TorusLink4D L → ZMod 2,
      glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) =
      C * ∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card := by
    rw [Finset.sum_congr rfl fun U _ => hWTorus U,
        ← Finset.sum_fiberwise_of_maps_to (g := torusExcitedPlaqs L) hMapIm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ U ∈ Finset.univ.filter (fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω),
        ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (TorusPlaq4D L) *
          (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card =
        ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (TorusPlaq4D L) * (Real.exp (-2 * β)) ^ ω.card := fun U hU => by
      rw [(Finset.mem_filter.mp hU).2]
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, card_torusFiber L hω]; simp only [C]; ring
  rw [hNum, hDen, mul_div_mul_left _ _ hCne]

/-! ### 3. Small-Cluster Coboundary Theorem on `T⁴(L)` -/

lemma torusCubeConnected_dist_le_pred (L : ℕ) [NeZero L] :
    ∀ (n : ℕ) (S : Finset (TorusPlaq4D L)) {p q : TorusPlaq4D L}, S.card = n → p ∈ S →
      Relation.ReflTransGen (torusCubeAdjIn L S) p q → torusPlaqDist L p q ≤ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath
    by_cases hqp : q = p
    · subst hqp; simp [torusPlaqDist, zmodLeeDist_self]
    · have hLift : ∀ {b}, Relation.ReflTransGen (torusCubeAdjIn L S) p b → b ≠ p →
          ∃ r ∈ S.erase p, torusSharesCube L p r ∧ Relation.ReflTransGen (torusCubeAdjIn L (S.erase p)) r b := by
        intro b hP; induction hP with
        | refl => intro hne; exact absurd rfl hne
        | @tail a c _ hac ihP =>
          intro hcp; by_cases hap : a = p
          · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
          · rcases ihP hap with ⟨r, hr, hpr, hra⟩
            exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
      rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
      have hErCard : (S.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hCard]
      have hn2 : 2 ≤ n := by
        have h1 : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩
        have h2 := Finset.card_erase_lt_of_mem hp; omega
      have hIH := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
      have hStep := torusPlaqDist_le_one_of_sharesCube hpr
      have hTri : torusPlaqDist L p q ≤ torusPlaqDist L p r + torusPlaqDist L r q :=
        (torusPlaqLattice L).dist_triangle p r q
      omega

/-- **Small-Cluster Coboundary Lemma on `T⁴(L)`:** Every 3-cube-connected closed mod-2 2-cocycle
`γ ∈ torusCocyclePolymers L` with `2 * γ.plaqs.card + 4 ≤ L` (`6 ≤ L`) is a coboundary on `T⁴(L)`
(`γ.plaqs ∈ torusImPlaqs L`). -/
theorem mem_torusImPlaqs_of_small_cluster {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {γ : TorusCubeCluster L} (hγ : γ ∈ torusCocyclePolymers L)
    (hSmall : 2 * γ.plaqs.card + 4 ≤ L) :
    γ.plaqs ∈ torusImPlaqs L := by
  classical
  obtain ⟨p₀, hp₀⟩ := γ.nonempty
  let shift : TorusSite4D L := fun ρ => ((L / 2 : ℕ) : ZMod L) - p₀.2 ρ
  let γSh : Finset (TorusPlaq4D L) := γ.plaqs.image (torusShiftPlaqEquiv L shift)
  have hValRange : ∀ q ∈ γSh, ∀ ρ : Fin 4, 2 ≤ (q.2 ρ).val ∧ (q.2 ρ).val + 2 ≤ L := fun q hq ρ => by
    rcases Finset.mem_image.mp hq with ⟨r, hrγ, rfl⟩
    have hDist := torusCubeConnected_dist_le_pred L γ.plaqs.card γ.plaqs rfl hp₀ (γ.connected p₀ hp₀ r hrγ)
    have hLee : zmodLeeDist L (p₀.2 ρ) (r.2 ρ) ≤ γ.plaqs.card - 1 :=
      le_trans (Finset.le_sup (f := fun σ => zmodLeeDist L (p₀.2 σ) (r.2 σ)) (Finset.mem_univ ρ)) hDist
    change 2 ≤ (r.2 ρ + (((L / 2 : ℕ) : ZMod L) - p₀.2 ρ)).val ∧
      (r.2 ρ + (((L / 2 : ℕ) : ZMod L) - p₀.2 ρ)).val + 2 ≤ L
    set δ : ZMod L := r.2 ρ - p₀.2 ρ
    have hEqD : r.2 ρ + (((L / 2 : ℕ) : ZMod L) - p₀.2 ρ) = ((L / 2 : ℕ) : ZMod L) + δ := by ring
    rw [hEqD]
    unfold zmodLeeDist at hLee
    rcases min_cases (p₀.2 ρ - r.2 ρ).val (r.2 ρ - p₀.2 ρ).val with ⟨hMin, _⟩ | ⟨hMin, _⟩
    · rw [hMin] at hLee
      have hNeg : δ = -((p₀.2 ρ - r.2 ρ).val : ZMod L) := by simp [δ]
      have hSub : ((L / 2 : ℕ) : ZMod L) + δ = (((L / 2 - (p₀.2 ρ - r.2 ρ).val : ℕ)) : ZMod L) := by
        rw [hNeg, Nat.cast_sub (by omega : (p₀.2 ρ - r.2 ρ).val ≤ L / 2)]; ring
      rw [hSub, ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [hMin] at hLee
      have hAdd : ((L / 2 : ℕ) : ZMod L) + δ = (((L / 2 + (r.2 ρ - p₀.2 ρ).val : ℕ)) : ZMod L) := by
        rw [Nat.cast_add]; simp [δ]
      rw [hAdd, ZMod.val_natCast_of_lt (by omega)]; omega
  -- Lift `γSh` to `ℤ⁴` inside `[2, L - 2]⁴`
  let liftPlaq : TorusPlaq4D L → PlaqZ4 := fun q => (q.1, fun ρ => ((q.2 ρ).val : ℤ))
  let projPlaq : PlaqZ4 → TorusPlaq4D L := fun p => (p.1, fun ρ => (p.2 ρ : ZMod L))
  have hProjLift : ∀ q, projPlaq (liftPlaq q) = q := fun q =>
    Prod.ext rfl (funext fun ρ => by simp [projPlaq, liftPlaq])
  let γZ4 : Finset PlaqZ4 := γSh.image liftPlaq
  have hSuppZ4 : ∀ p ∈ γZ4, ∀ ρ : Fin 4, (2 : ℤ) ≤ p.2 ρ ∧ p.2 ρ ≤ (L : ℤ) - 2 := fun p hp ρ => by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have := hValRange q hq ρ; dsimp only [liftPlaq]; omega
  -- `γZ4` is globally closed in `ℤ⁴`
  have hClZ4 : ∀ c : Cube3Z4, coboundaryZ4 γZ4 c = 0 := fun c => by
    by_cases hHit : ∃ p ∈ γZ4, p ∈ cube3FacesZ4 c
    · rcases hHit with ⟨p₀', hp₀', hp₀'c⟩
      have hRangeC : ∀ q ∈ cube3FacesZ4 c, ∀ ρ : Fin 4, (1 : ℤ) ≤ q.2 ρ ∧ q.2 ρ ≤ (L : ℤ) - 1 := fun q hqc ρ => by
        have hS := plaqSite_step_of_sharesCube (sharesCubeZ4_iff.mpr ⟨c, hp₀'c, hqc⟩) ρ
        have hB := hSuppZ4 p₀' hp₀' ρ; omega
      have hMemIff : ∀ q ∈ cube3FacesZ4 c, q ∈ γZ4 ↔ projPlaq q ∈ γSh := fun q hqc => by
        constructor
        · intro hq; rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩; rwa [hProjLift]
        · intro hq; refine Finset.mem_image.mpr ⟨projPlaq q, hq, Prod.ext rfl (funext fun ρ => ?_)⟩
          have hR := hRangeC q hqc ρ
          dsimp only [liftPlaq, projPlaq]
          have hCast : ((q.2 ρ : ℤ) : ZMod L) = (((q.2 ρ).toNat : ℕ) : ZMod L) := by
            rw [← Int.cast_natCast]; congr 1; omega
          rw [hCast, ZMod.val_natCast_of_lt (by omega)]; omega
      have hInjC : Set.InjOn projPlaq (cube3FacesZ4 c) := fun q₁ hq₁ q₂ hq₂ hEq => by
        have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
        refine Prod.ext h1 (funext fun ρ => ?_)
        have hR1 := hRangeC q₁ hq₁ ρ; have hR2 := hRangeC q₂ hq₂ ρ
        have hρ := congrFun h2 ρ; dsimp only [projPlaq] at hρ
        have hC1 : ((q₁.2 ρ : ℤ) : ZMod L) = (((q₁.2 ρ).toNat : ℕ) : ZMod L) := by rw [← Int.cast_natCast]; congr 1; omega
        have hC2 : ((q₂.2 ρ : ℤ) : ZMod L) = (((q₂.2 ρ).toNat : ℕ) : ZMod L) := by rw [← Int.cast_natCast]; congr 1; omega
        rw [hC1, hC2] at hρ
        have hV := congrArg ZMod.val hρ
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV; omega
      let cT : TorusCube3 L := (c.1, fun ρ => (c.2 ρ : ZMod L))
      have hImgC : (cube3FacesZ4 c).image projPlaq = torusCube3Faces L cT := by
        rcases c with ⟨σ, v⟩
        have hStepP : ∀ α : Fin 4, (fun ρ => ((stepZ4 v α ρ : ℤ) : ZMod L)) = torusStep L (fun ρ => (v ρ : ZMod L)) α :=
          fun α => funext fun ρ => by unfold stepZ4 torusStep; by_cases h : ρ = α <;> simp [h]
        unfold cube3FacesZ4 torusCube3Faces cT projPlaq
        simp only [Finset.image_insert, Finset.image_singleton, hStepP]
      unfold coboundaryZ4
      rw [Finset.sum_congr rfl fun q hq => if_congr (hMemIff q hq) rfl rfl,
          ← Finset.sum_image (f := fun r : TorusPlaq4D L => if r ∈ γSh then (1 : ZMod 2) else 0) hInjC,
          hImgC]
      have hTCl : torusCoboundary L γSh cT = 0 := by
        let cT0 : TorusCube3 L := (cT.1, fun ρ => cT.2 ρ - shift ρ)
        have hShC := (mem_torusCocyclePolymers_iff.mp hγ) cT0
        have hFaceShift : (torusCube3Faces L cT0).image (torusShiftPlaqEquiv L shift) = torusCube3Faces L cT := by
          rcases cT with ⟨σ, w⟩
          have hS : ∀ α : Fin 4, (fun ρ => torusStep L (fun τ => w τ - shift τ) α ρ + shift ρ) = torusStep L w α :=
            fun α => funext fun ρ => by unfold torusStep; split_ifs <;> ring
          have h0 : (fun ρ => w ρ - shift ρ + shift ρ) = w := funext fun ρ => by ring
          unfold torusCube3Faces cT0 torusShiftPlaqEquiv
          simp only [Finset.image_insert, Finset.image_singleton, Equiv.coe_fn_mk, hS, h0]
        unfold torusCoboundary at hShC ⊢
        rw [← hFaceShift, Finset.sum_image fun x _ y _ h => (torusShiftPlaqEquiv L shift).injective h]
        exact (Finset.sum_congr rfl fun q _ => if_congr (by
          simp [γSh, (torusShiftPlaqEquiv L shift).injective.eq_iff]) rfl rfl).trans hShC
      exact hTCl
    · exact Finset.sum_eq_zero fun p hp => by simp [show p ∉ γZ4 from fun h => hHit ⟨p, h, hp⟩]
  -- Apply `exists_compact_potential_Z2` on `[2, L - 2]⁴` and push forward to `T⁴(L)`
  obtain ⟨U_Z4, hCurlZ4, hSuppU⟩ := exists_compact_potential_Z2 hClZ4
    (a := fun _ => (2 : ℤ)) (b := fun _ => (L : ℤ) - 2) (fun _ => by omega) hSuppZ4
  let U_sh : TorusLink4D L → ZMod 2 := fun e => U_Z4 (e.1, fun ρ => ((e.2 ρ).val : ℤ))
  have hCurlSh : ∀ q : TorusPlaq4D L, torusPlaqZ2 L U_sh q = if q ∈ γSh then 1 else 0 := fun q => by
    by_cases hIn : ∀ ρ : Fin 4, 1 ≤ (q.2 ρ).val ∧ (q.2 ρ).val + 1 < L
    · have hStepVal : ∀ α : Fin 4, (fun ρ => ((torusStep L q.2 α ρ).val : ℤ)) =
          stepZ4 (fun ρ => ((q.2 ρ).val : ℤ)) α := fun α => funext fun ρ => by
        unfold torusStep stepZ4; by_cases h : ρ = α
        · subst h; simp only [↓reduceIte, Function.update_self]
          have hlt := (hIn ρ).2
          have hCast : q.2 ρ + 1 = (((q.2 ρ).val + 1 : ℕ) : ZMod L) := by simp
          rw [hCast, ZMod.val_natCast_of_lt hlt]; omega
        · simp only [if_neg h, add_zero, Function.update_of_ne h]
      have hEq : torusPlaqZ2 L U_sh q = plaqZ2Z4 U_Z4 (liftPlaq q) := by
        rcases q with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩
        rw [plaqZ2Z4_eq_four' U_Z4 μ ν hlt (fun ρ => ((w ρ).val : ℤ))]
        unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4 U_sh
        dsimp only [liftPlaq]; rw [hStepVal μ, hStepVal ν]
      rw [hEq, hCurlZ4]
      refine if_congr ⟨fun h => ?_, fun h => Finset.mem_image.mpr ⟨q, h, rfl⟩⟩ rfl rfl
      rcases Finset.mem_image.mp h with ⟨r, hr, hrEq⟩
      have : r = q := by rw [← hProjLift r, ← hProjLift q, hrEq]
      exact this ▸ hr
    · push Not at hIn; obtain ⟨ρ, hρ⟩ := hIn
      have hNotγ : q ∉ γSh := fun hq => by have := hValRange q hq ρ; omega
      rw [if_neg hNotγ]
      have hU0 : ∀ e ∈ torusPlaqEdges q, U_sh e = 0 := fun e he => by
        by_contra hne
        have hS := hSuppU (e.1, fun σ => ((e.2 σ).val : ℤ)) hne ρ
        dsimp only at hS
        have hCoord : e.2 ρ = q.2 ρ ∨ e.2 ρ = q.2 ρ + 1 := by
          simp only [torusPlaqEdges, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · dsimp only [torusPlaqEdge2, torusStep]; split_ifs <;> simp
          · dsimp only [torusPlaqEdge3, torusStep]; split_ifs <;> simp
          · exact Or.inl rfl
        have hqlt := (q.2 ρ).val_lt
        rcases hCoord with hE | hE
        · rw [hE] at hS; by_cases h1 : 1 ≤ (q.2 ρ).val; (have := hρ h1; omega); omega
        · rw [hE] at hS
          by_cases h1 : 1 ≤ (q.2 ρ).val
          · have h2 := hρ h1
            have hLast : (q.2 ρ).val = L - 1 := by omega
            have hZero : q.2 ρ + 1 = 0 := by
              rw [show q.2 ρ = ((L - 1 : ℕ) : ZMod L) by rw [← hLast, ZMod.natCast_zmod_val],
                  show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
                  show L - 1 + 1 = L by omega, ZMod.natCast_self]
            rw [hZero, ZMod.val_zero] at hS; omega
          · have h0 : (q.2 ρ).val = 0 := by omega
            have hOne : q.2 ρ + 1 = (1 : ZMod L) := by
              rw [show q.2 ρ = 0 by rw [← ZMod.natCast_zmod_val (q.2 ρ), h0]; simp, zero_add]
            have hVal1 : (1 : ZMod L).val = 1 := by
              rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt (by omega)]
            rw [hOne, hVal1] at hS
            omega
      unfold torusPlaqZ2
      rw [hU0 _ (by simp [torusPlaqEdges]), hU0 _ (by simp [torusPlaqEdges]),
          hU0 _ (by simp [torusPlaqEdges]), hU0 _ (by simp [torusPlaqEdges])]; simp
  -- Shift back by `-shift`
  let U_final : TorusLink4D L → ZMod 2 := U_sh ∘ torusShiftLinkEquiv L shift
  refine Finset.mem_image.mpr ⟨U_final, Finset.mem_univ _, (torusExcitedPlaqs_eq_iff L U_final γ.plaqs).mpr fun p => ?_⟩
  have hShPlaq : torusPlaqZ2 L U_final p = torusPlaqZ2 L U_sh (torusShiftPlaqEquiv L shift p) := by
    unfold torusPlaqZ2 U_final
    have hStep : ∀ (v : TorusSite4D L) (μ : Fin 4),
        (fun ρ => torusStep L v μ ρ + shift ρ) = torusStep L (fun ρ => v ρ + shift ρ) μ := fun v μ =>
      funext fun ρ => by unfold torusStep; split_ifs <;> ring
    have h1 : torusShiftLinkEquiv L shift (torusPlaqEdge1 p) = torusPlaqEdge1 (torusShiftPlaqEquiv L shift p) := rfl
    have h2 : torusShiftLinkEquiv L shift (torusPlaqEdge2 p) = torusPlaqEdge2 (torusShiftPlaqEquiv L shift p) :=
      Prod.ext rfl (hStep p.2 p.1.1.1)
    have h3 : torusShiftLinkEquiv L shift (torusPlaqEdge3 p) = torusPlaqEdge3 (torusShiftPlaqEquiv L shift p) :=
      Prod.ext rfl (hStep p.2 p.1.1.2)
    have h4 : torusShiftLinkEquiv L shift (torusPlaqEdge4 p) = torusPlaqEdge4 (torusShiftPlaqEquiv L shift p) := rfl
    dsimp only [Function.comp_apply]; rw [h1, h2, h3, h4]
  rw [hShPlaq, hCurlSh]
  exact if_congr (by simp [γSh, (torusShiftPlaqEquiv L shift).injective.eq_iff]) rfl rfl

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
