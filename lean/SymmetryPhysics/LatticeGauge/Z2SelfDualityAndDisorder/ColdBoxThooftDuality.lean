/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.HodgeZ4AndColdDualPoincare

/-!
# Exact Free-BC ↔ Cold-`+1`-BC Finite-Box and Infinite-Volume Wilson ↔ 't Hooft Duality (`∀ β > 0`)

Builds on `HodgeZ4AndColdDualPoincare.lean` to prove exact Wilson ↔ 't Hooft disorder-loop duality
for **EVERY `β > 0`** (no small-`β` or large-`β` restriction), explicitly naming the boundary
conditions on both sides:

1. **Cold-`+1`-BC Finite-Box 't Hooft Disorder Loops (`thooftExpectColdBox`):**
   Defined by flipping `β ↦ -β` on a dual defect surface `D ⊆ dualBoxPlaqs lo L` with all boundary
   and exterior dual links fixed to `0 ∈ ZMod 2` (cold-`+1` BC), and proved invariant under
   interior cold-BC gauge-spin flips (homological surface independence within one homology class).
2. **Exact Finite-Box Free-BC Wilson ↔ Cold-`+1`-BC 't Hooft Duality (`∀ β > 0`):**
   `thooftExpectColdBox lo L β (S₀.map hodgePlaqZ4) = z2ChainBoxExpect lo L J.1 (dualBeta β)`.
3. **Exact Infinite-Volume Cold-`+1`-BC 't Hooft Limit & All-`β` Duality (`∀ β > 0`):**
   `thooftBulkLimit β S₀` converges along dual centered boxes, depends only on `∂ S₀`, and obeys
   `thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)` and
   `thooftRectBulkLimit β R T = wilsonRectBulkLimit 0 R T (dualBeta β)`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open Filter
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds

noncomputable section

/-! ### 1. Cold-`+1`-BC 't Hooft Disorder Loops & Exact Finite-Box Duality (`∀ β > 0`) -/

/-- Cold-`+1`-BC finite-box 't Hooft disorder-loop expectation on the dual box of `[lo, lo + L]`,
obtained by flipping `β ↦ -β` on the dual defect surface `D ⊆ dualBoxPlaqs lo L` with all boundary
and exterior dual links fixed to `0 ∈ ZMod 2` (cold-`+1` BC). -/
def thooftExpectColdBox (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (D : Finset PlaqZ4) : ℝ :=
  (∑ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
    ∏ p ∈ dualBoxPlaqs lo L,
      Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p + if p ∈ D then 1 else 0))) /
  (∑ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
    ∏ p ∈ dualBoxPlaqs lo L, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p)))

/-- **Exact Surface Independence of Cold-`+1`-BC 't Hooft Disorder Loops:**
deforming `D₁` to `D₂` by an interior cold-BC gauge-spin flip `U₀` (a dual-volume boundary within
the same homology class) leaves `thooftExpectColdBox lo L β` identically unchanged. -/
theorem thooftExpectColdBox_surface_independent (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ)
    {D₁ D₂ : Finset PlaqZ4}
    (hHom : ∃ U₀ : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
      ∀ p ∈ dualBoxPlaqs lo L,
        (if p ∈ D₁ then (1 : ZMod 2) else 0) + (if p ∈ D₂ then 1 else 0) =
          plaqZ2Z4 (extendColdZero lo L U₀) p) :
    thooftExpectColdBox lo L β D₁ = thooftExpectColdBox lo L β D₂ := by
  rcases hHom with ⟨U₀, hU₀⟩
  unfold thooftExpectColdBox
  refine congrArg (· / _) ?_
  refine Finset.sum_bij (fun U _ => U + U₀) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun V _ => ⟨V + U₀, Finset.mem_univ _, by
      funext e; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]⟩)
    (fun U _ => Finset.prod_congr rfl fun p hp => ?_)
  have hAdd : plaqZ2Z4 (extendColdZero lo L (U + U₀)) p =
      plaqZ2Z4 (extendColdZero lo L U) p + plaqZ2Z4 (extendColdZero lo L U₀) p := by
    unfold plaqZ2Z4; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by unfold extendColdZero; split_ifs <;> simp
  have hArg : plaqZ2Z4 (extendColdZero lo L U) p + (if p ∈ D₁ then (1 : ZMod 2) else 0) =
      plaqZ2Z4 (extendColdZero lo L (U + U₀)) p + (if p ∈ D₂ then 1 else 0) := by
    rw [hAdd, ← hU₀ p hp]
    set a := plaqZ2Z4 (extendColdZero lo L U) p
    set b₁ := if p ∈ D₁ then (1 : ZMod 2) else 0
    set b₂ := if p ∈ D₂ then (1 : ZMod 2) else 0
    calc a + b₁ = a + b₁ + (b₂ + b₂) := by rw [z2_add_self, add_zero]
      _ = a + (b₁ + b₂) + b₂ := by ring
  rw [hArg]

/-- **Exact Finite-Box Free-BC Wilson ↔ Cold-`+1`-BC 't Hooft Duality (`∀ β > 0`):**
for EVERY 4D box `[lo, lo + L]`, EVERY coupling `β > 0`, and EVERY closed mod-2 1-chain `J` with
spanning surface `S₀ ⊆ shiftedBoxPlaqs lo L`, the **cold-`+1`-BC** 't Hooft disorder-loop
expectation at `β` equals the **free-BC** Wilson-loop expectation at `dualBeta β` identically. -/
theorem thooftExpectColdBox_eq_z2ChainBoxExpect (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 lo L J.1)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs lo L)
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) {β : ℝ} (hβ : 0 < β) :
    thooftExpectColdBox lo L β (S₀.map hodgePlaqZ4) = z2ChainBoxExpect lo L J.1 (dualBeta β) := by
  set Q := dualBoxPlaqs lo L
  set D := S₀.map hodgePlaqZ4
  have hDSub : D ⊆ Q := Finset.map_subset_map.mpr hS₀Sub
  set Ω := Q.powerset.filter fun ω => ∀ c : Cube3Z4, coboundaryZ4 ω c = 0
  set K := Finset.univ.filter fun U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2 =>
    coldDualExcited lo L U = ∅
  have hKPos : 0 < K.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    ext p; simp [coldDualExcited, plaqZ2Z4, extendColdZero]⟩⟩
  have hFiberCard : ∀ ω ∈ Ω,
      (Finset.univ.filter fun U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2 =>
        coldDualExcited lo L U = ω).card = K.card := fun ω hω => by
    have hω' := Finset.mem_filter.mp hω
    obtain ⟨U₀, hU₀⟩ := (exists_coldDual_potential_iff lo L ω).mpr ⟨Finset.mem_powerset.mp hω'.1, hω'.2⟩
    have hAddP : ∀ (U V : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2) (p : PlaqZ4),
        plaqZ2Z4 (extendColdZero lo L (U + V)) p =
          plaqZ2Z4 (extendColdZero lo L U) p + plaqZ2Z4 (extendColdZero lo L V) p := fun U V p => by
      unfold plaqZ2Z4; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by unfold extendColdZero; split_ifs <;> simp
    refine Finset.card_bij (fun U _ => U + U₀) ?_ ?_ ?_
    · intro U hU
      have hUe := (Finset.mem_filter.mp hU).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext p; simp only [coldDualExcited, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp; rw [hAddP, plaqZ2Z4_extendColdZero_eq_ind, plaqZ2Z4_extendColdZero_eq_ind, hUe, hU₀, z2_add_self]
      decide
    · intro U₁ _ U₂ _ hEq; exact add_right_cancel hEq
    · intro V hV
      have hVe := (Finset.mem_filter.mp hV).2
      refine ⟨V + U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by funext e; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]⟩
      ext p; simp only [coldDualExcited, Finset.mem_filter]
      rw [hAddP, plaqZ2Z4_extendColdZero_eq_ind, plaqZ2Z4_extendColdZero_eq_ind, hVe, hU₀]
      simp only [Finset.notMem_empty, ↓reduceIte, zero_add]
      by_cases hp : p ∈ ω
      · simp only [hp, ↓reduceIte, iff_true, and_true]; exact Finset.mem_powerset.mp hω'.1 hp
      · simp [hp]
  have hBoltz : ∀ (U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2) (F : Finset PlaqZ4),
      F ⊆ Q →
      (∏ p ∈ Q, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p + if p ∈ F then 1 else 0))) =
        Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ (symmDiff (coldDualExcited lo L U) F).card := fun U F hFQ => by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h1 : ∀ p ∈ Q, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p + if p ∈ F then 1 else 0)) =
        Real.exp β * (if p ∈ symmDiff (coldDualExcited lo L U) F then Real.exp (-2 * β) else 1) := fun p _ => by
      rw [plaqZ2Z4_extendColdZero_eq_ind]
      by_cases h1' : p ∈ coldDualExcited lo L U <;> by_cases h2' : p ∈ F <;>
        simp [Finset.mem_symmDiff, h1', h2', h11, z2Spin, ← Real.exp_add]
      all_goals ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hSub : symmDiff (coldDualExcited lo L U) F ⊆ Q :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset (Finset.filter_subset _ _) hFQ)
    have hFilt : Q.filter (· ∈ symmDiff (coldDualExcited lo L U) F) = symmDiff (coldDualExcited lo L U) F := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hp => hSub hp
    rw [hFilt, mul_comm (Q.card : ℝ) β]
  have hMapΩ : ∀ U ∈ (Finset.univ : Finset ({ e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2)),
      coldDualExcited lo L U ∈ Ω := fun U _ => by
    have h := (exists_coldDual_potential_iff lo L (coldDualExcited lo L U)).mp ⟨U, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h.2⟩
  have hThooftRatio : thooftExpectColdBox lo L β D =
      (∑ ω ∈ Ω, (Real.exp (-2 * β)) ^ (symmDiff ω D).card) /
      (∑ ω ∈ Ω, (Real.exp (-2 * β)) ^ ω.card) := by
    unfold thooftExpectColdBox
    set C : ℝ := (K.card : ℝ) * Real.exp (β * (Q.card : ℝ))
    have hCne : C ≠ 0 := ne_of_gt (mul_pos (Nat.cast_pos.mpr hKPos) (Real.exp_pos _))
    have hNum : (∑ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
        ∏ p ∈ Q, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p + if p ∈ D then 1 else 0))) =
        C * ∑ ω ∈ Ω, (Real.exp (-2 * β)) ^ (symmDiff ω D).card := by
      rw [Finset.sum_congr rfl fun U _ => hBoltz U D hDSub,
        ← Finset.sum_fiberwise_of_maps_to (g := coldDualExcited lo L) hMapΩ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hEq : ∀ U ∈ Finset.univ.filter (fun U => coldDualExcited lo L U = ω),
          Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ (symmDiff (coldDualExcited lo L U) D).card =
          Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ (symmDiff ω D).card := fun U hU => by
        rw [(Finset.mem_filter.mp hU).2]
      rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, hFiberCard ω hω]; simp only [C]; ring
    have hDen : (∑ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
        ∏ p ∈ Q, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p))) =
        C * ∑ ω ∈ Ω, (Real.exp (-2 * β)) ^ ω.card := by
      have h0 : ∀ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2,
          (∏ p ∈ Q, Real.exp (β * z2Spin (plaqZ2Z4 (extendColdZero lo L U) p))) =
          Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ (coldDualExcited lo L U).card := fun U => by
        have hSD : symmDiff (coldDualExcited lo L U) ∅ = coldDualExcited lo L U := by
          ext p; simp [Finset.mem_symmDiff]
        have := hBoltz U ∅ (Finset.empty_subset Q)
        rw [hSD] at this
        simpa using this
      rw [Finset.sum_congr rfl fun U _ => h0 U,
        ← Finset.sum_fiberwise_of_maps_to (g := coldDualExcited lo L) hMapΩ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hEq : ∀ U ∈ Finset.univ.filter (fun U => coldDualExcited lo L U = ω),
          Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ (coldDualExcited lo L U).card =
          Real.exp (β * (Q.card : ℝ)) * (Real.exp (-2 * β)) ^ ω.card := fun U hU => by
        rw [(Finset.mem_filter.mp hU).2]
      rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, hFiberCard ω hω]; simp only [C]; ring
    rw [hNum, hDen, mul_div_mul_left _ _ hCne]
  let A : Finset (Z2D4.Plaq4D L) := Finset.univ.filter fun p => shiftedEmbedPlaq4D lo p ∈ S₀
  have hAMap : A.map (shiftedEmbedPlaq4D lo) = S₀ := by
    ext p; simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun hp => by
      have hpB := hS₀Sub hp; rw [shiftedBoxPlaqs_eq_map] at hpB
      rcases Finset.mem_map.mp hpB with ⟨q, _, rfl⟩; exact ⟨q, hp, rfl⟩⟩
  have hABdry : ∀ e : Link4D L, boundary4D A e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0 := fun e => by
    have h1 : boundary4D A e = boundaryZ4 S₀ (shiftedEmbedLink4D lo e) := by
      rw [← hAMap]; unfold boundary4D boundaryZ4; rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by simp only [shiftedEmbedPlaq4D_edges, Finset.mem_map']
    rw [h1, hS₀B]; simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (J.1 (shiftedEmbedLink4D lo e)) with h | h <;> simp [h]
  rw [hThooftRatio, z2ChainBoxExpect_eq_wilsonSurfaceExpect4D lo L hIn hABdry (dualBeta β),
    wilsonSurfaceExpect4D_eq_ratio, ← tanh_dualBeta hβ]
  let φ : Finset (Z2D4.Plaq4D L) → Finset PlaqZ4 := fun C => (C.map (shiftedEmbedPlaq4D lo)).map hodgePlaqZ4
  have hShiftCl : ∀ C : Finset (Z2D4.Plaq4D L),
      C ∈ closedSurfaces4D L ↔ IsClosedSurfaceZ4 (C.map (shiftedEmbedPlaq4D lo)) := fun C => by
    rw [← isClosedSurfaceZ4_map_iff]
    have hEq : C.map (shiftedEmbedPlaq4D lo) = (C.map embedPlaq4D).map (shiftPlaqZ4 lo) := by
      ext p; simp only [Finset.mem_map]; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨embedPlaq4D q, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
    rw [hEq]
    have hB : ∀ e : LinkZ4, boundaryZ4 ((C.map embedPlaq4D).map (shiftPlaqZ4 lo)) (shiftLinkZ4 lo e) =
        boundaryZ4 (C.map embedPlaq4D) e := fun e => by
      rw [boundaryZ4, boundaryZ4, Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by simp only [shiftPlaqZ4_edges, Finset.mem_map']
    constructor
    · intro h e
      let e' : LinkZ4 := (e.1, fun ρ => e.2 ρ - lo ρ)
      have heq : shiftLinkZ4 lo e' = e := Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4, e'])
      rw [← heq, hB e']; exact h e'
    · intro h e; rw [← hB e]; exact h (shiftLinkZ4 lo e)
  have hφMem : ∀ C ∈ closedSurfaces4D L, φ C ∈ Ω := fun C hC =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (by
      rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ C))),
      (isClosedSurfaceZ4_iff_hodge_closed _).mp ((hShiftCl C).mp hC)⟩
  have hφInj : Set.InjOn φ (closedSurfaces4D L) := fun C₁ _ C₂ _ hEq =>
    Finset.map_injective (shiftedEmbedPlaq4D lo) (Finset.map_injective hodgePlaqZ4 hEq)
  have hφSurj : ∀ ω ∈ Ω, ∃ C ∈ closedSurfaces4D L, φ C = ω := fun ω hω => by
    rcases Finset.mem_filter.mp hω with ⟨hSubPow, hCl⟩
    let S := ω.map hodgePlaqZ4
    have hSSub : S ⊆ shiftedBoxPlaqs lo L := fun p hp => by
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSubPow hq) with ⟨r, hr, rfl⟩
      rwa [hodgePlaqZ4_involutive]
    let C : Finset (Z2D4.Plaq4D L) := Finset.univ.filter fun p => shiftedEmbedPlaq4D lo p ∈ S
    have hCMap : C.map (shiftedEmbedPlaq4D lo) = S := by
      ext p; simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun hp => by
        have hpB := hSSub hp; rw [shiftedBoxPlaqs_eq_map] at hpB
        rcases Finset.mem_map.mp hpB with ⟨q, _, rfl⟩; exact ⟨q, hp, rfl⟩⟩
    have hφC : φ C = ω := by
      dsimp only [φ]; rw [hCMap]
      ext q; simp only [S, Finset.mem_map]
      exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hEq⟩ => by rw [← hEq, hodgePlaqZ4_involutive]; exact hr,
        fun hq => ⟨hodgePlaqZ4 q, ⟨q, hq, rfl⟩, hodgePlaqZ4_involutive q⟩⟩
    exact ⟨C, (hShiftCl C).mpr ((isClosedSurfaceZ4_iff_hodge_closed _).mpr (by rwa [← hφC] at hCl)), hφC⟩
  have hDenEq : (∑ ω ∈ Ω, (Real.tanh (dualBeta β)) ^ ω.card) =
      ∑ C ∈ closedSurfaces4D L, (Real.tanh (dualBeta β)) ^ C.card :=
    (Finset.sum_bij (fun C _ => φ C) hφMem (fun C₁ h₁ C₂ h₂ h => hφInj h₁ h₂ h)
      (fun ω hω => let ⟨C, hC, hEq⟩ := hφSurj ω hω; ⟨C, hC, hEq⟩)
      (fun C _ => by simp [φ])).symm
  have hNumEq : (∑ ω ∈ Ω, (Real.tanh (dualBeta β)) ^ (symmDiff ω D).card) =
      ∑ S ∈ spanningSurfaces4D A, (Real.tanh (dualBeta β)) ^ S.card := by
    have hSpanBij : (∑ S ∈ spanningSurfaces4D A, (Real.tanh (dualBeta β)) ^ S.card) =
        ∑ C ∈ closedSurfaces4D L, (Real.tanh (dualBeta β)) ^ (symmDiff C A).card := by
      refine (Finset.sum_bij (fun C _ => symmDiff C A) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro C hC
        have hC0 := (Finset.mem_filter.mp hC).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [boundary4D_symmDiff, hC0 e, zero_add]⟩
      · intro C₁ _ C₂ _ hEq
        calc C₁ = symmDiff (symmDiff C₁ A) A := by simp [symmDiff_symmDiff_cancel_right]
          _ = symmDiff (symmDiff C₂ A) A := by rw [hEq]
          _ = C₂ := by simp [symmDiff_symmDiff_cancel_right]
      · intro S hS
        have hSb := (Finset.mem_filter.mp hS).2
        refine ⟨symmDiff S A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by
          rw [boundary4D_symmDiff, hSb e, z2_add_self]⟩, by simp [symmDiff_symmDiff_cancel_right]⟩
    rw [hSpanBij]
    refine (Finset.sum_bij (fun C _ => φ C) hφMem (fun C₁ h₁ C₂ h₂ h => hφInj h₁ h₂ h)
      (fun ω hω => let ⟨C, hC, hEq⟩ := hφSurj ω hω; ⟨C, hC, hEq⟩) ?_).symm
    intro C _
    have hSD : symmDiff (φ C) D = ((symmDiff C A).map (shiftedEmbedPlaq4D lo)).map hodgePlaqZ4 := by
      ext q; simp only [φ, D, ← hAMap, Finset.mem_symmDiff, Finset.mem_map]
      constructor
      · rintro (⟨⟨p₁, ⟨c, hc, rfl⟩, rfl⟩, hNot⟩ | ⟨⟨p₂, ⟨a, ha, rfl⟩, rfl⟩, hNot⟩)
        · exact ⟨shiftedEmbedPlaq4D lo c, ⟨c, Or.inl ⟨hc, fun ha => hNot ⟨_, ⟨c, ha, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
        · exact ⟨shiftedEmbedPlaq4D lo a, ⟨a, Or.inr ⟨ha, fun hc => hNot ⟨_, ⟨a, hc, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, (⟨hc, hna⟩ | ⟨ha, hnc⟩), rfl⟩, rfl⟩
        · exact Or.inl ⟨⟨_, ⟨p, hc, rfl⟩, rfl⟩, fun ⟨_, ⟨a, ha, h1⟩, h2⟩ =>
            hna ((shiftedEmbedPlaq4D lo).injective (hodgePlaqZ4.injective h2 ▸ h1) ▸ ha)⟩
        · exact Or.inr ⟨⟨_, ⟨p, ha, rfl⟩, rfl⟩, fun ⟨_, ⟨c, hc, h1⟩, h2⟩ =>
            hnc ((shiftedEmbedPlaq4D lo).injective (hodgePlaqZ4.injective h2 ▸ h1) ▸ hc)⟩
    rw [hSD, Finset.card_map, Finset.card_map]
  rw [hNumEq, hDenEq]

/-! ### 2. Infinite-Volume Cold-`+1`-BC 't Hooft Disorder-Loop Limit & All-`β` Duality -/

/-- Closed mod-2 1-chain `∂ S₀` of any finite plaquette surface `S₀ : Finset PlaqZ4`. -/
def boundaryChainZ2 (S₀ : Finset PlaqZ4) : ClosedChainZ2 :=
  ∑ p ∈ S₀, plaqChainZ2 p

lemma boundaryChainZ2_apply (S₀ : Finset PlaqZ4) (e : LinkZ4) :
    (boundaryChainZ2 S₀).1 e = boundaryZ4 S₀ e := by
  induction S₀ using Finset.induction_on with
  | empty => simp [boundaryChainZ2, boundaryZ4]
  | insert p S hp ih =>
    rw [boundaryChainZ2, Finset.sum_insert hp]
    change (plaqChainZ2 p).1 e + (boundaryChainZ2 S).1 e = boundaryZ4 (insert p S) e
    rw [ih]; unfold boundaryZ4; rw [Finset.sum_insert hp]
    congr 1; exact plaqChainZ2Raw_apply p e

/-- Unconditional infinite-volume cold-`+1`-BC 't Hooft disorder-loop expectation for any finite
dual surface `S₀.map hodgePlaqZ4` (`∀ β > 0`), defined directly as the `n → ∞` limit of
`thooftExpectColdBox` along growing dual centered boxes. -/
def thooftBulkLimit (β : ℝ) (S₀ : Finset PlaqZ4) : ℝ :=
  limUnder atTop fun n : ℕ =>
    thooftExpectColdBox (centeredBox n).lo (centeredBox n).L β (S₀.map hodgePlaqZ4)

/-- **Unconditional Infinite-Volume Cold-`+1`-BC 't Hooft Convergence & Exact All-`β` Duality (`∀ β > 0`):**
for EVERY `β > 0` and EVERY finite plaquette surface `S₀ : Finset PlaqZ4` with boundary
`J = boundaryChainZ2 S₀`:
1. Cold-`+1`-BC `thooftExpectColdBox` converges along dual centered boxes to `thooftBulkLimit β S₀`.
2. **Exact infinite-volume free-BC Wilson ↔ cold-`+1`-BC 't Hooft duality (`∀ β > 0`):**
   `thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)`. -/
theorem tendsto_thooftExpectColdBox_and_duality (S₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => thooftExpectColdBox (centeredBox n).lo (centeredBox n).L β (S₀.map hodgePlaqZ4))
      atTop (nhds (thooftBulkLimit β S₀)) ∧
    thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀) := by
  have hβ' : 0 ≤ dualBeta β := (dualBeta_pos hβ).le
  have hLimW := tendsto_z2ChainBoxExpect_centeredBox (boundaryChainZ2 S₀) hβ'
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain (boundaryChainZ2 S₀).1
  let M : ℕ := S₀.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-p.2 ρ).toNat (p.2 ρ + 1).toNat
  have hEvEq : (fun n : ℕ => thooftExpectColdBox (centeredBox n).lo (centeredBox n).L β (S₀.map hodgePlaqZ4)) =ᶠ[atTop]
      (fun n : ℕ => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L (boundaryChainZ2 S₀).1 (dualBeta β)) := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀, Filter.eventually_ge_atTop (M + 2)] with n hLe hM
    have hIn : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L (boundaryChainZ2 S₀).1 :=
      chainInBoxZ2_mono hLe hIn₀
    have hSub : S₀ ⊆ shiftedBoxPlaqs (centeredBox n).lo (centeredBox n).L := fun p hp => by
      refine mem_shiftedBoxPlaqs_iff.mpr fun ρ => ?_
      have hB : max (-p.2 ρ).toNat (p.2 ρ + 1).toNat ≤ M :=
        (Finset.le_sup (f := fun σ => max (-p.2 σ).toNat (p.2 σ + 1).toNat) (Finset.mem_univ ρ)).trans
          (Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
            max (-q.2 σ).toNat (q.2 σ + 1).toNat) hp)
      unfold plaqLoZ4 plaqHiZ4 centeredBox; dsimp only; split_ifs <;> omega
    exact thooftExpectColdBox_eq_z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L
      hIn hSub (fun e => (boundaryChainZ2_apply S₀ e).symm) hβ
  have hLimT : Tendsto (fun n : ℕ => thooftExpectColdBox (centeredBox n).lo (centeredBox n).L β (S₀.map hodgePlaqZ4))
      atTop (nhds (z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀))) :=
    hLimW.congr' hEvEq.symm
  have hEq : thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀) := hLimT.limUnder_eq
  exact ⟨hEq ▸ hLimT, hEq⟩

theorem thooftBulkLimit_surface_independent {S₁ S₂ : Finset PlaqZ4}
    (hB : ∀ e : LinkZ4, boundaryZ4 S₁ e = boundaryZ4 S₂ e) {β : ℝ} (hβ : 0 < β) :
    thooftBulkLimit β S₁ = thooftBulkLimit β S₂ := by
  rw [(tendsto_thooftExpectColdBox_and_duality S₁ hβ).2,
    (tendsto_thooftExpectColdBox_and_duality S₂ hβ).2]
  congr 1; apply Subtype.ext; ext e
  rw [boundaryChainZ2_apply, boundaryChainZ2_apply, hB e]

/-- Rectangular `R × T` cold-`+1`-BC infinite-volume 't Hooft disorder-loop expectation (`∀ β > 0`). -/
def thooftRectBulkLimit (β : ℝ) (R T : ℕ) : ℝ :=
  thooftBulkLimit β (rectPlaqAtZ4 0 R T)

/-- **Exact Rectangular All-`β` Free-BC Wilson ↔ Cold-`+1`-BC 't Hooft Duality (`∀ β > 0`, `∀ R T : ℕ`):**
`thooftRectBulkLimit β R T = wilsonRectBulkLimit 0 R T (dualBeta β)`. -/
theorem thooftRectBulkLimit_eq_wilsonRectBulkLimit (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    thooftRectBulkLimit β R T = wilsonRectBulkLimit 0 R T (dualBeta β) := by
  unfold thooftRectBulkLimit
  rw [(tendsto_thooftExpectColdBox_and_duality (rectPlaqAtZ4 0 R T) hβ).2]
  have hChain : boundaryChainZ2 (rectPlaqAtZ4 0 R T) = rectChainZ2 0 R T := by
    apply Subtype.ext; ext e
    rw [boundaryChainZ2_apply]
    have hInj : Set.InjOn (fun xy : Fin R × Fin T => ((⟨(0, 1), by decide⟩, rectSiteZ4 0 xy.1.1 xy.2.1) : PlaqZ4))
        (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
      have hs := congrArg Prod.snd hEq; have h0 := congrFun hs 0; have h1 := congrFun hs 1
      simp [rectSiteZ4] at h0 h1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [boundaryZ4, rectPlaqAtZ4, Finset.sum_image (fun x hx y hy h => hInj hx hy h)]
    unfold rectChainZ2; rw [AddSubgroup.val_finsetSum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hSite : rectSiteZ4 0 ab.1.1 ab.2.1 = fun ρ =>
        if ρ = 0 then (0 : SiteZ4) 0 + (ab.1.1 : ℤ) else if ρ = 1 then (0 : SiteZ4) 1 + (ab.2.1 : ℤ) else (0 : SiteZ4) ρ := by
      funext ρ; fin_cases ρ <;> rfl
    rw [hSite]; exact (plaqChainZ2Raw_apply _ e).symm
  rw [hChain, z2BulkWilson_rect_eq_wilsonRectBulkLimit 0 R T (dualBeta_pos hβ).le]

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
