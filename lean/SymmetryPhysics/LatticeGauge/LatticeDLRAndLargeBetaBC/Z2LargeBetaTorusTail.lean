/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaTorusCoboundary

/-!
# Large-`β` 4D `ℤ₂` Periodic 4-Torus `T⁴(L)` vs Free BC Decay & Convergence (All Flat Sectors Included)

Proves throughout the explicit large-`β` deconfined window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`
that 4D pure `ℤ₂` Wilson-loop expectations on the periodic 4-torus `T⁴(L)` — explicitly summing
over **ALL** link configurations including **ALL** `2^4 = 16` flat holonomy sectors (`torusGaugeKer L`) —
differ from free-BC expectations by an exponentially small boundary + large-cluster tail term and
converge to the exact same infinite-volume deconfined limit `z2BulkWilson β J`:

1. `torusClosedCocycles_sum_eq_polymerZR`: exact decomposition of closed mod-2 2-cocycles on `T⁴(L)`
   into compatible 3-cube-connected cocycle polymers in `torusCocyclePolymers L`.
2. `torus_im_ratio_diff_polymerZR_le`: sandwiching `torusImPlaqs L` between small-cluster coboundaries
   (`2 * |γ| + 4 ≤ L`) and all closed cocycles `torusClosedCocycles L`, bounding the difference by
   `3 * (exp (13 * L^4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1)`.
3. `z2_largeBeta_torus_diff_free_le` & `z2_largeBeta_torus_tendsto`: embedding strictly interior
   box cocycle polymers into `T⁴(L)` via `polymerZR_map_eq` and comparing both sides via
   `polymerZR_wilson_ratio_diff_le`, proving `z2LocalTorusExpect (L k) β (z2WilsonLoopObs J.1) → z2BulkWilson β J`
   for every `J : ClosedChainZ2` and every `L k → ∞`.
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
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

/-! ### 1. Closed-Cocycle Decomposition on `T⁴(L)` & Small-Cluster Tail Sandwich -/

/-- All globally closed mod-2 2-cocycles on `T⁴(L)`. -/
def torusClosedCocycles (L : ℕ) [NeZero L] : Finset (Finset (TorusPlaq4D L)) :=
  Finset.univ.powerset.filter fun ω => ∀ c : TorusCube3 L, torusCoboundary L ω c = 0

lemma torusImPlaqs_subset_closed (L : ℕ) [NeZero L] :
    torusImPlaqs L ⊆ torusClosedCocycles L := fun _ hω =>
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), torusImPlaqs_closed hω⟩

lemma torusBiUnion_inj_of_compatible {L : ℕ} [NeZero L] {Γ₁ Γ₂ : Finset (TorusCubeCluster L)}
    (h₁ : IsCompatible (incompatTorusCube L) Γ₁) (h₂ : IsCompatible (incompatTorusCube L) Γ₂)
    (hEq : Γ₁.biUnion TorusCubeCluster.plaqs = Γ₂.biUnion TorusCubeCluster.plaqs) : Γ₁ = Γ₂ := by
  have hSub : ∀ {A B : Finset (TorusCubeCluster L)}, IsCompatible (incompatTorusCube L) A →
      IsCompatible (incompatTorusCube L) B →
      A.biUnion TorusCubeCluster.plaqs = B.biUnion TorusCubeCluster.plaqs → A ⊆ B :=
    fun {A B} hA hB hAB γ₁ hγ₁ => by
      rcases γ₁.nonempty with ⟨p₀, hp₀⟩
      rcases Finset.mem_biUnion.mp (hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp₀⟩) with ⟨γ₂, hγ₂, hp₀γ₂⟩
      have hWalk : ∀ {C D : Finset (TorusCubeCluster L)} {a b : TorusCubeCluster L},
          IsCompatible (incompatTorusCube L) D →
          C.biUnion TorusCubeCluster.plaqs = D.biUnion TorusCubeCluster.plaqs →
          a ∈ C → b ∈ D → p₀ ∈ b.plaqs →
          ∀ {q}, Relation.ReflTransGen (torusCubeAdjIn L a.plaqs) p₀ q → q ∈ b.plaqs := by
        intro C D a b hD hCD ha hb hp0b q hP; induction hP with
        | refl => exact hp0b
        | @tail x y _ hxy ih =>
          rcases Finset.mem_biUnion.mp (hCD ▸ Finset.mem_biUnion.mpr ⟨a, ha, hxy.2.1⟩) with ⟨b', hb', hyb'⟩
          exact (Classical.byContradiction fun hne => hD b hb b' hb' hne ⟨x, ih, y, hyb', hxy.2.2⟩ : b = b') ▸ hyb'
      exact TorusCubeCluster.ext (Finset.Subset.antisymm
        (fun q hq => hWalk hB hAB hγ₁ hγ₂ hp₀γ₂ (γ₁.connected p₀ hp₀ q hq))
        (fun q hq => hWalk hA hAB.symm hγ₂ hγ₁ hp₀ (γ₂.connected p₀ hp₀γ₂ q hq))) ▸ hγ₂
  exact Finset.Subset.antisymm (hSub h₁ h₂ hEq) (hSub h₂ h₁ hEq.symm)

private lemma exists_torus_compatible_decomp {L : ℕ} [NeZero L]
    {ω : Finset (TorusPlaq4D L)} (hω : ω ∈ torusClosedCocycles L) :
    ∃ Γ ∈ (torusCocyclePolymers L).powerset.filter (IsCompatible (incompatTorusCube L)),
      Γ.biUnion TorusCubeCluster.plaqs = ω := by
  have hCl := (Finset.mem_filter.mp hω).2
  let comp (p : TorusPlaq4D L) : Finset (TorusPlaq4D L) :=
    @Finset.filter _ (fun q => Relation.ReflTransGen (torusCubeAdjIn L ω) p q) (Classical.decPred _) ω
  have hMemC : ∀ {p q : TorusPlaq4D L}, q ∈ comp p ↔ q ∈ ω ∧ Relation.ReflTransGen (torusCubeAdjIn L ω) p q :=
    fun {p q} => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hCompMem : ∀ p ∈ ω, p ∈ comp p := fun p hp => hMemC.mpr ⟨hp, .refl⟩
  have hCompConn : ∀ p ∈ ω, IsTorusCubeConnected L (comp p) := fun p _ a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp p → Relation.ReflTransGen (torusCubeAdjIn L ω) x y →
        Relation.ReflTransGen (torusCubeAdjIn L (comp p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨hMemC.mpr ⟨hstep.1, (hMemC.mp hx).2.trans huv⟩,
          hMemC.mpr ⟨hstep.2.1, (hMemC.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((torusCubeReach_symm (hMemC.mp ha).2).trans (hMemC.mp hb).2)
  have hCompClosed : ∀ p ∈ ω, ∀ c : TorusCube3 L, torusCoboundary L (comp p) c = 0 := fun p _ c => by
    by_cases hHit : ∃ a ∈ comp p, a ∈ torusCube3Faces L c
    · rcases hHit with ⟨a, ha, hac⟩
      have hRest : torusCoboundary L (ω \ comp p) c = 0 := Finset.sum_eq_zero fun b hb => by
        simp [show b ∉ ω \ comp p from fun hb' => (Finset.mem_sdiff.mp hb').2
          (hMemC.mpr ⟨(Finset.mem_sdiff.mp hb').1,
            (hMemC.mp ha).2.tail ⟨(hMemC.mp ha).1, (Finset.mem_sdiff.mp hb').1,
              torusSharesCube_iff.mpr ⟨c, hac, hb⟩⟩⟩)]
      have hC0 := hCl c
      have hSubC : comp p ⊆ ω := fun q hq => (hMemC.mp hq).1
      rw [← Finset.union_sdiff_of_subset hSubC,
        torusCoboundary_disjoint_union disjoint_sdiff_self_right, hRest, add_zero] at hC0; exact hC0
    · exact Finset.sum_eq_zero fun a ha => by simp [show a ∉ comp p from fun hac => hHit ⟨a, hac, ha⟩]
  let mkPoly : {p : TorusPlaq4D L // p ∈ ω} → TorusCubeCluster L :=
    fun x => ⟨comp x.1, ⟨x.1, hCompMem x.1 x.2⟩, hCompConn x.1 x.2⟩
  let Γ : Finset (TorusCubeCluster L) := ω.attach.image mkPoly
  have hΓSub : Γ ⊆ torusCocyclePolymers L := fun γ hγ => by
    rcases Finset.mem_image.mp hγ with ⟨⟨p, hp⟩, _, rfl⟩
    exact mem_torusCocyclePolymers_iff.mpr (hCompClosed p hp)
  have hΓComp : IsCompatible (incompatTorusCube L) Γ := fun γ₁ h₁ γ₂ h₂ hne hInc => by
    rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (torusCubeAdjIn L ω) p₁ p₂ :=
      ((hMemC.mp ha).2.tail ⟨(hMemC.mp ha).1, (hMemC.mp hb).1, hs⟩).trans (torusCubeReach_symm (hMemC.mp hb).2)
    exact hne (TorusCubeCluster.ext (by
      ext q; dsimp only [mkPoly]; rw [hMemC, hMemC]
      exact ⟨fun ⟨hq, h1q⟩ => ⟨hq, (torusCubeReach_symm hp12).trans h1q⟩, fun ⟨hq, h2q⟩ => ⟨hq, hp12.trans h2q⟩⟩))
  refine ⟨Γ, ?_, ?_⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_powerset.mpr hΓSub, hΓComp⟩
  · ext q; simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (hMemC.mp hq).1, fun hq => ⟨mkPoly ⟨q, hq⟩, ⟨q, hq, rfl⟩, hCompMem q hq⟩⟩

lemma torusClosedCocycles_sum_eq_polymerZR (L : ℕ) [NeZero L]
    (f : Finset (TorusPlaq4D L) → ℝ) (hEmpty : f ∅ = 1)
    (hDisj : ∀ A B, Disjoint A B → f (A ∪ B) = f A * f B) :
    (∑ ω ∈ torusClosedCocycles L, f ω) =
      polymerZR (incompatTorusCube L) (fun γ => f γ.plaqs) (torusCocyclePolymers L) := by
  have hDisjComp : ∀ {Γ : Finset (TorusCubeCluster L)}, IsCompatible (incompatTorusCube L) Γ →
      (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs := fun h γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => h γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, torusSharesCube_refl L p⟩
  have hBiU : ∀ (Γ : Finset (TorusCubeCluster L)),
      (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs →
      f (Γ.biUnion TorusCubeCluster.plaqs) = ∏ γ ∈ Γ, f γ.plaqs := by
    intro Γ; induction Γ using Finset.induction_on with
    | empty => intro _; simp [hEmpty]
    | insert γ Γ hγΓ ih =>
      intro hP
      have hD : Disjoint γ.plaqs (Γ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
        exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
          (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
      rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, hDisj _ _ hD,
        ih (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)]
  unfold polymerZR
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion TorusCubeCluster.plaqs) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rw [Finset.mem_filter] at hΓ; rcases hΓ with ⟨hSub, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun c => ?_⟩
    have hCobD : ∀ (Δ : Finset (TorusCubeCluster L)), Δ ⊆ torusCocyclePolymers L →
        (Δ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs →
        torusCoboundary L (Δ.biUnion TorusCubeCluster.plaqs) c = 0 := by
      intro Δ; induction Δ using Finset.induction_on with
      | empty => intro _ _; simp [torusCoboundary]
      | insert γ Δ hγΔ ih =>
        intro hS hP
        have hD : Disjoint γ.plaqs (Δ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
        rw [Finset.biUnion_insert, torusCoboundary_disjoint_union hD,
          mem_torusCocyclePolymers_iff.mp (hS (Finset.mem_insert_self _ _)) c,
          ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
            (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne), add_zero]
    exact hCobD Γ (Finset.mem_powerset.mp hSub) (hDisjComp hComp)
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    rw [Finset.mem_filter] at h₁ h₂; exact torusBiUnion_inj_of_compatible h₁.2 h₂.2 hEq
  · intro ω hω
    obtain ⟨Γ, hΓ, hEq⟩ := exists_torus_compatible_decomp hω
    rw [Finset.mem_filter] at hΓ; refine ⟨Γ, ?_, hEq⟩; rw [Finset.mem_filter]; exact hΓ
  · intro Γ hΓ; rw [Finset.mem_filter] at hΓ; exact (hBiU Γ (hDisjComp hΓ.2)).symm

/-- **Torus Coboundary vs Full Closed-Cocycle Polymer-Ratio Tail Bound:**
For `6 ≤ L` and `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, the periodic 4-torus expectation (summing
over `torusImPlaqs L`, including all flat sectors) differs from the full `torusCocyclePolymers L`
polymer ratio by at most `3 * (Real.exp (13 * L^4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1)`. -/
theorem torus_im_ratio_diff_polymerZR_le {L : ℕ} [NeZero L] (hL : 6 ≤ L) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) (S₀_T : Finset (TorusPlaq4D L)) :
    |(∑ ω ∈ torusImPlaqs L, z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
        (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card) -
      polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) (torusCocyclePolymers L) /
        polymerZR (incompatTorusCube L) (torusLowTempActivity β) (torusCocyclePolymers L)| ≤
      3 * (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) := by
  set Λ_T := torusCocyclePolymers L
  set Λ_sm := Λ_T.filter fun γ => 2 * γ.plaqs.card + 4 ≤ L
  have hSubSm : Λ_sm ⊆ Λ_T := Finset.filter_subset _ _
  set z := torusLowTempActivity β
  set zW := torusLowTempWilsonActivity S₀_T β
  -- Small-cluster compatible sets map injectively into `torusImPlaqs L`
  let Ω_sm : Finset (Finset (TorusPlaq4D L)) :=
    (Λ_sm.powerset.filter (IsCompatible (incompatTorusCube L))).image (fun Γ => Γ.biUnion TorusCubeCluster.plaqs)
  have hΩSmSubIm : Ω_sm ⊆ torusImPlaqs L := fun ω hω => by
    rcases Finset.mem_image.mp hω with ⟨Γ, hΓ, rfl⟩
    rw [Finset.mem_filter] at hΓ; rcases hΓ with ⟨hSub, hComp⟩
    have hDisj : (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
      Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, torusSharesCube_refl L p⟩
    have hMem : ∀ Δ : Finset (TorusCubeCluster L), Δ ⊆ Λ_sm →
        (Δ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs →
        Δ.biUnion TorusCubeCluster.plaqs ∈ torusImPlaqs L := by
      intro Δ; induction Δ using Finset.induction_on with
      | empty => intro _ _; simpa using torusImPlaqs_empty L
      | insert γ Δ hγΔ ih =>
        intro hS hP
        have hγSm := hS (Finset.mem_insert_self _ _)
        have hD : Disjoint γ.plaqs (Δ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
        rw [Finset.biUnion_insert]
        exact torusImPlaqs_union_disjoint
          (mem_torusImPlaqs_of_small_cluster hL (Finset.mem_filter.mp hγSm).1 (Finset.mem_filter.mp hγSm).2)
          (ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
            (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)) hD
    exact hMem Γ (Finset.mem_powerset.mp hSub) hDisj
  have hSmSumEq : ∀ (f : Finset (TorusPlaq4D L) → ℝ), f ∅ = 1 →
      (∀ A B, Disjoint A B → f (A ∪ B) = f A * f B) →
      (∑ ω ∈ Ω_sm, f ω) = polymerZR (incompatTorusCube L) (fun γ => f γ.plaqs) Λ_sm := fun f hE hD => by
    have hBiU : ∀ Γ ∈ Λ_sm.powerset.filter (IsCompatible (incompatTorusCube L)),
        f (Γ.biUnion TorusCubeCluster.plaqs) = ∏ γ ∈ Γ, f γ.plaqs := fun Γ hΓ => by
      rw [Finset.mem_filter] at hΓ
      have hP : (Γ : Set (TorusCubeCluster L)).PairwiseDisjoint TorusCubeCluster.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
        Finset.disjoint_left.mpr fun p hp1 hp2 => hΓ.2 γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, torusSharesCube_refl L p⟩
      clear hΓ; induction Γ using Finset.induction_on with
      | empty => simp [hE]
      | insert γ Γ hγΓ ih =>
        have hDis : Disjoint γ.plaqs (Γ.biUnion TorusCubeCluster.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
        rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, hD _ _ hDis,
          ih (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)]
    unfold Ω_sm polymerZR
    rw [Finset.sum_image fun Γ₁ h₁ Γ₂ h₂ hEq => by
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; exact torusBiUnion_inj_of_compatible h₁.2 h₂.2 hEq]
    exact Finset.sum_congr rfl hBiU
  -- Sandwich `Z_sm ≤ Z_im ≤ Z_T` and bound `|Z_W_im - Z_W_T| ≤ 2 * (Z_T - Z_sm)`
  set fW : Finset (TorusPlaq4D L) → ℝ := fun ω =>
    z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card
  set f0 : Finset (TorusPlaq4D L) → ℝ := fun ω => (Real.exp (-2 * β)) ^ ω.card
  have hfWMult : ∀ X Y, Disjoint X Y → fW (X ∪ Y) = fW X * fW Y := fun X Y hXY => by
    have hDI : Disjoint (X ∩ S₀_T) (Y ∩ S₀_T) :=
      Finset.disjoint_left.mpr fun p h1 h2 => Finset.disjoint_left.mp hXY (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    dsimp only [fW]; rw [Finset.union_inter_distrib_right, Finset.sum_union hDI, z2Spin_add,
      Finset.card_union_of_disjoint hXY, pow_add]; ring
  have hf0Mult : ∀ X Y, Disjoint X Y → f0 (X ∪ Y) = f0 X * f0 Y := fun X Y hXY => by
    dsimp only [f0]; rw [Finset.card_union_of_disjoint hXY, pow_add]
  have hf0NN : ∀ ω, 0 ≤ f0 ω := fun ω => by dsimp only [f0]; positivity
  have hfWAbs : ∀ ω, |fW ω| = f0 ω := fun ω => by
    dsimp only [fW, f0]; rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_nonneg _) _)]
    rcases z2_cases (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) with h | h <;> simp [z2Spin, h]
  have hZSm : ∑ ω ∈ Ω_sm, f0 ω = polymerZR (incompatTorusCube L) z Λ_sm :=
    hSmSumEq f0 (by simp [f0]) hf0Mult
  have hZT : ∑ ω ∈ torusClosedCocycles L, f0 ω = polymerZR (incompatTorusCube L) z Λ_T :=
    torusClosedCocycles_sum_eq_polymerZR L f0 (by simp [f0]) hf0Mult
  have hZWT : ∑ ω ∈ torusClosedCocycles L, fW ω = polymerZR (incompatTorusCube L) zW Λ_T :=
    torusClosedCocycles_sum_eq_polymerZR L fW (by simp [fW, z2Spin_zero]) hfWMult
  have hImSubCl := torusImPlaqs_subset_closed L
  have hZSmLeIm : polymerZR (incompatTorusCube L) z Λ_sm ≤ ∑ ω ∈ torusImPlaqs L, f0 ω := by
    rw [← hZSm]; exact Finset.sum_le_sum_of_subset_of_nonneg hΩSmSubIm fun _ _ _ => hf0NN _
  have hZImLeT : ∑ ω ∈ torusImPlaqs L, f0 ω ≤ polymerZR (incompatTorusCube L) z Λ_T := by
    rw [← hZT]; exact Finset.sum_le_sum_of_subset_of_nonneg hImSubCl fun _ _ _ => hf0NN _
  have hZWSub : |∑ ω ∈ torusImPlaqs L, fW ω - polymerZR (incompatTorusCube L) zW Λ_T| ≤
      polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm := by
    rw [← hZWT, ← Finset.sum_sdiff hImSubCl, sub_add_cancel_right, abs_neg]
    calc |∑ ω ∈ torusClosedCocycles L \ torusImPlaqs L, fW ω|
        ≤ ∑ ω ∈ torusClosedCocycles L \ torusImPlaqs L, |fW ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω ∈ torusClosedCocycles L \ torusImPlaqs L, f0 ω := Finset.sum_congr rfl fun ω _ => hfWAbs ω
      _ ≤ ∑ ω ∈ torusClosedCocycles L \ Ω_sm, f0 ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff Finset.Subset.rfl hΩSmSubIm) fun _ _ _ => hf0NN _
      _ = polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm := by
          rw [← hZT, ← hZSm, ← Finset.sum_sdiff (hΩSmSubIm.trans hImSubCl)]; ring
  have hKP := (koteckyPreissDecayCond_torusLowTemp L hLarge (zR := z) (fun γ => abs_of_nonneg (by unfold z torusLowTempActivity; positivity))).toKoteckyPreissCond
  have hZSmPos := (polymerZR_pos_and_erase_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L) hKP Λ_sm hSubSm).1
  have hZTPos := (polymerZR_pos_and_erase_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L) hKP Λ_T Finset.Subset.rfl).1
  have hZImPos : 0 < ∑ ω ∈ torusImPlaqs L, f0 ω := lt_of_lt_of_le hZSmPos hZSmLeIm
  have hRatLe1 : |polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T| ≤ 1 := by
    rw [abs_div, abs_of_pos hZTPos, div_le_one hZTPos, ← hZWT, ← hZT]
    calc |∑ ω ∈ torusClosedCocycles L, fW ω| ≤ ∑ ω ∈ torusClosedCocycles L, |fW ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω ∈ torusClosedCocycles L, f0 ω := Finset.sum_congr rfl fun ω _ => hfWAbs ω
  have hAlg : (∑ ω ∈ torusImPlaqs L, fW ω) / (∑ ω ∈ torusImPlaqs L, f0 ω) -
      polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T =
      ((∑ ω ∈ torusImPlaqs L, fW ω - polymerZR (incompatTorusCube L) zW Λ_T) +
        (polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T) *
          (polymerZR (incompatTorusCube L) z Λ_T - ∑ ω ∈ torusImPlaqs L, f0 ω)) /
        (∑ ω ∈ torusImPlaqs L, f0 ω) := by
    field_simp [hZImPos.ne', hZTPos.ne']; ring
  have hRatioBound : |((∑ ω ∈ torusImPlaqs L, fW ω) / (∑ ω ∈ torusImPlaqs L, f0 ω)) -
      polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T| ≤
      2 * (polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm - 1) := by
    rw [hAlg, abs_div, abs_of_pos hZImPos]
    have hNumLe : |(∑ ω ∈ torusImPlaqs L, fW ω - polymerZR (incompatTorusCube L) zW Λ_T) +
        (polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T) *
          (polymerZR (incompatTorusCube L) z Λ_T - ∑ ω ∈ torusImPlaqs L, f0 ω)| ≤
        2 * (polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm) := by
      calc _ ≤ |∑ ω ∈ torusImPlaqs L, fW ω - polymerZR (incompatTorusCube L) zW Λ_T| +
            |polymerZR (incompatTorusCube L) zW Λ_T / polymerZR (incompatTorusCube L) z Λ_T| *
              |polymerZR (incompatTorusCube L) z Λ_T - ∑ ω ∈ torusImPlaqs L, f0 ω| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm) +
            1 * (polymerZR (incompatTorusCube L) z Λ_T - ∑ ω ∈ torusImPlaqs L, f0 ω) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hZImLeT)]
            exact add_le_add hZWSub (mul_le_mul_of_nonneg_right hRatLe1 (sub_nonneg.mpr hZImLeT))
        _ ≤ 2 * (polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm) := by linarith
    calc _ ≤ (2 * (polymerZR (incompatTorusCube L) z Λ_T - polymerZR (incompatTorusCube L) z Λ_sm)) /
            polymerZR (incompatTorusCube L) z Λ_sm :=
          div_le_div₀ (by linarith) hNumLe hZSmPos hZSmLeIm
      _ = 2 * (polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm - 1) := by
          field_simp [hZSmPos.ne']
  -- Bound `Z_T / Z_sm` via `polymerZR_sdiff_ratio_bounds` and `sum_torusBigPolymers_le`
  have hSdiffEq : Λ_T \ (Λ_T \ Λ_sm) = Λ_sm := by
    ext γ; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by tauto, fun h => ⟨hSubSm h, fun h' => h'.2 h⟩⟩
  have hLogLo := (polymerZR_sdiff_ratio_bounds (incompatTorusCube_refl L) (incompatTorusCube_symm L)
    hKP (T := Λ_T \ Λ_sm) Finset.sdiff_subset).1
  rw [hSdiffEq] at hLogLo
  have hBigSub : Λ_T \ Λ_sm ⊆ Λ_T.filter (fun γ => (L - 3) / 2 ≤ γ.plaqs.card) := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨h1, ?_⟩
    have hNot : ¬ (2 * γ.plaqs.card + 4 ≤ L) := fun h => h2 (Finset.mem_filter.mpr ⟨h1, h⟩)
    omega
  have hSumBig : ∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ) ≤
      13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2) := by
    calc ∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)
        = ∑ γ ∈ Λ_T \ Λ_sm, z γ * Real.exp (aTorusLow γ) := Finset.sum_congr rfl fun γ _ => by
          rw [abs_of_nonneg (by unfold z torusLowTempActivity; positivity)]
      _ ≤ ∑ γ ∈ Λ_T.filter (fun γ => (L - 3) / 2 ≤ γ.plaqs.card), z γ * Real.exp (aTorusLow γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hBigSub fun _ _ _ => by unfold z torusLowTempActivity; positivity
      _ ≤ 13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2) := sum_torusBigPolymers_le L hLarge ((L - 3) / 2)
  have hDivLeExp : polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm ≤
      Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) := by
    have hInv : polymerZR (incompatTorusCube L) z Λ_T / polymerZR (incompatTorusCube L) z Λ_sm ≤
        Real.exp (∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)) := by
      have h1 : Real.exp (-(∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ))) *
          polymerZR (incompatTorusCube L) z Λ_T ≤ polymerZR (incompatTorusCube L) z Λ_sm := by
        rwa [le_div_iff₀ hZTPos] at hLogLo
      rw [div_le_iff₀ hZSmPos]
      calc polymerZR (incompatTorusCube L) z Λ_T
          = Real.exp (∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)) *
              (Real.exp (-(∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ))) *
                polymerZR (incompatTorusCube L) z Λ_T) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (∑ γ ∈ Λ_T \ Λ_sm, |z γ| * Real.exp (aTorusLow γ)) *
              polymerZR (incompatTorusCube L) z Λ_sm :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    exact hInv.trans (Real.exp_le_exp.mpr hSumBig)
  have hExpGe1 : 0 ≤ Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1 := by
    have ⟨_, _, _, _, hqPos⟩ := deconf_window_bounds hLarge
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2) by positivity)]
  linarith

/-! ### 2. Interior Box Embedding Into `T⁴(L)`, Seam Distance & Exponential Torus vs Free Decay -/

/-- Minimum distance from a torus plaquette `q` to the seam `{0, L - 3, L - 2, L - 1}` of the
embedded interior box `[torusCenterLo L, torusCenterLo L + torusInnerBoxL L] ↪ T⁴(L)`. -/
def torusPlaqSeamDist (L : ℕ) [NeZero L] (q : TorusPlaq4D L) : ℕ :=
  (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty fun ρ =>
    min (q.2 ρ).val (L - 3 - (q.2 ρ).val)

/-- Seam distance of a torus cocycle polymer (minus 1, truncated at 0). -/
def torusClusterSeamDist (L : ℕ) [NeZero L] (γ : TorusCubeCluster L) : ℕ :=
  (γ.plaqs.inf' γ.nonempty (torusPlaqSeamDist L)) - 1

lemma torusPlaqSeamDist_le_add_one_of_sharesCube {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {p q : TorusPlaq4D L} (h : torusSharesCube L p q) :
    torusPlaqSeamDist L p ≤ torusPlaqSeamDist L q + 1 := by
  obtain ⟨ρ, _, hEq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun ρ : Fin 4 => min (q.2 ρ).val (L - 3 - (q.2 ρ).val))
  have h1 : torusPlaqSeamDist L p ≤ min (p.2 ρ).val (L - 3 - (p.2 ρ).val) :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  have hq : torusPlaqSeamDist L q = min (q.2 ρ).val (L - 3 - (q.2 ρ).val) := hEq
  have hLee : zmodLeeDist L (p.2 ρ) (q.2 ρ) ≤ 1 :=
    le_trans (Finset.le_sup (f := fun σ => zmodLeeDist L (p.2 σ) (q.2 σ)) (Finset.mem_univ ρ))
      (torusPlaqDist_le_one_of_sharesCube h)
  have hpLt := (p.2 ρ).val_lt; have hqLt := (q.2 ρ).val_lt
  unfold zmodLeeDist at hLee
  have hCases : (p.2 ρ - q.2 ρ).val ≤ 1 ∨ (q.2 ρ - p.2 ρ).val ≤ 1 := by
    rcases min_cases (p.2 ρ - q.2 ρ).val (q.2 ρ - p.2 ρ).val with ⟨hM, _⟩ | ⟨hM, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hValStep : ∀ a b : ZMod L, (a - b).val ≤ 1 →
      a.val = b.val ∨ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = L - 1) := fun a b hab => by
    have haLt := a.val_lt; have hbLt := b.val_lt
    by_cases h0 : (a - b).val = 0
    · left; have : a - b = 0 := by rw [← ZMod.natCast_zmod_val (a - b), h0]; simp
      exact congrArg ZMod.val (sub_eq_zero.mp this)
    · have h1' : (a - b).val = 1 := by omega
      have hEq1 : a = b + 1 := by
        have : a - b = 1 := by rw [← ZMod.natCast_zmod_val (a - b), h1']; simp
        exact eq_add_of_sub_eq' this
      by_cases hbLast : b.val + 1 < L
      · right; left
        have hCast : b + 1 = ((b.val + 1 : ℕ) : ZMod L) := by simp
        rw [hEq1, hCast, ZMod.val_natCast_of_lt hbLast]
      · right; right
        have hbEq : b.val = L - 1 := by omega
        have ha0 : a = 0 := by
          rw [hEq1, show b = ((L - 1 : ℕ) : ZMod L) by rw [← hbEq, ZMod.natCast_zmod_val],
              show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
              show L - 1 + 1 = L by omega, ZMod.natCast_self]
        exact ⟨by rw [ha0, ZMod.val_zero], hbEq⟩
  rcases hCases with hPQ | hQP
  · rcases hValStep (p.2 ρ) (q.2 ρ) hPQ with hE | hE | ⟨hP0, _⟩ <;> omega
  · rcases hValStep (q.2 ρ) (p.2 ρ) hQP with hE | hE | ⟨_, hPL⟩ <;> omega

lemma torusPlaqSeamDist_connected_le {L : ℕ} [NeZero L] (hL : 6 ≤ L) :
    ∀ n (T : Finset (TorusPlaq4D L)) {x y : TorusPlaq4D L}, T.card = n → x ∈ T →
      Relation.ReflTransGen (torusCubeAdjIn L T) x y →
      torusPlaqSeamDist L x ≤ torusPlaqSeamDist L y + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T x y hC hx hR; by_cases hxy : y = x
    · subst hxy; omega
    · have hLift : ∀ {u}, Relation.ReflTransGen (torusCubeAdjIn L T) x u → u ≠ x →
          ∃ z ∈ T.erase x, torusSharesCube L x z ∧ Relation.ReflTransGen (torusCubeAdjIn L (T.erase x)) z u := by
        intro u hU; induction hU with
        | refl => intro hne; exact absurd rfl hne
        | @tail a c _ hac ihU =>
          intro hcx; by_cases hax : a = x
          · subst hax; exact ⟨c, Finset.mem_erase.mpr ⟨hcx, hac.2.1⟩, hac.2.2, .refl⟩
          · rcases ihU hax with ⟨z, hz, hxz, hza⟩
            exact ⟨z, hz, hxz, hza.tail ⟨Finset.mem_erase.mpr ⟨hax, hac.1⟩, Finset.mem_erase.mpr ⟨hcx, hac.2.1⟩, hac.2.2⟩⟩
      rcases hLift hR hxy with ⟨z, hz, hxz, hzy⟩
      have hErC : (T.erase x).card = n - 1 := by rw [Finset.card_erase_of_mem hx, hC]
      have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨z, hz⟩; have := Finset.card_erase_lt_of_mem hx; omega
      have hIH := ih (n - 1) (by omega) (T.erase x) hErC hz hzy
      have hSt := torusPlaqSeamDist_le_add_one_of_sharesCube hL hxz; omega

lemma torusClusterSeamDist_tri {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {γ γ' : TorusCubeCluster L} (hInc : incompatTorusCube L γ γ') :
    torusClusterSeamDist L γ ≤ torusClusterSeamDist L γ' + γ'.plaqs.card := by
  rcases hInc with ⟨p, hpγ, q, hqγ', hSh⟩
  obtain ⟨r, hrγ', hrEq⟩ := Finset.exists_mem_eq_inf' γ'.nonempty (torusPlaqSeamDist L)
  have h1 : torusClusterSeamDist L γ ≤ torusPlaqSeamDist L p - 1 :=
    Nat.sub_le_sub_right (Finset.inf'_le _ hpγ) 1
  have h2 : torusPlaqSeamDist L p ≤ torusPlaqSeamDist L q + 1 :=
    torusPlaqSeamDist_le_add_one_of_sharesCube hL hSh
  have hQR := torusPlaqSeamDist_connected_le hL γ'.plaqs.card γ'.plaqs rfl hqγ' (γ'.connected q hqγ' r hrγ')
  have hCardPos : 1 ≤ γ'.plaqs.card := Finset.card_pos.mpr γ'.nonempty
  have hG' : torusClusterSeamDist L γ' = torusPlaqSeamDist L r - 1 := by unfold torusClusterSeamDist; rw [hrEq]
  omega

/-- Embedding of a strictly interior `ℤ⁴` 3-cube cluster into `T⁴(L)`. -/
def embClusterToTorus (L : ℕ) (γ : CubeClusterZ4) : TorusCubeCluster L where
  plaqs := γ.plaqs.image (embZ4PlaqToTorus L)
  nonempty := γ.nonempty.image _
  connected := fun p₁ hp₁ p₂ hp₂ => by
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
    have hWalk : ∀ {x y : PlaqZ4}, Relation.ReflTransGen (cubeAdjInZ4 γ.plaqs) x y →
        Relation.ReflTransGen (torusCubeAdjIn L (γ.plaqs.image (embZ4PlaqToTorus L)))
          (embZ4PlaqToTorus L x) (embZ4PlaqToTorus L y) := by
      intro x y hP; induction hP with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        refine ih.tail ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, ?_⟩
        rcases sharesCubeZ4_iff.mp hab.2.2 with ⟨c, ha, hb⟩
        let cT : TorusCube3 L := (c.1, fun ρ => ((c.2 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L))
        have hFace : ∀ {r : PlaqZ4}, r ∈ cube3FacesZ4 c → embZ4PlaqToTorus L r ∈ torusCube3Faces L cT := by
          intro r hr; rcases c with ⟨σ, v⟩
          have hStep : ∀ α : Fin 4,
              (fun ρ => (((stepZ4 v α ρ : ℤ) + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) =
              torusStep L (fun ρ => ((v ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) α := fun α => funext fun ρ => by
            unfold stepZ4 torusStep; by_cases h : ρ = α
            · subst h; simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]; ring
            · simp only [Function.update_of_ne h, if_neg h, Int.cast_add, Int.cast_natCast, add_zero]
          fin_cases σ <;> dsimp only [cube3FacesZ4, torusCube3Faces, cube3Dirs, cT, embZ4PlaqToTorus] at hr ⊢ <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢ <;>
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [hStep, true_or, or_true]
        exact torusSharesCube_iff.mpr ⟨cT, hFace ha, hFace hb⟩
    exact hWalk (γ.connected q₁ hq₁ q₂ hq₂)

/-- Generic polymer partition function invariance under an injective map `f` on `A` that preserves
incompatibility and activities on `A`. -/
lemma polymerZR_image_eq {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {incompat₁ : P₁ → P₁ → Prop} [DecidableRel incompat₁]
    {incompat₂ : P₂ → P₂ → Prop} [DecidableRel incompat₂]
    {z₁ : P₁ → ℝ} {z₂ : P₂ → ℝ} {A : Finset P₁} (f : P₁ → P₂)
    (hInj : Set.InjOn f A)
    (hInc : ∀ x ∈ A, ∀ y ∈ A, incompat₂ (f x) (f y) ↔ incompat₁ x y)
    (hAct : ∀ x ∈ A, z₂ (f x) = z₁ x) :
    polymerZR incompat₂ z₂ (A.image f) = polymerZR incompat₁ z₁ A := by
  unfold polymerZR
  refine (Finset.sum_bij (fun Γ _ => Γ.image f) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rw [Finset.mem_filter] at hΓ ⊢
    rcases hΓ with ⟨hSub, hComp⟩; have hSubA := Finset.mem_powerset.mp hSub
    refine ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hSubA), fun a ha b hb hne => ?_⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rw [hInc x (hSubA hx) y (hSubA hy)]
    exact hComp x hx y hy (fun h => hne (congrArg f h))
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    rw [Finset.mem_filter] at h₁ h₂
    have hS1 := Finset.mem_powerset.mp h₁.1; have hS2 := Finset.mem_powerset.mp h₂.1
    ext x; constructor
    · intro hx; rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyEq⟩
      exact (hInj (hS2 hy) (hS1 hx) hyEq) ▸ hy
    · intro hx; rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyEq⟩
      exact (hInj (hS1 hy) (hS2 hx) hyEq) ▸ hy
  · intro Δ hΔ; rw [Finset.mem_filter] at hΔ; rcases hΔ with ⟨hSub, hComp⟩
    have hSubIm := Finset.mem_powerset.mp hSub
    let Γ := A.filter fun x => f x ∈ Δ
    have hEqIm : Γ.image f = Δ := by
      ext y; simp only [Γ, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hy⟩, hEq⟩ => hEq ▸ hy, fun hy => by
        rcases Finset.mem_image.mp (hSubIm hy) with ⟨x, hxA, rfl⟩; exact ⟨x, ⟨hxA, hy⟩, rfl⟩⟩
    refine ⟨Γ, ?_, hEqIm⟩; rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), fun x hx y hy hne => ?_⟩
    have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
    rw [← hInc x hxA y hyA]
    exact hComp (f x) (Finset.mem_filter.mp hx).2 (f y) (Finset.mem_filter.mp hy).2
      (fun h => hne (hInj hxA hyA h))
  · intro Γ hΓ; rw [Finset.mem_filter] at hΓ
    have hSubA := Finset.mem_powerset.mp hΓ.1
    rw [Finset.prod_image (fun x hx y hy hEq => hInj (hSubA hx) (hSubA hy) hEq)]
    exact (Finset.prod_congr rfl fun x hx => hAct x (hSubA hx)).symm

lemma torusCube_coord_range_of_face {L : ℕ} [NeZero L] {cT : TorusCube3 L} {q : TorusPlaq4D L}
    (hqc : q ∈ torusCube3Faces L cT) {ρ : Fin 4}
    (hqR : 2 ≤ (q.2 ρ).val ∧ (q.2 ρ).val + 5 ≤ L) :
    1 ≤ (cT.2 ρ).val ∧ (cT.2 ρ).val + 5 ≤ L := by
  have hFace : q.2 ρ = cT.2 ρ ∨ q.2 ρ = cT.2 ρ + 1 := by
    rcases cT with ⟨σ, w⟩
    fin_cases σ <;> dsimp only [torusCube3Faces, cube3Dirs] at hqc <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqc <;>
      rcases hqc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [torusStep] <;> (try split_ifs) <;> simp
  have hcLt := (cT.2 ρ).val_lt
  rcases hFace with hE | hE
  · rw [hE] at hqR; omega
  · by_cases hLast : (cT.2 ρ).val + 1 < L
    · have hCast : cT.2 ρ + 1 = (((cT.2 ρ).val + 1 : ℕ) : ZMod L) := by simp
      rw [hE, hCast, ZMod.val_natCast_of_lt hLast] at hqR; omega
    · have hLastEq : (cT.2 ρ).val = L - 1 := by omega
      have hZero : cT.2 ρ + 1 = 0 := by
        rw [show cT.2 ρ = ((L - 1 : ℕ) : ZMod L) by rw [← hLastEq, ZMod.natCast_zmod_val],
            show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add, show L - 1 + 1 = L by omega, ZMod.natCast_self]
      rw [hE, hZero, ZMod.val_zero] at hqR; omega

lemma torusCubeFaces_image_emb {L : ℕ} [NeZero L] (cT : TorusCube3 L) :
    let cZ4 : Cube3Z4 := (cT.1, fun ρ => ((cT.2 ρ).val : ℤ) + torusCenterLo L ρ)
    (cube3FacesZ4 cZ4).image (embZ4PlaqToTorus L) = torusCube3Faces L cT := by
  intro cZ4; rcases cT with ⟨σ, w⟩
  have hS0 : (fun ρ : Fin 4 => ((((w ρ).val : ℤ) + torusCenterLo L ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) = w :=
    funext fun ρ => by dsimp only [torusCenterLo]; rw [neg_add_cancel_right, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hS1 : ∀ α : Fin 4,
      (fun ρ : Fin 4 => (((stepZ4 (fun τ => ((w τ).val : ℤ) + torusCenterLo L τ) α ρ + ((L / 2 : ℕ) : ℤ)) : ℤ) : ZMod L)) =
      torusStep L w α := fun α => funext fun ρ => by
    unfold stepZ4 torusStep; dsimp only [torusCenterLo]
    by_cases h : ρ = α
    · subst ρ; simp only [Function.update_self, ↓reduceIte]
      rw [show ((w α).val : ℤ) + -((L / 2 : ℕ) : ℤ) + 1 + ((L / 2 : ℕ) : ℤ) = ((w α).val : ℤ) + 1 by ring,
          Int.cast_add, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
    · simp only [Function.update_of_ne h, if_neg h, neg_add_cancel_right, Int.cast_natCast,
        ZMod.natCast_zmod_val, add_zero]
  unfold cube3FacesZ4 torusCube3Faces cZ4 embZ4PlaqToTorus
  simp only [Finset.image_insert, Finset.image_singleton, hS0, hS1]

lemma torusCubeFaces_lift_sub_box {L : ℕ} [NeZero L] {cT : TorusCube3 L}
    (hLC : ∀ ρ : Fin 4, 1 ≤ (cT.2 ρ).val ∧ (cT.2 ρ).val + 5 ≤ L) :
    let cZ4 : Cube3Z4 := (cT.1, fun ρ => ((cT.2 ρ).val : ℤ) + torusCenterLo L ρ)
    cube3FacesZ4 cZ4 ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L) := by
  intro cZ4 r hr; rw [mem_shiftedBoxPlaqs_iff]; intro ρ
  have hStepIn : ∀ α : Fin 4, cZ4.2 ρ ≤ stepZ4 cZ4.2 α ρ ∧ stepZ4 cZ4.2 α ρ ≤ cZ4.2 ρ + 1 := fun α => by
    unfold stepZ4; by_cases h : ρ = α <;> simp [h]
  have hIn : cZ4.2 ρ ≤ r.2 ρ ∧ r.2 ρ ≤ cZ4.2 ρ + 1 := by
    rcases cT with ⟨σ, w⟩
    fin_cases σ <;> dsimp only [cube3FacesZ4, cube3Dirs, cZ4] at hr ⊢ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only; first | exact ⟨le_rfl, by omega⟩ | exact hStepIn _
  have hR := hLC ρ; unfold plaqLoZ4 plaqHiZ4
  dsimp only [cZ4, torusCenterLo, torusInnerBoxL] at hIn ⊢; split_ifs <;> omega


end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
