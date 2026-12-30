/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaColdPoincare

/-!
# Large-`β` 4D `ℤ₂` Cold-`+1` vs Free BC Exponential Decay & Arbitrary-Exhaustion Convergence

Builds on `Z2LargeBetaColdPoincare.lean` and `Z2LargeBetaPolymerDiff.lean` to prove throughout the
explicit deconfined window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`:

1. `z2LocalBoxExpectBC_cold_eq_polymerZR_ratio`: exact low-temperature cocycle polymer ratio for
   cold-`+1` boundary conditions (`U e = 0` on `boxBoundaryLinks L`).
2. `z2_largeBeta_coldBC_diff_free_le`: exponential decay in `d` (`BoxLinkMargin lo L J.1.support d`)
   of `|z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) -
        z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J.1)|`.
3. `z2_largeBeta_free_subbox_diff_le`, `z2_largeBeta_free_tendsto`, and
   `z2_largeBeta_coldBC_tendsto`: subbox-vs-superbox exponential decay and exhaustion-independent
   convergence of BOTH free-BC and cold-`+1`-BC expectations to `z2BulkWilson β J` for every
   `J : ClosedChainZ2`.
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

local instance instTopZMod2ColdBC : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2ColdBC : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2ColdBC : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Exact Cold-`+1` Cocycle Polymer Ratio -/

private lemma z2LocalBoxExpectBC_cold_eq_coldSum {lo : SiteZ4} {L : Fin 4 → ℕ}
    {J : ClosedChainZ2} {S₀ : Finset PlaqZ4} (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) (β : ℝ) :
    z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) =
      (∑ V ∈ coldConfigs4D L, z2Spin (∑ _p ∈ (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∩ S₀, (1 : ZMod 2)) *
        (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card) /
      (∑ V ∈ coldConfigs4D L, (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card) := by
  let pin0 : Z2Config4D L → Z2Config4D L := fun U e => if e ∈ boxBoundaryLinks L then 0 else U e
  have hPinMem : ∀ U : Z2Config4D L, pin0 U ∈ coldConfigs4D L := fun U =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => if_pos he⟩
  have hPinFiber : ∀ V ∈ coldConfigs4D L,
      (Finset.univ.filter fun U : Z2Config4D L => pin0 U = V).card =
      2 ^ (boxBoundaryLinks L).card := fun V hV => by
    have hV0 := (Finset.mem_filter.mp hV).2
    have hBij : (Finset.univ.filter fun U : Z2Config4D L => pin0 U = V).card =
        Fintype.card ({e : Link4D L // e ∈ boxBoundaryLinks L} → ZMod 2) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun U _ e => U e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro U₁ h₁ U₂ h₂ hEq; funext e
        by_cases he : e ∈ boxBoundaryLinks L
        · exact congrFun hEq ⟨e, he⟩
        · have e1 := congrFun (Finset.mem_filter.mp h₁).2 e
          have e2 := congrFun (Finset.mem_filter.mp h₂).2 e
          dsimp only [pin0] at e1 e2; rw [if_neg he] at e1 e2; exact e1.trans e2.symm
      · intro W _
        refine ⟨fun e => if h : e ∈ boxBoundaryLinks L then W ⟨e, h⟩ else V e,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun e => ?_⟩,
          funext fun ⟨e, he⟩ => by simp [dif_pos he]⟩
        dsimp only [pin0]; by_cases he : e ∈ boxBoundaryLinks L
        · rw [if_pos he, hV0 e he]
        · rw [if_neg he, dif_neg he]
    rw [hBij, Fintype.card_fun, ZMod.card, Fintype.card_coe]
  have hSumPin : ∀ H : Z2Config4D L → ℝ,
      (∑ U : Z2Config4D L, H (pin0 U)) =
      (2 ^ (boxBoundaryLinks L).card : ℝ) * ∑ V ∈ coldConfigs4D L, H V := fun H => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pin0) (fun U _ => hPinMem U), Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hC : ∀ U ∈ Finset.univ.filter (fun U : Z2Config4D L => pin0 U = V),
        H (pin0 U) = H V := fun U hU => congrArg H (Finset.mem_filter.mp hU).2
    rw [Finset.sum_congr rfl hC, Finset.sum_const, nsmul_eq_mul, hPinFiber V hV]; norm_cast
  have hObsEq : ∀ V ∈ coldConfigs4D L,
      (z2WilsonLoopObs J.1).fn (extendBoxG lo V 0) =
        z2Spin (∑ _p ∈ (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∩ S₀, (1 : ZMod 2)) := fun V hV => by
    have hStokes := sum_plaqZ2Z4_eq_boundary (extendBoxG lo V 0) hS₀B
    dsimp only [z2WilsonLoopObs]
    rw [← z2Spin_sum, ← hStokes]
    refine congrArg z2Spin ?_
    rw [Finset.sum_congr rfl fun p _ => plaqZ2Z4_extendBoxG_zero hV p, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext p; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm) fun _ _ => rfl
  have hPinDef : ∀ U : Z2Config4D L,
      pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (0 : Z2Config4D L) U = pin0 U :=
    fun _ => rfl
  have hWtDef : ∀ U : Z2Config4D L,
      glWeight (boxPlaqLattice L) (pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L)
        (0 : Z2Config4D L) (boxPlaqPerturbOf (z2PlaqPhi β))) U =
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) :=
    fun _ => Finset.prod_congr rfl fun _ _ => rfl
  have hNumInt : (∫ U : Z2Config4D L, (z2WilsonLoopObs J.1).fn (extendBoxG lo (pin0 U) 0) *
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) ∂(Measure.pi fun _ => μZ2)) =
      ((1 / 2 : ℝ) ^ Fintype.card (Link4D L)) * ∑ U : Z2Config4D L,
        (z2WilsonLoopObs J.1).fn (extendBoxG lo (pin0 U) 0) *
          glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) :=
    integral_pi_μZ2_eq_sum _
  have hDenInt : (∫ U : Z2Config4D L,
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) ∂(Measure.pi fun _ => μZ2)) =
      ((1 / 2 : ℝ) ^ Fintype.card (Link4D L)) * ∑ U : Z2Config4D L,
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) :=
    integral_pi_μZ2_eq_sum _
  have hHalfNe : ((1 / 2 : ℝ) ^ Fintype.card (Link4D L)) ≠ 0 := by positivity
  have hNum : (∑ U : Z2Config4D L, (z2WilsonLoopObs J.1).fn (extendBoxG lo (pin0 U) 0) *
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U)) =
      ((2 ^ (boxBoundaryLinks L).card : ℝ) * ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (Z2D4.Plaq4D L)) *
      ∑ V ∈ coldConfigs4D L, z2Spin (∑ _p ∈ (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∩ S₀, (1 : ZMod 2)) *
        (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card := by
    rw [hSumPin (fun V => (z2WilsonLoopObs J.1).fn (extendBoxG lo V 0) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) V), mul_assoc]
    refine congrArg (fun x : ℝ => (2 ^ (boxBoundaryLinks L).card : ℝ) * x) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V hV => by rw [hObsEq V hV, glWeight_z2_eq_lowTemp β V]; ring
  have hDen : (∑ U : Z2Config4D L,
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U)) =
      ((2 ^ (boxBoundaryLinks L).card : ℝ) * ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (Z2D4.Plaq4D L)) *
      ∑ V ∈ coldConfigs4D L, (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card := by
    rw [hSumPin (fun V => glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) V), mul_assoc]
    refine congrArg (fun x : ℝ => (2 ^ (boxBoundaryLinks L).card : ℝ) * x) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ => glWeight_z2_eq_lowTemp β V
  have hCpos : ((2 ^ (boxBoundaryLinks L).card : ℝ) * ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (Z2D4.Plaq4D L)) ≠ 0 :=
    ne_of_gt (mul_pos (by positivity) (pow_pos (mul_pos (inv_pos.mpr (Real.cosh_pos β)) (Real.exp_pos β)) _))
  have hStep : z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) =
      (((1 / 2 : ℝ) ^ Fintype.card (Link4D L)) * ∑ U : Z2Config4D L,
        (z2WilsonLoopObs J.1).fn (extendBoxG lo (pin0 U) 0) *
          glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U)) /
      (((1 / 2 : ℝ) ^ Fintype.card (Link4D L)) * ∑ U : Z2Config4D L,
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U)) := by
    unfold z2LocalBoxExpectBC localBoxExpectBC glExpect glZ μGLCfg
    refine congrArg₂ (· / ·) ?_ ?_
    · exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => by
        dsimp only; rw [hPinDef U, hWtDef U])).trans hNumInt
    · exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U =>
        hWtDef U)).trans hDenInt
  rw [hStep, mul_div_mul_left _ _ hHalfNe, hNum, hDen, mul_div_mul_left _ _ hCpos]

private lemma z2LocalBoxExpectBC_cold_eq_cocycle_ratio {lo : SiteZ4} {L : Fin 4 → ℕ}
    (hL3 : ∀ ρ, 3 ≤ L ρ) {J : ClosedChainZ2}
    {S₀ : Finset PlaqZ4} (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) (β : ℝ) :
    z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) =
      (∑ ω ∈ coldClosedCocycles lo L,
        z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ coldClosedCocycles lo L, (Real.exp (-2 * β)) ^ ω.card) := by
  let ker : Finset (Z2Config4D L) := (coldConfigs4D L).filter fun U => plaqZ2_4D U = 0
  have hKerPos : 0 < ker.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, funext fun p => by simp [plaqZ2_4D]⟩⟩
  have hFiberCard : ∀ ω ∈ coldClosedCocycles lo L,
      ((coldConfigs4D L).filter fun U => (excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo) = ω).card = ker.card :=
    fun ω hω => by
      obtain ⟨U₀, hU₀Cold, hU₀Eq⟩ := (exists_coldBC_config_iff hL3 ω).mpr hω
      have hU₀0 := (Finset.mem_filter.mp hU₀Cold).2
      refine Finset.card_bij (fun U _ => fun e => U e + U₀ e) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUCold, hUEq⟩
        have hEqExc : excitedPlaqs4D U = excitedPlaqs4D U₀ := by
          ext p; have := congrArg (fun S : Finset PlaqZ4 => shiftedEmbedPlaq4D lo p ∈ S) (hUEq.trans hU₀Eq.symm)
          simpa [Finset.mem_map] using this
        have hPlaqEq : plaqZ2_4D U = plaqZ2_4D U₀ := by
          rw [← indicator4D_excitedPlaqs4D U, ← indicator4D_excitedPlaqs4D U₀, hEqExc]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by
          dsimp only; rw [(Finset.mem_filter.mp hUCold).2 e he, hU₀0 e he, add_zero]⟩, funext fun p => ?_⟩
        rw [plaqZ2_4D_add, hPlaqEq, z2_add_self]; rfl
      · intro U₁ _ U₂ _ hEq; funext e
        have he := congrFun hEq e
        calc U₁ e = (U₁ e + U₀ e) + U₀ e := by rw [add_assoc, z2_add_self, add_zero]
          _ = (U₂ e + U₀ e) + U₀ e := by rw [he]
          _ = U₂ e := by rw [add_assoc, z2_add_self, add_zero]
      · intro V hV
        rcases Finset.mem_filter.mp hV with ⟨hVCold, hV0⟩
        refine ⟨fun e => V e + U₀ e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e he => by dsimp only; rw [(Finset.mem_filter.mp hVCold).2 e he, hU₀0 e he, add_zero]⟩, ?_⟩,
          funext fun e => by rw [add_assoc, z2_add_self, add_zero]⟩
        rw [← hU₀Eq]; refine congrArg (Finset.map (shiftedEmbedPlaq4D lo)) ?_
        rw [excitedPlaqs4D_eq_iff, indicator4D_excitedPlaqs4D]
        funext p; rw [plaqZ2_4D_add, congrFun hV0 p]; simp
  have hMapCold : ∀ V ∈ coldConfigs4D L, (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∈ coldClosedCocycles lo L :=
    fun V hV => (exists_coldBC_config_iff hL3 _).mp ⟨V, hV, rfl⟩
  have hNum : (∑ V ∈ coldConfigs4D L, z2Spin (∑ _p ∈ (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∩ S₀, (1 : ZMod 2)) *
      (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card) =
      (ker.card : ℝ) * ∑ ω ∈ coldClosedCocycles lo L, z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun V => (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo)) hMapCold, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ V ∈ (coldConfigs4D L).filter (fun V => (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) = ω),
        z2Spin (∑ _p ∈ (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card =
        z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card := fun V hV => by
      have hEq := (Finset.mem_filter.mp hV).2
      rw [hEq, ← Finset.card_map (shiftedEmbedPlaq4D lo), hEq]
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, hFiberCard ω hω]
  have hDen : (∑ V ∈ coldConfigs4D L, (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card) =
      (ker.card : ℝ) * ∑ ω ∈ coldClosedCocycles lo L, (Real.exp (-2 * β)) ^ ω.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun V => (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo)) hMapCold, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ V ∈ (coldConfigs4D L).filter (fun V => (excitedPlaqs4D V).map (shiftedEmbedPlaq4D lo) = ω),
        (Real.exp (-2 * β)) ^ (excitedPlaqs4D V).card = (Real.exp (-2 * β)) ^ ω.card := fun V hV => by
      rw [← Finset.card_map (shiftedEmbedPlaq4D lo), (Finset.mem_filter.mp hV).2]
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, hFiberCard ω hω]
  rw [z2LocalBoxExpectBC_cold_eq_coldSum hS₀B β, hNum, hDen, mul_div_mul_left _ _ (Nat.cast_pos.mpr hKerPos).ne']

private lemma coldClosedCocycles_sum_eq_polymerZR (lo : SiteZ4) (L : Fin 4 → ℕ)
    (f : Finset PlaqZ4 → ℝ) (hEmpty : f ∅ = 1)
    (hDisj : ∀ A B, Disjoint A B → f (A ∪ B) = f A * f B) :
    (∑ ω ∈ coldClosedCocycles lo L, f ω) =
      polymerZR incompatCube (fun γ => f γ.plaqs) (coldCocyclePolymers lo L) := by
  have hDisjComp : ∀ {Γ : Finset CubeClusterZ4}, IsCompatible incompatCube Γ →
      (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs := fun h γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => h γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesCubeZ4_refl p⟩
  have hBiU : ∀ (Γ : Finset CubeClusterZ4), (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs →
      f (Γ.biUnion CubeClusterZ4.plaqs) = ∏ γ ∈ Γ, f γ.plaqs := by
    intro Γ; induction Γ using Finset.induction_on with
    | empty => intro _; simp [hEmpty]
    | insert γ Γ hγΓ ih =>
      intro hP
      have hD : Disjoint γ.plaqs (Γ.biUnion CubeClusterZ4.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
        exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ') (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
      rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, hDisj _ _ hD,
        ih (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)]
  unfold polymerZR
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion CubeClusterZ4.plaqs) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    refine mem_coldClosedCocycles_iff.mpr ⟨fun p hp => ?_, fun c => ?_⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩
      exact (mem_coldCocyclePolymers_iff.mp (Finset.mem_powerset.mp hSub hγ)).2.1 hpγ
    · have hCobD : ∀ (Δ : Finset CubeClusterZ4), Δ ⊆ coldCocyclePolymers lo L →
          (Δ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs → coboundaryZ4 (Δ.biUnion CubeClusterZ4.plaqs) c = 0 := by
        intro Δ; induction Δ using Finset.induction_on with
        | empty => intro _ _; simp [coboundaryZ4]
        | insert γ Δ hγΔ ih =>
          intro hS hP
          have hD : Disjoint γ.plaqs (Δ.biUnion CubeClusterZ4.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
            rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
            exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ') (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
          rw [Finset.biUnion_insert, coboundaryZ4_disjoint_union hD,
            (mem_coldCocyclePolymers_iff.mp (hS (Finset.mem_insert_self _ _))).2.2 c,
            ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
              (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne), add_zero]
      exact hCobD Γ (Finset.mem_powerset.mp hSub) (hDisjComp hComp)
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    exact biUnion_plaqs_inj_of_compatible (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
  · intro ω hω
    obtain ⟨Γ, hΓ, hEq⟩ := exists_cold_compatible_decomp hω
    rw [Finset.mem_filter] at hΓ
    refine ⟨Γ, ?_, hEq⟩
    rw [Finset.mem_filter]; exact hΓ
  · intro Γ hΓ; exact (hBiU Γ (hDisjComp (Finset.mem_filter.mp hΓ).2)).symm

/-- Exact low-temperature cocycle polymer ratio for cold-`+1` boundary conditions. -/
theorem z2LocalBoxExpectBC_cold_eq_polymerZR_ratio {lo : SiteZ4} {L : Fin 4 → ℕ}
    (hL3 : ∀ ρ, 3 ≤ L ρ) {J : ClosedChainZ2}
    {S₀ : Finset PlaqZ4} (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) (β : ℝ) :
    z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) =
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) (coldCocyclePolymers lo L) /
      polymerZR incompatCube (lowTempActivity β) (coldCocyclePolymers lo L) := by
  have hActW : (fun γ : CubeClusterZ4 =>
      z2Spin (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ γ.plaqs.card) =
      lowTempWilsonActivity S₀ β := rfl
  have hAct0 : (fun γ : CubeClusterZ4 => (Real.exp (-2 * β)) ^ γ.plaqs.card) =
      lowTempActivity β := rfl
  rw [z2LocalBoxExpectBC_cold_eq_cocycle_ratio hL3 hS₀B β,
      coldClosedCocycles_sum_eq_polymerZR lo L
        (fun ω => z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card)
        (by simp [z2Spin_zero]) (fun X Y hXY => by
          have hDI : Disjoint (X ∩ S₀) (Y ∩ S₀) :=
            Finset.disjoint_left.mpr fun p h1 h2 => Finset.disjoint_left.mp hXY (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
          rw [Finset.union_inter_distrib_right, Finset.sum_union hDI, z2Spin_add, Finset.card_union_of_disjoint hXY, pow_add]; ring),
      coldClosedCocycles_sum_eq_polymerZR lo L (fun ω => (Real.exp (-2 * β)) ^ ω.card)
        (by simp) (fun X Y hXY => by rw [Finset.card_union_of_disjoint hXY, pow_add]),
      hActW, hAct0]

/-! ### 2. Cold-`+1` vs Free BC Exponential Decay & Free-BC Subbox Comparison -/

/-- Any cocycle polymer strictly in the interior (`clusterBoxDist lo L γ ≥ 1`) is automatically
in `coldCocyclePolymers lo L` AND in `cocyclePolymers lo₂ L₂` for any superbox `[lo₂, lo₂ + L₂]`. -/
lemma mem_coldCocyclePolymers_of_clusterBoxDist_pos {lo : SiteZ4} {L : Fin 4 → ℕ}
    {γ : CubeClusterZ4} (hγ : γ ∈ cocyclePolymers lo L) (hPos : 0 < clusterBoxDist lo L γ) :
    γ ∈ coldCocyclePolymers lo L := by
  have hMarg : ∀ p ∈ γ.plaqs, ∀ ρ : Fin 4,
      lo ρ + 2 ≤ p.2 ρ ∧ p.2 ρ + 2 ≤ lo ρ + (L ρ : ℤ) - 1 := fun p hp ρ => by
    have h1 : 2 ≤ plaqBoxMarginZ4 lo L p := by
      have hInf : 2 ≤ γ.plaqs.inf' γ.nonempty (plaqBoxMarginZ4 lo L) := by
        unfold clusterBoxDist at hPos; omega
      exact hInf.trans (Finset.inf'_le _ hp)
    have h2 : 2 ≤ min (p.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - 1 - p.2 ρ).toNat :=
      h1.trans (Finset.inf'_le _ (Finset.mem_univ ρ))
    omega
  refine mem_coldCocyclePolymers_iff.mpr ⟨hγ, fun p hp => ?_, fun c => ?_⟩
  · have hIn := (mem_cocyclePolymers_iff.mp hγ).1 hp
    rw [shiftedBoxPlaqs_eq_map] at hIn
    rcases Finset.mem_map.mp hIn with ⟨q, _, rfl⟩
    refine Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hSub => ?_⟩, rfl⟩
    rcases q with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have he1 : SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∈ boxBoundaryLinks L :=
      hSub (by rw [SU2D4Coupled.plaq4DEdges_eq_four]; simp)
    rcases (Finset.mem_filter.mp he1).2 with ⟨ρ, h0 | hL | ⟨hEq, hL1⟩⟩
    · have hM := hMarg (shiftedEmbedPlaq4D lo ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) hp ρ
      simp only [shiftedEmbedPlaq4D_apply, shiftSiteZ4, embedSite4D] at hM
      dsimp only [SU2D4Coupled.plaqEdge1] at h0; omega
    · have hM := hMarg (shiftedEmbedPlaq4D lo ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) hp ρ
      simp only [shiftedEmbedPlaq4D_apply, shiftSiteZ4, embedSite4D] at hM
      dsimp only [SU2D4Coupled.plaqEdge1] at hL; omega
    · have hM := hMarg (shiftedEmbedPlaq4D lo ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) hp ρ
      simp only [shiftedEmbedPlaq4D_apply, shiftSiteZ4, embedSite4D] at hM
      dsimp only [SU2D4Coupled.plaqEdge1] at hL1; omega
  · by_cases hHit : ∃ p ∈ γ.plaqs, p ∈ cube3FacesZ4 c
    · rcases hHit with ⟨p, hpγ, hpc⟩
      have hInC : cube3InBox lo L c := by
        intro q hqc
        have hStep := plaqSite_step_of_sharesCube (sharesCubeZ4_iff.mpr ⟨c, hpc, hqc⟩)
        rw [mem_shiftedBoxPlaqs_iff]; intro ρ
        have hM := hMarg p hpγ ρ; have hS := hStep ρ
        unfold plaqLoZ4 plaqHiZ4; split_ifs <;> omega
      exact (mem_cocyclePolymers_iff.mp hγ).2 c hInC
    · exact Finset.sum_eq_zero fun p hp => by simp [show p ∉ γ.plaqs from fun h => hHit ⟨p, h, hp⟩]

/-- **Cold-`+1` vs Free BC Exponential Difference Bound (Large `β`):**
For every `J : ClosedChainZ2` with spanning surface `S₀` lying inside `[lo, lo + L]` at margin `≥ d`
(`∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 lo L p`), every `∀ ρ, 3 ≤ L ρ`, and every `β` with
`2^34 * exp (-2 * β) < 1`:
`|z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) -
  z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J.1)| ≤
  6 * |S₀| * exp (4 * |S₀|) * exp (-(d - 1 : ℕ))`. -/
theorem z2_largeBeta_coldBC_diff_free_le {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {lo : SiteZ4} {L : Fin 4 → ℕ} (hL3 : ∀ ρ, 3 ≤ L ρ)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 lo L J.1)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs lo L)
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e)
    {d : ℕ} (hS₀Marg : ∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 lo L p) :
    |z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs J.1) -
      z2LocalBoxExpectFree lo L β (z2WilsonLoopObs J.1)| ≤
      6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
  classical
  rw [z2LocalBoxExpectBC_cold_eq_polymerZR_ratio hL3 hS₀B β,
      z2LocalBoxExpectFree_wilsonLoop_eq hIn β,
      z2ChainBoxExpect_eq_polymerZR_ratio lo L hIn hS₀Sub hS₀B β,
      abs_sub_comm]
  set B := cocyclePolymers lo L
  set A := coldCocyclePolymers lo L
  set S := B.filter fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1
  refine polymerZR_wilson_ratio_diff_le incompatCube_refl incompatCube_symm
    (coldCocyclePolymers_subset lo L) (Finset.filter_subset _ B)
    (fun γ hγ => by
      have hNot1 : (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) ≠ 1 := fun h1 =>
        (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h1⟩)
      simp [lowTempWilsonActivity, lowTempActivity, (z2_cases _).resolve_right hNot1, z2Spin_zero])
    (fun γ _ => by rw [abs_lowTempWilsonActivity, abs_lowTempActivity])
    (koteckyPreissDecayCond_lowTemp lo L hLarge (abs_lowTempActivity β))
    (fun γ _ => Finset.card_pos.mpr γ.nonempty)
    (fun γ _ => by unfold aLow; linarith)
    (fun γ hγ => by
      by_contra hNe
      have hPos : 0 < clusterBoxDist lo L γ := Nat.pos_of_ne_zero hNe
      exact (Finset.mem_sdiff.mp hγ).2 (mem_coldCocyclePolymers_of_clusterBoxDist_pos (Finset.mem_sdiff.mp hγ).1 hPos))
    (fun _ _ _ _ hInc => clusterBoxDist_tri lo L hInc)
    (Nat.cast_nonneg _)
    (fun γ hγ => by
      have hOdd := (Finset.mem_filter.mp hγ).2
      have hNe : (γ.plaqs ∩ S₀).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
      obtain ⟨p, hp⟩ := hNe; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpS⟩
      obtain ⟨r, hr, hrEq⟩ := Finset.exists_mem_eq_inf' γ.nonempty (plaqBoxMarginZ4 lo L)
      have hMp := hS₀Marg p hpS
      have hPR := plaqBoxMarginZ4_le_add_dist lo L p r
      have hDpr : plaqDistZ4 p r ≤ γ.plaqs.card - 1 :=
        Finset.sup_le fun ρ _ => cubeConnected_coord_dist_le_pred ρ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
      unfold clusterBoxDist; rw [hrEq]; omega)
    (fun _ _ => le_rfl)
    (by
      have hSum := sum_odd_lowTemp_exp3_le lo L S₀ hLarge
      simpa only [abs_lowTempActivity] using hSum)

/-- **Free-BC Subbox vs Superbox Exponential Difference Bound (Large `β`):**
For any `BoxLe lo₁ L₁ lo₂ L₂` with `∀ ρ, 3 ≤ L₁ ρ` and spanning surface `S₀` at margin `≥ d`
inside `[lo₁, lo₁ + L₁]`, free-BC expectations on the two boxes differ by
`≤ 12 * |S₀| * exp (4 * |S₀|) * exp (-(d - 1 : ℕ))`. -/
theorem z2_largeBeta_free_subbox_diff_le {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) (hL₁3 : ∀ ρ, 3 ≤ L₁ ρ)
    {J : ClosedChainZ2} (hIn₁ : ChainInBoxZ2 lo₁ L₁ J.1)
    {S₀ : Finset PlaqZ4} (hS₀Sub₁ : S₀ ⊆ shiftedBoxPlaqs lo₁ L₁)
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e)
    {d : ℕ} (hS₀Marg : ∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 lo₁ L₁ p) :
    |z2LocalBoxExpectFree lo₂ L₂ β (z2WilsonLoopObs J.1) -
      z2LocalBoxExpectFree lo₁ L₁ β (z2WilsonLoopObs J.1)| ≤
      12 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
  classical
  have hBoxSub : shiftedBoxPlaqs lo₁ L₁ ⊆ shiftedBoxPlaqs lo₂ L₂ := fun p hp => by
    have h1 := mem_shiftedBoxPlaqs_iff.mp hp
    exact mem_shiftedBoxPlaqs_iff.mpr fun ρ => ⟨le_trans (h12 ρ).1 (h1 ρ).1, le_trans (h1 ρ).2 (h12 ρ).2⟩
  have hIn₂ : ChainInBoxZ2 lo₂ L₂ J.1 := chainInBoxZ2_mono h12 hIn₁
  have hS₀Sub₂ : S₀ ⊆ shiftedBoxPlaqs lo₂ L₂ := hS₀Sub₁.trans hBoxSub
  have hColdSub₂ : coldCocyclePolymers lo₁ L₁ ⊆ cocyclePolymers lo₂ L₂ := fun γ hγ => by
    rcases mem_coldCocyclePolymers_iff.mp hγ with ⟨h1, _, hGlob⟩
    exact mem_cocyclePolymers_iff.mpr ⟨(mem_cocyclePolymers_iff.mp h1).1.trans hBoxSub, fun c _ => hGlob c⟩
  have hFree1 := z2_largeBeta_coldBC_diff_free_le hLarge hL₁3 hIn₁ hS₀Sub₁ hS₀B hS₀Marg
  rw [z2LocalBoxExpectBC_cold_eq_polymerZR_ratio hL₁3 hS₀B β] at hFree1
  have hFree2 : |z2LocalBoxExpectFree lo₂ L₂ β (z2WilsonLoopObs J.1) -
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) (coldCocyclePolymers lo₁ L₁) /
      polymerZR incompatCube (lowTempActivity β) (coldCocyclePolymers lo₁ L₁)| ≤
      6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
    rw [z2LocalBoxExpectFree_wilsonLoop_eq hIn₂ β, z2ChainBoxExpect_eq_polymerZR_ratio lo₂ L₂ hIn₂ hS₀Sub₂ hS₀B β]
    set B := cocyclePolymers lo₂ L₂
    set A := coldCocyclePolymers lo₁ L₁
    set S := B.filter fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1
    refine polymerZR_wilson_ratio_diff_le incompatCube_refl incompatCube_symm
      hColdSub₂ (Finset.filter_subset _ B)
      (fun γ hγ => by
        have hNot1 : (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) ≠ 1 := fun h1 =>
          (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h1⟩)
        simp [lowTempWilsonActivity, lowTempActivity, (z2_cases _).resolve_right hNot1, z2Spin_zero])
      (fun γ _ => by rw [abs_lowTempWilsonActivity, abs_lowTempActivity])
      (koteckyPreissDecayCond_lowTemp lo₂ L₂ hLarge (abs_lowTempActivity β))
      (fun γ _ => Finset.card_pos.mpr γ.nonempty)
      (fun γ _ => by unfold aLow; linarith)
      (fun γ hγ => by
        by_contra hNe
        have hPos : 0 < clusterBoxDist lo₁ L₁ γ := Nat.pos_of_ne_zero hNe
        have hIn1 : γ.plaqs ⊆ shiftedBoxPlaqs lo₁ L₁ := fun p hp => by
          have hInf : 2 ≤ plaqBoxMarginZ4 lo₁ L₁ p := by
            have h2 : 2 ≤ γ.plaqs.inf' γ.nonempty (plaqBoxMarginZ4 lo₁ L₁) := by unfold clusterBoxDist at hPos; omega
            exact h2.trans (Finset.inf'_le _ hp)
          rw [mem_shiftedBoxPlaqs_iff]; intro ρ
          have hρ : 2 ≤ min (p.2 ρ - lo₁ ρ).toNat (lo₁ ρ + (L₁ ρ : ℤ) - 1 - p.2 ρ).toNat :=
            hInf.trans (Finset.inf'_le _ (Finset.mem_univ ρ))
          unfold plaqLoZ4 plaqHiZ4; split_ifs <;> omega
        have hγ1 : γ ∈ cocyclePolymers lo₁ L₁ := mem_cocyclePolymers_iff.mpr ⟨hIn1, fun c hc =>
          (mem_cocyclePolymers_iff.mp (Finset.mem_sdiff.mp hγ).1).2 c (hc.trans hBoxSub)⟩
        exact (Finset.mem_sdiff.mp hγ).2 (mem_coldCocyclePolymers_of_clusterBoxDist_pos hγ1 hPos))
      (fun _ _ _ _ hInc => clusterBoxDist_tri lo₁ L₁ hInc)
      (Nat.cast_nonneg _)
      (fun γ hγ => by
        have hOdd := (Finset.mem_filter.mp hγ).2
        have hNe : (γ.plaqs ∩ S₀).Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
        obtain ⟨p, hp⟩ := hNe; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpS⟩
        obtain ⟨r, hr, hrEq⟩ := Finset.exists_mem_eq_inf' γ.nonempty (plaqBoxMarginZ4 lo₁ L₁)
        have hMp := hS₀Marg p hpS
        have hPR := plaqBoxMarginZ4_le_add_dist lo₁ L₁ p r
        have hDpr : plaqDistZ4 p r ≤ γ.plaqs.card - 1 :=
          Finset.sup_le fun ρ _ => cubeConnected_coord_dist_le_pred ρ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
        unfold clusterBoxDist; rw [hrEq]; omega)
      (fun _ _ => le_rfl)
      (by simpa only [abs_lowTempActivity] using sum_odd_lowTemp_exp3_le lo₂ L₂ S₀ hLarge)
  have hTri := abs_sub_le (z2LocalBoxExpectFree lo₂ L₂ β (z2WilsonLoopObs J.1))
    (polymerZR incompatCube (lowTempWilsonActivity S₀ β) (coldCocyclePolymers lo₁ L₁) /
      polymerZR incompatCube (lowTempActivity β) (coldCocyclePolymers lo₁ L₁))
    (z2LocalBoxExpectFree lo₁ L₁ β (z2WilsonLoopObs J.1))
  linarith

/-- **Exhaustion-Independent Large-`β` Convergence (Free BC & Cold-`+1` BC):**
Along ANY box exhaustion `IsBoxExhaustion lo L`, both free-BC and cold-`+1`-BC Wilson-loop
expectations converge to the exact same infinite-volume deconfined limit `z2BulkWilson β J`. -/
theorem z2_largeBeta_free_and_coldBC_tendsto {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L) (J : ClosedChainZ2) :
    Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) ∧
    Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
  have hβPos : 0 < β := by
    by_contra hLe; push Not at hLe
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * β) := Real.one_le_exp (by linarith)
    have : (2 : ℝ) ^ 34 * 1 ≤ (2 : ℝ) ^ 34 * Real.exp (-2 * β) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (1 : ℝ) < (2 : ℝ) ^ 34 by norm_num]
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  obtain ⟨S₀, hS₀Sub₀, hS₀B⟩ := exists_spanning_surface_Z2_in_box hIn₀
  have hCentExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    ⟨fun ρ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp only [centeredBox]; omega⟩,
     fun ρ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp only [centeredBox]; omega⟩⟩
  have hEvMarg : ∀ {lo' : ℕ → SiteZ4} {L' : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo' L' → ∀ d : ℕ,
      ∀ᶠ k in atTop, (∀ ρ, 3 ≤ L' k ρ) ∧ ChainInBoxZ2 (lo' k) (L' k) J.1 ∧
        S₀ ⊆ shiftedBoxPlaqs (lo' k) (L' k) ∧ ∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 (lo' k) (L' k) p := fun {lo' L'} hE d => by
    let loB : SiteZ4 := fun ρ => lo₀ ρ - (d : ℤ) - 2
    let LB : Fin 4 → ℕ := fun ρ => L₀ ρ + 2 * d + 5
    have hLo := fun ρ => (tendsto_atBot.mp (hE.1 ρ)) (loB ρ)
    have hHi := fun ρ => (tendsto_atTop.mp (hE.2 ρ)) (loB ρ + (LB ρ : ℤ))
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with
      k l0 l1 l2 l3 u0 u1 u2 u3
    have hLeB : BoxLe loB LB (lo' k) (L' k) := fun ρ => by fin_cases ρ <;> exact ⟨by assumption, by assumption⟩
    have hLe0 : BoxLe lo₀ L₀ (lo' k) (L' k) := fun ρ => by have := hLeB ρ; dsimp only [loB, LB] at this; omega
    refine ⟨fun ρ => by have := hLeB ρ; dsimp only [loB, LB] at this; omega,
      chainInBoxZ2_mono hLe0 hIn₀,
      fun p hp => by
        have h0 := mem_shiftedBoxPlaqs_iff.mp (hS₀Sub₀ hp)
        exact mem_shiftedBoxPlaqs_iff.mpr fun ρ => ⟨le_trans (hLe0 ρ).1 (h0 ρ).1, le_trans (h0 ρ).2 (hLe0 ρ).2⟩,
      fun p hp => Finset.le_inf' _ _ fun ρ _ => ?_⟩
    have h0 := mem_shiftedBoxPlaqs_iff.mp (hS₀Sub₀ hp) ρ
    have hB := hLeB ρ; dsimp only [loB, LB] at hB
    unfold plaqLoZ4 plaqHiZ4 at h0; split_ifs at h0 <;> omega
  have hCentFree : Tendsto (fun n => z2LocalBoxExpectFree (centeredBox n).lo (centeredBox n).L β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
    have hC := tendsto_z2ChainBoxExpect_centeredBox J hβPos.le
    refine hC.congr' ?_
    filter_upwards [hEvMarg hCentExh 0] with n hn
    exact (z2LocalBoxExpectFree_wilsonLoop_eq hn.2.1 β).symm
  have hExpZ : ∀ C : ℝ, Tendsto (fun d : ℕ => C * Real.exp (-((d - 1 : ℕ) : ℝ))) atTop (𝓝 0) := fun C => by
    have h1 : Tendsto (fun d : ℕ => -((d - 1 : ℕ) : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hFree : Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
      ((hExpZ (24 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)))).eventually (gt_mem_nhds (half_pos hδ)))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hEvMarg hExh d)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hEvMarg hCentExh d)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hCentFree (δ / 2) (half_pos hδ)
    refine ⟨K₁, fun k hk => ?_⟩
    let m := max N₁ N₂
    obtain ⟨hLk3, hInk, hS₀k, hMk⟩ := hK₁ k hk
    obtain ⟨hLm3, hInm, hS₀m, hMm⟩ := hN₁ m (le_max_left _ _)
    let lo₃ : SiteZ4 := fun ρ => min (lo k ρ) ((centeredBox m).lo ρ)
    let L₃ : Fin 4 → ℕ := fun ρ =>
      (max (lo k ρ + (L k ρ : ℤ)) ((centeredBox m).lo ρ + ((centeredBox m).L ρ : ℤ)) - lo₃ ρ).toNat
    have h13 : BoxLe (lo k) (L k) lo₃ L₃ := fun ρ => by dsimp only [lo₃, L₃]; omega
    have h23 : BoxLe (centeredBox m).lo (centeredBox m).L lo₃ L₃ := fun ρ => by dsimp only [lo₃, L₃]; omega
    have hb1 := z2_largeBeta_free_subbox_diff_le hLarge h13 hLk3 hInk hS₀k hS₀B hMk
    have hb2 := z2_largeBeta_free_subbox_diff_le hLarge h23 hLm3 hInm hS₀m hS₀B hMm
    have hMid := hN₂ m (le_max_right _ _); rw [Real.dist_eq] at hMid ⊢
    rw [abs_sub_comm (z2LocalBoxExpectFree lo₃ L₃ β (z2WilsonLoopObs J.1))] at hb1
    linarith [hd d le_rfl,
      abs_sub_le (z2LocalBoxExpectFree (lo k) (L k) β (z2WilsonLoopObs J.1))
        (z2LocalBoxExpectFree lo₃ L₃ β (z2WilsonLoopObs J.1))
        (z2LocalBoxExpectFree (centeredBox m).lo (centeredBox m).L β (z2WilsonLoopObs J.1)),
      abs_sub_le (z2LocalBoxExpectFree (lo k) (L k) β (z2WilsonLoopObs J.1))
        (z2LocalBoxExpectFree (centeredBox m).lo (centeredBox m).L β (z2WilsonLoopObs J.1))
        (z2BulkWilson β J)]
  refine ⟨hFree, ?_⟩
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
    ((hExpZ (6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)))).eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hEvMarg hExh d)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hFree (δ / 2) (half_pos hδ)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  obtain ⟨hLk3, hInk, hS₀k, hMk⟩ := hK₁ k (le_trans (le_max_left _ _) hk)
  have h1 := (z2_largeBeta_coldBC_diff_free_le hLarge hLk3 hInk hS₀k hS₀B hMk).trans_lt (hd d le_rfl)
  have h2 := hK₂ k (le_trans (le_max_right _ _) hk); rw [Real.dist_eq] at h2 ⊢
  linarith [abs_sub_le (z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 β (z2WilsonLoopObs J.1))
    (z2LocalBoxExpectFree (lo k) (L k) β (z2WilsonLoopObs J.1)) (z2BulkWilson β J)]

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
