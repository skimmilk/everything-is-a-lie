/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.AdamsBordism.SpinBordismAnomalies
import SymmetryPhysics.Topology.AdamsBordism.ThomRPA1Modules
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtSpin
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtPinMinus
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtPinPlus
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtSpinZ4
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtSpinC
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtGaugeGroups
import SymmetryPhysics.Topology.AdamsBordism.LongRootA2WittenCriterion
import SymmetryPhysics.Topology.AdamsBordism.WittenSU2SpectralFlow
import SymmetryPhysics.Topology.DiracEta.ABSCliffordKOTheory
import SymmetryPhysics.Topology.AdamsBordism.AHSSCyclicDifferentials
import SymmetryPhysics.Topology.Cobordism.WuManifoldAndHigherCobordism
import SymmetryPhysics.Topology.Cobordism.Spin8ManifoldsAndRokhlin
import SymmetryPhysics.Topology.Cobordism.OrientedAndComplexCobordism
import SymmetryPhysics.Topology.Cobordism.HopfFibrationsAndFramedBordism

/-!
# Unified Master Integration for Global Anomalies and Bordism Computations

Connects all first-principles bordism, Adams `Ext`, Atiyah–Hirzebruch spectral sequence,
Killing–Cartan, Bott periodicity, spectral-flow, Dirac `η`-invariant, and characteristic-number
modules in the library into a single verified architecture:

1. **Explicit `𝒜(1)`-Module Isomorphisms (`A1Iso`):**
   Constructs `pinMinusModIso`, `pinPlusModIso`, and `spinZ4ModIso` identifying the universal
   4-periodic Thom modules in `ThomRPA1Modules` with the concrete resolution modules in
   `AdamsExtPinMinus`, `AdamsExtPinPlus`, and `AdamsExtSpinZ4`.
2. **First-Principles Derivation of Every Entry of `SpinBordismAnomalies.spinBordism5`:**
   Defines `derivedBordism5Order` purely from the AHSS `E³_{4,1}` page (`LongRootA2WittenCriterion`)
   and the `Spin-ℤ₄` Adams `Ext_{𝒜(1)}` stem-5 count (`AdamsExtSpinZ4`), proves exact agreement
   `(spinBordism5 s).order = derivedBordism5Order s` for every `s : SpinGaugeStructure`, proves
   `spinBordism5 (.simple g) = .z2 ↔ ¬ HasLongRootA2 g`, proves four-way agreement on Witten's
   `SU(2)` global anomaly (AHSS, Adams `Ext`, Bott `π₄(Sp)`, Pfaffian spectral flow), and bridges
   the `Spin-ℤ₄` order-16 completeness pinch to `wwwZ16Index`.
3. **Standard Model Global Quotients (Davighi–Gripaios–Lohitsiri + Wang–Wen–Witten):**
   Unifies matter survival across all four `Γ ∈ {1, ℤ₂, ℤ₃, ℤ₆}`, the `BSU(2)` vs. `BU(2)`
   stem-5 Adams dichotomy (`2` vs. `1`), `N_c = 3` vs. `N_c = 2` Witten parity, and the universal
   `Spin-ℤ₄` `ℤ₁₆` pinch selecting `nNuR ≡ nGen [MOD 16]`.
4. **Unified Master Theorem and Sanity Checks:**
   Packages `global_anomaly_and_bordism_completeness_master` across `Spin`, `Pin⁻`/`Bℤ₂`/`Bℤ_m`,
   `Pin⁺`, `Spin-ℤ₄`, `Spinᶜ`, gauge classifying spaces, unoriented/oriented/complex cobordism,
   and Hopf/framed bordism, followed by concrete sanity checks.
-/

namespace SymmetryPhysics.Topology.GlobalAnomalyBordismMaster
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Lie

/-! ### Part 1: Explicit `𝒜(1)`-Module Isomorphisms (`ThomRPA1Modules` ↔ Adams Resolutions) -/

/-- Isomorphism of graded `𝒜(1)`-modules consisting of mutually inverse `A1Hom` morphisms. -/
structure A1Iso (M N : GradedA1Module) where
  toFun : A1Hom M N
  invFun : A1Hom N M
  left_inv : invFun.comp toFun = A1Hom.id M
  right_inv : toFun.comp invFun = A1Hom.id N

/-- Direct `𝒜(1)`-module isomorphism `ThomRPA1Modules.pinMinusMod ≅ AdamsExtPinMinus.pinMinusMod`. -/
def pinMinusModIso : A1Iso ThomRPA1Modules.pinMinusMod AdamsExtPinMinus.pinMinusMod where
  toFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + 1) • x = ((t + 1 : ℕ) : ZMod 2) • x
        rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + 1) • x =
          ((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) • x
        rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  invFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ((t + 1 : ℕ) : ZMod 2) • x = ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + 1) • x
        rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) • x =
          ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + 1) • x
        rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  left_inv := rfl
  right_inv := rfl

/-- Direct `𝒜(1)`-module isomorphism `ThomRPA1Modules.pinPlusMod ≅ AdamsExtPinPlus.pinPlusMod`. -/
def pinPlusModIso : A1Iso ThomRPA1Modules.pinPlusMod AdamsExtPinPlus.pinPlusMod where
  toFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + (-1)) • x = ((t + 3 : ℕ) : ZMod 2) • x
        rw [← ThomRPA1Modules.intChoose1Mod2_add_four,
          show ((t : ℤ) + (-1)) + 4 = ((t + 3 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + (-1)) • x =
          ((Nat.choose (t + 3) 2 : ℕ) : ZMod 2) • x
        rw [← ThomRPA1Modules.intChoose2Mod2_add_four,
          show ((t : ℤ) + (-1)) + 4 = ((t + 3 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  invFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ((t + 3 : ℕ) : ZMod 2) • x = ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + (-1)) • x
        rw [← ThomRPA1Modules.intChoose1Mod2_add_four,
          show ((t : ℤ) + (-1)) + 4 = ((t + 3 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ((Nat.choose (t + 3) 2 : ℕ) : ZMod 2) • x =
          ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + (-1)) • x
        rw [← ThomRPA1Modules.intChoose2Mod2_add_four,
          show ((t : ℤ) + (-1)) + 4 = ((t + 3 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  left_inv := rfl
  right_inv := rfl

/-- Direct `𝒜(1)`-module isomorphism `ThomRPA1Modules.spinZ4Mod ≅ AdamsExtSpinZ4.spinZ4Mod`. -/
def spinZ4ModIso : A1Iso ThomRPA1Modules.spinZ4Mod AdamsExtSpinZ4.spinZ4Mod where
  toFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + 2) • x = ((t + 2 : ℕ) : ZMod 2) • x
        rw [show ((t : ℤ) + 2) = ((t + 2 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + 2) • x =
          ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) • x
        rw [show ((t : ℤ) + 2) = ((t + 2 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  invFun :=
    { toFun := fun _ => LinearMap.id
      map_sq1 := fun t x => by
        change ((t + 2 : ℕ) : ZMod 2) • x = ThomRPA1Modules.intChoose1Mod2 ((t : ℤ) + 2) • x
        rw [show ((t : ℤ) + 2) = ((t + 2 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose1Mod2_nat, Nat.choose_one_right]
      map_sq2 := fun t x => by
        change ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) • x =
          ThomRPA1Modules.intChoose2Mod2 ((t : ℤ) + 2) • x
        rw [show ((t : ℤ) + 2) = ((t + 2 : ℕ) : ℤ) by push_cast; ring,
          ThomRPA1Modules.intChoose2Mod2_nat] }
  left_inv := rfl
  right_inv := rfl

/-- Non-triviality check: all three `A1Iso` morphisms preserve the degree-0 Thom class `1 ↦ 1`
in both directions and intertwine the characteristic degree-0 `Sq¹` and `Sq²` actions. -/
theorem thom_adams_a1_isos_deg0_nontrivial :
    (pinMinusModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen 1 0) = (1 : ZMod 2) ∧
      pinMinusModIso.invFun.toFun 0 (1 : ZMod 2) = ThomRPA1Modules.thomGen 1 0 ∧
      pinMinusModIso.toFun.toFun 1
        (ThomRPA1Modules.pinMinusMod.actSq1 0 (ThomRPA1Modules.thomGen 1 0)) = (1 : ZMod 2)) ∧
    (pinPlusModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen (-1) 0) = AdamsExtPinPlus.pinPlusGen 0 ∧
      pinPlusModIso.invFun.toFun 0 (AdamsExtPinPlus.pinPlusGen 0) =
        ThomRPA1Modules.thomGen (-1) 0 ∧
      pinPlusModIso.toFun.toFun 2
        (ThomRPA1Modules.pinPlusMod.actSq2 0 (ThomRPA1Modules.thomGen (-1) 0)) =
          AdamsExtPinPlus.pinPlusGen 2) ∧
    (spinZ4ModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen 2 0) = (1 : ZMod 2) ∧
      spinZ4ModIso.invFun.toFun 0 (1 : ZMod 2) = ThomRPA1Modules.thomGen 2 0 ∧
      spinZ4ModIso.toFun.toFun 2
        (ThomRPA1Modules.spinZ4Mod.actSq2 0 (ThomRPA1Modules.thomGen 2 0)) = (1 : ZMod 2)) :=
  ⟨⟨rfl, rfl, by rw [ThomRPA1Modules.sanity_thomRPMod_deg0_actions.2.1.1]; rfl⟩,
   ⟨rfl, rfl, by rw [ThomRPA1Modules.sanity_thomRPMod_deg0_actions.2.2.2.2]; rfl⟩,
   ⟨rfl, rfl, by rw [ThomRPA1Modules.sanity_thomRPMod_deg0_actions.2.2.1.2]; rfl⟩⟩

/-! ### Part 2: First-Principles Derivation of Every Entry of `SpinBordismAnomalies.spinBordism5` -/

noncomputable section

/-- First-principles 5D Spin-bordism group order derived purely from the AHSS `E³_{4,1}(BG̃)`
page (`LongRootA2WittenCriterion`) for compact simple groups and from the Adams `Ext_{𝒜(1)}`
stem-5 dot count (`AdamsExtSpinZ4`) for `Spin ×_{ℤ₂} ℤ₄`. -/
def derivedBordism5Order : SpinGaugeStructure → ℕ
  | .simple g => Nat.card (E3_41 (classifyingHMod2 g))
  | .spinZ4 => 2 ^ (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (AdamsExtSpinZ4.spinZ4Res.ext s (s + 5)))

/-- **Exact Agreement with `SpinBordismAnomalies.spinBordism5`:**
Every entry of `spinBordism5` agrees with its first-principles derivation `derivedBordism5Order`. -/
theorem spinBordism5_order_eq_derived (s : SpinGaugeStructure) :
    (spinBordism5 s).order = derivedBordism5Order s := by
  cases s with
  | simple g =>
    rw [spinBordism5, derivedBordism5Order, card_E3_41_classifyingHMod2]
    cases g.hasWittenPi4Z2 <;> rfl
  | spinZ4 =>
    rw [spinBordism5, FiniteBordismGroup.order, derivedBordism5Order,
      AdamsExtSpinZ4.spinZ4_stem5_upper_bound_eq_sixteen]

/-- **Killing–Cartan Long-Root `A₂` Criterion for `spinBordism5`:**
Among compact simply-connected simple Lie groups, `spinBordism5 (.simple g) = .z2` holds if and
only if the root system of `g` admits no long-root `A₂` subsystem. -/
theorem spinBordism5_simple_z2_iff_no_longRootA2 (g : SimpleLieType) :
    spinBordism5 (.simple g) = .z2 ↔ ¬ HasLongRootA2 g := by
  rw [spinBordism5_simple_eq_z2_iff, hasLongRootA2_iff_not_witten]
  cases g.hasWittenPi4Z2 <;> decide

/-- Finite instance on `π₄(Sp) = absKO 9` transported from `ABSCliffordKOTheory.bottPiSp_4`. -/
instance instFintypeBottPiSp4 : Fintype (ABSCliffordKOTheory.bottPiSp 4) :=
  Fintype.ofEquiv (ZMod 2) ABSCliffordKOTheory.bottPiSp_4.symm.toEquiv

private lemma gauge_stem5_sum_bsu2 :
    2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5))) = 2 := by
  rw [Finset.sum_congr rfl fun s hs =>
    AdamsExtGaugeGroups.bsu2_ext_table.2.2.2.2.2.1 s (Finset.mem_range.mp hs)]
  decide

private lemma gauge_stem5_sum_bu1 :
    2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu1Res.ext s (s + 5))) = 1 := by
  rw [Finset.sum_congr rfl fun s hs =>
    AdamsExtGaugeGroups.bu1_ext_table.2.2.2.2.2.1 s (Finset.mem_range.mp hs)]
  decide

private lemma gauge_stem5_sum_bsu3 :
    2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu3Res.ext s (s + 5))) = 1 := by
  rw [Finset.sum_congr rfl fun s hs =>
    AdamsExtGaugeGroups.bsu3_ext_table.2.2.2.2.2.1 s (Finset.mem_range.mp hs)]
  decide

private lemma gauge_stem5_sum_bu2 :
    2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu2Res.ext s (s + 5))) = 1 := by
  rw [Finset.sum_congr rfl fun s hs =>
    AdamsExtGaugeGroups.bu2_ext_table.2.2.2.2.2.1 s (Finset.mem_range.mp hs)]
  decide

/-- **Four-Way First-Principles Agreement on Witten's `SU(2)` Global Anomaly:**
1. Long-root `A₂` / Wu–Steenrod AHSS `E³_{4,1}` order `derivedBordism5Order (.simple su2) = 2`;
2. Adams `Ext_{𝒜(1)}(H̃*(BSU(2); 𝔽₂), 𝔽₂)` stem-5 order `= 2` (contrasted with `= 1` for
   `BU(1)`, `BSU(3)`, and `BU(2)`);
3. Atiyah–Bott–Shapiro Bott stable homotopy `|π₄(Sp)| = 2` (contrasted with `π₄(U) = 0`);
4. Single-doublet Pfaffian crossing (`Pf(0) = 1`, `Pf(1) = -1`, spectral flow `= 1`) and
   `N_f`-doublet parity criterion (`∏ Pf(1)/Pf(0) = 1 ↔ Even N_f`). -/
theorem su2_witten_four_way_agreement :
    (derivedBordism5Order (.simple SimpleLieType.su2) = 2 ∧
      ¬ HasLongRootA2 SimpleLieType.su2 ∧
      (classifyingHMod2 SimpleLieType.su2).sq2_x4 = 0) ∧
    (2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5))) = 2 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu1Res.ext s (s + 5))) = 1 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu3Res.ext s (s + 5))) = 1 ∧
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu2Res.ext s (s + 5))) = 1) ∧
    (Fintype.card (ABSCliffordKOTheory.bottPiSp 4) = 2 ∧
      Subsingleton (ABSCliffordKOTheory.bottPiU 4)) ∧
    (WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0) = 1 ∧
      WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) = -1 ∧
      WittenSU2SpectralFlow.spectralFlowCount
        (WittenSU2SpectralFlow.wittenMultiDoubletSpectralPath 1) = 1 ∧
      ∀ N_f : ℕ,
        (∏ _ : Fin N_f,
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = 1 ↔
          Even N_f) := by
  refine ⟨⟨?_, (spinBordism5_simple_z2_iff_no_longRootA2 SimpleLieType.su2).mp rfl, rfl⟩,
    ⟨gauge_stem5_sum_bsu2, gauge_stem5_sum_bu1, gauge_stem5_sum_bsu3, gauge_stem5_sum_bu2⟩,
    ⟨(Fintype.card_congr ABSCliffordKOTheory.bottPiSp_4.toEquiv).trans (ZMod.card 2),
      ABSCliffordKOTheory.bottPiU_4⟩,
    ⟨WittenSU2SpectralFlow.wittenSingleDoubletPath_pfaffian_zero,
      WittenSU2SpectralFlow.wittenSingleDoubletPath_pfaffian_one,
      WittenSU2SpectralFlow.wittenSingleDoublet_spectralFlow_eq_one,
      fun N_f => (WittenSU2SpectralFlow.witten_su2_global_anomaly_parity N_f).2⟩⟩
  rw [← spinBordism5_order_eq_derived]; rfl

/-- **`Spin-ℤ₄` Order-16 Pinch Matches `spinBordism5 .spinZ4` and `wwwZ16Index`:**
Derives `derivedBordism5Order .spinZ4 = 16 = (spinBordism5 .spinZ4).order` and combines
`AdamsExtSpinZ4.www_spinZ4_completeness_pinch` with `SpinBordismAnomalies.www_z16_anomaly_cancellation`. -/
theorem spinZ4_order_16_pinch_matches_table :
    derivedBordism5Order .spinZ4 = 16 ∧
    (spinBordism5 .spinZ4).order = derivedBordism5Order .spinZ4 ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ)),
      φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) →
      Nat.card G ≤ derivedBordism5Order .spinZ4 →
      Nat.card G = 16 ∧ addOrderOf gRP5 = 16 ∧ Nonempty (G ≃+ ZMod 16) ∧
      (∀ g : G, ∃ k : Fin 16, g = k.val • gRP5) ∧
      (∀ nGen nNuR : ℕ, φ ((15 * nGen + nNuR) • gRP5) = 0 ↔ nNuR ≡ nGen [MOD 16])) := by
  refine ⟨AdamsExtSpinZ4.spinZ4_stem5_upper_bound_eq_sixteen,
    spinBordism5_order_eq_derived .spinZ4, ?_⟩
  intro G _ _ gRP5 φ hφ hle
  obtain ⟨h1, h2, h3, h4, h5⟩ := AdamsExtSpinZ4.www_spinZ4_completeness_pinch gRP5 φ hφ hle
  refine ⟨h1, h2, h3, h4, fun nGen nNuR => ?_⟩
  rw [h5 nGen nNuR, www_z16_anomaly_cancellation]; simp

/-! ### Part 3: Standard Model Global Quotients (Davighi–Gripaios–Lohitsiri + Wang–Wen–Witten) -/

/-- First-principles Adams `Ext_{𝒜(1)}` stem-5 order of the electroweak factor of each SM global
quotient: `BSU(2)` for `Γ ∈ {1, ℤ₃}` (`SU(2) × U(1)`) and `BU(2)` for `Γ ∈ {ℤ₂, ℤ₆}`
(`(SU(2) × U(1))/ℤ₂`). -/
def smElectroweakStem5Order : SMGlobalQuotient → ℕ
  | .trivial | .z3 =>
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5)))
  | .z2 | .z6 =>
      2 ^ (∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu2Res.ext s (s + 5)))

/-- **First-Principles Electroweak-Factor Global Anomaly Theorem Across the Four Standard Model Quotients:**
Note: items 2 and 3 analyze the electroweak classifying space (`BSU(2)` for `Γ ∈ {1, ℤ₃}` and
`BU(2)` for `Γ ∈ {ℤ₂, ℤ₆}`), omitting the `SU(3)` factor and its quotient action for `Γ ∈ {ℤ₃, ℤ₆}`.
1. All four `q : SMGlobalQuotient` accommodate all SM fermions and the Higgs doublet.
2. For `Γ ∈ {1, ℤ₃}`, the electroweak factor has `BSU(2)` stem-5 Adams order `2`, cancelled for
   every `nGen` by `N_c = 3` even doublet parity (`smWittenDoubletCount nGen 3 = 4 * nGen`) and
   positive Pfaffian ratio `+1` (contrasting with anomalous `N_c = 2, nGen = 1` where the doublet
   count `3` is odd and the Pfaffian ratio is `-1`).
3. For `Γ ∈ {ℤ₂, ℤ₆}`, the electroweak factor is `U(2) = (SU(2) × U(1))/ℤ₂`, whose Adams `E₂`-page
   vanishes identically in stem `5` (`∀ s < 5, finrank (bu2Res.ext s (s + 5)) = 0`, order `1`),
   eliminating Witten's `ℤ₂` anomaly independently of doublet parity.
4. For all four quotients, gauging `Spin-ℤ₄` gives Adams stem-5 bound `16` pinched by the `ℝℙ⁵`
   Dirac `η`-invariant to `G ≃+ ZMod 16`, selecting `nNuR ≡ nGen [MOD 16]` (`3` generations
   without `ν_R` anomalous; `3` right-handed neutrinos cancel). -/
theorem sm_global_quotients_first_principles_anomalies :
    (∀ q : SMGlobalQuotient, ∀ m ∈ smFermionsAndHiggs,
      survivesSMQuotient q m.triality m.su2Dim m.y6) ∧
    (smElectroweakStem5Order .trivial = 2 ∧ smElectroweakStem5Order .z3 = 2 ∧
      (∀ nGen : ℕ, Even (smWittenDoubletCount nGen 3) ∧
        (∏ _ : Fin (WittenSU2SpectralFlow.smTotalDoublets 3 nGen),
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = 1) ∧
      (¬ Even (smWittenDoubletCount 1 2) ∧
        (∏ _ : Fin (WittenSU2SpectralFlow.smTotalDoublets 2 1),
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = -1)) ∧
    (smElectroweakStem5Order .z2 = 1 ∧ smElectroweakStem5Order .z6 = 1 ∧
      ∀ s < 5, Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bu2Res.ext s (s + 5)) = 0) ∧
    (derivedBordism5Order .spinZ4 = 16 ∧
      wwwZ16Index 3 0 0 ≠ 0 ∧ wwwZ16Index 3 3 0 = 0 ∧
      (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ)),
        φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) →
        Nat.card G ≤ derivedBordism5Order .spinZ4 →
        Nat.card G = 16 ∧ Nonempty (G ≃+ ZMod 16) ∧
        (∀ nGen nNuR : ℕ, φ ((15 * nGen + nNuR) • gRP5) = 0 ↔ nNuR ≡ nGen [MOD 16]))) := by
  refine ⟨sm_matter_survives_all_quotients,
    ⟨gauge_stem5_sum_bsu2, gauge_stem5_sum_bsu2,
      fun nGen => ⟨sm_witten_parity_even_for_three_colors nGen,
        (WittenSU2SpectralFlow.sm_three_colors_su2_anomaly_free nGen).2⟩,
      sm_witten_two_colors_one_gen_odd,
      WittenSU2SpectralFlow.sm_two_colors_one_gen_anomalous.2.2.1⟩,
    ⟨gauge_stem5_sum_bu2, gauge_stem5_sum_bu2, AdamsExtGaugeGroups.bu2_ext_table.2.2.2.2.2.1⟩,
    ⟨spinZ4_order_16_pinch_matches_table.1, www_sm_three_gen_without_nuR_anomalous,
      www_sm_with_one_nuR_per_gen_cancels 3, fun G _ _ gRP5 φ hφ hle => ?_⟩⟩
  obtain ⟨h1, _, h3, _, h5⟩ := spinZ4_order_16_pinch_matches_table.2.2 G gRP5 φ hφ hle
  exact ⟨h1, h3, h5⟩

/-! ### Part 4: Unified Master Theorem and Explicit Sanity Checks -/

/-- **Unified Global Anomaly and Bordism Completeness Master Theorem:**
Packages all verified domains across the symmetry and bordism library:
1. `Spin` bordism (`AdamsExtSpin`, `ABSCliffordKOTheory`, `Spin8ManifoldsAndRokhlin`);
2. `Pin⁻`, `Bℤ₂`, `Bℤ_m`, and 4-periodic Thom `𝒜(1)`-modules (`ThomRPA1Modules`,
   `AdamsExtPinMinus`, `AHSSCyclicDifferentials`, and `pinMinusModIso`/`pinPlusModIso`/`spinZ4ModIso`);
3. `Pin⁺` bordism and forced `d₂ = 0` `ℤ₁₆` pinch (`AdamsExtPinPlus`);
4. `Spin-ℤ₄` Wang–Wen–Witten `ℤ₁₆` completeness pinch (`AdamsExtSpinZ4`, `SpinBordismAnomalies`);
5. `Spinᶜ` bordism via the infinite `ℰ(1)` Koszul resolution (`AdamsExtSpinC`);
6. Gauge classifying spaces, Killing–Cartan long-root `A₂` dichotomy, four-way `SU(2)` Witten
   agreement, and SM global quotients (`AdamsExtGaugeGroups`, `LongRootA2WittenCriterion`,
   `WittenSU2SpectralFlow`);
7. Unoriented (`d = 1..7`, Wu manifold `W⁵`), oriented & complex (`Ω_*^{SO}`, `Ω_*^U`), and
   Hopf/framed bordism (`WuManifoldAndHigherCobordism`, `OrientedAndComplexCobordism`,
   `HopfFibrationsAndFramedBordism`). -/
theorem global_anomaly_and_bordism_completeness_master :
    -- (1) Spin: Adams Ext ↔ ABS KO periodicity + 8D Spin lattice & 4D Rokhlin
    ((∀ s t, s < 4 → t + 12 ≤ 15 →
        Module.finrank (ZMod 2) (AdamsExtSpin.spinMinimalRes.ext (s + 4) (t + 12)) =
        Module.finrank (ZMod 2) (AdamsExtSpin.spinMinimalRes.ext s t)) ∧
      (∀ k, Nonempty (ABSCliffordKOTheory.absKO (k + 8) ≃+ ABSCliffordKOTheory.absKO k)) ∧
      (∀ x : ABSCliffordKOTheory.absKO 4,
        ABSCliffordKOTheory.absKU_even 2 (ABSCliffordKOTheory.absComplexify 4 x) =
          2 * ABSCliffordKOTheory.absKO_4 x) ∧
      (Spin8Bordism.spin8BasisMatrix.det = 1 ∧
        Spin8Bordism.hpManifold2.w 1 = 0 ∧ Spin8Bordism.hpManifold2.w 2 = 0 ∧
        Spin8Bordism.hpManifold2.evalTop (Spin8Bordism.hpManifold2.w 4 ^ 2) = 1)) ∧
    -- (2) Pin⁻, Bℤ₂, Bℤ_m & 4-periodic Thom modules
    ((∀ k : ℤ, ThomRPA1Modules.thomRPMod (k + 4) = ThomRPA1Modules.thomRPMod k) ∧
      (Nonempty (A1Iso ThomRPA1Modules.pinMinusMod AdamsExtPinMinus.pinMinusMod) ∧
        Nonempty (A1Iso ThomRPA1Modules.pinPlusMod AdamsExtPinPlus.pinPlusMod) ∧
        Nonempty (A1Iso ThomRPA1Modules.spinZ4Mod AdamsExtSpinZ4.spinZ4Mod)) ∧
      (AdamsExtPinMinus.pinMinusTotalExtDots 2 = 3 ∧
        AdamsExtPinMinus.pinMinusTotalExtDots 3 = 0 ∧
        AdamsExtPinMinus.spinBZ2TotalExtDots 3 = 3 ∧
        AdamsExtPinMinus.spinBZ2TotalExtDots 5 = 0) ∧
      ((∀ m : ℕ, Odd m → AHSSCyclicDifferentials.ahssE3SpinReducedTotal5Card m = m ^ 2) ∧
        (∀ k : ℕ, 1 ≤ k → AHSSCyclicDifferentials.ahssE3SpinReducedTotal5Card (2 * k) = 2 * k ^ 2) ∧
        AHSSCyclicDifferentials.lens5DDaiFreedPeriod 3 = 9 ∧
        AHSSCyclicDifferentials.lens5DDaiFreedPeriod 5 = 5)) ∧
    -- (3) Pin⁺: exact stems & forced d₂ = 0 ℝℙ⁴ ℤ₁₆ pinch
    ((AdamsExtPinPlus.pinPlusStemDots 0 = 1 ∧ AdamsExtPinPlus.pinPlusStemDots 1 = 0 ∧
        AdamsExtPinPlus.pinPlusStemDots 2 = 1 ∧ AdamsExtPinPlus.pinPlusStemDots 3 = 1 ∧
        AdamsExtPinPlus.pinPlusStemDots 4 = 4 ∧ AdamsExtPinPlus.pinPlusStemDots 5 = 0) ∧
      (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP4 : G) (φ : Multiplicative G →* ℂˣ),
        (φ (Multiplicative.ofAdd gRP4) : ℂ) = RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase 1 →
        ∀ d2 : AdamsExtPinPlus.pinPlusRes.ext 0 4 →ₗ[ZMod 2] AdamsExtPinPlus.pinPlusRes.ext 2 5,
          Nat.card G ≤ 2 ^ AdamsExtPinPlus.stem4SurvivingDots d2 →
          d2 = 0 ∧ AdamsExtPinPlus.stem3SurvivingDots d2 = 1 ∧
          Nat.card G = 16 ∧ Nonempty (G ≃+ ZMod 16))) ∧
    -- (4) Spin-ℤ₄: order 16 & Wang–Wen–Witten ℝℙ⁵ completeness pinch
    (derivedBordism5Order .spinZ4 = 16 ∧
      (spinBordism5 .spinZ4).order = derivedBordism5Order .spinZ4 ∧
      (∀ nGen nNuR : ℕ, wwwZ16Index nGen nNuR 0 = 0 ↔ nNuR ≡ nGen [MOD 16])) ∧
    -- (5) Spinᶜ: infinite ℰ(1) Koszul collapse & exact ranks
    ((∀ r s t, 2 ≤ r →
        ∀ f : AdamsExtSpinC.koszulE1Resolution.ext s t →ₗ[ZMod 2]
          AdamsExtSpinC.koszulE1Resolution.ext (s + r) (t + r - 1), f = 0) ∧
      (AdamsExtSpinC.spinCTowerRank 0 = 1 ∧ AdamsExtSpinC.spinCTowerRank 1 = 0 ∧
        AdamsExtSpinC.spinCTowerRank 2 = 1 ∧ AdamsExtSpinC.spinCTowerRank 3 = 0 ∧
        AdamsExtSpinC.spinCTowerRank 4 = 2 ∧ AdamsExtSpinC.spinCTowerRank 5 = 0 ∧
        AdamsExtSpinC.spinCTowerRank 6 = 2) ∧
      Matrix.det AdamsExtSpinC.spinC4GenMatrix = -1) ∧
    -- (6) Gauge classifying spaces, Killing–Cartan, four-way SU(2), & SM quotients
    ((∀ s : SpinGaugeStructure, (spinBordism5 s).order = derivedBordism5Order s) ∧
      (∀ g : SimpleLieType, spinBordism5 (.simple g) = .z2 ↔ ¬ HasLongRootA2 g) ∧
      (Fintype.card (ABSCliffordKOTheory.bottPiSp 4) = 2 ∧
        Subsingleton (ABSCliffordKOTheory.bottPiU 4)) ∧
      (smElectroweakStem5Order .trivial = 2 ∧ smElectroweakStem5Order .z3 = 2 ∧
        smElectroweakStem5Order .z2 = 1 ∧ smElectroweakStem5Order .z6 = 1)) ∧
    -- (7) Unoriented (W⁵, d=6,7), oriented & complex cobordism, and Hopf/framed bordism
    ((WuAdemCobordism.wuManifold5.w 1 = 0 ∧ WuAdemCobordism.wuManifold5.w 2 ≠ 0 ∧
        WuAdemCobordism.wuManifold5.evalTop
          (WuAdemCobordism.wuManifold5.w 2 * WuAdemCobordism.wuManifold5.w 3) = 1 ∧
        Module.finrank (ZMod 2) WuAdemCobordism.swSubspace6 = WuAdemCobordism.thomCobordismDim 6 ∧
        Module.finrank (ZMod 2) WuAdemCobordism.swSubspace7 = WuAdemCobordism.thomCobordismDim 7) ∧
      (OrientedComplexCobordism.oriented8BasisMatrix.det = 1 ∧
        OrientedComplexCobordism.spin8IntoOriented8Matrix.det = -128 ∧
        OrientedComplexCobordism.omegaU4TdSigmaMatrix.det = -1 ∧
        OrientedComplexCobordism.omegaU6MilnorTdMatrix.det = 1) ∧
      ((∀ n ∈ ({3, 5, 6, 7} : Finset ℕ),
          ∀ M : HopfFibrationsAndFramedBordism.ThreeCellSteenrodAlgebra n,
            M.Sq n M.u = 0 ∧ M.u ^ 2 = 0) ∧
        HopfFibrationsAndFramedBordism.jOrder 1 = 24 ∧
        HopfFibrationsAndFramedBordism.jOrder 2 = 240 ∧
        HopfFibrationsAndFramedBordism.jOrder 3 = 504)) := by
  have hSpin := AdamsExtSpin.adams_ext_spin_master
  have hKO := ABSCliffordKOTheory.abs_clifford_ko_bott_master
  have hS8 := Spin8Bordism.spin8_manifolds_and_rokhlin_master
  have hPM := AdamsExtPinMinus.adams_ext_pin_minus_master
  have hAH := AHSSCyclicDifferentials.ahss_cyclic_differentials_master
  have hPP := AdamsExtPinPlus.adams_ext_pin_plus_master
  have hSC := AdamsExtSpinC.adams_ext_spinc_master
  have hWu := WuAdemCobordism.wu_manifold_and_higher_cobordism_master
  have hOC := OrientedComplexCobordism.oriented_and_complex_cobordism_master
  have hHF := HopfFibrationsAndFramedBordism.hopf_fibrations_and_framed_bordism_master
  refine ⟨⟨hSpin.2.1, hKO.2.2.1.2.2.2.2.2.2.2.2, hKO.2.2.2.2.2.1.2.1,
      hS8.2.2.2.2.1.2.1, hS8.1.1, hS8.1.2.1, hS8.1.2.2.2.2.2.2.1⟩,
    ⟨ThomRPA1Modules.thomRPMod_add_four,
      ⟨⟨pinMinusModIso⟩, ⟨pinPlusModIso⟩, ⟨spinZ4ModIso⟩⟩,
      ⟨hPM.1.2.2.1, hPM.1.2.2.2.1, hPM.2.1.2.2.2.1, hPM.2.1.2.2.2.2.2.1⟩,
      ⟨fun m hm => (hAH.2.1 m hm).2.2.2, hAH.2.2.1,
        AHSSCyclicDifferentials.lens5DDaiFreedPeriod_odd_benchmarks.1,
        AHSSCyclicDifferentials.lens5DDaiFreedPeriod_odd_benchmarks.2.1⟩⟩,
    ⟨⟨hPP.2.2.1.1, hPP.2.2.1.2.1, hPP.2.2.1.2.2.1, hPP.2.2.1.2.2.2.1,
        hPP.2.2.1.2.2.2.2.1, hPP.2.2.1.2.2.2.2.2.1⟩,
      fun G _ _ gRP4 φ hφ d2 hup => by
        obtain ⟨_, hd2, hs3, h16, heq⟩ := hPP.2.2.2.2.2 G gRP4 φ hφ d2 hup
        exact ⟨hd2, hs3, h16, heq⟩⟩,
    ⟨spinZ4_order_16_pinch_matches_table.1, spinZ4_order_16_pinch_matches_table.2.1,
      fun nGen nNuR => by simpa using www_z16_anomaly_cancellation nGen nNuR 0⟩,
    ⟨hSC.2.2.2.2.1, hSC.2.2.2.2.2.1, hSC.2.2.2.2.2.2.2⟩,
    ⟨spinBordism5_order_eq_derived, spinBordism5_simple_z2_iff_no_longRootA2,
      su2_witten_four_way_agreement.2.2.1,
      ⟨sm_global_quotients_first_principles_anomalies.2.1.1,
        sm_global_quotients_first_principles_anomalies.2.1.2.1,
        sm_global_quotients_first_principles_anomalies.2.2.1.1,
        sm_global_quotients_first_principles_anomalies.2.2.1.2.1⟩⟩,
    ⟨⟨hWu.1.1, hWu.1.2.1, hWu.1.2.2.1, hWu.2.2.2.2.1, hWu.2.2.2.2.2.2.2⟩,
      ⟨hOC.2.2.2.2.2.2.2.1.2.1, hOC.2.2.2.2.2.2.2.1.2.2,
        hOC.2.2.2.2.2.2.2.2.2.2.2.2.1, hOC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      ⟨hHF.2.2.2.1.2, hHF.2.2.2.2.1.1, hHF.2.2.2.2.1.2.1, hHF.2.2.2.2.1.2.2.1⟩⟩⟩

/-- Sanity check 1: concrete evaluation of `derivedBordism5Order` across the canonical compact
simple Lie types (`su2, B 2, C 3, su3, su5, so10, E6, E7, E8`) and `spinZ4`. -/
theorem sanity_derivedBordism5Order_canonical_values :
    derivedBordism5Order (.simple SimpleLieType.su2) = 2 ∧
    derivedBordism5Order (.simple (.B 2 (by omega))) = 2 ∧
    derivedBordism5Order (.simple (.C 3 (by omega))) = 2 ∧
    derivedBordism5Order (.simple SimpleLieType.su3) = 1 ∧
    derivedBordism5Order (.simple SimpleLieType.su5) = 1 ∧
    derivedBordism5Order (.simple SimpleLieType.so10) = 1 ∧
    derivedBordism5Order (.simple .E6) = 1 ∧
    derivedBordism5Order (.simple .E7) = 1 ∧
    derivedBordism5Order (.simple .E8) = 1 ∧
    derivedBordism5Order .spinZ4 = 16 := by
  simp only [← spinBordism5_order_eq_derived]
  decide

/-- Sanity check 2: explicit verification of `pinMinusModIso`, `pinPlusModIso`, and `spinZ4ModIso`
on degree-0 generators and of `smElectroweakStem5Order` across all four SM global quotients. -/
theorem sanity_isos_and_sm_electroweak_orders :
    pinMinusModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen 1 0) = (1 : ZMod 2) ∧
    pinPlusModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen (-1) 0) = AdamsExtPinPlus.pinPlusGen 0 ∧
    spinZ4ModIso.toFun.toFun 0 (ThomRPA1Modules.thomGen 2 0) = (1 : ZMod 2) ∧
    smElectroweakStem5Order .trivial = 2 ∧
    smElectroweakStem5Order .z2 = 1 ∧
    smElectroweakStem5Order .z3 = 2 ∧
    smElectroweakStem5Order .z6 = 1 :=
  ⟨rfl, rfl, rfl, gauge_stem5_sum_bsu2, gauge_stem5_sum_bu2,
    gauge_stem5_sum_bsu2, gauge_stem5_sum_bu2⟩

end

end SymmetryPhysics.Topology.GlobalAnomalyBordismMaster
