/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.SpinBordismBSU2
import SymmetryPhysics.Topology.AdamsBordism.GlobalAnomalyBordismMaster

/-!
# Geometric Bridge for Witten's `SU(2)` Global Anomaly Bordism Table Entry

Connects the geometric 5-dimensional embedded Spin bordism theorem
`SpinBordismBSU2.omega5_spin_bsu2_iso_zmod2` (`Ω₅^{Spin}(ℍℙ^n) ≅ ℤ₂` for `k ≥ 8`,
`N ≥ k + 10`, `m ≥ 8`, `n ≥ 2`, with `ℍℙ^n` approximating `BSU(2)` through degree `4n + 3 ≥ 11`)
to the `SU(2)` row of the anomaly table `SpinBordismAnomalies.spinBordism5` and the
algebraic/homotopy/spectral-flow derivations in `GlobalAnomalyBordismMaster`.

Main results:
1. `omega5_spin_hp_equiv_zmod2`: explicit additive group equivalence
   `Ω₅^{Spin}(ℍℙ^n) ≃+ ZMod 2`.
2. `omega5_spin_hp_card_eq_spinBordism5_su2`: exact equality between the order
   `Nat.card (Ω₅^{Spin}(ℍℙ^n))` of the geometric Spin bordism group, the table entry
   `(spinBordism5 (.simple SimpleLieType.su2)).order`, the AHSS derivation
   `derivedBordism5Order (.simple SimpleLieType.su2)`, and the algebraic Adams `Ext_{𝒜(1)}`
   stem-5 order of `BSU(2)`.
3. `su2_witten_five_way_agreement`: extends `GlobalAnomalyBordismMaster.su2_witten_four_way_agreement`
   with the geometric 5D Spin bordism identification for `ℍℙ^n` (`n ≥ 2`).
4. `sm_electroweak_su2_geometric_bridge`: matches `smElectroweakStem5Order` on the
   `Γ ∈ {1, ℤ₃}` Standard Model quotients to `Nat.card (Ω₅^{Spin}(ℍℙ^n))`.
5. `su2_geometric_anomaly_bridge_sanity`: concrete witness at `(k = 8, N = 18, m = 8, n = 2)`.

Scope note: this geometric identification applies to the `SU(2)` entry (modeled via `ℍℙ^n`,
`n ≥ 2`, with embedded codimension-`k` Spin bordism). The remaining entries of `spinBordism5`
(such as `Sp(n)` for `n ≥ 2` and `Spin ×_{ℤ₂} ℤ₄`) rest on the algebraic Adams/AHSS derivations
in `GlobalAnomalyBordismMaster`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SU2GeometricAnomalyBridge

noncomputable section

open SymmetryPhysics.Topology
open SymmetryPhysics.Topology.GlobalAnomalyBordismMaster
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.SpinBordismBSU2
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

/-- Explicit additive group isomorphism between embedded 5D Spin bordism of `ℍℙ^n` (`n ≥ 2`,
codimension `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`) and `ZMod 2`. -/
def omega5SpinHPEquivZMod2
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m) (QuatProjManifold n) ≃+
      ZMod 2 :=
  AddEquiv.ofBijective (omega5SpinBSU2Hom k N m n hk hN hm hn)
    (omega5_spin_bsu2_iso_zmod2 k N m n hk hN hm hn)

/-- The geometric 5D Spin bordism group `Ω₅^{Spin}(ℍℙ^n)` (`n ≥ 2`) has exact cardinality `2`. -/
theorem omega5_spin_hp_card_eq_two
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) = 2 := by
  rw [Nat.card_congr (omega5SpinHPEquivZMod2 k N m n hk hN hm hn).toEquiv, Nat.card_zmod]

/-- **Geometric Bridge for the `SU(2)` Anomaly Table Entry:**
The order of the geometric 5D embedded Spin bordism group `Ω₅^{Spin}(ℍℙ^n)` (`n ≥ 2`,
with `ℍℙ^n` approximating `BSU(2)` through degree `4n + 3 ≥ 11`) equals:
- the `SU(2)` entry order `(spinBordism5 (.simple SimpleLieType.su2)).order`,
- the AHSS `E³_{4,1}` order `derivedBordism5Order (.simple SimpleLieType.su2)`, and
- the algebraic Adams `Ext_{𝒜(1)}(H̃*(BSU(2); 𝔽₂), 𝔽₂)` stem-5 order. -/
theorem omega5_spin_hp_card_eq_spinBordism5_su2
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      (spinBordism5 (.simple SimpleLieType.su2)).order ∧
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      derivedBordism5Order (.simple SimpleLieType.su2) ∧
    Nat.card
      (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
        (QuatProjManifold n)) =
      2 ^ (∑ s ∈ Finset.range 5,
        Module.finrank (ZMod 2) (AdamsExtGaugeGroups.bsu2Res.ext s (s + 5))) := by
  have hcard := omega5_spin_hp_card_eq_two k N m n hk hN hm hn
  have hfour := su2_witten_four_way_agreement
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard]; rfl
  · rw [hcard, hfour.1.1]
  · rw [hcard, hfour.2.1.1]

/-- **Five-Way First-Principles Agreement on Witten's `SU(2)` Global Anomaly:**
Combines the four algebraic/homotopy/spectral-flow derivations from
`GlobalAnomalyBordismMaster.su2_witten_four_way_agreement` with the geometric 5D Spin bordism
isomorphism `Ω₅^{Spin}(ℍℙ^n) ≅ ℤ₂` (`n ≥ 2`, `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`):
1. Long-root `A₂` / Wu–Steenrod AHSS `E³_{4,1}` order `= 2`;
2. Algebraic Adams `Ext_{𝒜(1)}(H̃*(BSU(2); 𝔽₂), 𝔽₂)` stem-5 order `= 2` (vs. `1` for
   `BU(1)`, `BSU(3)`, `BU(2)`);
3. Atiyah–Bott–Shapiro Bott stable homotopy `|π₄(Sp)| = 2` (vs. `π₄(U) = 0`);
4. Single-doublet Pfaffian spectral flow `= 1` and `Even N_f` parity criterion;
5. Geometric 5D embedded Spin bordism `Ω₅^{Spin}(ℍℙ^n) ≃+ ℤ₂` with exact order matching
   `(spinBordism5 (.simple SimpleLieType.su2)).order = 2`. -/
theorem su2_witten_five_way_agreement :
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
          Even N_f) ∧
    (∀ (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n),
      Function.Bijective (omega5SpinBSU2Hom k N m n hk hN hm hn) ∧
      Nat.card
        (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
          (QuatProjManifold n)) =
        (spinBordism5 (.simple SimpleLieType.su2)).order) := by
  refine ⟨su2_witten_four_way_agreement.1, su2_witten_four_way_agreement.2.1,
    su2_witten_four_way_agreement.2.2.1, su2_witten_four_way_agreement.2.2.2, ?_⟩
  intro k N m n hk hN hm hn
  exact ⟨omega5_spin_bsu2_iso_zmod2 k N m n hk hN hm hn,
    (omega5_spin_hp_card_eq_spinBordism5_su2 k N m n hk hN hm hn).1⟩

/-- On the Standard Model global quotients `Γ ∈ {1, ℤ₃}` (electroweak factor `SU(2) × U(1)`),
the algebraic electroweak stem-5 order `smElectroweakStem5Order` equals the cardinality of the
geometric 5D Spin bordism group `Ω₅^{Spin}(ℍℙ^n)` (`n ≥ 2`). -/
theorem sm_electroweak_su2_geometric_bridge
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    smElectroweakStem5Order .trivial =
      Nat.card
        (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
          (QuatProjManifold n)) ∧
    smElectroweakStem5Order .z3 =
      Nat.card
        (ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m)
          (QuatProjManifold n)) := by
  have h := (omega5_spin_hp_card_eq_spinBordism5_su2 k N m n hk hN hm hn).2.2
  exact ⟨h.symm, h.symm⟩

/-- Concrete non-vacuous sanity check at `(k = 8, N = 18, m = 8, n = 2)`: the unique nonzero
Spin 5-bordism class in `Ω₅^{Spin}(ℍℙ²)` witnesses the nontrivial `SU(2)` table entry of order `2`. -/
theorem su2_geometric_anomaly_bridge_sanity :
    spinBordism5 (.simple SimpleLieType.su2) = .z2 ∧
    Nat.card
      (ThetaBordismGroup 5 8 18 (by omega) (by omega) (spinStructure 8 18 8)
        (QuatProjManifold 2)) =
      (spinBordism5 (.simple SimpleLieType.su2)).order ∧
    ∃ x : ThetaBordismGroup 5 8 18 (by omega) (by omega) (spinStructure 8 18 8)
        (QuatProjManifold 2),
      omega5SpinBSU2Hom 8 18 8 2 (by omega) (by omega) (by omega) (by omega) x = 1 ∧ x ≠ 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (omega5_spin_hp_card_eq_spinBordism5_su2 8 18 8 2
      (by omega) (by omega) (by omega) (by omega)).1
  · have hbij := omega5_spin_bsu2_iso_zmod2 8 18 8 2 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨x, hx⟩ := hbij.2 1
    exact ⟨x, hx, fun h0 => one_ne_zero (α := ZMod 2) (by rw [← hx, h0, map_zero])⟩

end

end SymmetryPhysics.Topology.GeometricBordism.SU2GeometricAnomalyBridge
