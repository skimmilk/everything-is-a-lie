/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.FreeEnergyAllBetaSelfDuality
import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.OrderDisorderPhaseDichotomy

/-!
# 4D Pure `ℤ₂` Exact Infinite-Volume Free-Energy Self-Duality & Wilson ↔ 't Hooft Disorder-Loop Duality: Master Module

Unified master entry point for 4D pure `ℤ₂` lattice gauge theory self-duality and order/disorder
duality, transitively importing all modules in `Z2SelfDualityAndDisorder/`:

1. **Dual Coupling & Finite-Torus `T⁴(L)` Self-Duality (`DualCouplingAndTorusPartition.lean`):**
   Exact involution, strict antitonicity, `sinh(2β) * sinh(2 dualBeta β) = 1`, unique self-dual
   fixed point `betaCrit = (1 / 2) * log (1 + √2) ∈ (0.44, 0.45)`, exact counting of all `16` flat
   holonomy sectors (`|H¹(T⁴; ℤ₂)| = 16`) and all `64` dual 2-cohomology sectors
   (`|H²(T⁴; ℤ₂)| = 64`), and exact `T⁴(L)` partition-function self-duality.
2. **Exact Infinite-Volume Free-Energy Self-Duality for EVERY `β > 0`
   (`PlaqPartitionFekete.lean`, `TorusInteriorComparison.lean`, `FreeEnergyAllBetaSelfDuality.lean`):**
   Unconditional existence of the per-site infinite-volume free-energy density `z2FreeEnergyAllBeta β`
   for every `β ≥ 0`, equality of free-BC (`Z4D`) and untwisted periodic `T⁴(L)` (`Z_T4`, including
   all `16` flat sectors) limits via boundary-plaquette counting `O(∑_μ 1 / L_μ) → 0`, exact
   self-duality `f(β) = f(dualBeta β) + 3 * log (sinh (2β))` per site
   (`(1 / 2) * log (sinh (2β))` per plaquette) for EVERY `β > 0`, and large-`β` asymptotics
   `6β - 3 log 2 + O(e^{-12β})`.
3. **Exact Wilson ↔ 't Hooft Disorder-Loop Duality with Explicit Boundary Conditions on Both Sides
   (`TorusWilsonThooftDuality.lean`, `HodgeZ4AndColdDualPoincare.lean`, `ColdBoxThooftDuality.lean`,
   `TorusCellBridge.lean`, `TorusThooftConvergence.lean`):**
   - **Periodic `T⁴(L)`:** untwisted periodic-torus Wilson loops are dual to `H²(T⁴; ℤ₂)`-twist-
     summed 't Hooft disorder loops (summed over all `64` dual flux sectors), and untwisted
     periodic-torus 't Hooft disorder loops are dual to `H²(T⁴; ℤ₂)`-twist-summed Wilson loops;
     't Hooft loops are surface-independent within one homology class (`D₁ + D₂ = d₁ λ`).
   - **Free BC ↔ Cold-`+1` BC (`∀ β > 0`):** exact finite-box and unconditional infinite-volume
     duality `thooftExpectColdBox lo L β (S₀.map hodgePlaqZ4) = z2ChainBoxExpect lo L J.1 (dualBeta β)`
     and `thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀)`.
4. **Order/Disorder Phase Dichotomy & Critical-Coupling Duality (`OrderDisorderPhaseDichotomy.lean`):**
   Proves `thooftCriticalCoupling4D = dualBeta criticalCoupling4D`, enclosure
   `dualBeta 20 ≤ β_c^V ≤ dualBeta (1 / 2^48)`, and the explicit order/disorder dichotomy inside
   the small-`β` (`0 < β`, `2^46 * tanh β < 1`) and large-`β` (`2^46 * exp(-2β) < 1`) windows,
   with periodic `T⁴(L)` convergence of both untwisted and `H²`-twist-summed 't Hooft loops.

**Scope boundary:** Exact self-duality proves `β_c^V = dualBeta β_c^W`, NOT that
`β_c^W = betaCrit` or that there is a single transition. Unless both equal `betaCrit`, there is an
intermediate range between `β_c^W` and `β_c^V` where Wilson and 't Hooft loops could have the same
scaling law; accordingly, no all-`β` exclusivity is claimed outside the proved small-`β` and
large-`β` windows, and neither uniqueness nor order (first-order vs continuous) of the phase
transition is claimed.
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
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- **Master Theorem: 4D Pure `ℤ₂` Exact Infinite-Volume Free-Energy Self-Duality,
Wilson ↔ 't Hooft Disorder-Loop Duality, and Order/Disorder Phase Dichotomy.** -/
theorem z2_4d_self_duality_and_disorder_master :
    -- (1) Dual coupling properties & unique self-dual point β_sd = betaCrit ∈ (0.44, 0.45)
    ((∀ {β : ℝ}, 0 < β → 0 < dualBeta β ∧ dualBeta (dualBeta β) = β ∧
        Real.sinh (2 * β) * Real.sinh (2 * dualBeta β) = 1) ∧
      StrictAntiOn dualBeta (Set.Ioi 0) ∧
      (dualBeta betaCrit = betaCrit ∧ Real.sinh (2 * betaCrit) = 1 ∧
        (0.44 : ℝ) < betaCrit ∧ betaCrit < 0.45)) ∧
    -- (2) Exact T⁴(L) flat-sector & H² counting and finite-torus gauging self-duality
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      Fintype.card (H1 L) = 16 ∧ Fintype.card (H2 L) = 64 ∧
      Nat.card (LinearMap.ker (d1 L)) = 16 * 2 ^ (Fintype.card (Vertex L) - 1) ∧
      ∀ {β : ℝ}, 0 < β →
        (1 / 8 : ℝ) * ∑ B : H2 L, Z_T4_H2 L β B =
          (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L (dualBeta β) 0) ∧
    -- (3) Unconditional free-BC & periodic-T⁴(L) free-energy convergence (∀ β ≥ 0)
    --     and exact infinite-volume free-energy self-duality (∀ β > 0)
    ((∀ {β : ℝ}, 0 ≤ β → ∀ (LSeq : ℕ → (Fin 4 → ℕ)) [∀ k μ, NeZero (LSeq k μ)],
        (∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) →
        Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
          atTop (nhds (z2FreeEnergyAllBeta β)) ∧
        Tendsto (fun k => Real.log (Z_T4 (LSeq k) β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
          atTop (nhds (z2FreeEnergyAllBeta β))) ∧
      (∀ {β : ℝ}, 0 < β →
        z2FreeEnergyAllBeta β = z2FreeEnergyAllBeta (dualBeta β) + 3 * Real.log (Real.sinh (2 * β)) ∧
        z2FreeEnergyPerPlaqAllBeta β =
          z2FreeEnergyPerPlaqAllBeta (dualBeta β) + (1 / 2 : ℝ) * Real.log (Real.sinh (2 * β)))) ∧
    -- (4) Exact Wilson ↔ 't Hooft duality:
    --     (a) Periodic T⁴(L): untwisted Wilson ↔ H²-twist-summed 't Hooft & homological surface independence
    --     (b) Free BC ↔ Cold-+1 BC: exact finite-box & infinite-volume all-β duality
    ((∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, 0 < β →
        (∀ {D₁ D₂ : C2 L}, (∃ lam : C1 L, D₁ + D₂ = d1 L lam) →
          thooftExpect_T4 L β D₁ = thooftExpect_T4 L β D₂ ∧
          thooftExpect_T4_twistSum L β D₁ = thooftExpect_T4_twistSum L β D₂) ∧
        (∀ S₀ : C2 L,
          wilsonExpect_T4 L β (d1T L S₀) = thooftExpect_T4_twistSum L (dualBeta β) (hodge22 L S₀) ∧
          thooftExpect_T4 L β (hodge22 L S₀) = wilsonExpect_T4_twistSum L (dualBeta β) S₀ ∧
          thooftExpect_T4 L β (hodge22 L S₀) ≤ 64 * wilsonExpect_T4 L (dualBeta β) (d1T L S₀))) ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) {J : ClosedChainZ2}, ChainInBoxZ2 lo L J.1 →
        ∀ {S₀ : Finset PlaqZ4}, S₀ ⊆ shiftedBoxPlaqs lo L →
          (∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) → ∀ {β : ℝ}, 0 < β →
            thooftExpectColdBox lo L β (S₀.map hodgePlaqZ4) = z2ChainBoxExpect lo L J.1 (dualBeta β)) ∧
      (∀ (S₀ : Finset PlaqZ4) {β : ℝ}, 0 < β →
        Tendsto (fun n : ℕ => thooftExpectColdBox (centeredBox n).lo (centeredBox n).L β (S₀.map hodgePlaqZ4))
          atTop (nhds (thooftBulkLimit β S₀)) ∧
        thooftBulkLimit β S₀ = z2BulkWilson (dualBeta β) (boundaryChainZ2 S₀))) ∧
    -- (5) Exact critical-coupling duality β_c^V = dualBeta β_c^W & explicit small-β / large-β dichotomy
    ((thooftCriticalCoupling4D = dualBeta criticalCoupling4D ∧
        dualBeta 20 ≤ thooftCriticalCoupling4D ∧
        thooftCriticalCoupling4D ≤ dualBeta ((1 : ℝ) / 2 ^ 48)) ∧
      (∀ {β : ℝ}, 0 < β → (2 : ℝ) ^ 46 * Real.tanh β < 1 →
        0 < thermoStringTension β ∧ thermoStringTension β ≤ stringTensionLower4D β ∧
        thooftStringTensionUpper4D β = 0 ∧
        ∀ R T : ℕ, Real.exp (-deconfPerimCoeff (dualBeta β) * (2 * (R + T : ℝ))) ≤ thooftRectBulkLimit β R T) ∧
      (∀ {β : ℝ}, (2 : ℝ) ^ 46 * Real.exp (-2 * β) < 1 →
        0 < β ∧ stringTensionUpper4D β = 0 ∧
        0 < thermoStringTension (dualBeta β) ∧
        thermoStringTension (dualBeta β) ≤ thooftStringTensionLower4D β ∧
        ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
          thooftRectBulkLimit β R T ≤
            thermoAreaPrefactor (dualBeta β) * Real.exp (-thermoStringTension (dualBeta β) * (R * T : ℝ)))) := by
  refine ⟨⟨fun hβ => ⟨dualBeta_pos hβ, dualBeta_involutive hβ, sinh_two_mul_dualBeta hβ⟩,
      dualBeta_strictAntiOn,
      ⟨dualBeta_betaCrit, sinh_two_mul_betaCrit, betaCrit_bounds⟩⟩,
    fun L _ => ⟨card_H1 L, card_H2 L, card_ker_d1_eq_16_mul L, fun hβ => wegner_4d_gauging_identity L hβ⟩,
    ⟨fun hβ LSeq _ hGrow => ⟨tendsto_freeBC_freeEnergy_all_beta hβ LSeq hGrow,
        tendsto_torus_freeEnergy_all_beta hβ LSeq hGrow⟩,
      fun hβ => z2FreeEnergyAllBeta_self_duality hβ⟩,
    ⟨fun L _ {_β} hβ => ⟨fun hHom => ⟨(thooftExpect_T4_surface_independent L _ hHom).2.1,
          (thooftExpect_T4_surface_independent L _ hHom).2.2⟩,
        fun S₀ => ⟨wilsonExpect_T4_eq_thooft_twistSum L hβ S₀,
          thooftExpect_T4_eq_wilson_twistSum L hβ S₀,
          thooftExpect_T4_le_64_wilson L hβ S₀⟩⟩,
      fun lo L {_J} hIn {_S₀} hSub hB {_β} hβ => thooftExpectColdBox_eq_z2ChainBoxExpect lo L hIn hSub hB hβ,
      fun S₀ {_β} hβ => tendsto_thooftExpectColdBox_and_duality S₀ hβ⟩,
    ⟨⟨thooftCriticalCoupling4D_eq_dualBeta_criticalCoupling4D,
        thooftCriticalCoupling4D_sharp_threshold.1,
        thooftCriticalCoupling4D_sharp_threshold.2.1⟩,
      fun hβ hSmall => by
        have h := z2_4d_smallBeta_order_disorder_dichotomy hβ hSmall
        exact ⟨h.1.1, h.1.2.1, h.2.2.2.1, fun R T => (h.2.2.2.2.1 R T).1⟩,
      fun hLarge => by
        have h := z2_4d_largeBeta_order_disorder_dichotomy hLarge
        exact ⟨h.1.1, h.1.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩⟩

/-- **Concrete Non-Vacuous Witness Bundle:**
Combines the exact `L = 2` (`T⁴(2, 2, 2, 2)`) duality check, self-dual coupling enclosure
`0.44 < betaCrit < 0.45`, and explicit small-`β` (`β = 1 / 2^48`) vs large-`β` (`β = 20`)
rectangular `R × T` Wilson and 't Hooft order/disorder witnesses (including periodic `T⁴(L)`
convergence). -/
theorem z2_4d_self_duality_and_disorder_witnesses
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) :
    -- (1) Concrete L = 2 (T⁴(2,2,2,2)) & β_sd ∈ (0.44, 0.45) witness
    (Fintype.card (H1 L2222) = 16 ∧ Fintype.card (H2 L2222) = 64 ∧
      Nat.card (LinearMap.ker (d1 L2222)) = 16 * 2 ^ 15 ∧
      ((0.44 : ℝ) < betaCrit ∧ betaCrit < 0.45) ∧
      0 < thooftExpect_T4 L2222 betaCrit (hodge22 L2222 unitPlaqSurf2222) ∧
      wilsonExpect_T4 L2222 betaCrit (d1T L2222 unitPlaqSurf2222) =
        thooftExpect_T4_twistSum L2222 betaCrit (hodge22 L2222 unitPlaqSurf2222)) ∧
    -- (2) Concrete small-β (β = 1 / 2^48) witness: Wilson area law & 't Hooft perimeter law
    (0 < stringTensionLower4D ((1 : ℝ) / 2 ^ 48) ∧
      thooftStringTensionUpper4D ((1 : ℝ) / 2 ^ 48) = 0 ∧
      Real.exp (-deconfPerimCoeff (dualBeta ((1 : ℝ) / 2 ^ 48)) * (2 * (R + T : ℝ))) ≤
        thooftRectBulkLimit ((1 : ℝ) / 2 ^ 48) R T ∧
      Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) ((1 : ℝ) / 2 ^ 48)
        (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
        atTop (nhds (thooftRectBulkLimit ((1 : ℝ) / 2 ^ 48) R T))) ∧
    -- (3) Concrete large-β (β = 20) witness: Wilson perimeter law & 't Hooft area law
    (stringTensionUpper4D 20 = 0 ∧
      0 < thooftStringTensionLower4D 20 ∧
      thooftRectBulkLimit 20 R T ≤
        thermoAreaPrefactor (dualBeta 20) * Real.exp (-thermoStringTension (dualBeta 20) * (R * T : ℝ)) ∧
      Tendsto (fun k => thooftExpect_T4 (isoTorus (L k)) 20
        (hodge22 (isoTorus (L k)) (embSurfToTorus (L k) (rectPlaqAtZ4 0 R T))))
        atTop (nhds (thooftRectBulkLimit 20 R T))) := by
  have h2 := sanity_L2_self_duality_and_disorder
  have hW := sanity_small_and_large_beta_order_disorder_witnesses R T hR hT hL
  exact ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩,
    ⟨hW.1.1, hW.1.2.1, hW.1.2.2.2.1, hW.1.2.2.2.2⟩,
    ⟨hW.2.1, hW.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩⟩

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
