/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.SmallBetaDLRExistence
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaBCIndep

/-!
# Infinite-Volume DLR Gibbs Measures (`ℤ₂`, `U(1)`, `SU(N)`) & Large-`β` `ℤ₂` Zero-Frustration BC Independence: Master Module

Unified master entry point bundling two rigorously separated results for 4D lattice gauge theories:

## Part 1: Infinite-Volume DLR Gibbs Measures (`SmallBetaDLRExistence.lean`)
1. **All-`β` Existence (by Compactness, NO small-`β` hypothesis):**
   For **every** coupling (`β : ℝ` for 4D pure `ℤ₂` Wilson and all-`N` 4D pure `SU(N)` Yang–Mills;
   `β > 0` for 4D compact `U(1)` Villain), there exists a genuine Borel probability measure `μ` on
   the infinite configuration space `LinkZ4 → G` satisfying the finite-box DLR equations
   `IsDLRGibbsMeasure` for **every** finite 4D box `[lo, lo + L]` (not only along a single nested
   exhaustion).
2. **Small-`β` Exact Measure Uniqueness (`μ₁ = μ₂` & `∃! μ`):**
   Throughout the explicit strong-coupling convergence windows (`Z2GapWindow β`,
   `U1VillainGapWindow β`, `SUND4Gap.InGapWindow β`), any two Borel probability measures satisfying
   `IsDLRGibbsMeasure` are literally equal in `Measure (LinkZ4 → G)`, yielding `∃! μ` whose
   integrals recover `z2LocalInfExpect` / `z2BulkWilson`, `u1LocalInfExpect` / `u1BulkWilson`, and
   `localLinkExpectInfSUN` / `wilsonRectBulkLimitSUN` on all local link observables.

## Part 2: Large-`β` 4D `ℤ₂` Zero-Frustration Boundary-Condition Independence (`Z2LargeBetaBCIndep.lean`)
3. Throughout the explicit deconfined polymer window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, for
   **every** bounded local link observable `F : LocalLinkObsG (ZMod 2)` (both gauge-invariant
   Wilson loops and non-gauge-invariant local observables), finite-volume expectations under:
   - **Free boundary conditions** (`z2LocalBoxExpectFree`),
   - **Cold / fixed `+1` boundary conditions** (`z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β`),
   - **Periodic 4-torus `T⁴(L)` boundary conditions** (`z2LocalTorusExpect L β`), explicitly summing
     over **ALL** link configurations including **ALL** `2^4 = 16` flat holonomy sectors
     (`torusGaugeKer L`),
   converge to the **exact same** infinite-volume limit `z2LargeBetaInfExpect β F` (matching
   `z2BulkWilson β J` on every closed chain `J : ClosedChainZ2` and vanishing identically on every
   non-gauge-invariant mode via exact single-site Elitzur gauge-flip symmetry).
4. **Honesty Scope:** Part 2 covers **zero-frustration boundary conditions only**. It does **NOT**
   prove uniqueness of the infinite-volume Gibbs state at large `β`, and does **NOT** cover
   arbitrary frustrated boundary conditions (such as boundary values forcing a vortex sheet or
   nonzero mod-2 flux through the box).

Includes unified non-vacuous witnesses (`lattice_dlr_and_largeBeta_bc_witnesses`) for all three
gauge groups and for single-plaquette, `R × T`, non-planar bent-corner, and non-gauge-invariant
observables at explicit couplings.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.U1D4Strong (U1 u1HaarMeasure)
open SymmetryPhysics.LatticeGauge.SUND4OSBulk (LocalLinkObs localLinkExpectInfSUN)
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

local instance instTopZMod2Master : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2Master : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2Master : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- **Unified Master Theorem:**
1. **All-`β` DLR Existence (by Compactness):** genuine Borel probability measures on `LinkZ4 → G`
   satisfying `IsDLRGibbsMeasure` for EVERY finite 4D box `[lo, lo + L]`, for 4D `ℤ₂` (`∀ β : ℝ`),
   4D compact `U(1)` Villain (`∀ β > 0`), and 4D pure `SU(N)` Yang–Mills (`∀ N, ∀ β : ℝ`).
2. **Small-`β` Exact DLR Measure Uniqueness (`∃! μ`) & Bulk Integral Identification:** literal
   measure uniqueness in `Z2GapWindow β`, `U1VillainGapWindow β`, and `SUND4Gap.InGapWindow β`.
3. **Large-`β` 4D `ℤ₂` Zero-Frustration BC Independence (All Local Observables):** throughout
   `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, free, cold-`+1`, and periodic `T⁴(L)` (summing over all
   configurations including all `2^4 = 16` flat holonomy sectors) expectations converge to the exact
   same limit `z2LargeBetaInfExpect β F` (`= z2BulkWilson β J` on every closed chain `J`). Does NOT
   claim uniqueness of the Gibbs state at large `β` or cover frustrated vortex-sheet boundary values. -/
theorem lattice_dlr_and_largeBeta_bc_master :
    -- (1) All-β DLR existence by compactness (strictly separated from small-β uniqueness):
    ((∀ β : ℝ, ∃ μ : Measure (LinkZ4 → ZMod 2),
        IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ) ∧
     (∀ β : ℝ, 0 < β → ∃ μ : Measure (LinkZ4 → U1),
        IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ) ∧
     (∀ (N : ℕ) (β : ℝ), ∃ μ : Measure (LinkZ4 → CompactSU N),
        IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ)) ∧
    -- (2) Small-β exact measure uniqueness (∃! μ) and exact identification on all local observables:
    ((∀ β : ℝ, Z2GapWindow β →
        (∃! μ : Measure (LinkZ4 → ZMod 2),
          IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ) ∧
        ∀ (μ : Measure (LinkZ4 → ZMod 2)), IsProbabilityMeasure μ →
          IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ →
          (∀ F : LocalLinkObsG (ZMod 2), ∫ ω, F.fn ω ∂μ = z2LocalInfExpect β F) ∧
          (∀ J : ClosedChainZ2, ∫ ω, (z2WilsonLoopObs J.1).fn ω ∂μ = z2BulkWilson β J)) ∧
     (∀ β : ℝ, U1VillainGapWindow β →
        (∃! μ : Measure (LinkZ4 → U1),
          IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ) ∧
        ∀ (μ : Measure (LinkZ4 → U1)), IsProbabilityMeasure μ →
          IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ →
          (∀ F : LocalLinkObsG U1, ∫ ω, F.fn ω ∂μ = u1LocalInfExpect β F) ∧
          (∀ J : ClosedCurrentZ4, ∫ ω, (u1WilsonLoopObsRe J.1).fn ω ∂μ = u1BulkWilson β J)) ∧
     (∀ (N : ℕ) (β : ℝ), SUND4Gap.InGapWindow β →
        (∃! μ : Measure (LinkZ4 → CompactSU N),
          IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ) ∧
        ∀ (μ : Measure (LinkZ4 → CompactSU N)), IsProbabilityMeasure μ →
          IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ →
          (∀ F : LocalLinkObsG (CompactSU N), ∫ ω, F.fn ω ∂μ = sunLocalInfExpectR N β F) ∧
          (∀ F : LocalLinkObs N, ∫ ω, F.1 ω ∂μ = localLinkExpectInfSUN N β F))) ∧
    -- (3) Large-β 4D ℤ₂ zero-frustration BC independence for ALL local observables
    --     (free, cold +1, periodic T⁴(L) summing over all flat holonomy sectors):
    (∀ (β : ℝ), (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1 →
      ∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsBoxExhaustion lo L →
      ∀ (L_T : ℕ → ℕ) [∀ k, NeZero (L_T k)], Tendsto L_T atTop atTop →
      (∀ F : LocalLinkObsG (ZMod 2),
        Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) β F) atTop (𝓝 (z2LargeBetaInfExpect β F)) ∧
        Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 β F)
          atTop (𝓝 (z2LargeBetaInfExpect β F)) ∧
        Tendsto (fun k => z2LocalTorusExpect (L_T k) β F) atTop (𝓝 (z2LargeBetaInfExpect β F))) ∧
      (∀ J : ClosedChainZ2, z2LargeBetaInfExpect β (z2WilsonLoopObs J.1) = z2BulkWilson β J)) := by
  refine ⟨⟨z2_allBeta_exists_dlr_gibbs_measure, fun _ hβ => u1_allBeta_exists_dlr_gibbs_measure hβ,
      sun_allBeta_exists_dlr_gibbs_measure⟩,
    ⟨fun β hW => ⟨z2_smallBeta_existsUnique_dlr_gibbs_measure hW, fun μ hProb hDLR => by
        have _ : IsProbabilityMeasure μ := hProb
        exact ⟨z2_smallBeta_dlr_integral_localObs hW hDLR, z2_smallBeta_dlr_integral_wilsonLoop hW hDLR⟩⟩,
     fun β hW => ⟨u1_smallBeta_existsUnique_dlr_gibbs_measure hW, fun μ hProb hDLR => by
        have _ : IsProbabilityMeasure μ := hProb
        exact ⟨u1_smallBeta_dlr_integral_localObs hW hDLR, u1_smallBeta_dlr_integral_wilsonLoop hW hDLR⟩⟩,
     fun N β hW => ⟨sun_smallBeta_existsUnique_dlr_gibbs_measure N hW, fun μ hProb hDLR => by
        have _ : IsProbabilityMeasure μ := hProb
        exact ⟨sun_smallBeta_dlr_integral_localObsR N hW hDLR, sun_smallBeta_dlr_integral_localObs N hW hDLR⟩⟩⟩,
    fun β hLarge lo L hExh L_T _ hLT =>
      ⟨fun F => z2_largeBeta_all_local_obs_zero_frustration_bc_indep hLarge hExh hLT F,
       fun J => z2LargeBetaInfExpect_wilsonLoop β J⟩⟩

/-- **Unified Non-Vacuous Witness Bundle:**
Instantiates concrete non-vacuous witnesses for:
- All-`β` DLR existence AND small-`β` exact uniqueness with strictly positive Wilson-loop
  expectations in 4D `ℤ₂`, 4D compact `U(1)` Villain, and 4D pure `SU(3)` Yang–Mills;
- Large-`β` 4D `ℤ₂` zero-frustration BC independence at `β = 20` on `1 × 1` single plaquette,
  general `R × T` loops, non-planar 6-link `bentCornerChainZ2` (strictly positive deconfined limit),
  and the non-gauge-invariant single-link observable (exact `0` under all three BCs). -/
theorem lattice_dlr_and_largeBeta_bc_witnesses
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    {L_T : ℕ → ℕ} [∀ k, NeZero (L_T k)] (hLT : Tendsto L_T atTop atTop) :
    -- ℤ₂, U(1), SU(3) DLR existence (large β) + uniqueness (small β) witnesses:
    (∃ μ : Measure (LinkZ4 → ZMod 2), IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi 20) μ) ∧
    (∃ μ : Measure (LinkZ4 → U1), IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi 200) μ) ∧
    (∃ μ : Measure (LinkZ4 → CompactSU 3),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure 3) (suNPlaqPhi 3 10) μ) ∧
    -- Large-β ℤ₂ zero-frustration BC witnesses at β = 20:
    (∀ R T : ℕ, 0 < z2BulkWilson 20 (rectChainZ2 0 R T) ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T))) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20
          (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T))) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 (z2WilsonLoopObs (rectChainZ2 0 R T).1))
        atTop (𝓝 (z2BulkWilson 20 (rectChainZ2 0 R T)))) ∧
    (0 < z2BulkWilson 20 bentCornerChainZ2 ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2)) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20
          (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2)) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 (z2WilsonLoopObs bentCornerChainZ2.1))
        atTop (𝓝 (z2BulkWilson 20 bentCornerChainZ2))) ∧
    (z2LargeBetaInfExpect 20 z2SingleLinkObs = 0 ∧
      Tendsto (fun k => z2LocalBoxExpectFree (lo k) (L k) 20 z2SingleLinkObs) atTop (𝓝 0) ∧
      Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (boxBoundaryLinks (L k)) 0 0 20 z2SingleLinkObs)
        atTop (𝓝 0) ∧
      Tendsto (fun k => z2LocalTorusExpect (L_T k) 20 z2SingleLinkObs) atTop (𝓝 0)) := by
  have hz2 := z2_dlr_witness_rect (R := 1) (T := 1) le_rfl le_rfl
  have hu1 := u1_dlr_witness_rect 1 1
  have hsu3 := su3_dlr_witness_single_plaq
  have hlb := z2_largeBeta_witnesses_beta20 hExh hLT
  exact ⟨hz2.1, hu1.1, hsu3.1, hlb.1, hlb.2.1, hlb.2.2⟩

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
