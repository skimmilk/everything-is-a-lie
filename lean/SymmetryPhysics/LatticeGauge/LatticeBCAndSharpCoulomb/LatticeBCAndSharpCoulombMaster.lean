/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.Z2SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.SUNSmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SharpCoulombMaster

/-!
# Master Theorem: 4D Lattice Small-`β` BC Independence / DLR Uniqueness (`ℤ₂`, `U(1)`, `SU(N)`) & Asymptotically Sharp Large-`β` `U(1)` Villain Coulomb Bound

Bundles both deliverables of `LatticeBCAndSharpCoulomb/` into a single verified master theorem and
non-vacuous witness suite:

## Part A: Small-`β` Boundary-Condition Independence, Periodic Torus Convergence & DLR Uniqueness
For all three 4D lattice gauge theories — pure `ℤ₂` Wilson (`Z2GapWindow β`), compact `U(1)`
Villain (`U1VillainGapWindow β`), and all-`N` pure `SU(N)` Yang–Mills (`SUND4Gap.InGapWindow β`,
including `SU(3)`):
- **Uniform exponential fixed-BC decay:** for EVERY boundary link subset
  `E_bdry ⊆ boxBoundaryLinks L`, EVERY prescribed boundary gauge configuration `U_bdry` (covering
  free, cold/`+1`, and arbitrary fixed BCs), and EVERY bounded continuous local link observable `F`
  (gauge-invariant Wilson loops as well as non-gauge-invariant local link observables) at distance
  `≥ d` from `∂Λ`, the fixed-BC expectation differs from the free-BC expectation by an explicit
  `O(exp (-d))` bound uniform in `U_bdry` and `E_bdry`.
- **Boundary-condition independence & periodic 4-torus convergence:** along ANY box exhaustion
  `IsBoxExhaustion lo L` and ANY sequence of boundary configurations `(U_bdry)_k`, as well as along
  ANY sequence of periodic 4-tori `T⁴(L_k)` with `L_k → ∞`, finite-volume expectations converge to
  the exact same infinite-volume limit (`z2BulkWilson`, `u1BulkWilson`, `localLinkExpectInfSUN` /
  `wilsonRectBulkLimitSUN`).
- **DLR uniqueness (at most one infinite-volume DLR Gibbs state):** every probability measure `ν`
  on `LinkZ4 → G` satisfying the finite-box Dobrushin–Lanford–Ruelle (DLR) equations along a box
  exhaustion agrees with the infinite-volume bulk expectation on EVERY bounded continuous local
  link observable `F` (with kernel integrability discharged directly from continuity on the compact
  configuration space).

## Part B: Asymptotically Sharp Large-`β` `U(1)` Villain Coulomb Bound
For 4D compact `U(1)` Villain LGT (`β ≥ 170`) and EVERY finitely supported closed integer
1-current `J : ClosedCurrentZ4`:
- `exp (-(1 / (2β) + sharpMonopoleCoeff β) * coulombEnergy4D J) ≤ u1BulkWilson β J ≤ exp (-(1 / (2β)) * coulombEnergy4D J)`,
  where `sharpMonopoleCoeff β = (4 / 3) * exp (60 - π² β / 24)` depends on NEITHER `J` NOR any box
  size and satisfies `Tendsto (fun β => β * sharpMonopoleCoeff β) atTop (𝓝 0)`.
- **Exact fixed-`J` asymptotic limit:**
  `Tendsto (fun β => -2 * β * Real.log (u1BulkWilson β J)) atTop (𝓝 (coulombEnergy4D J))`.

### Scope Disclaimer for Part B
The limit `lim_{β → ∞} (-2β log ⟨W_J⟩_∞) = E_Coul(J)` is taken for a **FIXED** finite closed
current `J` after the infinite-volume limit. It is NOT a statement about large loops at fixed
finite `β` (where the two-sided bounds allow any effective coupling between `1 / (2β)` and
`1 / (2β) + sharpMonopoleCoeff β`), and it does NOT claim a massless photon or an exact Coulomb
law at finite `β`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUND4Bulk
open SymmetryPhysics.LatticeGauge.SUND4OSBulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.U1D4Strong (U1)
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

private local instance : TopologicalSpace (ZMod 2) := ⊥
private local instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩
private local instance : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- **Master Theorem for Part A (Small-`β` BC Independence, Periodic Torus Limit & DLR Uniqueness
for 4D `ℤ₂`, `U(1)` Villain, and All-`N` Pure `SU(N)` Yang–Mills):**
Bundles uniform exponential fixed-BC decay, arbitrary-exhaustion BC independence, periodic
`T⁴(L_k)` convergence, and DLR uniqueness (at most one infinite-volume DLR Gibbs state on all
bounded continuous local link observables) simultaneously for all three 4D lattice gauge theories. -/
theorem lattice_smallBeta_bc_indep_and_dlr_master :
    -- 1. 4D pure ℤ₂ Wilson LGT in `Z2GapWindow β`
    (∀ {β : ℝ}, Z2GapWindow β →
      (∀ {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)},
        E_bdry ⊆ boxBoundaryLinks L →
        ∀ (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (F : LocalLinkObsG (ZMod 2)) {d : ℕ},
          BoxLinkMargin lo L F.supp d →
          |z2LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - z2LocalBoxExpectFree lo L β F| ≤
            F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
        ∀ (U_bdry : ∀ k, Z2Config4D (L k)) (ω_ext : ℕ → LinkZ4 → ZMod 2) (J : ClosedChainZ2),
          Tendsto (fun k => z2LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β
            (z2WilsonLoopObs J.1)) atTop (𝓝 (z2BulkWilson β J))) ∧
      (∀ {L : ℕ → ℕ} [∀ k, NeZero (L k)], Tendsto L atTop atTop → ∀ (J : ClosedChainZ2),
        Tendsto (fun k => z2LocalTorusExpect (L k) β (z2WilsonLoopObs J.1))
          atTop (𝓝 (z2BulkWilson β J))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (ν : Measure (LinkZ4 → ZMod 2)) [IsProbabilityMeasure ν] (F : LocalLinkObsG (ZMod 2)),
          (∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, z2GibbsKernel (lo k) (L k) β F ω ∂ν) →
          ∫ ω, F.fn ω ∂ν = z2LocalInfExpect β F)) ∧
    -- 2. 4D compact U(1) Villain LGT in `U1VillainGapWindow β`
    (∀ {β : ℝ}, U1VillainGapWindow β →
      (∀ {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)},
        E_bdry ⊆ boxBoundaryLinks L →
        ∀ (U_bdry : LinkCfg U1 L) (ω_ext : LinkZ4 → U1) (F : LocalLinkObsG U1) {d : ℕ},
          BoxLinkMargin lo L F.supp d →
          |u1LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - u1LocalBoxExpectFree lo L β F| ≤
            F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
        ∀ (U_bdry : ∀ k, LinkCfg U1 (L k)) (ω_ext : ℕ → LinkZ4 → U1) (J : ClosedCurrentZ4),
          Tendsto (fun k => u1LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β
            (u1WilsonLoopObsRe J.1)) atTop (𝓝 (u1BulkWilson β J))) ∧
      (∀ {L : ℕ → ℕ} [∀ k, NeZero (L k)], Tendsto L atTop atTop → ∀ (J : ClosedCurrentZ4),
        Tendsto (fun k => u1LocalTorusExpect (L k) β (u1WilsonLoopObsRe J.1))
          atTop (𝓝 (u1BulkWilson β J))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (ν : Measure (LinkZ4 → U1)) [IsProbabilityMeasure ν] (F : LocalLinkObsG U1),
          (∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, u1GibbsKernel (lo k) (L k) β F ω ∂ν) →
          ∫ ω, F.fn ω ∂ν = u1LocalInfExpect β F)) ∧
    -- 3. 4D pure SU(N) Yang–Mills (all N : ℕ, including N ≥ 2 and SU(3)) in `SUND4Gap.InGapWindow β`
    (∀ (N : ℕ) {β : ℝ}, SUND4Gap.InGapWindow β →
      (∀ {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)},
        E_bdry ⊆ boxBoundaryLinks L →
        ∀ (U_bdry : Config4D N L) (ω_ext : LinkZ4 → CompactSU N) (F : LocalLinkObs N) {d : ℕ},
          BoxLinkMargin lo L F.supp d →
          ‖sunLocalBoxExpectBC N lo L E_bdry U_bdry ω_ext β F - localLinkExpectBulkSUN N ⟨lo, L⟩ F β‖ ≤
            2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
        ∀ (U_bdry : ∀ k, Config4D N (L k)) (ω_ext : ℕ → LinkZ4 → CompactSU N) (F : LocalLinkObs N),
          Tendsto (fun k => sunLocalBoxExpectBC N (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β F)
            atTop (𝓝 (localLinkExpectInfSUN N β F))) ∧
      (∀ {L : ℕ → ℕ} [∀ k, NeZero (L k)], Tendsto L atTop atTop → ∀ (F : LocalLinkObs N),
        Tendsto (fun k => sunLocalTorusExpect N (L k) β F) atTop (𝓝 (localLinkExpectInfSUN N β F))) ∧
      (∀ {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
        ∀ (ν : Measure (LinkZ4 → CompactSU N)) [IsProbabilityMeasure ν] (F : LocalLinkObs N),
          (∀ k, ∫ ω, F.1 ω ∂ν = ∫ ω, sunGibbsKernel N (lo k) (L k) β F ω ∂ν) →
          ∫ ω, F.1 ω ∂ν = localLinkExpectInfSUN N β F)) :=
  ⟨fun hW => ⟨fun hE => z2_smallBeta_fixedBC_exp_decay hW hE,
      fun hExh => z2_smallBeta_wilson_bc_independence hW hExh,
      fun hL => z2_smallBeta_wilson_torus_convergence hW hL,
      fun hExh ν _ F hDLR => z2_smallBeta_unique_dlr_gibbs_state hW hExh ν F hDLR⟩,
   fun hW => ⟨fun hE => u1_smallBeta_fixedBC_exp_decay hW hE,
      fun hExh => u1_smallBeta_wilson_bc_independence hW hExh,
      fun hL => u1_smallBeta_wilson_torus_convergence hW hL,
      fun hExh ν _ F hDLR => u1_smallBeta_unique_dlr_gibbs_state hW hExh ν F hDLR⟩,
   fun N {_β} hW => ⟨fun hE => sun_smallBeta_localObs_fixedBC_exp_decay N hW hE,
      fun hExh => sun_smallBeta_localObs_bc_independence N hW hExh,
      fun hL => sun_smallBeta_localObs_torus_convergence N hW hL,
      fun hExh ν _ F hDLR => sun_smallBeta_localObs_unique_dlr_gibbs_state N hW hExh ν F hDLR⟩⟩

/-- **Master Theorem for Part B (Asymptotically Sharp Large-`β` `U(1)` Villain Coulomb Bound):**
Eliminates both the `+1` monopole constant (`β * sharpMonopoleCoeff β → 0`, independent of `J`
and box size) and the `16×` reflection-folding factor, giving exact two-sided bounds for all
`β ≥ 170` and the exact fixed-`J` asymptotic limit
`lim_{β → ∞} (-2 * β * log (u1BulkWilson β J)) = coulombEnergy4D J` for EVERY `J : ClosedCurrentZ4`.
(Limit taken for a FIXED finite `J` after the infinite-volume limit; not a large-loop limit at
fixed finite `β`.) -/
theorem u1_sharp_largeBeta_coulomb_master :
    Tendsto (fun β : ℝ => β * sharpMonopoleCoeff β) atTop (𝓝 0) ∧
    (∀ (J : ClosedCurrentZ4),
      Tendsto (fun n : ℕ => boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1)
        atTop (𝓝 (coulombEnergy4D J))) ∧
    (∀ {β : ℝ}, 170 ≤ β → ∀ (J : ClosedCurrentZ4),
      Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D J) ≤ u1BulkWilson β J ∧
      u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J)) ∧
    (∀ (J : ClosedCurrentZ4),
      Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β J))
        atTop (𝓝 (coulombEnergy4D J))) :=
  ⟨tendsto_mul_sharpMonopoleCoeff_zero,
   tendsto_boxSpinWaveEnergy_centeredBox,
   fun hβ J => u1BulkWilson_sharp_two_sided_coulomb_bound hβ J,
   u1BulkWilson_asymptotic_coulomb_law⟩

/-- **Unified Non-Vacuous Witness Bundle** across all three 4D gauge groups (`ℤ₂`, `U(1)`, `SU(3)`)
and all benchmark loop geometries (single plaquette, `R × T` rectangular loop, and non-planar
bent cube-corner loop). -/
theorem lattice_bc_and_sharp_coulomb_witness_bundle (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (∃ β : ℝ, Z2GapWindow β ∧ 0 < z2BulkWilson β (rectChainZ2 0 R T)) ∧
    (∃ β : ℝ, U1VillainGapWindow β ∧ 0 < u1BulkWilson β (rectCurrentZ4 0 1 R T)) ∧
    (∃ β₀ : ℝ, InBulkPosWindow 3 β₀ ∧ SUND4Gap.InGapWindow β₀ ∧
      0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re) ∧
    (Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (rectCurrentZ4 0 1 1 1)))
      atTop (𝓝 (coulombEnergy4D (rectCurrentZ4 0 1 1 1))) ∧
     Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (rectCurrentZ4 0 1 R T)))
      atTop (𝓝 (coulombEnergy4D (rectCurrentZ4 0 1 R T))) ∧
     Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (bentCornerCurrentZ4 1)))
      atTop (𝓝 (coulombEnergy4D (bentCornerCurrentZ4 1)))) := by
  have hz2 := z2_bc_indep_witness_rect hR hT
  have hu1 := u1_bc_indep_witness_rect R T
  obtain ⟨β₃, hP₃, hW₃, hPos₃, _, _⟩ := su3_bc_indep_witness_single_plaq
  exact ⟨⟨1 / (2 : ℝ) ^ 50, hz2.1, hz2.2.1⟩,
    ⟨1 / 100, hu1.1, hu1.2.1⟩,
    ⟨β₃, hP₃, hW₃, hPos₃⟩,
    (u1_sharp_coulomb_witness_single_plaq).2.1,
    (u1_sharp_coulomb_witness_rect hR hT).2.1,
    (u1_sharp_coulomb_witness_bent_corner).2⟩

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
