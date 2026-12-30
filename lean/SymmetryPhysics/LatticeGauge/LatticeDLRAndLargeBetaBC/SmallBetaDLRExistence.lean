/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.InfiniteVolumeGibbsMeasure
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.Z2SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.SUNSmallBetaBCIndep

/-!
# All-`β` Existence (Compactness) & Small-`β` Exact Uniqueness of Infinite-Volume DLR Gibbs Measures for 4D `ℤ₂`, `U(1)`, and `SU(N)`

Instantiates `InfiniteVolumeGibbsMeasure.lean` for all three 4D lattice gauge theories while
strictly separating **all-`β` existence** (which requires only compactness and strict positivity of
the Boltzmann weight) from **small-`β` uniqueness** (which uses the strong-coupling cluster
expansion):

## Part 1: All-`β` DLR Gibbs Measure Existence (No Small-`β` Hypothesis)
For **every** finite 4D box `[lo, lo + L]` and every bounded continuous local link observable
`F : LocalLinkObsG G`:
- **4D pure `ℤ₂` Wilson LGT (`z2_allBeta_exists_dlr_gibbs_measure`):** holds for **ALL `β : ℝ`**
  (in particular all `β ≥ 0`, including the large-`β` deconfined regime).
- **4D compact `U(1)` Villain LGT (`u1_allBeta_exists_dlr_gibbs_measure`):** holds for **ALL `β > 0`**.
- **4D pure `SU(N)` Yang–Mills (`sun_allBeta_exists_dlr_gibbs_measure`):** holds for **ALL `N : ℕ`**
  (including `SU(3)`) and **ALL `β : ℝ`** (in particular all `β ≥ 0`).

## Part 2: Small-`β` Exact Measure Uniqueness & `∃!`
In the explicit strong-coupling gap windows (`Z2GapWindow β`, `U1VillainGapWindow β`,
`SUND4Gap.InGapWindow β`), any two Borel probability measures on `LinkZ4 → G` satisfying
`IsDLRGibbsMeasure` are **literally equal** (`μ₁ = μ₂`), and integrate every local link observable
to its exact infinite-volume limit (`z2BulkWilson`, `u1BulkWilson`, `localLinkExpectInfSUN` /
`wilsonRectBulkLimitSUN`).
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUND4Bulk
open SymmetryPhysics.LatticeGauge.SUND4OSBulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. 4D Pure `ℤ₂` Wilson LGT: All-`β` Existence & Small-`β` Uniqueness -/

section Z2DLR

local instance instTopZMod2DLR : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2DLR : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2DLR : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

private lemma one_add_z2PlaqPhi_pos (β : ℝ) (x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    0 < 1 + z2PlaqPhi β x := by
  rcases x with ⟨u₁, u₂, u₃, u₄⟩
  unfold z2PlaqPhi
  have hTanh : |Real.tanh β| < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos β), div_lt_one (Real.cosh_pos β)]
    have hSq := Real.cosh_sq_sub_sinh_sq β
    nlinarith [sq_abs (Real.sinh β), Real.cosh_pos β]
  rcases z2_cases (u₁ + u₂ + u₃ + u₄) with h | h <;>
    simp only [z2Spin, h, ↓reduceIte, one_ne_zero]
  · linarith [(abs_lt.mp hTanh).1]
  · linarith [(abs_lt.mp hTanh).2]

/-- **All-`β` Existence (by Compactness) for 4D Pure `ℤ₂` Wilson LGT:**
For **every** coupling `β : ℝ` (in particular every `β ≥ 0`, with NO small-`β` assumption),
there exists a Borel probability measure on `LinkZ4 → ZMod 2` satisfying the DLR equations
`IsDLRGibbsMeasure μZ2 (z2PlaqPhi β)` for **every** finite 4D box `[lo, lo + L]`. -/
theorem z2_allBeta_exists_dlr_gibbs_measure (β : ℝ) :
    ∃ μ : Measure (LinkZ4 → ZMod 2),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ :=
  exists_dlr_gibbs_measure_of_pos μZ2 (z2PlaqPhi β)
    (continuous_of_discreteTopology (f := z2PlaqPhi β)) (one_add_z2PlaqPhi_pos β)

/-- **Small-`β` Exact Measure Uniqueness for 4D Pure `ℤ₂` Wilson LGT:**
In `Z2GapWindow β`, any two Borel probability measures satisfying `IsDLRGibbsMeasure μZ2 (z2PlaqPhi β)`
are literally equal (`μ₁ = μ₂`). -/
theorem z2_smallBeta_unique_dlr_gibbs_measure {β : ℝ} (hW : Z2GapWindow β)
    {μ₁ μ₂ : Measure (LinkZ4 → ZMod 2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ₁) (h₂ : IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ₂) :
    μ₁ = μ₂ :=
  unique_dlr_gibbs_measure_of_small μZ2 (z2PlaqPhi β)
    (continuous_of_discreteTopology (f := z2PlaqPhi β))
    (tanh_nonneg hW.1.le) (abs_z2PlaqPhi_le hW.1.le) hW.2 h₁ h₂

/-- **Small-`β` Combined Existence & Exact Measure Uniqueness for 4D Pure `ℤ₂` Wilson LGT.** -/
theorem z2_smallBeta_existsUnique_dlr_gibbs_measure {β : ℝ} (hW : Z2GapWindow β) :
    ∃! μ : Measure (LinkZ4 → ZMod 2),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ :=
  existsUnique_dlr_gibbs_measure_of_small μZ2 (z2PlaqPhi β)
    (continuous_of_discreteTopology (f := z2PlaqPhi β))
    (tanh_nonneg hW.1.le) (abs_z2PlaqPhi_le hW.1.le) hW.2

theorem z2_smallBeta_dlr_integral_localObs {β : ℝ} (hW : Z2GapWindow β)
    {μ : Measure (LinkZ4 → ZMod 2)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ) (F : LocalLinkObsG (ZMod 2)) :
    ∫ ω, F.fn ω ∂μ = z2LocalInfExpect β F :=
  integral_dlr_gibbs_measure_eq_localInfExpect_of_small μZ2 (z2PlaqPhi β) 0
    (continuous_of_discreteTopology (f := z2PlaqPhi β))
    (tanh_nonneg hW.1.le) (abs_z2PlaqPhi_le hW.1.le) hW.2 hDLR F

theorem z2_smallBeta_dlr_integral_wilsonLoop {β : ℝ} (hW : Z2GapWindow β)
    {μ : Measure (LinkZ4 → ZMod 2)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ) (J : ClosedChainZ2) :
    ∫ ω, (z2WilsonLoopObs J.1).fn ω ∂μ = z2BulkWilson β J :=
  (z2_smallBeta_dlr_integral_localObs hW hDLR (z2WilsonLoopObs J.1)).trans
    (z2LocalInfExpect_wilsonLoop_eq hW J)

/-- Non-vacuous witness for 4D pure `ℤ₂`: all-`β` existence at `β = 20` AND small-`β` uniqueness
at `β = 1 / 2^50` with strictly positive `R × T` Wilson-loop expectation. -/
theorem z2_dlr_witness_rect {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (∃ μ : Measure (LinkZ4 → ZMod 2),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi 20) μ) ∧
    (let β : ℝ := 1 / (2 : ℝ) ^ 50
     let J := rectChainZ2 0 R T
     Z2GapWindow β ∧
     (∃! μ : Measure (LinkZ4 → ZMod 2),
       IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ) ∧
     (∀ μ : Measure (LinkZ4 → ZMod 2), IsProbabilityMeasure μ →
       IsDLRGibbsMeasure μZ2 (z2PlaqPhi β) μ →
       0 < ∫ ω, (z2WilsonLoopObs J.1).fn ω ∂μ)) := by
  have hw := z2_bc_indep_witness_rect hR hT
  refine ⟨z2_allBeta_exists_dlr_gibbs_measure 20, hw.1,
    z2_smallBeta_existsUnique_dlr_gibbs_measure hw.1, fun μ hProb hDLR => ?_⟩
  have _ : IsProbabilityMeasure μ := hProb
  rw [z2_smallBeta_dlr_integral_wilsonLoop hw.1 hDLR]
  exact hw.2.1

end Z2DLR

/-! ### 2. 4D Compact `U(1)` Villain LGT: All-`β` Existence & Small-`β` Uniqueness -/

section U1DLR

private lemma one_add_u1PlaqPhi_pos {β : ℝ} (hβ : 0 < β) (x : U1 × U1 × U1 × U1) :
    0 < 1 + u1PlaqPhi β x := by
  rcases x with ⟨u₁, u₂, u₃, u₄⟩
  unfold u1PlaqPhi villainPlaqPerturb
  rw [add_sub_cancel]
  exact div_pos (villainWeightU1_pos hβ _) (Real.sqrt_pos.mpr (by positivity))

/-- **All-`β` Existence (by Compactness) for 4D Compact `U(1)` Villain LGT:**
For **every** coupling `β > 0` (NO small-`β` assumption), there exists a Borel probability
measure on `LinkZ4 → U1` satisfying `IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β)` for **every**
finite 4D box `[lo, lo + L]`. -/
theorem u1_allBeta_exists_dlr_gibbs_measure {β : ℝ} (hβ : 0 < β) :
    ∃ μ : Measure (LinkZ4 → U1),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ :=
  exists_dlr_gibbs_measure_of_pos u1HaarMeasure (u1PlaqPhi β)
    (continuous_u1PlaqPhi hβ) (one_add_u1PlaqPhi_pos hβ)

/-- **Small-`β` Exact Measure Uniqueness for 4D Compact `U(1)` Villain LGT.** -/
theorem u1_smallBeta_unique_dlr_gibbs_measure {β : ℝ} (hW : U1VillainGapWindow β)
    {μ₁ μ₂ : Measure (LinkZ4 → U1)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ₁)
    (h₂ : IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ₂) :
    μ₁ = μ₂ :=
  unique_dlr_gibbs_measure_of_small u1HaarMeasure (u1PlaqPhi β)
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 h₁ h₂

/-- **Small-`β` Combined Existence & Exact Measure Uniqueness for 4D Compact `U(1)` Villain LGT.** -/
theorem u1_smallBeta_existsUnique_dlr_gibbs_measure {β : ℝ} (hW : U1VillainGapWindow β) :
    ∃! μ : Measure (LinkZ4 → U1),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ :=
  existsUnique_dlr_gibbs_measure_of_small u1HaarMeasure (u1PlaqPhi β)
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2

theorem u1_smallBeta_dlr_integral_localObs {β : ℝ} (hW : U1VillainGapWindow β)
    {μ : Measure (LinkZ4 → U1)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ) (F : LocalLinkObsG U1) :
    ∫ ω, F.fn ω ∂μ = u1LocalInfExpect β F :=
  integral_dlr_gibbs_measure_eq_localInfExpect_of_small u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hDLR F

theorem u1_smallBeta_dlr_integral_wilsonLoop {β : ℝ} (hW : U1VillainGapWindow β)
    {μ : Measure (LinkZ4 → U1)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ) (J : ClosedCurrentZ4) :
    ∫ ω, (u1WilsonLoopObsRe J.1).fn ω ∂μ = u1BulkWilson β J :=
  (u1_smallBeta_dlr_integral_localObs hW hDLR (u1WilsonLoopObsRe J.1)).trans
    (u1LocalInfExpect_wilsonLoop_eq hW J)

/-- Non-vacuous witness for 4D compact `U(1)` Villain: all-`β` existence at `β = 200` AND
small-`β` uniqueness at `β = 1 / 100` with strictly positive `R × T` Wilson-loop expectation. -/
theorem u1_dlr_witness_rect (R T : ℕ) :
    (∃ μ : Measure (LinkZ4 → U1),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi 200) μ) ∧
    (let β : ℝ := 1 / 100
     let J := rectCurrentZ4 0 1 R T
     U1VillainGapWindow β ∧
     (∃! μ : Measure (LinkZ4 → U1),
       IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ) ∧
     (∀ μ : Measure (LinkZ4 → U1), IsProbabilityMeasure μ →
       IsDLRGibbsMeasure u1HaarMeasure (u1PlaqPhi β) μ →
       0 < ∫ ω, (u1WilsonLoopObsRe J.1).fn ω ∂μ)) := by
  have hw := u1_bc_indep_witness_rect R T
  refine ⟨u1_allBeta_exists_dlr_gibbs_measure (by norm_num), hw.1,
    u1_smallBeta_existsUnique_dlr_gibbs_measure hw.1, fun μ hProb hDLR => ?_⟩
  have _ : IsProbabilityMeasure μ := hProb
  rw [u1_smallBeta_dlr_integral_wilsonLoop hw.1 hDLR]
  exact hw.2.1

end U1DLR

/-! ### 3. 4D Pure `SU(N)` Yang–Mills: All-`β` Existence & Small-`β` Uniqueness (All `N`) -/

section SUNDLR

private lemma one_add_suNPlaqPhi_pos (N : ℕ) (β : ℝ)
    (x : CompactSU N × CompactSU N × CompactSU N × CompactSU N) :
    0 < 1 + suNPlaqPhi N β x := by
  rcases x with ⟨u₁, u₂, u₃, u₄⟩
  unfold suNPlaqPhi SUND4Coupled.plaqPerturb
  rw [add_sub_cancel]
  exact div_pos (Real.exp_pos _) (linkPartition_pos N β)

/-- **All-`β` Existence (by Compactness) for 4D Pure `SU(N)` Yang–Mills:**
For **every** rank `N : ℕ` (including `SU(3)`) and **every** coupling `β : ℝ` (in particular
every `β ≥ 0`, with NO small-`β` assumption), there exists a Borel probability measure on
`LinkZ4 → CompactSU N` satisfying `IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β)` for
**every** finite 4D box `[lo, lo + L]`. -/
theorem sun_allBeta_exists_dlr_gibbs_measure (N : ℕ) (β : ℝ) :
    ∃ μ : Measure (LinkZ4 → CompactSU N),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ :=
  exists_dlr_gibbs_measure_of_pos (suNHaarMeasure N) (suNPlaqPhi N β)
    (continuous_suNPlaqPhi N β) (one_add_suNPlaqPhi_pos N β)

/-- **Small-`β` Exact Measure Uniqueness for 4D Pure `SU(N)` Yang–Mills (all `N : ℕ`).** -/
theorem sun_smallBeta_unique_dlr_gibbs_measure (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {μ₁ μ₂ : Measure (LinkZ4 → CompactSU N)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ₁)
    (h₂ : IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ₂) :
    μ₁ = μ₂ :=
  unique_dlr_gibbs_measure_of_small (suNHaarMeasure N) (suNPlaqPhi N β)
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le)
    (abs_suNPlaqPhi_le N hW.1.le) hW.2 h₁ h₂

/-- **Small-`β` Combined Existence & Exact Measure Uniqueness for 4D Pure `SU(N)` Yang–Mills.** -/
theorem sun_smallBeta_existsUnique_dlr_gibbs_measure (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    ∃! μ : Measure (LinkZ4 → CompactSU N),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ :=
  existsUnique_dlr_gibbs_measure_of_small (suNHaarMeasure N) (suNPlaqPhi N β)
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le)
    (abs_suNPlaqPhi_le N hW.1.le) hW.2

theorem sun_smallBeta_dlr_integral_localObsR (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {μ : Measure (LinkZ4 → CompactSU N)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ)
    (F : LocalLinkObsG (CompactSU N)) :
    ∫ ω, F.fn ω ∂μ = sunLocalInfExpectR N β F :=
  integral_dlr_gibbs_measure_eq_localInfExpect_of_small (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le)
    (abs_suNPlaqPhi_le N hW.1.le) hW.2 hDLR F

theorem sun_smallBeta_dlr_integral_localObs (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {μ : Measure (LinkZ4 → CompactSU N)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ) (F : LocalLinkObs N) :
    ∫ ω, F.1 ω ∂μ = localLinkExpectInfSUN N β F := by
  have hContF : Continuous F.1 := by
    have hEq : F.1 = fun ω => F.1 (extendByOneSUN (fun e : { e : LinkZ4 // e ∈ F.supp } => ω e.1)) :=
      funext fun ω => F.supportedOn_supp ω _ fun e he => by simp only [extendByOneSUN]; rw [dif_pos he]
    rw [hEq]; exact F.cont_supp.comp (continuous_pi fun e => continuous_apply e.1)
  have hIntF : Integrable F.1 μ :=
    hContF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hInfRe, hInfIm⟩ := sunLocalInfExpectR_eq_re_im N hW F
  have hRe : (∫ ω, F.1 ω ∂μ).re = (localLinkExpectInfSUN N β F).re :=
    (Complex.reCLM.integral_comp_comm hIntF).symm.trans
      ((sun_smallBeta_dlr_integral_localObsR N hW hDLR (suNLocalObsRe F)).trans hInfRe)
  have hIm : (∫ ω, F.1 ω ∂μ).im = (localLinkExpectInfSUN N β F).im :=
    (Complex.imCLM.integral_comp_comm hIntF).symm.trans
      ((sun_smallBeta_dlr_integral_localObsR N hW hDLR (suNLocalObsIm F)).trans hInfIm)
  exact Complex.ext hRe hIm

theorem sun_smallBeta_dlr_integral_wilsonRect (N : ℕ) (v₀ : SiteZ4) (R T : ℕ)
    {β : ℝ} (hB : InBulkWindow β) {μ : Measure (LinkZ4 → CompactSU N)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure (suNHaarMeasure N) (suNPlaqPhi N β) μ) :
    ∫ ω, (wilsonRectLocalObs N v₀ R T).1 ω ∂μ = wilsonRectBulkLimitSUN N v₀ R T β :=
  (sun_smallBeta_dlr_integral_localObs N (inGapWindow_of_inBulkWindow hB) hDLR
    (wilsonRectLocalObs N v₀ R T)).trans (localLinkExpectInfSUN_wilsonRect_eq N v₀ R T hB)

/-- Non-vacuous pure `SU(3)` Yang–Mills witness: all-`β` existence at `β = 10` AND small-`β`
uniqueness with strictly positive single-plaquette Wilson-loop expectation. -/
theorem su3_dlr_witness_single_plaq :
    (∃ μ : Measure (LinkZ4 → CompactSU 3),
      IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure 3) (suNPlaqPhi 3 10) μ) ∧
    (∃ β₀ : ℝ, SUND4Gap.InGapWindow β₀ ∧
      (∃! μ : Measure (LinkZ4 → CompactSU 3),
        IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure (suNHaarMeasure 3) (suNPlaqPhi 3 β₀) μ) ∧
      (∀ μ : Measure (LinkZ4 → CompactSU 3), IsProbabilityMeasure μ →
        IsDLRGibbsMeasure (suNHaarMeasure 3) (suNPlaqPhi 3 β₀) μ →
        0 < (∫ ω, (wilsonRectLocalObs 3 0 1 1).1 ω ∂μ).re)) := by
  obtain ⟨β₀, hP₀, hB₀, _⟩ := bulkPosWindow_nonempty (N := 3) (by decide)
  have hW₀ := inGapWindow_of_inBulkWindow hB₀
  have hPos := (wilsonRectBulkLimitSUN_singlePlaq_pos (N := 3) (by decide) 0 hP₀).2.1
  refine ⟨sun_allBeta_exists_dlr_gibbs_measure 3 10, β₀, hW₀,
    sun_smallBeta_existsUnique_dlr_gibbs_measure 3 hW₀, fun μ hProb hDLR => ?_⟩
  have _ : IsProbabilityMeasure μ := hProb
  rw [sun_smallBeta_dlr_integral_wilsonRect 3 0 1 1 hB₀ hDLR]
  exact hPos

end SUNDLR

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
