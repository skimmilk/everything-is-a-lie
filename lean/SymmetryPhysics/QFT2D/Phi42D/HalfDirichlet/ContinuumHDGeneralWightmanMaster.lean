/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanWitnesses
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointWitnesses

/-!
# Continuum Half-Dirichlet `φ⁴₂` on `ℝ²`: Arbitrary-`TestFnR2` Wightman Master Summary

Bundles the arbitrary-test-function 2-point Wightman theory and the `n`-point reconstruction
theorems for the unconditional `ISO(2)`-invariant Half-Dirichlet continuum `φ⁴₂` limit
`phi4R2HDSchwinger` (`m > 0, lam ≥ 0`), keeping unconditional results and conditional `n ≥ 3`
results strictly separated:

1. **Unconditional Master Theorem (`unconditional_phi4_2d_HD_general_wightman_master`):**
   holds with ZERO extra hypotheses for EVERY `m > 0` and `lam ≥ 0`:
   - **Arbitrary-`TestFnR2` 2-point interacting Wightman distribution `dirHDWightman2 hm hlam`**
     (NO radial, positivity, or support-location restriction): polynomially tempered forward-cone
     spectral measure `dirHDWightmanMeasure2 hm hlam`, Wightman positivity, Hermiticity, spectral
     support `H ≥ |P|`, exact 1+1D Poincaré (`SO⁺(1, 1) ⋉ ℝ^{1,1}`) covariance for ALL
     `f, g : TestFnR2`, exact 1+1D spacelike locality `W₂(f, g) = W₂(g, f)` for ALL
     spacelike-separated `f, g : TestFnR2`, exact Euclidean Schwinger match, and unconditional
     `k = 1` (`n = 2`) discharge of `DirHDNPointOSLaplaceRep hm hlam 1`.
   - **Unconditional `n`-point OS linear growth (`E0'`)** uniformly over all `ISO(2)` motions
     (`phi4R2HDSchwinger_euclidAct_os_linear_growth`) and **unconditional `n`-point multi-cut
     `H ≥ |P|` analytic continuation** (`dirHDMultiCutTube_unconditional_npoint`) for ALL `n : ℕ`.
2. **Conditional `n = k + 1` Tempered Reconstruction (`conditional_phi4_2d_HD_npoint_wightman_of_osLaplaceRep`):**
   explicitly takes a finite-order tempered forward-cone representation
   `R : DirHDNPointOSLaplaceRep hm hlam k` (arbitrary derivative order `R.data.derivOrder : ℕ`,
   capturing all tempered distributions supported in `Γ_+^k` per Osterwalder–Schrader 1975
   Theorem 4.1 and the Schwartz/Vladimirov orthant structure theorem; unconditionally discharged
   at `k = 1` here by `dirHDTwoPointOSLaplaceRep` and unconditionally discharged for every `k : ℕ`
   — together with all-`n` positivity, Hermiticity, and adjacent spacelike locality — in
   `NPointOS/UnconditionalNPointOSDischarge.lean` and `NPointOS/NPointOSMaster.lean`) and proves:
   - joint holomorphy of `dirHDTemperedTube R.data` on `ForwardTube2D k`,
   - translation invariance and spectral support `H ≥ |P|` in every difference variable,
   - exact `ε → 0⁺` boundary-value convergence and exact 1+1D Poincaré covariance on arbitrary
     `TestFnR2` tuples (from `R.so2_invariant`),
   - exact `CPT` / total-reversal symmetry on configurations in `ExtendedTube2D k` under the
     **two explicit hypotheses**: (a) `R.so2_invariant` (`SO(2)` invariance on `ForwardTube2D k`)
     AND (b) Jost-point total-reversal invariance `bhwExtend2D (dirHDTemperedTube R.data)
     (totalReversal2D k (jostToMink2D ξ)) = bhwExtend2D (dirHDTemperedTube R.data) (jostToMink2D ξ)`
     for all `ξ` with `IsJostPoint2D k ξ`.
3. **Non-Vacuous Witnesses (`general_wightman_nonvacuous_witnesses`):**
   packages the non-radial spacelike locality check, timelike separation check, non-radial Poincaré
   boost check, free-field (`m = 1, lam = 0`) non-radial strict positivity check, the
   `∀ k, d : ℕ` massive-shell tempered witness `massiveShellTemperedData` (including exact
   `SO⁺(1, 1)` boost invariance), and the non-measure separation theorem
   `diracDerivOrderOne_not_represented_by_orderZero`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-- **Unconditional General-Test-Function Wightman & Multi-Point OS Master Theorem**
for continuum Half-Dirichlet `φ⁴₂` on `ℝ²` (`∀ m > 0, lam ≥ 0`, ZERO extra hypotheses). -/
theorem unconditional_phi4_2d_HD_general_wightman_master {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    -- (1) Unconditional polynomially tempered forward-cone 2-point Wightman spectral measure
    (∀ᵐ z ∂(dirHDWightmanMeasure2 hm hlam), |z.im| ≤ z.re) ∧
    Integrable (fun z : ℂ => (1 + z.re)⁻¹ ^ 6) (dirHDWightmanMeasure2 hm hlam) ∧
    (∀ β : ℝ, (dirHDWightmanMeasure2 hm hlam).map (minkMomBoost β) = dirHDWightmanMeasure2 hm hlam) ∧
    -- (2) Arbitrary-`TestFnR2` 2-point Wightman positivity, Hermiticity, Poincaré covariance, and spacelike locality
    (∀ f : TestFnR2, (dirHDWightman2 hm hlam f f).im = 0 ∧ 0 ≤ (dirHDWightman2 hm hlam f f).re) ∧
    (∀ f g : TestFnR2, starRingEnd ℂ (dirHDWightman2 hm hlam f g) = dirHDWightman2 hm hlam g f) ∧
    (∀ (β : ℝ) (a : ℝ × ℝ) (f g : TestFnR2),
      dirHDWightman2 hm hlam (f.poincareAct β a) (g.poincareAct β a) = dirHDWightman2 hm hlam f g) ∧
    (∀ f g : TestFnR2,
      (∀ x ∈ tsupport f.toFun, ∀ y ∈ tsupport g.toFun, (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) →
      dirHDWightman2 hm hlam f g = dirHDWightman2 hm hlam g f) ∧
    -- (3) Unconditional `k = 1` (`n = 2`) discharge of `DirHDNPointOSLaplaceRep`
    (∀ f g : TestFnR2,
      dirHDTemperedWightman (dirHDTwoPointOSLaplaceRep hm hlam).data ![f, g] =
        dirHDWightman2 hm hlam f g) ∧
    -- (4) Unconditional `ISO(2)`-invariant `n`-point OS linear growth (`E0'`) for ALL `R ≥ 1, n : ℕ`
    (∀ R : ℕ, 1 ≤ R → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (g : Fin n → TestFnR2) (θ : Fin n → ℝ) (a : Fin n → ℝ × ℝ),
        (∀ i, (g i).SupportedIn R) →
        |phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤
          (n.factorial : ℝ) * A ^ n * ∏ i : Fin n, (g i).supNorm) ∧
    -- (5) Unconditional `n`-point multi-cut `H ≥ |P|` holomorphy & continuity for ALL `P_L, P_R : PosPolyR2`
    (∀ P_L P_R : PosPolyR2,
      DifferentiableOn ℂ (dirHDMultiCutTube hm hlam P_L P_R) euclidTube2D ∧
      ContinuousOn (dirHDMultiCutTube hm hlam P_L P_R) closedEuclidTube2D) :=
  ⟨dirHDWightmanMeasure2_ae_cone hm hlam,
   dirHDWightmanMeasure2_integrable_inv_pow6 hm hlam,
   dirHDWightmanMeasure2_map_minkMomBoost hm hlam,
   dirHDWightman2_self_nonneg hm hlam,
   dirHDWightman2_hermitian hm hlam,
   dirHDWightman2_poincare_invariant hm hlam,
   dirHDWightman2_spacelike_locality hm hlam,
   dirHDTwoPointOSLaplaceRep_wightman_eq hm hlam,
   fun _ hR => phi4R2HDSchwinger_euclidAct_os_linear_growth hm hlam hR,
   fun P_L P_R => ⟨dirHDMultiCutTube_differentiableOn hm hlam P_L P_R,
     dirHDMultiCutTube_continuousOn hm hlam P_L P_R⟩⟩

/-- **Conditional `(k + 1)`-Point Tempered Wightman Reconstruction Theorem** from an explicit
finite-order OS Laplace–Fourier tempered-distribution representation
`R : DirHDNPointOSLaplaceRep hm hlam k` (unconditionally discharged at `k = 1` here by
`dirHDTwoPointOSLaplaceRep`, and unconditionally discharged for every `k : ℕ` in
`NPointOS/UnconditionalNPointOSDischarge.lean` and `NPointOS/NPointOSMaster.lean`). Note that the final total-reversal (`CPT`) clause additionally requires Jost-point
total-reversal invariance on `IsJostPoint2D k` (alongside `R.so2_invariant`). -/
theorem conditional_phi4_2d_HD_npoint_wightman_of_osLaplaceRep
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ}
    (R : DirHDNPointOSLaplaceRep hm hlam k) :
    DifferentiableOn ℂ (dirHDTemperedTube R.data) (ForwardTube2D k) ∧
    (∀ (a : ℝ × ℝ) (f : Fin (k + 1) → TestFnR2),
      dirHDTemperedWightman R.data (fun i => (f i).translate a) = dirHDTemperedWightman R.data f) ∧
    (∀ (f : Fin (k + 1) → TestFnR2),
      (∀ p : Fin k → ℂ, (∀ j : Fin k, |(p j).im| ≤ (p j).re) →
        nPointWeightedMinkFourier R.data.derivOrder f p = 0) →
      dirHDTemperedWightman R.data f = 0) ∧
    (∀ (β : ℝ) (a : ℝ × ℝ) (f : Fin (k + 1) → TestFnR2),
      dirHDTemperedWightman R.data (fun i => (f i).poincareAct β a) = dirHDTemperedWightman R.data f) ∧
    ((∀ ξ : Fin k → ℝ × ℝ, IsJostPoint2D k ξ →
        bhwExtend2D (dirHDTemperedTube R.data) (totalReversal2D k (jostToMink2D ξ)) =
          bhwExtend2D (dirHDTemperedTube R.data) (jostToMink2D ξ)) →
      ∀ (f : Fin (k + 1) → TestFnR2),
        (∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (f i).toFun) →
          (fun j : Fin k => (I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))) ∈ ExtendedTube2D k) →
        dirHDTemperedWightman R.data (fun i => f (Fin.rev i)) = dirHDTemperedWightman R.data f) :=
  ⟨dirHDTemperedTube_differentiableOn R.data,
   dirHDTemperedWightman_translate R.data,
   dirHDTemperedWightman_spectral_support R.data,
   dirHDTemperedWightman_poincare_invariant R.data R.so2_invariant,
   fun hrev f hsep => dirHDTemperedWightman_total_reversal R.data R.so2_invariant hrev f hsep⟩

/-- **Non-Vacuous Witnesses** for the arbitrary-`TestFnR2` 2-point interacting Wightman theory
and the `∀ k, d : ℕ` finite-order tempered multi-point framework (including a strict non-measure
separation witness at `derivOrder = 1`). -/
theorem general_wightman_nonvacuous_witnesses {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (k d : ℕ) :
    (¬ ∀ θ : ℝ, nonRadialBumpLeft.rotate θ = nonRadialBumpLeft) ∧
    (¬ ∀ θ : ℝ, nonRadialBumpRight.rotate θ = nonRadialBumpRight) ∧
    (dirHDWightman2 hm hlam nonRadialBumpLeft nonRadialBumpRight =
      dirHDWightman2 hm hlam nonRadialBumpRight nonRadialBumpLeft) ∧
    (∀ x ∈ tsupport nonRadialBumpPast.toFun, ∀ y ∈ tsupport nonRadialBumpFuture.toFun,
      (x.2 - y.2) ^ 2 < (x.1 - y.1) ^ 2) ∧
    (nonRadialBumpRight.poincareAct 1 (2, 3) ≠ nonRadialBumpRight) ∧
    (dirHDWightman2 hm hlam (nonRadialBumpLeft.poincareAct 1 (2, 3))
        (nonRadialBumpRight.poincareAct 1 (2, 3)) =
      dirHDWightman2 hm hlam nonRadialBumpLeft nonRadialBumpRight) ∧
    (∃ f : TestFnR2, (¬ ∀ θ : ℝ, f.rotate θ = f) ∧
      0 < (dirHDWightman2 one_pos le_rfl f f).re) ∧
    DifferentiableOn ℂ (dirHDTemperedTube (massiveShellTemperedData 1 one_pos k d)) (ForwardTube2D k) ∧
    (∀ (β : ℝ) (ζ : Fin k → ℂ × ℂ),
      dirHDTemperedTube (massiveShellTemperedData 1 one_pos k d) (lorentzBoost2DVec k β ζ) =
        dirHDTemperedTube (massiveShellTemperedData 1 one_pos k d) ζ) ∧
    (¬ ∃ D₀ : DirHDTemperedNPointData 1, D₀.derivOrder = 0 ∧
      ∀ f : Fin 2 → TestFnR2, dirHDTemperedWightman D₀ f = dirHDTemperedWightman diracDerivOrderOne f) :=
  ⟨nonRadialBumpLeft_not_radial,
   nonRadialBumpRight_not_radial,
   nonRadialBumps_spacelike_locality hm hlam,
   nonRadialBumps_timelike_separated,
   nonRadialBumpRight_poincare_ne,
   nonRadialBumps_poincare_covariance hm hlam,
   dirHDWightman2_free_field_nonradial_strict_pos,
   dirHDTemperedTube_differentiableOn (massiveShellTemperedData 1 one_pos k d),
   massiveShellTemperedData_lorentzBoost_invariant 1 one_pos k d,
   diracDerivOrderOne_not_represented_by_orderZero⟩

end

end SymmetryPhysics.QFT2D.Phi42D
