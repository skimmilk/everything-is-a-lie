/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.WilsonToContinuumLimit
import SymmetryPhysics.YangMills2D.Geometry.HolonomyMeasure
import SymmetryPhysics.YangMills2D.Continuum.MakeenkoMigdal
import SymmetryPhysics.YangMills2D.Continuum.SU2HeatKernelPositivity
import SymmetryPhysics.YangMills2D.Continuum.CylinderOSReconstruction
import SymmetryPhysics.YangMills2D.Continuum.SUNHeatEquation
import SymmetryPhysics.YangMills2D.Continuum.SUNWilsonContinuumLimit
import SymmetryPhysics.YangMills2D.Continuum.SUNGenusContinuumLimit
import SymmetryPhysics.YangMills2D.Continuum.GeneralMakeenkoMigdal
import SymmetryPhysics.YangMills2D.Continuum.GeneralGenusWilsonLoops
import SymmetryPhysics.YangMills2D.Geometry.NonOrientable
import SymmetryPhysics.YangMills2D.LargeN.GrossTaylorString
import SymmetryPhysics.YangMills2D.LargeN.BianeMasterField
import SymmetryPhysics.YangMills2D.LargeN.BianeAllKConvergence
import SymmetryPhysics.YangMills2D.Geometry.WhiteNoiseField
import SymmetryPhysics.YangMills2D.Geometry.SU2SharpHolder
import SymmetryPhysics.YangMills2D.Geometry.ProjectiveHolonomyField
import SymmetryPhysics.YangMills2D.Geometry.WittenLocalization
import SymmetryPhysics.YangMills2D.Continuum.AbelianContinuumAndChernClass
import SymmetryPhysics.YangMills2D.LargeN.LevyMaidaLargeN
import SymmetryPhysics.YangMills2D.LargeN.GrossWittenWadiaLargeN

/-!
# 2D Continuum Yang–Mills Master Theorem

Unifies the machine-checked two-dimensional continuum Yang–Mills library across its main results:
1. Wilson-lattice-to-continuum and character-expansion limits: for `U(1)` and `SU(2)`, uniform
   heat-kernel limit, Haar-derived all-genus `Σ_g` Wilson partition functions (`hasSum_wilsonPartition`),
   `S²`/`ℝ²` Wilson loops, and string tensions (`q²/2`, `C₂(j/2)`); for all `SU(N)` (`N ≥ 2`,
   including `SU(3)`), generalized `U(N)` Bessel-determinant character coefficients, exact `SU(N)`
   Schwinger–Dyson identities, all-representation continuum string tensions `C₂(λ)`, dynamical
   Casimir scaling, all-representation refined rectangular Wilson-loop limits, all-`N` Witten zeta
   convergence (`g ≥ 2`), and continuum limits of the `SU(N)` Wilson-action character series
   `suNWilsonPartitionNorm` for `g ≥ 2` here and all genera `g ≥ 0` (including `S²` and `T²`) in
   `SUNLowGenusLimit.lean`, together with the exact handle Haar-integral derivation of
   `suNWilsonPartitionNorm` from `P`-fold Wilson weights (`P ≥ N²`, `β > 0`, all `g ≥ 0`) in
   `SUNWilsonHaarLimit.lean`.
2. General compact Lie group heat-kernel Migdal–Witten formula and Atiyah–Segal 2D TQFT gluing,
   instantiated from Mathlib Haar measure on `U(1)`, `SU(2)`, and all-`N` (`N ≥ 2`) `CompactSU N`,
   together with all-`N` Casimir lower bounds (`C₂(λ) ≥ λ₁²/4`), `ℤ_N` center / `PSU(N)` `w₂`
   sectors, separating and non-separating handle Wilson loops on `Σ_g` (with `ℤ_N` center-symmetry
   vanishing for nonzero `N`-ality), and `T²` Polyakov correlators.
3. Exact heat equations on compact Lie groups: radial maximal-torus Laplace–Beltrami PDE on
   `SU(2)` and all-`N` `SU(N)` (`N ≥ 2`), full bi-invariant Lie-group Casimir-Laplacian heat PDE
   `∂_t K_t = Δ K_t` everywhere on `CompactSU N` (`N ≥ 2`) and `CompactU N` (`N ≥ 1`), non-Abelian
   instanton Poisson summation, unconditional `SU(2)` positivity `K_t(U) > 0`, and Dirac-delta limits.
4. Cylinder Osterwalder–Schrader reconstruction directly from the two-time Euclidean cylinder Haar
   measure (null-space quotient, completion, time-shift transfer semigroup, unitary isomorphism to
   the character-basis Hilbert space, sharp mass gaps, and explicit coupling-convention comparison:
   `U(1)` uses standard `H = (g² L / 2) n²` with gap `(1/2) g² L`, while `SU(2)`/`SU(N)` use
   `e^{-A C₂}` giving gap `(3/4) g² L`, equal to `(3/8) g² L` in standard `H = (g² L / 2) C₂`).
5. Projective finite-graph holonomy measure on planar graphs and closed surfaces `Σ_g` (gauge
   invariance, multi-step subdivision pushforward consistency, `Z = 1` open normalization,
   area-additivity invariance), Driver's `SU(2)` Brownian motion (Feller–Markov semigroup, uniform
   `L∞` ergodicity `e^{-3t/4}`, infinitesimal mean-square chordal displacement rate `3/2`, compact
   Kolmogorov extension path measure, all-order `O(t^m)` even moment bounds, and sharp universally
   locally `γ`-Hölder continuous sample paths for every `0 < γ < 1/2`), and the 2D Abelian `U(1)`
   white-noise distributional gauge field (`H^{-s}(T²)` iff `s > 1`, axial-gauge 1-form, stochastic
   Stokes theorem, Wilson-loop area law).
6. All-`N` `U(N)`/`SU(N)` Fierz identities and general planar-graph simple-crossing Makeenko–Migdal
   loop equations for arbitrary external Borel probability measures `ν` on `G⁶` (`SU(N)` for
   `N ≥ 2`, `U(N)` for `N ≥ 1`), plus Biane's free unitary Brownian motion for all winding numbers
   `k ≥ 1` and all-tuple multi-trace large-`N` factorization for both `U(N)` and `SU(N)` with
   explicit `O(1/N²)` convergence rates (together with planar figure-8 Makeenko–Migdal and the
   `t = 4` spectral-support transition; Lévy's master field on words in independent face variables,
   Driver's edge-variable axial-gauge reduction, and automatic primal/dual spanning-tree
   triangulation from arbitrary finite connected combinatorial planar maps `(D, α, σ)` with
   `V - E + F = 2` are proved downstream in `LevyMasterFieldSummary.lean`,
   `PlanarGraphReduction/PlanarGraphReductionMaster.lean`, and
   `PlanarMapTriangulation/PlanarMapTriangulationMaster.lean`, leaving open arbitrary continuous
   or piecewise-`C¹` curves in `ℝ²`).
7. Non-orientable surfaces `N_k = #^k ℝℙ²` via Frobenius–Schur indicators (`SU(2)`, `U(1)`, all-`N`
   `SU(N)`), Gross–Taylor chiral `1/N` string and Frobenius–Burnside Hurwitz expansions, Witten's
   volume formula (`1/6, 1/180, 1/3780`), `SO(3)` untwisted/twisted limits, all-`N` Witten zeta,
   the Atiyah–Bott / Goldman symplectic form, exact `ℂℙ³` Fubini–Study volume `1/6` matching
   `wittenSymplecticVolume 2` for untwisted `ℳ₂(SU(2))` (Narasimhan–Ramanan 1969), and Witten
   non-Abelian localization polynomials on `ℳ_g^{odd}` with `O(e^{-π²/A})` remainders.
8. Continuum `U(1)` first-Chern-number instanton sectors and topological susceptibility
   `χ_top(A) → 1/(4π²)`, full-domain Douglas–Kazakov variational optimality on `S²` for all `A > 0`
   (global `C²`, third-derivative jump `-2/π⁶` at `A_c = π²`, large-`A` slope `-1/24`), Lévy–Maïda
   finite-`N → ∞` convergence of both `U(N)` and `SU(N)` sphere free energies to
   `dkFreeEnergy A + A / 24 + 3 / 2` for every `A > 0`, and Gross–Witten–Wadia finite-`N → ∞`
   convergence of `(1/N²) log Z_{U(N)}(2 N / λ) → gwwFreeEnergy λ` for every `λ > 0`.
-/

namespace SymmetryPhysics.YangMills2D.Continuum
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped Real BigOperators
open Filter _root_.Topology MeasureTheory
open SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.SU2
open SymmetryPhysics.YangMills2D.U1Wilson
open SymmetryPhysics.YangMills2D.U1ThetaVacuum
open SymmetryPhysics.YangMills2D.BesselContinuumAsymptotics
open SymmetryPhysics.YangMills2D.WilsonToContinuumLimit
open SymmetryPhysics.YangMills2D.CompactGroup
open SymmetryPhysics.YangMills2D.HolonomyMeasure
open SymmetryPhysics.YangMills2D.MakeenkoMigdal
open SymmetryPhysics.YangMills2D.ContinuumOS
open SymmetryPhysics.YangMills2D.CylinderOS
open SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.DriverBrownian
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.YangMills2D.WittenSymplecticVolume
open SymmetryPhysics.YangMills2D.WittenLocalization
open SymmetryPhysics.YangMills2D.AbelianContinuum
open SymmetryPhysics.YangMills2D
open SymmetryPhysics.YangMills2D.GrossWittenWadia
open SymmetryPhysics.YangMills2D.LieGroupHeatEquation
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.GeneralMakeenkoMigdal
open SymmetryPhysics.YangMills2D.GeneralGenusWilsonLoops
open SymmetryPhysics.YangMills2D.NonOrientable
open SymmetryPhysics.YangMills2D.GrossTaylor
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.BianeAllK
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Unified flagship theorem for two-dimensional continuum Yang–Mills theory across `U(1)`,
`SU(2)`, all-`N` `SU(N)`/`U(N)`/`PSU(N)`, non-orientable surfaces, Gross–Taylor string and all-`k`
Biane large-`N` limits, Abelian white-noise and sharp `γ < 1/2` Hölder `SU(2)` Brownian paths,
Witten localization, Lévy–Maïda / Douglas–Kazakov on `S²`, and Gross–Witten–Wadia `N → ∞`. -/
theorem yang_mills_2d_continuum_master :
    -- 1. Wilson-lattice-to-continuum limits: U(1), SU(2) (all-genus) & all-N SU(N) (all reps, g ≥ 2)
    ((∀ (g : ℕ) {A : ℝ}, 0 < A →
        Tendsto (fun P : ℕ => wilsonPartition g P (2 * (P : ℝ) / A) /
            (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
          atTop (nhds (heatKernelPartition g A)) ∧
        Tendsto (fun P : ℕ => u1PartitionFn P ((P : ℝ) / A) /
            (SymmetryPhysics.LatticeGauge.LatticeSU2CharacterExpansion.besselI 0 ((P : ℝ) / A)) ^ P)
          atTop (nhds (u1ThetaZ A 0))) ∧
      (∀ j : ℕ, Tendsto (fun a : ℝ => su2StringTension j (2 / a ^ 2) / a ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (su2Casimir j))) ∧
      (∀ {N : ℕ} (hN : 2 ≤ N),
        (∀ lam : SUNDomPart N,
          Tendsto (fun a : ℝ => suNStringTensionRep N hN lam ((N : ℝ) / a ^ 2) / a ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val))) ∧
        (∀ {g : ℕ}, 2 ≤ g → ∀ {A : ℝ}, 0 < A →
          Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
            atTop (nhds (suNMigdalWittenZ N g A))))) ∧
    -- 2. Heat PDEs on SU(2), all-N SU(N) (torus & Lie group), and all-N U(N) (Lie group)
    ((∀ {t : ℝ}, 0 < t → ∀ U : CompactSU 2, 0 < heatKernel t U) ∧
      (∀ f : CompactSU 2 → ℝ, Continuous f →
        Tendsto (fun t : ℝ => ∫ U, heatKernel t U * f U ∂su2HaarMeasure)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1))) ∧
      (∀ (N : ℕ) (hN : 2 ≤ N) (t : ℝ), 0 < t → ∀ U : CompactSU N,
        HasDerivAt (fun s => heatKernelG (suNYM2DSystem N hN) s U)
          (suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) t) U) t) ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), 0 < t → ∀ W : CompactU N,
        HasDerivAt (fun s => uNHeatKernel N s W)
          (uNGroupLaplacian N (uNHeatKernel N t) W) t)) ∧
    -- 3. Cylinder OS reconstruction from Euclidean Haar measure & coupling-convention comparison
    (∀ {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L),
      (∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ cylVacuumOrth g2 L hg2 hL,
        ‖cylTransferOp g2 L hg2 hL τ v‖ ≤
          Real.exp (-su2ContinuumMassGap g2 L * τ) * ‖v‖) ∧
      su2ContinuumMassGap g2 L = (3 / 4 : ℝ) * g2 * L ∧
      su2ContinuumMassGap (g2 / 2) L = (3 / 8 : ℝ) * g2 * L ∧
      u1ContinuumMassGap g2 L = (1 / 2 : ℝ) * g2 * L) ∧
    -- 4. General planar-graph Makeenko–Migdal loop equations for all SU(N) and U(N)
    ((∀ (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ A₃ A₄ : ℝ), 0 < A₁ → 0 < A₂ → 0 < A₃ → 0 < A₄ →
        ∀ (ν : Measure (ExtConfig (CompactSU N))) [IsProbabilityMeasure ν],
        deriv (fun a => suNCrossingExpect N hN a A₂ A₃ A₄ ν) A₁ -
        deriv (fun a => suNCrossingExpect N hN A₁ a A₃ A₄ ν) A₂ +
        deriv (fun a => suNCrossingExpect N hN A₁ A₂ a A₄ ν) A₃ -
        deriv (fun a => suNCrossingExpect N hN A₁ A₂ A₃ a ν) A₄ =
          suNSplitExpect N hN A₁ A₂ A₃ A₄ ν -
            (1 / (N : ℂ)) * suNCrossingExpect N hN A₁ A₂ A₃ A₄ ν) ∧
      (∀ (N : ℕ) [NeZero N] (A₁ A₂ A₃ A₄ : ℝ), 0 < A₁ → 0 < A₂ → 0 < A₃ → 0 < A₄ →
        ∀ (ν : Measure (ExtConfig (CompactU N))) [IsProbabilityMeasure ν],
        deriv (fun a => uNCrossingExpect N a A₂ A₃ A₄ ν) A₁ -
        deriv (fun a => uNCrossingExpect N A₁ a A₃ A₄ ν) A₂ +
        deriv (fun a => uNCrossingExpect N A₁ A₂ a A₄ ν) A₃ -
        deriv (fun a => uNCrossingExpect N A₁ A₂ A₃ a ν) A₄ =
          uNSplitExpect N A₁ A₂ A₃ A₄ ν)) ∧
    -- 5. All-N SU(N) Haar Migdal–Witten, general-genus Wilson loops, and ℤ_N center vanishing
    (∀ (N : ℕ) (hN : 2 ≤ N),
      (∀ (g : ℕ) {A : ℝ}, 0 < A →
        migdalWittenZ (suNYM2DSystem N hN) g A = (suNMigdalWittenZ N g A : ℂ)) ∧
      (∀ {A₁ : ℝ}, 0 < A₁ → ∀ μ : SUNDomPart N,
        Tendsto (fun A₂ : ℝ => sepWilsonLoop (suNYM2DSystem N hN) 0 0 A₁ A₂ μ) atTop
          (nhds ((suNWeylDimReal N μ.val : ℂ) * (Real.exp (-A₁ * suNCasimir N μ.val) : ℂ)))) ∧
      (∀ {g : ℕ}, 1 ≤ g → ∀ {A : ℝ}, 0 < A → ∀ μ : SUNDomPart N, nAlity N μ.val ≠ 0 →
        handleWilsonLoop (suNYM2DSystem N hN) g A μ = 0) ∧
      (∀ lam : SUNDomPart N, (1 / 4 : ℝ) * (lam.val ⟨0, by omega⟩ : ℝ) ^ 2 ≤ suNCasimir N lam.val)) ∧
    -- 6. Projective holonomy measure, sharp γ < 1/2 Hölder SU(2) paths, & Abelian white noise
    ((∀ {V₁ E₁ F₁ V₂ E₂ F₂ : ℕ} {Γ₁ : PlanarGraphYM V₁ E₁ F₁} {Γ₂ : PlanarGraphYM V₂ E₂ F₂}
        (h : GraphRefinement Γ₁ Γ₂),
        Measure.map (coarsenMap h) (ym2DMeasure Γ₂) = ym2DMeasure Γ₁) ∧
      (IsProjectiveLimit (α := fun _ : Set.Ici (0 : ℝ) => CompactSU 2)
        su2PathMeasure su2BrownianProjFamily ∧
        (∀ ω, Continuous (fun t : Set.Ici (0 : ℝ) => su2SharpBrownianPath t ω)) ∧
        (∀ (ω : Set.Ici (0 : ℝ) → CompactSU 2) (N : ℕ) (γ : ℝ), 0 < γ → γ < 1 / 2 →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Ici (0 : ℝ), s.1 ≤ (N : ℝ) → t.1 ≤ (N : ℝ) →
            su2ChordalDist (su2SharpBrownianPath s ω) (su2SharpBrownianPath t ω) ≤
              C * |s.1 - t.1| ^ γ)) ∧
      HasDerivWithinAt
        (fun t : ℝ => if 0 < t then ∫ U, su2ChordalDistSq U * heatKernel t U ∂su2HaarMeasure else 0)
        (3 / 2 : ℝ) (Set.Ici 0) 0 ∧
      ((∀ s : ℝ, 1 < s → ∀ᵐ ω ∂whiteNoiseMeasure, sobolevNegNormSq s ω < ⊤) ∧
        ∫⁻ ω, sobolevNegNormSq 1 ω ∂whiteNoiseMeasure = ⊤)) ∧
    -- 7. Non-orientable surfaces, Gross–Taylor 1/N string, & all-k Biane / multi-trace limits
    (((∀ (A : ℝ), 0 < A → nonOrientableZ su2CrosscapYM2DSystem 2 A = migdalWittenZ su2YM2DSystem 1 A) ∧
        Tendsto (fun A : ℝ => nonOrientableZ su2CrosscapYM2DSystem 3 A)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2 : ℂ))) ∧
      (∀ (n g : ℕ) (lam : ℝ),
        Tendsto (fun N : ℕ => normalizedChiralZ N n g lam) atTop (nhds (hurwitzSpectral n g 0 : ℝ))) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ (t : ℝ), 0 < t →
        Tendsto (fun N : ℕ => uNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ)) ∧
        Tendsto (fun N : ℕ => suNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ))) ∧
      (∀ (D : ℕ) (L : Nat.Partition D) (t : ℝ), 0 < t →
        Tendsto (fun N : ℕ => suNMultiTraceExpect N L t) atTop (nhds (bianeMultiTrace L t)))) ∧
    -- 8. Witten volume formula, untwisted ℂℙ³ volume, non-Abelian localization, all-N zeta, U(1) χ_top
    ((∀ {g : ℕ}, 2 ≤ g →
        wittenSymplecticVolume g = (wittenSymplecticVolumeRat g : ℝ) ∧
        0 < wittenSymplecticVolume g) ∧
      cp3FubiniStudyVolume = wittenSymplecticVolume 2 ∧
      (∀ g : ℕ, 2 ≤ g → ∀ A ∈ Set.Ioc (0 : ℝ) 1,
        |Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A| ≤
          wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / A)) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ {g : ℕ}, 2 ≤ g →
        Tendsto (fun A : ℝ => suNMigdalWittenZ N g A)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaSUN N g))) ∧
      (∀ (g : ℕ) {A : ℝ}, 0 < A → migdalWittenZ u1YM2DSystem g A = (u1ThetaZ A 0 : ℂ)) ∧
      Tendsto u1TopSusceptibility atTop (nhds (1 / (4 * Real.pi ^ 2)))) ∧
    -- 9. Full-domain Douglas–Kazakov, Lévy–Maïda N → ∞ on S², and Gross–Witten–Wadia N → ∞
    ((∀ A > 0, DKAdmissibleDensity (dkSaddleDensity A) ∧
        dkEnergy A (dkSaddleDensity A) = dkFreeEnergy A ∧
        ∀ ρ : ℝ → ℝ, DKAdmissibleDensity ρ →
          dkEnergy A ρ ≤ dkFreeEnergy A ∧
            (dkEnergy A ρ = dkFreeEnergy A ↔ ρ =ᵐ[volume] dkSaddleDensity A)) ∧
      (∀ A > 0, Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A))
        atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2))) ∧
      (∀ A > 0, Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (suNMigdalWittenZ N 0 (A / (N : ℝ))))
        atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2))) ∧
      (∀ lam : ℝ, 0 < lam →
        Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)))
          atTop (nhds (gwwFreeEnergy lam))) ∧
      ContDiffOn ℝ 2 dkFreeEnergy (Set.Ioi 0) ∧
      deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) - deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) =
        -(2 / Real.pi ^ 6) ∧
      ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2) ∧
      Tendsto dkFreeEnergyDerivStrong atTop (nhds (-(1 / 24 : ℝ)))) := by
  have hMM := yang_mills_2d_general_makeenko_migdal_master
  have hGG := yang_mills_2d_general_genus_wilson_loops_master
  have hPH := yang_mills_2d_projective_holonomy_and_paths_master
  have hSH := yang_mills_2d_su2_sharp_holder_master
  have hWN := yang_mills_2d_white_noise_field_master
  have hNO := yang_mills_2d_non_orientable_master
  have hGT := yang_mills_2d_gross_taylor_string_master
  have hBK := yang_mills_2d_biane_all_k_master
  have hWL := yang_mills_2d_witten_localization_master
  have hDK := dk_variational_third_order_phase_transition
  have hLM := yang_mills_2d_levy_maida_largeN_master
  have hGW := gross_witten_wadia_largeN_master
  refine ⟨⟨fun g _ hA => ⟨tendsto_su2_wilsonPartition_continuum g hA,
        tendsto_u1_wilsonPartition_continuum hA⟩,
      tendsto_su2_stringTension_continuum,
      fun {_} hN => ⟨(yang_mills_2d_suN_higher_rep_and_genus_master hN).2.1,
        fun {_} hg {_} hA => (yang_mills_2d_suN_higher_rep_and_genus_master hN).2.2.2.2.2 hg hA⟩⟩,
    ⟨fun ht U => heatKernel_pos ht U,
      fun _ hf => tendsto_heatKernel_integral_at_zero hf,
      hMM.1, hMM.2.1⟩,
    fun hg2 hL => ⟨(cylinder_os_reconstructed_mass_gap hg2 hL).2.2.1,
      (su2_standard_vs_unscaled_gap_convention hg2 hL).1,
      (su2_standard_vs_unscaled_gap_convention hg2 hL).2.1,
      (su2_standard_vs_unscaled_gap_convention hg2 hL).2.2.1⟩,
    ⟨hMM.2.2.1, hMM.2.2.2.1⟩,
    fun N hN => ⟨fun g _ hA => suN_migdalWittenZ_eq_continuum hN g hA,
      fun {_} hA₁ μ => hGG.2.2.1 hN hA₁ μ,
      fun {_} hg {_} hA μ hμ => (hGG.2.2.2.1 hN hg hA).1 μ hμ,
      fun lam => suNCasimir_ge_quarter_sq hN lam⟩,
    ⟨hPH.1, ⟨hPH.2.2.2.2.1.2.1, hSH.2.2.2.2.1, hSH.2.2.2.2.2.1⟩,
      hasDerivWithinAt_su2ChordalDistSq_expectation,
      ⟨hWN.2.2.1, hWN.2.2.2.1.2⟩⟩,
    ⟨⟨fun A hA => (hNO.2.1 A hA).2.1, hNO.2.2.1.1⟩,
      fun n g lam => (hGT.2.2.2.2.1 n g lam).1,
      hBK.2.2.2.2.2.2.1,
      fun D L t ht => (hBK.2.2.2.2.2.2.2 D L t ht).2⟩,
    ⟨fun hg => ⟨wittenSymplecticVolume_eq_rat hg, wittenSymplecticVolume_pos hg⟩,
      hWL.2.1.2.2,
      fun g hg => (hWL.2.2.2.1 g hg).2.1,
      fun {_} hN {_} hg => ((yang_mills_2d_suN_higher_rep_and_genus_master hN).2.2.2.2.1 hg).2.2,
      fun g _ hA => migdalWittenZ_u1_eq_u1ThetaZ g hA,
      tendsto_u1TopSusceptibility⟩,
    ⟨hDK.1, hLM.1, hLM.2.1, hGW.1, hDK.2.1, hDK.2.2.2.2.2.2.2.1,
      hDK.2.2.2.2.2.2.2.2.1, hDK.2.2.2.2.2.2.2.2.2⟩⟩

end
end SymmetryPhysics.YangMills2D.Continuum
