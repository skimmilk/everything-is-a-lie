/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.FlatConnectionTheta
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.FluxSectorsAndCondensate
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonGibbsMeasure

/-!
# Full-Torus 2D Schwinger Model (`QED₂`) & Subcritical (`β² < 4π`) Sine-Gordon Gibbs Measure

Master entry module for `SymmetryPhysics.QFT2D.Schwinger2D.FullTorus`, cleanly separating two
distinct mathematical results:

## Part A — Massless 2D `QED₂` on the Full Torus `T²`
1. **Hodge–Flux Gauge Parameterization & Fourier Hodge Decomposition (`HodgeFluxSpace.lean`):**
   exact flux quantization `∫_{T²} F = 2π Q / e` (`Q ∈ ℤ`), plus unique Fourier-mode Hodge
   decomposition of periodic 1-forms into harmonic (flat), transverse (oscillator), and exact
   (gauge) parts.
2. **Flat Connections (`Q = 0`) & Jacobi Theta Weight (`JacobiThetaTorus.lean`,
   `FlatConnectionTheta.lean`):** defines the Jacobi theta flat-connection weight `|θ₁(h; i)|²`
   (vanishing at periodic `h = (0, 0)` and strictly positive at antiperiodic `h = (1/2, 1/2)`)
   and the product measure `qed2FullZeroFluxMeasure` on `T²_flat × Ω_osc`. Both the Jacobi
   theta weight and the product factorization are definitions taken from the literature rather
   than derived from the twisted Dirac determinant limit.
3. **Topological Flux Sectors `Q ∈ ℤ`, Continuum Index, & Berezin `θ`-Vacua (`PhysHermite.lean`,
   `LandauZeroModes.lean`, `LandauHigherLevels.lean`, `LandauLadderPDE.lean`,
   `LandauDiracMatrix.lean`, `LandauIndexTheorem.lean`, `FluxSectorsAndCondensate.lean`):**
   - constructs the `L²([0, 1]²)`-orthonormal Landau-level eigenbasis `landauBasisSpinor Q L`
     and proves `diracOp2E_landauBasisSpinor_matrix_element`, identifying `landauDiracMat Q L`
     with the exact `L²([0, 1]²)` matrix of `diracOp2E e (fluxGaugeField e Q)`;
   - proves the genuine continuum Atiyah–Singer zero-mode classification
     (`continuum_dirac_zero_mode_classification`: `n_+ - n_- = Q`, with no other `C¹`
     magnetic-quasiperiodic zero modes);
   - sums the actual regulated Berezin integrals across all `Q ∈ ℤ` weighted by `e^{i θ Q}`
     (`thetaBerezin_exact_eval`), proving collapse to `Q = 0` for `Z_L(θ)` and to `Q = ±1` for
     chiral bilinears, with exact `θ`-independent cluster product `A_L²` (scope: each sector `Q`
     uses one fixed background gauge field with no gauge-field integral and no Maxwell weight
     `exp(-2π² Q² / e²)`, and `Q = 0` uses a Fourier cutoff while `Q ≠ 0` uses a Landau-level
     cutoff, so `A_L` depends on two separate cutoffs).

## Part B — Continuum Subcritical (`0 ≤ β² < 4π`) Sine-Gordon Gibbs Probability Measure on `T²`
- **Subcritical UV Stability & Gibbs Measure (`SineGordonKernelPD.lean` through
  `SineGordonGibbsMeasure.lean`):** proves the uniform UV-cutoff exponential moment stability
  bound `∫ exp(μ · sineGordonHeatCutoff m δ N β θ) ∂gffMeasure ≤ M` for all `m > 0`, `β² < 4π`,
  and `μ, θ ∈ ℝ` uniformly in `δ ∈ (0, 1]` and `N : ℕ`; proves `L¹` convergence of the Boltzmann
  weights as `δ → 0⁺`, `Z_SG ≥ exp(μ cos θ) > 0`, constructs the continuum Gibbs probability
  measure `sineGordonGibbsMeasure m hm β hβ μ θ`, and proves expectation convergence for all
  bounded measurable observables.
- **Scope note:** The massive Schwinger model sits at the critical bosonization frequency
  `β² = 4π`, where UV cutoff removal of the Gibbs measure remains open; Part B covers the full
  subcritical sine-Gordon regime `0 ≤ β² < 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-- **Part A Master Theorem — Massless 2D `QED₂` on Full `T²` (Flat Connections & Flux Sectors):**
packages the continuum `L²([0, 1]²)` Landau-level matrix identity for `diracOp2E`, the genuine
continuum zero-mode classification (`n_+ - n_- = Q`), the actual regulated Berezin `θ`-vacuum
sector collapse over `Q ∈ ℤ`, and the `Q = 0` Jacobi theta flat-connection probability measure. -/
theorem massless_qed2_fullTorus_master {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0)
    (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S)
    (L : ℕ) (θ : ℝ) :
    -- (1) Exact `L²([0, 1]²)` matrix representation of `diracOp2E e (fluxGaugeField e Q)`
    (∀ r c : LandauIdx Q L,
      (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        ∑ α : Fin 2, conj (landauBasisSpinor Q L r ![x₀, x₁] α) *
          diracOp2E e (fluxGaugeField e Q) (landauBasisSpinor Q L c) ![x₀, x₁] α) =
        landauDiracMat Q L r c) ∧
    -- (2) Genuine continuum Atiyah–Singer zero-mode classification (`n_+ - n_- = Q`, no other zero modes)
    (∀ Ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ), ContDiff ℝ 1 Ψ → IsMagneticQuasiperiodic Q Ψ →
      (∀ x, diracOp2E e (fluxGaugeField e Q) Ψ x = 0) →
      (0 < Q → (∀ x, Ψ x 1 = 0) ∧
        ∃! c : Fin Q.natAbs → ℂ, ∀ x, Ψ x 0 = ∑ j : Fin Q.natAbs, c j * landauZeroMode Q j x) ∧
      (Q < 0 → (∀ x, Ψ x 0 = 0) ∧
        ∃! c : Fin Q.natAbs → ℂ, ∀ x, Ψ x 1 = ∑ j : Fin Q.natAbs, c j * landauZeroMode Q j x)) ∧
    -- (3) Actual regulated Berezin `θ`-vacuum collapse over `Q ∈ ℤ`
    (let A_L : ℂ := (((∏ n ∈ Finset.range (L + 1), (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) /
        (diracFinMat S h e Ahat).det;
      thetaBerezinPartition S h e Ahat L θ = (diracFinMat S h e Ahat).det ∧
      thetaBerezinCondPlus S h e Ahat k₀ L θ = A_L * Complex.exp (Complex.I * (θ : ℂ)) ∧
      thetaBerezinCondMinus S h e Ahat k₀ L θ = A_L * Complex.exp (-(Complex.I * (θ : ℂ))) ∧
      thetaBerezinCondPlus S h e Ahat k₀ L θ * thetaBerezinCondMinus S h e Ahat k₀ L θ = A_L ^ 2) ∧
    -- (4) `Q = 0` flat-connection Jacobi theta vanishing at periodic BCs and positivity at antiperiodic BCs
    (flatHolonomyWeight (0, 0) = 0 ∧ 0 < flatHolonomyWeight (1 / 2, 0) ∧
      IsProbabilityMeasure (qed2FullZeroFluxMeasure e he)) := by
  have hev := thetaBerezin_exact_eval S h e Ahat k₀ L θ
  refine ⟨fun r c => diracOp2E_landauBasisSpinor_matrix_element he hQ L r c,
    fun Ψ h1 h2 h3 => continuum_dirac_zero_mode_classification he hQ h1 h2 h3,
    ⟨hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.2⟩,
    ⟨flatHolonomyWeight_periodic_zero, flatHolonomyWeight_antiperiodic_pos,
      instIsProbabilityMeasure_qed2FullZeroFluxMeasure e he⟩⟩

/-- **Part B Master Theorem — Continuum Subcritical (`0 ≤ β² < 4π`) Sine-Gordon Gibbs Measure on `T²`:**
for every `m > 0`, subcritical `β² < 4π`, and coupling `(μ, θ) ∈ ℝ²`, proves uniform UV-cutoff
exponential moment stability, `L¹` convergence of Boltzmann weights as `δ → 0⁺`, positivity
`Z_SG ≥ exp(μ cos θ) > 0`, existence of the continuum Gibbs probability measure
`sineGordonGibbsMeasure m hm β hβ μ θ`, and convergence of expectations for every bounded
measurable observable `F`. (Note: the massive Schwinger model sits at the critical frequency
`β² = 4π`, which remains open.) -/
theorem subcritical_sineGordon_gibbs_master {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    (∃ M : ℝ, 0 < M ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ) (θ' : ℝ),
      ∫ ω, Real.exp (μ * sineGordonHeatCutoff m δ N β θ' ω) ∂gffMeasure m hm ≤ M) ∧
    Integrable (fun ω => Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω))
      (gffMeasure m hm) ∧
    Real.exp (μ * Real.cos θ) ≤ sineGordonPartition m hm β hβ μ θ ∧
    0 < sineGordonPartition m hm β hβ μ θ ∧
    IsProbabilityMeasure (sineGordonGibbsMeasure m hm β hβ μ θ) ∧
    (∀ (F : GFFSample → ℝ), Measurable F → (∃ B : ℝ, ∀ ω, |F ω| ≤ B) →
      Tendsto (fun δ : ℝ => if hδ : 0 < δ then
        ∫ ω, F ω ∂sineGordonHeatGibbsMeasure m hm δ hδ β μ θ else 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∫ ω, F ω ∂sineGordonGibbsMeasure m hm β hβ μ θ))) :=
  ⟨exists_uniform_exp_moment_bound_sineGordon hm hβ μ,
    integrable_exp_sineGordonContinuumAction hm hβ μ θ,
    exp_mul_cos_le_sineGordonPartition hm hβ μ θ,
    sineGordonPartition_pos hm hβ μ θ,
    isProbabilityMeasure_sineGordonGibbsMeasure hm hβ μ θ,
    fun _ hFm ⟨_, hFb⟩ => tendsto_integral_sineGordonHeatGibbsMeasure hm hβ μ θ hFm hFb⟩

/-- Concrete non-vacuity check bundling witnesses for Part A (flat connections and flux sectors)
and Part B (continuum subcritical `β = 1, μ = 1, θ = 0` sine-Gordon Gibbs probability measure). -/
theorem fullTorus_master_nonvacuity_check :
    (flatHolonomyWeight (0, 0) = 0 ∧ 0 < flatHolonomyWeight (1 / 2, 0)) ∧
    (∀ r c : LandauIdx 1 1,
      (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        ∑ α : Fin 2, conj (landauBasisSpinor 1 1 r ![x₀, x₁] α) *
          diracOp2E 1 (fluxGaugeField 1 1) (landauBasisSpinor 1 1 c) ![x₀, x₁] α) =
        landauDiracMat 1 1 r c) ∧
    (∃ (hβ : (1 : ℝ) ^ 2 < 4 * Real.pi),
      1 < Real.exp 1 ∧
      Real.exp 1 ≤ sineGordonPartition 1 zero_lt_one 1 hβ 1 0 ∧
      IsProbabilityMeasure (sineGordonGibbsMeasure 1 zero_lt_one 1 hβ 1 0)) :=
  ⟨⟨flatHolonomyWeight_periodic_zero, flatHolonomyWeight_antiperiodic_pos⟩,
    fluxSectors_nonvacuity_check.1,
    sineGordonGibbs_nonvacuity_check⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
