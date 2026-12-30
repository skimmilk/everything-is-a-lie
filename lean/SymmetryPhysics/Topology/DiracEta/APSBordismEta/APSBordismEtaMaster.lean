/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.DiracEta.APSBordismEta.SpectralFlowReducedEta
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.CylinderAPSOperator
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.LocalIndexDensityVanishing
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.ConcreteReducedEtaValues
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.ConditionalAPSBordismInvariance

/-!
# Spectral Flow, Local-Anomaly Vanishing, and Conditional APS Bordism Invariance of `(η + h)/2 mod ℤ`

Master entry point transitively importing all modules in `APSBordismEta/` and separating the two
logical layers cleanly:

1. **Layer 1 (`aps_bordism_eta_unconditional_master`) — Unconditional Foundations (Zero APS Hypothesis):**
   - Direct-sum additivity, orientation-reversal negation mod `ℤ`, exact spectral-flow jump law
     `ξ(λ₁) - ξ(λ₀) = SF(λ₀, λ₁)`, and topological continuity of `ξ mod ℤ` in `AddCircle (1 : ℝ)`
     across zero-mode crossings (`SpectralFlowReducedEta`).
   - First-principles analytic cylinder APS operator `D_L = ∂_u + A(u)` for a boundary operator
     with finitely many eigenvalues, with Green's identity, exact Fredholm solvability via
     variation of parameters, spectral-flow index `ind(D_L) = SF`, and symmetric APS index
     `ind(D_L) = -(ξ(A₀) + ξ(-A₁))` (`CylinderAPSOperator`).
   - Chern–Weil flat-bundle vanishing `Â(R) ∧ (ch(0) - rk(E)) = 0`, all-degree parity vanishing of
     `Â(R)` in every `(4k + 2)` bulk dimension and every odd bulk dimension, and the sharp `4D`
     non-vanishing contrast on `ℂℙ²` (`-1/8 ∉ ℤ`) and `K3` (`2 ≠ 0`) (`LocalIndexDensityVanishing`).
   - Exact `ξ mod ℤ` values and additive orders on `ℝℙ⁵` (`±1/16`, order `16`), `ℝℙ⁴` (`±1/16`,
     order `16`), `ℝℙ²` (`±1/8`, order `8`), homogeneous `L₅(m; 1, 1, 1)` (`m = 2, 3, 4, 5`), and
     inhomogeneous `L₅(4; 1, 1, 3)` and `L₅(5; 1, 1, 2)` (`ConcreteReducedEtaValues`).

2. **Layer 2 (`conditional_aps_bordism_eta_master`) — Explicitly Conditional on `APSBoundaryIndexHypothesis`:**
   - **Scope notice:** The analytic elliptic boundary-value PDE proof of the Atiyah–Patodi–Singer
     index theorem on arbitrary compact Riemannian manifolds with boundary remains open.
   - General APS formula `ξ(∂W) ≡ localIndexIntegral W (mod ℤ)` keeping `localIndexIntegral W`
     explicitly, zero-local-anomaly bordism homomorphism `BordismGroup D →+ AddCircle (1 : ℝ)`,
     a formal example showing that the vanishing-density hypothesis cannot be dropped (no
     Riemannian manifold with boundary is constructed; only the index-density number `-1/8` from
     Fubini–Study `ℂℙ²(c)` is proved from geometry), and conditional bordism-order divisibility
     bounds forcing the bordism order to be divisible by `16` (`ℝℙ⁵`, `ℝℙ⁴`), `8` (`ℝℙ²`), `9`
     (`L₅(3)`), and `5` (`L₅(5)`) under the index-theorem hypothesis, together with integer-indexed
     formal data consistent with the hypothesis (`ConditionalAPSBordismInvariance`).
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open SymmetryPhysics.Topology.Hirzebruch
open SymmetryPhysics.Topology.Curvature4D
open SymmetryPhysics.Topology.VanDerBlij
open SymmetryPhysics.Topology.InhomogeneousLensSpace5D
open SymmetryPhysics.Topology.RP4PinPlusDiracEta
open SymmetryPhysics.Topology.RP2PinMinusDiracEta

noncomputable section

/-- **Layer 1 Unconditional Master Theorem (Zero APS Hypothesis):**
Bundles the unconditional spectral-flow, cylinder APS Fredholm, Chern–Weil local-anomaly
vanishing, and concrete `ξ mod ℤ` evaluations and additive-order theorems. -/
theorem aps_bordism_eta_unconditional_master :
    (∀ S₁ S₂ : RegularizedSpectrum,
      (S₁.directSum S₂).xi = S₁.xi + S₂.xi ∧
      S₁.reverse.xi = -S₁.xi + (S₁.zeroDim : ℝ) ∧
      (S₁.directSum S₁.reverse).xiModInt = 0) ∧
    (∀ (n : ℕ) (lam₀ lam₁ : Fin n → ℝ),
      finiteXi lam₁ - finiteXi lam₀ = (spectralFlow lam₀ lam₁ : ℝ)) ∧
    (∀ (n : ℕ) (μ : Fin n → ℝ → ℝ) (L : ℝ), (∀ i, Continuous (μ i)) →
      apsFredholmIndex μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i L < 0)) L =
        spectralFlow (fun i => μ i 0) (fun i => μ i L) ∧
      ((apsFredholmIndex μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i L ≤ 0)) L : ℤ) : ℝ) =
        -(finiteXi (fun i => μ i 0) + finiteXi (fun i => -(μ i L)))) ∧
    (∀ (r : ℕ) (xs : List ℚ) (k : ℕ),
      twistedMinusUntwistedDensity xs (0 : Matrix (Fin r) (Fin r) ℚ) = 0 ∧
      formDegreeComponent (4 * k + 2) (mulSeq Q_Ahat xs) = 0 ∧
      formDegreeComponent (4 * k + 2) (twistedDiracDensity xs (0 : Matrix (Fin r) (Fin r) ℚ)) = 0 ∧
      formDegreeComponent (2 * k + 1) (mulSeq Q_Ahat xs) = 0) ∧
    (∀ c : ℝ, 0 < c →
      -(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24 = -(1 / 8 : ℝ) ∧
      AHatPoly1 (3 * (latticeSignature k3Form : ℚ)) = (2 : ℚ)) ∧
    (xiRP5 = -(1 / 16 : ℝ) ∧ addOrderOf (xiRP5 : AddCircle (1 : ℝ)) = 16 ∧
     xiRP4 = 1 / 16 ∧ addOrderOf (xiRP4 : AddCircle (1 : ℝ)) = 16 ∧
     xiRP2 = 1 / 8 ∧ addOrderOf (xiRP2 : AddCircle (1 : ℝ)) = 8 ∧
     xiLens5D 3 ![1, 1, 1] 1 = -(1 / 9 : ℝ) ∧
      addOrderOf (xiLens5D 3 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 9 ∧
     xiLens5D 5 ![1, 1, 1] 1 = -(1 / 5 : ℝ) ∧
      addOrderOf (xiLens5D 5 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 5 ∧
     (xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) ≠
      (xiLens5D 4 ![1, 1, 3] 1 : AddCircle (1 : ℝ))) :=
  ⟨fun S₁ S₂ => ⟨S₁.xi_directSum S₂, S₁.xi_reverse, S₁.xiModInt_directSum_reverse⟩,
   fun _ lam₀ lam₁ => finiteXi_sub_eq_spectralFlow lam₀ lam₁,
   fun _ _ L hμ => ⟨(cylinder_spectralFlow_aps_index hμ L).1, cylinder_symmetric_aps_index hμ L⟩,
   fun r xs k =>
     ⟨(flat_bundle_twisted_minus_untwisted_density_zero (ι := Fin r) xs).1,
      aHat_vanishes_in_dim_4k_add_2 xs k,
      flat_twisted_aHat_vanishes_in_dim_4k_add_2 (ι := Fin r) xs k,
      even_char_form_vanishes_in_odd_dim _ k⟩,
   fun c hc => ⟨(four_dim_aHat_nonzero_contrast c hc).1,
     (four_dim_aHat_nonzero_contrast c hc).2.2.1⟩,
   ⟨xiRP5_values_and_order.1, xiRP5_values_and_order.2.2.1,
    xiRP4_values_and_order.1, xiRP4_values_and_order.2.2.1,
    xiRP2_values_and_order.1, xiRP2_values_and_order.2.2.1,
    xiLens5D_homogeneous_benchmarks.2.1.1, xiLens5D_homogeneous_benchmarks.2.1.2,
    xiLens5D_homogeneous_benchmarks.2.2.2.1, xiLens5D_homogeneous_benchmarks.2.2.2.2,
    xiLens5D_inhomogeneous_benchmarks.2.2.1⟩⟩

/-- **Layer 2 Explicitly Conditional Master Theorem (Conditional on `APSBoundaryIndexHypothesis`):**
Bundles:
1. The general APS mod-`ℤ` formula keeping `localIndexIntegral W`;
2. Zero-local-anomaly bordism invariance and the induced bordism homomorphism
   `BordismGroup D →+ AddCircle (1 : ℝ)`;
3. A formal example showing that the vanishing-density hypothesis cannot be dropped (no Riemannian
   manifold with boundary is constructed; only the index-density number `-1/8` from Fubini–Study
   `ℂℙ²(c)` is proved from geometry);
4. Conditional bordism-order divisibility bounds (under the index-theorem hypothesis) forcing the
   bordism order to be divisible by `16` (`ℝℙ⁵`, `ℝℙ⁴`), `8` (`ℝℙ²`), `9` (`L₅(3)`), and `5`
   (`L₅(5)`), accompanied by integer-indexed formal data consistent with the hypothesis (no
   geometric bulk bordisms are constructed).

The analytic elliptic PDE proof of `APSBoundaryIndexHypothesis` on arbitrary Riemannian manifolds
with boundary remains open. -/
theorem conditional_aps_bordism_eta_master :
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D →
      ∀ W : D.BulkMfd, D.xiModInt (D.boundary W) = (D.localIndexIntegral W : AddCircle (1 : ℝ))) ∧
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D →
      (∀ W : D.BulkMfd, D.localIndexIntegral W = 0) →
        (∀ M₁ M₂ : D.ClosedMfd, D.IsBordant M₁ M₂ → D.xiModInt M₁ = D.xiModInt M₂) ∧
        (∀ M : D.ClosedMfd, D.IsNullBordant M → D.xiModInt M = 0) ∧
        ∃ φ : D.BordismGroup →+ AddCircle (1 : ℝ),
          ∀ M : D.ClosedMfd, φ (D.bordismClass M) = D.xiModInt M) ∧
    (∀ c : ℝ, 0 < c →
      APSBoundaryIndexHypothesis (cp2CurvedBulkData c) ∧
      (cp2CurvedBulkData c).IsNullBordant (1 : ℤ) ∧
      (cp2CurvedBulkData c).localIndexIntegral (1 : ℤ) = -(1 / 8 : ℝ) ∧
      (cp2CurvedBulkData c).xiModInt (1 : ℤ) ≠ 0) ∧
    (APSBoundaryIndexHypothesis spinZ4RP5WitnessData ∧
      addOrderOf (spinZ4RP5WitnessData.bordismClass (1 : ℤ)) = 16 ∧
     APSBoundaryIndexHypothesis pinPlusRP4WitnessData ∧
      addOrderOf (pinPlusRP4WitnessData.bordismClass (1 : ℤ)) = 16 ∧
     APSBoundaryIndexHypothesis pinMinusRP2WitnessData ∧
      addOrderOf (pinMinusRP2WitnessData.bordismClass (1 : ℤ)) = 8) := by
  refine ⟨fun _ hAPS W => (conditional_aps_xi_mod_int_eq_localIndex hAPS W).1,
    fun _ hAPS hZero => conditional_aps_xi_bordism_invariant_of_zero_localIndex hAPS hZero,
    fun c hc =>
      let h := conditional_aps_nonzero_localIndex_counterexample c hc
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩,
    conditional_aps_rp5_rp4_rp2_bordism_detectors.2.2.2.2.2⟩

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
