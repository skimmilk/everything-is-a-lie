/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.InfiniteVolumeEnergySlope
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.ChiralSusceptibility2D
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.SchwingerBosonMassShift

/-!
# Infinite-Volume Small-Mass `QED₂` Perturbation: Master Entry Point

Transitively imports and packages the exact small-`m_f` infinite-volume thermodynamics, UV
renormalization structure, chiral susceptibility difference, and effective bosonized curvature
shift of the 2D massive Schwinger model (`QED₂`):

1. **Infinite-Volume Limit of the Finite-Volume `O(m_f)` Vacuum Energy-Density Slope
   (`InfiniteVolumeEnergySlope.lean`):**
   - From the derived gauge-integrated torus partition function `qed2LeadingSectorPartition` in
     `SchwingerThetaVacuumMaster.lean`, proves reality `(Z).im = 0`, defines the finite-volume
     free-energy density `f(L₁, L₂, e, θ; m_f) = -(1 / (L₁ L₂)) log(Re Z(m_f) / Re Z(0))`, and
     proves `HasDerivAt (finiteVolFreeEnergyDensity L₁ L₂ e θ) (-2 cos(θ) chiralCondDensity L₁ L₂ e) 0`.
   - Taking the **`m_f = 0` derivative at fixed volume first, and THEN the volume scaling `s → ∞`
     on `T²(s L₁, s L₂)`** for every aspect ratio `L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, proves convergence
     to `-(m_γ e^γ / (2π)) cos θ = schwingerChiralCondensate e θ`, minimized at `θ = 0` and
     maximized at `θ = π` for `m_f > 0`.
   - *Explicit scope note:* `-(m_γ e^γ / (2π)) cos θ` is proved as the **infinite-volume limit of
     the finite-volume derivative at `m_f = 0`**. Showing that it equals the `m_f = 0` derivative of
     the infinite-volume energy density (exchanging `∂_{m_f}|_0` and `s → ∞`) would require a
     volume-uniform `O(m_f²)` bound after UV subtraction, which is not proved here.
2. **Connected Scalar Correlator, `log(1 / (m_γ ε))` UV Divergence, & UV-Finite Chiral
   Susceptibility Difference (`BesselK0SmallArg.lean`, `PolarRadialAndAdamIntegral.lean`,
   `ConnectedCorrelatorUV.lean`, `ChiralSusceptibility2D.lean`):**
   - From `QED2ClusterFactorization.lean`, expresses
     `G_conn(e, θ, x) = Σ² · [(e^{2 K₀(m_γ |x|)} - 1) / 2 + cos(2θ) · (e^{-2 K₀(m_γ |x|)} - 1) / 2]`
     (`Σ = m_γ e^γ / (2π) = 2 c`), proves IR integrability on `{|x| ≥ ε}` for every `ε > 0`, and
     proves the exact logarithmic UV divergence
     `∫_{|x| ≥ ε} G_conn(e, θ, x) d²x = (1 / π) log(1 / (m_γ ε)) + O(1) → +∞` as `ε → 0⁺`
     (giving `-(1 / 2) m_f² · (1 / π) log(1 / (m_γ ε)) = -(m_f² / (2π)) log(1 / (m_γ ε))`, matching
     the free-fermion UV counterterm in `SineGordonCritical4Pi`).
   - Proves that the `θ`-difference `G_conn(e, θ, x) - G_conn(e, 0, x) = 4 c² sin²(θ) (1 - e^{-2 K₀(m_γ |x|)})`
     is nonneg, bounded at `x = 0` (`→ 4 c² sin² θ`), and globally integrable on all of `ℝ²` with
     zero UV cutoff, yielding the strictly **`e`-independent** Adam (1997, `hep-ph/9507331`) formula:
     `chiralSusceptibilityDiff e θ = (e^{2γ} / (4π²)) · I_{K₀} · sin² θ`,
     with certified rational bounds on the 2D planar integral `I_{K₀} = ∫_{ℝ²} (1 - e^{-2 K₀(|y|)}) d²y`
     (`2 < I_{K₀} < 12`, true value `≈ 8.9139`), on the 1D radial integral
     `I_{K₀} / (2π) = ∫₀^∞ r (1 - e^{-2 K₀(r)}) dr` (`3 / 10 < ... < 2`, true value `≈ 1.4187`),
     and on the overall prefactor `(e^{2γ} / (4π²)) · I_{K₀}` (`1 / 10 < ... < 3 / 2`, true value
     `≈ 0.7163`).
   - *Terminology note:* `chiralSusceptibilityDiff e θ` is the `θ`-dependent difference of the
     **chiral susceptibility** (response of the chiral condensate `⟨ψ̄ ψ⟩` to the fermion mass `m_f`),
     NOT the topological susceptibility `∂²ℰ / ∂θ²`.
3. **Exact First-Order Curvature Shift of the Effective Bosonized Potential & Dashen Threshold
   (`SchwingerBosonMassShift.lean`):**
   - For `V_bos(m_γ, m_f, θ; φ) = (1/2) m_γ² φ² - m_f (m_γ e^γ / (2π)) cos(2√π φ - θ)`, proves
     uniqueness of the global minimizer `φ_*` below the Dashen threshold `|m_f| < m_γ / (2 e^γ)`,
     proves `HasDerivAt (fun m_f => bosonVacuumField m_γ m_f θ) (e^γ sin θ / (m_γ √π)) 0` (with
     `φ_* = 0` identically at `θ = 0, π`), proves the exact first-order curvature coefficient
     `HasDerivAt (fun m_f => bosonMassSq m_γ m_f θ) (2 m_γ e^γ cos θ) 0` (matching
     `4π · infVolScalarCondensate e θ`), and proves exact equivalence with the Dashen semiclassical
     CP-breaking instability threshold at `θ = π` (`V_bos''(0; π) < 0 ↔ m_f / |e| > 1 / (2 e^γ √π)`).
   - *Explicit scope note:* `2 m_γ e^γ cos θ` is the exact first-order shift of the mass-squared
     curvature from the second derivative of the effective cosine potential `V_bos`; determining the
     physical particle mass requires locating the pole of the full two-point function in a
     non-perturbatively constructed massive `QED₂` Hilbert space, which remains open.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-- **Master Theorem — Infinite-Volume Small-Mass `QED₂` Perturbation:**
for every aspect ratio `L₁, L₂ > 0`, couplings `e, e' ≠ 0`, vacuum angle `θ ∈ ℝ`, UV cutoff `ε > 0`,
and fermion mass `m_f > 0`:
1. Exact finite-volume `m_f = 0` free-energy density derivative `finiteVolEnergySlope`, converging
   as `s → ∞` (in the order `∂_{m_f}|_0` at fixed volume first, then `s → ∞`) to
   `-(m_γ e^γ / (2π)) cos θ = schwingerChiralCondensate e θ`, minimized at `θ = 0` and maximized
   at `θ = π` for `m_f > 0`.
2. IR integrability of `G_conn(e, θ, ·)` on `{|x| ≥ ε}`, exact logarithmic UV divergence
   `∫_{|x| ≥ ε} G_conn(e, θ, x) d²x = (1 / π) log(1 / (m_γ ε)) + O(1) → +∞`, global `ℝ²`
   integrability of `G_conn(e, θ, ·) - G_conn(e, 0, ·)` with zero UV cutoff, exact `e`-independent
   chiral susceptibility difference `chiralSusceptibilityDiff e θ = adamUniversalConstant * sin² θ`,
   and certified rational bounds `2 < I_{K₀} < 12`, `3 / 10 < I_{K₀} / (2π) < 2`,
   `1 / 10 < adamUniversalConstant < 3 / 2`.
3. Exact first-order derivatives at `m_f = 0` of `bosonVacuumField` and `bosonMassSq` in the
   effective bosonized potential `V_bos`, matching `4π · infVolScalarCondensate e θ`, and exact
   equivalence with the Dashen semiclassical CP-breaking threshold at `θ = π`. -/
theorem massive_qed2_perturbation_master {L₁ L₂ e e' ε m_f : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0) (he' : e' ≠ 0) (hε : 0 < ε) (hm_f : 0 < m_f)
    (θ : ℝ) :
    -- (1) Finite-volume `m_f = 0` energy-density derivative, `s → ∞` limit, & `θ`-extrema
    (HasDerivAt (finiteVolFreeEnergyDensity L₁ L₂ e θ) (finiteVolEnergySlope L₁ L₂ e θ) 0 ∧
      Tendsto (fun s : ℝ => finiteVolEnergySlope (s * L₁) (s * L₂) e θ)
        atTop (nhds (-(schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) *
          Real.cos θ)) ∧
      schwingerVacEnergyPert e m_f 0 ≤ schwingerVacEnergyPert e m_f θ ∧
      schwingerVacEnergyPert e m_f θ ≤ schwingerVacEnergyPert e m_f Real.pi) ∧
    -- (2) IR integrability, `(1 / π) log(1 / (m_γ ε))` UV divergence, & UV-finite `e`-independent
    --     chiral susceptibility difference with certified rational bounds
    (IntegrableOn (infVolScalarConnectedTwoPt e θ) (uvCutoffSet ε) volume ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / schwingerMass e →
        |(∫ x in uvCutoffSet δ, infVolScalarConnectedTwoPt e θ x) -
            (1 / Real.pi) * Real.log (1 / (schwingerMass e * δ))| ≤ C) ∧
      Tendsto (fun δ : ℝ => ∫ x in uvCutoffSet δ, infVolScalarConnectedTwoPt e θ x)
        (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Integrable (fun x : ℝ × ℝ =>
        infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x) volume ∧
      chiralSusceptibilityDiff e θ = adamUniversalConstant * Real.sin θ ^ 2 ∧
      chiralSusceptibilityDiff e θ = chiralSusceptibilityDiff e' θ ∧
      (2 : ℝ) < adamUniversalIntegral ∧ adamUniversalIntegral < 12 ∧
      (3 / 10 : ℝ) < adamRadialIntegral ∧ adamRadialIntegral < 2 ∧
      (1 / 10 : ℝ) < adamUniversalConstant ∧ adamUniversalConstant < 3 / 2) ∧
    -- (3) Exact first-order bosonized vacuum shift, curvature shift `2 m_γ e^γ cos θ`, & Dashen threshold
    (HasDerivAt (fun m : ℝ => bosonVacuumField (schwingerMass e) m θ)
        (Real.exp Real.eulerMascheroniConstant * Real.sin θ / (schwingerMass e * Real.sqrt Real.pi)) 0 ∧
      HasDerivAt (fun m : ℝ => bosonMassSq (schwingerMass e) m θ)
        (2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos θ) 0 ∧
      2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos θ =
        4 * Real.pi * infVolScalarCondensate e θ ∧
      (bosonizedPotentialDeriv2 (schwingerMass e) m_f Real.pi 0 < 0 ↔
        1 / (2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi) < m_f / |e|)) := by
  have hm := schwingerMass_pos he
  have h1_ext := infVolFirstOrderVacEnergy_extrema he hm_f θ
  have h2_ir := (integrableOn_infVolScalarConnectedTwoPt_uvCutoff he θ hε).2.2
  have h2_sum := chiralSusceptibilityDiff_summary he he' m_f θ
  have hI := adamUniversalIntegral_bounds
  have hR := adamRadialIntegral_bounds
  have h3_match := bosonMassSq_firstOrder_condensate_match he θ
  have h3_dash := dashen_instability_threshold_iff he m_f
  refine ⟨⟨hasDerivAt_finiteVolFreeEnergyDensity_zero hL₁ hL₂ he θ,
      tendsto_finiteVolEnergySlope_atTop hL₁ hL₂ he θ, h1_ext.1, h1_ext.2.1⟩,
    ⟨h2_ir, exists_bound_uvCutoff_integral_sub_log he θ, tendsto_uvCutoff_integral_atTop he θ,
      integrable_infVolScalarConnectedTwoPt_sub_zero he θ,
      chiralSusceptibilityDiff_eq he θ, h2_sum.1, hI.1, hI.2, hR.1, hR.2, h2_sum.2.1, h2_sum.2.2.1⟩,
    ⟨hasDerivAt_bosonVacuumField_zero hm θ, hasDerivAt_bosonMassSq_zero hm θ,
      h3_match.1, h3_dash.1.trans h3_dash.2.1⟩⟩

/-- **Concrete Non-Vacuous Benchmark Witnesses (`e = 1, 2`, `L₁ = 1, L₂ = 2`, `θ = 0, π/2, π`, `m_f = 1/10`):**
verifies non-vacuity of every headline theorem: strict separation of `θ = 0` vs `θ = π` vacuum
energy density, `e = 1` vs `e = 2` equality and strict positivity of `chiralSusceptibilityDiff`
at `θ = π / 2`, certified rational bounds on `I_{K₀}` and `adamUniversalConstant`, exact
vanishing `bosonVacuumField (schwingerMass 1) (1 / 10) 0 = 0`, positive vs negative curvature
shift at `θ = 0` vs `θ = π`, and super-threshold Dashen instability at `e = 1, m_f = 1`. -/
theorem massiveQED2Perturbation_nonvacuity_benchmarks :
    HasDerivAt (finiteVolFreeEnergyDensity 1 2 1 0) (finiteVolEnergySlope 1 2 1 0) 0 ∧
    finiteVolEnergySlope 1 2 1 0 < 0 ∧
    0 < finiteVolEnergySlope 1 2 1 Real.pi ∧
    schwingerVacEnergyPert 1 (1 / 10) 0 < schwingerVacEnergyPert 1 (1 / 10) Real.pi ∧
    chiralSusceptibilityDiff 1 (Real.pi / 2) = chiralSusceptibilityDiff 2 (Real.pi / 2) ∧
    0 < chiralSusceptibilityDiff 1 (Real.pi / 2) ∧
    chiralSusceptibilityDiff 1 0 = 0 ∧
    (2 : ℝ) < adamUniversalIntegral ∧ adamUniversalIntegral < 12 ∧
    (3 / 10 : ℝ) < adamRadialIntegral ∧ adamRadialIntegral < 2 ∧
    (1 / 10 : ℝ) < adamUniversalConstant ∧ adamUniversalConstant < 3 / 2 ∧
    bosonVacuumField (schwingerMass 1) (1 / 10) 0 = 0 ∧
    bosonVacuumField (schwingerMass 1) (1 / 10) Real.pi = 0 ∧
    bosonMassSq (schwingerMass 1) (1 / 10) Real.pi < bosonMassSq (schwingerMass 1) (1 / 10) 0 ∧
    bosonizedPotentialDeriv2 (schwingerMass 1) 1 Real.pi 0 < 0 := by
  have hL1 : (0 : ℝ) < 1 := zero_lt_one
  have hL2 : (0 : ℝ) < 2 := two_pos
  have h1_ext := finiteVolEnergySlope_extrema hL1 hL2 1 0
  have hv_ext := infVolFirstOrderVacEnergy_extrema one_ne_zero (by norm_num : (0 : ℝ) < 1 / 10) Real.pi
  have hcs := chiralSusceptibilityDiff_summary one_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (1 / 10) (Real.pi / 2)
  have hI := adamUniversalIntegral_bounds
  have hR := adamRadialIntegral_bounds
  have hm1 : 0 < schwingerMass 1 := schwingerMass_pos one_ne_zero
  have hsub10 : |(1 / 10 : ℝ)| < dashenThresholdMass (schwingerMass 1) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    unfold dashenThresholdMass schwingerMass
    rw [abs_one, lt_div_iff₀ (by positivity)]
    have hrt : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_d2]
    have hg : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have he1 : Real.exp Real.eulerMascheroniConstant < 2 := by
      have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp (2 / 3) := Real.exp_lt_exp.mpr hg
      have h2 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have he2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos 1]
      have hcube : Real.exp (2 / 3) ^ 3 < 2 ^ 3 := by linarith
      have hlt2 : Real.exp (2 / 3) < 2 := by
        by_contra hge; push Not at hge
        have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
        linarith
      linarith
    have hmul : (1 / 10 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) < 2 / 5 := by linarith
    have hinv : (1 / 2 : ℝ) < 1 / Real.sqrt Real.pi := by
      rw [one_div_lt_one_div two_pos (Real.sqrt_pos.mpr Real.pi_pos)]; exact hrt
    linarith
  have hvac := bosonVacuumField_special_zero hm1 hsub10 0
  have hmsq := bosonMassSq_special hm1 hsub10 0
  have hdash1 : bosonizedPotentialDeriv2 (schwingerMass 1) 1 Real.pi 0 < 0 := by
    rw [(dashen_instability_threshold_iff one_ne_zero 1).1]
    unfold dashenThresholdMass schwingerMass
    rw [abs_one, div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
      Real.one_lt_exp_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hrt : (1 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
    have hinv : 1 / Real.sqrt Real.pi < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)]; exact hrt
    linarith
  refine ⟨hasDerivAt_finiteVolFreeEnergyDensity_zero hL1 hL2 one_ne_zero 0,
    h1_ext.2.2.1, h1_ext.2.2.2.1, lt_trans hv_ext.2.2.1 hv_ext.2.2.2.1,
    hcs.1, hcs.2.2.2.1.mpr (by simp),
    by rw [chiralSusceptibilityDiff_eq one_ne_zero 0, Real.sin_zero]; ring,
    hI.1, hI.2, hR.1, hR.2, hcs.2.1, hcs.2.2.1,
    hvac.2.1, hvac.2.2, ?_, hdash1⟩
  rw [hmsq.2.1, hmsq.2.2]
  have hpos : 0 < 2 * (1 / 10 : ℝ) * schwingerMass 1 * Real.exp Real.eulerMascheroniConstant := by
    positivity
  linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
