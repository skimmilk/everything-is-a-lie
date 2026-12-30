/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.ChiralCondensateLimit
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.LandauQ2RectSlater

/-!
# Infinite-Volume 2D Schwinger (`QED₂`) Chiral Condensate & General-`(L₁, L₂)` `Q = +2` Landau Zero Modes

Master entry module for `SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate`, proving:

1. **Exact Infinite-Volume Limit of the Finite-Volume Sachs–Wipf Chiral Condensate
   (`LatticePartialFractions.lean`, `HarmonicHypotAsymp.lean`, `ChiralCondensateLimit.lean`):**
   starting directly from the derived finite-volume formula
   `chiralCondDensity L₁ L₂ e = exp(-2π²/(e² L₁ L₂)) · (η(i L₂/L₁)² / L₁) · exp(2 e² K(L₁, L₂, e))`
   (order of limits: **massless limit `m_f = 0` taken first, then infinite-volume scaling
   `(s L₁, s L₂)` as `s → ∞`**):
   - proves that the absent `k = (0, 0)` mode in `K` cancels `exp(-2π²/(e² L₁ L₂))` identically
     and the `k₁ ≠ 0` exponential modes cancel `η(i L₂ / L₁)²` identically at every finite volume
     (`chiralCondDensity_eq_exact_cancellation`);
   - proves for every fixed aspect ratio `L₁, L₂ > 0` and every coupling `e ≠ 0` that
     `chiralCondDensity (s L₁) (s L₂) e → m_γ e^γ / (4π)` (strictly independent of `L₂ / L₁`,
     where `m_γ = |e| / √π` and `γ = Real.eulerMascheroniConstant`);
   - deduces the exact infinite-volume limits of both chiral condensates
     `⟨ψ̄_L ψ_R⟩_θ → e^{iθ} m_γ e^γ / (4π)`, `⟨ψ̄_R ψ_L⟩_θ → e^{-iθ} m_γ e^γ / (4π)`, and the
     scalar condensate `⟨ψ̄ ψ⟩_θ = ⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ → (m_γ e^γ / (2π)) cos θ`.
2. **General-`(L₁, L₂)` Continuum `Q = +2` Landau Zero Modes (`LandauQ2RectModes.lean`,
   `LandauQ2RectSlater.lean`):**
   generalizes the physical `Q = +2` continuum Dirac Landau zero modes from `L₁ = L₂ = 1`
   (`FluxTwoSlaterDet.lean`) to EVERY rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`), proving
   the exact continuum Dirac zero-mode PDE `(∂₀ + i ∂₁ + 4π x₀ / (L₁ L₂)) ψ = 0`, exact
   `L²([0, L₁] × [0, L₂])` orthonormality for all flat holonomies `α ∈ ℝ²` (with shifts
   `(α₁ L₁ / 2, α₂ L₂ / 2)`), double-integral Slater determinant normalization `= 2`, Pauli
   exclusion at coincidence `x = y`, strict positivity at `(0, 0)` vs `(0, L₂ / 2)`, and full
   instantiation of `qed2ChiralTwoPtPlus L₁ L₂ e θ` for all `L₁, L₂ > 0`.

**Explicit Scope Note:** The infinite-volume condensate limits are proved in the exact order
`m_f = 0` first, then `s → ∞`. The infinite-volume clustering limit of the `Q = +2` two-point
correlator `qed2ChiralTwoPtPlus` at large spatial separation is left for future work and is not
claimed here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- **Master Theorem — Infinite-Volume 2D Schwinger (`QED₂`) Chiral & Scalar Condensates and
General-`(L₁, L₂)` Continuum `Q = +2` Landau Zero-Mode Instantiation:**
for every rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`), coupling `e ≠ 0`, vacuum angle `θ ∈ ℝ`,
flat holonomy `α ∈ ℝ²`, and points `x, y ∈ ℝ²` (order of limits: `m_f = 0` first, then `s → ∞`):
1. `chiralCondDensity (s L₁) (s L₂) e → m_γ e^γ / (4π) > 0`, strictly independent of `L₂ / L₁`;
2. `⟨ψ̄_L ψ_R⟩_θ(s L₁, s L₂) → e^{iθ} m_γ e^γ / (4π)` and
   `⟨ψ̄_R ψ_L⟩_θ(s L₁, s L₂) → e^{-iθ} m_γ e^γ / (4π)`;
3. `⟨ψ̄ ψ⟩_θ(s L₁, s L₂) = ⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ → (m_γ e^γ / (2π)) cos θ`;
4. `(landauQ2HolModeRect0 L₁ L₂ α, landauQ2HolModeRect1 L₁ L₂ α)` is `L²([0, L₁] × [0, L₂])`-
   orthonormal, satisfies `∫∫ slaterDet2Avg = 2`, obeys Pauli exclusion at `x = y`, and gives
   strict positivity and `θ = π/2 ≠ θ = 0` separation of `qed2ChiralTwoPtPlus` at `(0, 0)` vs
   `(0, L₂ / 2)`. -/
theorem schwinger_infiniteVolumeCondensate_master {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) (α x y : ℝ × ℝ) :
    -- (1) Strict positivity & aspect-ratio-independent infinite-volume condensate density `m_γ e^γ / (4π)`
    (0 < schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) ∧
      Tendsto (fun s : ℝ => chiralCondDensity (s * L₁) (s * L₂) e)
        atTop (nhds (schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi)))) ∧
    -- (2) Exact infinite-volume limits of both chiral condensates and scalar condensate `⟨ψ̄ ψ⟩_θ`
    (Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ)
        atTop (nhds (Complex.exp (Complex.I * (θ : ℂ)) *
          ((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ))) ∧
      Tendsto (fun s : ℝ => qed2ChiralCondMinus (s * L₁) (s * L₂) e θ)
        atTop (nhds (Complex.exp (-(Complex.I * (θ : ℂ))) *
          ((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ))) ∧
      Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ +
          qed2ChiralCondMinus (s * L₁) (s * L₂) e θ)
        atTop (nhds (((schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) *
          Real.cos θ : ℝ) : ℂ)))) ∧
    -- (3) Exact `L²([0, L₁] × [0, L₂])` orthonormality of general-`(L₁, L₂)` `Q = +2` Landau zero modes
    ((∫ u in torusRect L₁ L₂, ‖landauQ2HolModeRect0 L₁ L₂ α u‖ ^ 2 = 1) ∧
      (∫ u in torusRect L₁ L₂, ‖landauQ2HolModeRect1 L₁ L₂ α u‖ ^ 2 = 1) ∧
      (∫ u in torusRect L₁ L₂, conj (landauQ2HolModeRect0 L₁ L₂ α u) *
        landauQ2HolModeRect1 L₁ L₂ α u = 0)) ∧
    -- (4) Double-integral normalization `= 2`, Pauli exclusion, & `qed2ChiralTwoPtPlus` instantiation
    ((∫ u in torusRect L₁ L₂, ∫ v in torusRect L₁ L₂,
        slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) u v) = 2 ∧
      qed2ChiralTwoPtPlus L₁ L₂ e θ (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x x = 0 ∧
      qed2ChiralTwoPtPlus L₁ L₂ e θ (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
        Complex.exp (2 * Complex.I * (θ : ℂ)) *
          (chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y : ℂ) ∧
      0 < slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) (0, 0) (0, L₂ / 2) ∧
      qed2ChiralTwoPtPlus L₁ L₂ e (Real.pi / 2) (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂)
        (0, 0) (0, L₂ / 2) ≠
      qed2ChiralTwoPtPlus L₁ L₂ e 0 (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂)
        (0, 0) (0, L₂ / 2)) := by
  have horth := landauQ2HolModesRect_orthonormal_L2 hL₁ hL₂ α
  have h2pt := qed2ChiralTwoPtPlus_landauQ2HolRect hL₁ hL₂ e θ x y
  exact ⟨⟨infiniteVolumeChiralCondensate_pos he, tendsto_chiralCondDensity_atTop hL₁ hL₂ he⟩,
    ⟨tendsto_qed2ChiralCondPlus_atTop hL₁ hL₂ he θ,
      tendsto_qed2ChiralCondMinus_atTop hL₁ hL₂ he θ,
      tendsto_qed2ScalarCondensate_atTop hL₁ hL₂ he θ⟩,
    horth,
    ⟨h2pt.1, h2pt.2.1, h2pt.2.2.1,
      slaterDet2Avg_landauQ2HolRect_separated_pos hL₁ hL₂, h2pt.2.2.2.2⟩⟩

/-- **Concrete Non-Vacuous Benchmark Witnesses (`e = 1`, `L₁ = L₂ = 1` & asymmetric `L₁ = 1, L₂ = 2`,
`θ = 0, π/2, π`):**
verifies strict positivity of `m_γ e^γ / (4π)`, exact infinite-volume chiral and scalar condensate
limits at `θ = 0` (`→ m_γ e^γ / (2π)`), `θ = π/2` (`→ 0`), and `θ = π` (`→ -m_γ e^γ / (2π)`),
aspect-ratio independence (`1 × 1` vs `1 × 2`), exact agreement of `landauQ2HolModeRect` with
`FluxTwoSlaterDet` at `L₁ = L₂ = 1`, and full `Q = +2` Landau instantiation on the asymmetric
torus `T²(1, 2)`. -/
theorem infiniteVolumeCondensate_nonvacuity_benchmarks :
    0 < schwingerMass 1 * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi) ∧
    Tendsto (fun s : ℝ => chiralCondDensity (s * 1) (s * 1) 1)
      atTop (nhds (schwingerMass 1 * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi))) ∧
    Tendsto (fun s : ℝ => chiralCondDensity (s * 1) (s * 2) 1)
      atTop (nhds (schwingerMass 1 * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi))) ∧
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * 1) (s * 1) 1 0 +
        qed2ChiralCondMinus (s * 1) (s * 1) 1 0)
      atTop (nhds (((schwingerMass 1 * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) : ℝ) : ℂ))) ∧
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * 1) (s * 1) 1 (Real.pi / 2) +
        qed2ChiralCondMinus (s * 1) (s * 1) 1 (Real.pi / 2))
      atTop (nhds (0 : ℂ)) ∧
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * 1) (s * 1) 1 Real.pi +
        qed2ChiralCondMinus (s * 1) (s * 1) 1 Real.pi)
      atTop (nhds (((-(schwingerMass 1 * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) : ℝ) : ℂ))) ∧
    (∀ α x, landauQ2HolModeRect0 1 1 α x = landauQ2HolMode0 α x ∧
      landauQ2HolModeRect1 1 1 α x = landauQ2HolMode1 α x) ∧
    (∫ u in torusRect 1 2, ∫ v in torusRect 1 2,
      slaterDet2Avg (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2) u v) = 2 ∧
    qed2ChiralTwoPtPlus 1 2 1 0 (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2) (0, 0) (0, 0) = 0 ∧
    qed2ChiralTwoPtPlus 1 2 1 (Real.pi / 2) (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2)
      (0, 0) (0, 1) ≠
    qed2ChiralTwoPtPlus 1 2 1 0 (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2)
      (0, 0) (0, 1) := by
  have h12 := qed2ChiralTwoPtPlus_landauQ2HolRect zero_lt_one (by norm_num : (0 : ℝ) < 2) 1 0 (0, 0) (0, 1)
  have hsc0 := tendsto_qed2ScalarCondensate_atTop zero_lt_one zero_lt_one one_ne_zero 0
  have hsc_half := tendsto_qed2ScalarCondensate_atTop zero_lt_one zero_lt_one one_ne_zero (Real.pi / 2)
  have hsc_pi := tendsto_qed2ScalarCondensate_atTop zero_lt_one zero_lt_one one_ne_zero Real.pi
  rw [Real.cos_zero, mul_one] at hsc0
  rw [Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero] at hsc_half
  rw [Real.cos_pi, mul_neg_one] at hsc_pi
  have hsep12 : qed2ChiralTwoPtPlus 1 2 1 (Real.pi / 2) (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2)
        (0, 0) (0, 1) ≠
      qed2ChiralTwoPtPlus 1 2 1 0 (landauQ2HolModeRect0 1 2) (landauQ2HolModeRect1 1 2)
        (0, 0) (0, 1) := by
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using h12.2.2.2.2
  exact ⟨infiniteVolumeChiralCondensate_pos one_ne_zero,
    tendsto_chiralCondDensity_atTop zero_lt_one zero_lt_one one_ne_zero,
    tendsto_chiralCondDensity_atTop zero_lt_one (by norm_num) one_ne_zero,
    hsc0, hsc_half, hsc_pi,
    landauQ2HolModeRect_unit,
    h12.1, h12.2.1, hsep12⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
