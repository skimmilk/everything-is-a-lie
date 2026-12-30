/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.TorusFluxGaugeIntegral

/-!
# Massless & First-Order Massive 2D Schwinger Model (`QED₂`): Gauge-Integrated Torus Partition Function & `θ`-Vacua

Master entry module for `SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral`, deriving the
gauge-integrated massless `QED₂` torus partition function, exact finite-volume Sachs–Wipf chiral
condensate density with `θ`-selection rules, and exact fixed-volume `O(m_f)` instanton breaking on
the rectangular Euclidean 2-torus `T²(L₁, L₂)` (`L₁, L₂ > 0`, area `A = L₁ L₂`, `τ = i L₂ / L₁`).

## Explicit Regularization & Scope Summary
1. **Derived from first principles (zero hand-typed tables):**
   - **Twisted Dirac spectrum & large-gauge invariance (`TorusDiracSpectrum.lean`):** exact
     `L²([0, L₁] × [0, L₂])`-orthonormal discrete Fourier chiral spinor basis, exact eigenvalues
     `λ_{m, n}(a) = (2π/L₁)(m + ν₁ + α₁) + i (2π/L₂)(n + ν₂ + α₂)`, unitary large-gauge
     intertwining under `a_μ ↦ a_μ + 2π p_μ / (e L_μ)`, and exact zero-mode criterion.
   - **Flat-connection determinant derivation & Parseval integrals (`JacobiTripleProduct.lean`,
     `JacobiThetaRect.lean`, `FlatSpectralRatio.lean`, `FlatConnectionDet2D.lean`):** derives
     `detFlat(ν, α) = exp(-2π ρ (ν₁ + α₁)²) |ϑ₁((ν₂ + α₂) + iρ (ν₁ + α₁) | iρ) / η(iρ)|²`
     as the exact iterated finite-mode spectral-ratio limit (inner `n ∈ [-M, M]` via Euler's sine
     product, outer `m ∈ [-N, N]`) times the exact local gauge-restoring Schwinger counterterm
     `exp(-2π ρ ((ν₁ + α₁)² - (ν₁⁰ + α₁⁰)²))`, proves modular `S`-invariance (`L₁ ↔ L₂`), proves
     exact single-holonomy Parseval evaluation (recovering `ϑ₃(0 | 2i L₂/L₁) / |η(i L₂/L₁)|²` at
     `ν₁ + α₁ = 1/2`), and proves `∫_{[0,1]²} detFlat = 1 / (√(2 L₂/L₁) |η(i L₂/L₁)|²) > 0`,
     strictly independent of spin structure `ν`.
   - **Oscillating transverse modes & exact zero-mode exponential integral
     (`OscillatingModeMeasure.lean`, `OscillatingModeExpectation.lean`):** constructs the
     rectangular-torus Maxwell and massive-photon (`m_γ = |e| / √π`) Gaussian product probability
     measures, proves the exact single-mode determinant tilt shifting variance from `λ_k⁻²` to
     `(λ_k (λ_k + e²/π))⁻¹`, identifies `schwingerMeasureRect 1 1 e` with the continuum
     `L²`-martingale tilted measure `qed2TiltedMeasure e he`, proves 2D UV finiteness of
     `K(L₁, L₂, e) = (1 / A) ∑'_{k ≠ 0} (λ_k (λ_k + e²/π))⁻¹ > 0`, and derives the exact continuum
     `L²` zero-mode expectation `𝔼[e^{±2eφ(x)}] = exp(2 e² K(L₁, L₂, e))` (and exact two-point
     expectation `exp(4 e² (K + G(x - y)))`) directly as integrals under `schwingerMeasureRect`.
   - **Flux-sector Maxwell action & spectral-zeta primed Landau determinant
     (`TorusFluxGaugeIntegral.lean`):** proves `L²([0, L₁] × [0, L₂])` orthogonality yielding
     `S_M(Q) = 2π² Q² / (e² A)`, derives `det'_ζ(D_Q) = (A / (2 |Q|))^{|Q|/2}` from
     `ζ_Q(s) = |Q| (4π |Q| / A)^{-s} ζ_R(s)` via `riemannZeta_zero` and `deriv_riemannZeta_zero`,
     and derives the exact Sachs–Wipf finite-volume chiral condensate density
     `e^{-2π²/(e²A)} (η(i L₂/L₁)² / L₁) e^{2e²K}` (`chiralCondDensity_eq_sachs_wipf`).
2. **Explicit scope boundaries:**
   - The `Q = 0` massless partition function, the `Q = ±1` finite-volume chiral condensate density
     `⟨ψ̄_L(x) ψ_R(x)⟩_θ`, and the fixed-volume first mass derivative `∂_{m_f}|_{m_f = 0} Z`
     include all three Hodge sectors (flux `Q`, flat holonomy `α`, and the full oscillating-mode
     integral `𝔼[e^{±2eφ(x)}] = exp(2 e² K)`).
   - The `Q = +2` two-point algebraic statements (`qed2ChiralTwoPtPlus`, `chiralTwoPtDensity`,
     Pauli vanishing at `x = y`, and the `e^{2iθ}` phase law) are stated for arbitrary functions
     `χ₁, χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ` (with double-integral normalization `∫∫ slaterDet2Avg = 2`
     proved for any jointly continuous `L²([0, L₁] × [0, L₂])`-orthonormal family), while the
     physical continuum `Q = +2` Dirac Landau zero-mode instantiation `(landauQ2HolMode0,
     landauQ2HolMode1)` is proved on the unit square torus `L₁ = L₂ = 1` (`FluxTwoSlaterDet.lean`).
   - At finite fermion mass `m_f ≠ 0`, `qed2LeadingSectorPartition` keeps only the lowest zero-mode
     power `m_f^{|Q|}` in each `|Q| ≥ 2` sector (omitting `O(m_f²)` perturbative insertions in
     `Q = 0` and multi-point oscillating correlations in `|Q| ≥ 2`); accordingly, `θ`-breaking by
     `m_f` (`massive_qed2_first_order_theta_breaking`) is stated **strictly as a fixed-volume
     derivative at `m_f = 0`** and does not claim finite-`m_f` or infinite-volume validity.
   - The infinite-volume limit `chiralCondDensity L₁ L₂ e → (m_γ e^γ) / (4π)` as `L₁, L₂ → ∞`
     (which requires Kronecker's first limit formula for `2 e² K`) is left as future work and is
     not claimed here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

noncomputable section

/-! ### 1. Massless Zero-Mode Selection & Exact `θ`-Independence of `Z_{QED₂}(m_f = 0)` -/

/-- **Theorem 1 — Massless Zero-Mode Selection & Exact `θ`-Independence of `Z_{QED₂}`:**
at `m_f = 0`, every nonzero flux sector `Q ≠ 0` vanishes identically (`leadingSectorWeight = 0`),
so `Z_{QED₂}(L₁, L₂, e, θ, 0)` collapses strictly to `Q = 0`, equals the spin-structure-independent
flat-connection integral `flatPartitionRect L₁ L₂ > 0`, is strictly independent of `θ`, and is
invariant under modular `S`-exchange `L₁ ↔ L₂`. -/
theorem massless_qed2_partition_theta_independent {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) (θ : ℝ) :
    (∀ Q : ℤ, Q ≠ 0 → leadingSectorWeight L₁ L₂ e 0 Q = 0) ∧
    qed2LeadingSectorPartition L₁ L₂ e θ 0 = (flatPartitionRect L₁ L₂ : ℂ) ∧
    qed2LeadingSectorPartition L₁ L₂ e θ 0 = ((∫ α in unitSquare, detFlat L₁ L₂ ν α : ℝ) : ℂ) ∧
    qed2LeadingSectorPartition L₁ L₂ e θ 0 = qed2LeadingSectorPartition L₁ L₂ e 0 0 ∧
    0 < (qed2LeadingSectorPartition L₁ L₂ e θ 0).re ∧
    qed2LeadingSectorPartition L₁ L₂ e θ 0 = qed2LeadingSectorPartition L₂ L₁ e θ 0 := by
  have hQ0 : ∀ Q : ℤ, Q ≠ 0 → leadingSectorWeight L₁ L₂ e 0 Q = 0 := fun Q hQ => by
    unfold leadingSectorWeight
    rw [if_neg hQ]
    split_ifs
    · ring
    · rw [zero_pow (Int.natAbs_ne_zero.mpr hQ), mul_zero, zero_mul]
  have hZ : ∀ θ' : ℝ, qed2LeadingSectorPartition L₁ L₂ e θ' 0 = (flatPartitionRect L₁ L₂ : ℂ) := fun θ' => by
    unfold qed2LeadingSectorPartition
    rw [tsum_eq_single (0 : ℤ) (fun Q hQ => by rw [hQ0 Q hQ, Complex.ofReal_zero, mul_zero])]
    simp [leadingSectorWeight]
  have hZ_swap : qed2LeadingSectorPartition L₂ L₁ e θ 0 = (flatPartitionRect L₂ L₁ : ℂ) := by
    unfold qed2LeadingSectorPartition
    rw [tsum_eq_single (0 : ℤ) (fun Q hQ => by
      have h0 : leadingSectorWeight L₂ L₁ e 0 Q = 0 := by
        unfold leadingSectorWeight; rw [if_neg hQ]; split_ifs
        · ring
        · rw [zero_pow (Int.natAbs_ne_zero.mpr hQ), mul_zero, zero_mul]
      rw [h0, Complex.ofReal_zero, mul_zero])]
    simp [leadingSectorWeight]
  refine ⟨hQ0, hZ θ, ?_, ?_, ?_, ?_⟩
  · rw [hZ θ, flatPartitionRect_eq_setIntegral hL₁ hL₂ ν]
  · rw [hZ θ, hZ 0]
  · rw [hZ θ, Complex.ofReal_re]; exact flatPartitionRect_pos hL₁ hL₂
  · rw [hZ θ, hZ_swap, flatPartitionRect_modular_S hL₁ hL₂]

/-! ### 2. Exact Finite-Volume Sachs–Wipf Chiral Condensate Density, `θ`-Phases & Two-Point Correlator -/

/-- **Theorem 2 — Exact Chiral Condensate Density `⟨ψ̄_L(x) ψ_R(x)⟩_θ`, `2π`-Periodicity &
Two-Point Correlator:**
in the massless theory on `T²(L₁, L₂)` including all three Hodge sectors (`Q`, `α`, `φ`):
- `⟨ψ̄_L(x) ψ_R(x)⟩_θ = e^{iθ} C_dens(L₁, L₂, e)` (`Q = +1` alone) and
  `⟨ψ̄_R(x) ψ_L(x)⟩_θ = e^{-iθ} C_dens(L₁, L₂, e)` (`Q = -1` alone), where
  `C_dens = e^{-2π²/(e²A)} (η(i L₂/L₁)² / L₁) e^{2e²K} > 0`;
- total chiral condensate density equals `2 cos(θ) C_dens(L₁, L₂, e)`, with exact `2π`-periodicity
  and `θ = π` sign flip;
- opposite-chirality product `⟨ψ̄_L ψ_R⟩_θ ⟨ψ̄_R ψ_L⟩_θ = C_dens(L₁, L₂, e)²` is strictly
  `θ`-independent;
- same-chirality two-point expectation `⟨(ψ̄_L ψ_R)(x)(ψ̄_L ψ_R)(y)⟩_θ = e^{2iθ} C₂(χ₁, χ₂; x, y)`
  (`Q = +2` alone, stated for arbitrary functions `χ₁, χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ`, with the
  physical continuum `Q = +2` Dirac Landau zero modes instantiated at `L₁ = L₂ = 1` in
  `FluxTwoSlaterDet.lean` and `fullTorusGaugeIntegral_nonvacuity_benchmarks`) vanishes identically
  at coincidence `x = y` by Pauli exclusion, flips sign at `θ = π/2`, and is strictly nonzero with
  `θ = π/2 ≠ θ = 0` wherever `0 < slaterDet2Avg χ₁ χ₂ x y`. -/
theorem massless_qed2_chiral_condensate_theta {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) :
    0 < chiralCondDensity L₁ L₂ e ∧
    0 ≤ chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y ∧
    qed2ChiralCondPlus L₁ L₂ e θ = Complex.exp (Complex.I * (θ : ℂ)) * (chiralCondDensity L₁ L₂ e : ℂ) ∧
    qed2ChiralCondMinus L₁ L₂ e θ = Complex.exp (-(Complex.I * (θ : ℂ))) * (chiralCondDensity L₁ L₂ e : ℂ) ∧
    qed2ChiralCondPlus L₁ L₂ e θ + qed2ChiralCondMinus L₁ L₂ e θ =
      ((2 * Real.cos θ * chiralCondDensity L₁ L₂ e : ℝ) : ℂ) ∧
    qed2ChiralCondPlus L₁ L₂ e (θ + 2 * Real.pi) = qed2ChiralCondPlus L₁ L₂ e θ ∧
    qed2ChiralCondPlus L₁ L₂ e Real.pi = -qed2ChiralCondPlus L₁ L₂ e 0 ∧
    qed2ChiralCondPlus L₁ L₂ e θ * qed2ChiralCondMinus L₁ L₂ e θ =
      ((chiralCondDensity L₁ L₂ e ^ 2 : ℝ) : ℂ) ∧
    qed2ChiralTwoPtPlus L₁ L₂ e θ χ₁ χ₂ x x = 0 ∧
    qed2ChiralTwoPtPlus L₁ L₂ e θ χ₁ χ₂ x y =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y : ℂ) ∧
    qed2ChiralTwoPtPlus L₁ L₂ e (Real.pi / 2) χ₁ χ₂ x y = -qed2ChiralTwoPtPlus L₁ L₂ e 0 χ₁ χ₂ x y ∧
    (0 < slaterDet2Avg χ₁ χ₂ x y →
      qed2ChiralTwoPtPlus L₁ L₂ e (Real.pi / 2) χ₁ χ₂ x y ≠ qed2ChiralTwoPtPlus L₁ L₂ e 0 χ₁ χ₂ x y) := by
  have hZ : ∀ θ' : ℝ, qed2LeadingSectorPartition L₁ L₂ e θ' 0 = (flatPartitionRect L₁ L₂ : ℂ) :=
    fun θ' => (massless_qed2_partition_theta_independent hL₁ hL₂ (0, 0) θ').2.1
  have hp : ∀ θ' : ℝ, qed2ChiralCondPlus L₁ L₂ e θ' =
      Complex.exp (Complex.I * (θ' : ℂ)) * (chiralCondDensity L₁ L₂ e : ℂ) := fun θ' => by
    unfold qed2ChiralCondPlus chiralCondDensity
    rw [hZ θ', tsum_eq_single (1 : ℤ) (fun Q hQ => by simp [chiralPlusDensityWeight, hQ])]
    simp only [chiralPlusDensityWeight, ↓reduceIte, Int.cast_one, mul_one]
    push_cast; ring
  have hm : ∀ θ' : ℝ, qed2ChiralCondMinus L₁ L₂ e θ' =
      Complex.exp (-(Complex.I * (θ' : ℂ))) * (chiralCondDensity L₁ L₂ e : ℂ) := fun θ' => by
    unfold qed2ChiralCondMinus chiralCondDensity
    rw [hZ θ', tsum_eq_single (-1 : ℤ) (fun Q hQ => by simp [chiralMinusDensityWeight, hQ])]
    have hact : fluxMaxwellActionRect L₁ L₂ e (-1) = fluxMaxwellActionRect L₁ L₂ e 1 := by
      unfold fluxMaxwellActionRect; simp
    simp only [chiralMinusDensityWeight, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg_one,
      hact, primedDetZeta_neg]
    push_cast; ring
  have h2 : ∀ (θ' : ℝ) (u v : ℝ × ℝ), qed2ChiralTwoPtPlus L₁ L₂ e θ' χ₁ χ₂ u v =
      Complex.exp (2 * Complex.I * (θ' : ℂ)) * (chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ u v : ℂ) := fun θ' u v => by
    unfold qed2ChiralTwoPtPlus chiralTwoPtDensity
    rw [hZ θ', tsum_eq_single (2 : ℤ) (fun Q hQ => by simp [chiralTwoPtPlusWeight, hQ])]
    simp only [chiralTwoPtPlusWeight, ↓reduceIte, Int.cast_ofNat]
    have harg : Complex.I * (θ' : ℂ) * 2 = 2 * Complex.I * (θ' : ℂ) := by ring
    rw [harg]; push_cast; ring
  have hC := chiralCondDensity_pos hL₁ hL₂ e
  have hC2_nn := chiralTwoPtDensity_nonneg hL₁ hL₂ e χ₁ χ₂ x y
  refine ⟨hC, hC2_nn, hp θ, hm θ, ?_, ?_, ?_, ?_, ?_, h2 θ x y, ?_, ?_⟩
  · rw [hp θ, hm θ, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    have h2' : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
    rw [h1, h2']; ring
  · rw [hp (θ + 2 * Real.pi), hp θ]
    congr 1; push_cast
    rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  · rw [hp Real.pi, hp 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    ring
  · rw [hp θ, hm θ, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    push_cast; ring
  · rw [h2 θ x x, chiralTwoPtDensity_self, Complex.ofReal_zero, mul_zero]
  · rw [h2 (Real.pi / 2) x y, h2 0 x y, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hpi : 2 * Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]; ring
  · intro hs
    have hC2 := chiralTwoPtDensity_pos_of_slater_pos hL₁ hL₂ e hs
    rw [h2 (Real.pi / 2) x y, h2 0 x y, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hpi : 2 * Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]
    intro heq
    have h0 : (chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y : ℂ) = 0 := by linear_combination -heq / 2
    exact hC2.ne' (Complex.ofReal_eq_zero.mp h0)

/-! ### 3. Fixed-Volume First-Order Mass Derivative at `m_f = 0` (`Q = ±1` Instanton `θ`-Breaking) -/

/-- Exact fixed-volume first-order mass slope coefficient coming strictly from `Q = ±1`
(including the exact oscillating-mode zero-mode integral `oscZeroModeAvg L₁ L₂ e = exp(2 e² K)`):
`∂_{m_f}|_{m_f = 0} Z = 2 cos(θ) exp(-2π²/(e² A)) √(A / 2) exp(2 e² K(L₁, L₂, e))`. -/
def firstOrderMassSlope (L₁ L₂ e θ : ℝ) : ℝ :=
  2 * Real.cos θ * Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
    Real.sqrt (L₁ * L₂ / 2) * oscZeroModeAvg L₁ L₂ e

/-- **Exact Schwinger–Dyson Identity Relating `∂_{m_f}|_{m_f = 0} log Z` and the Chiral Condensate:**
`firstOrderMassSlope(L₁, L₂, e, θ) / Z_flat(L₁, L₂) = A · (2 cos(θ) · chiralCondDensity(L₁, L₂, e))`. -/
theorem firstOrderMassSlope_eq_area_mul_condensate {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) :
    firstOrderMassSlope L₁ L₂ e θ / flatPartitionRect L₁ L₂ =
      (L₁ * L₂) * (2 * Real.cos θ * chiralCondDensity L₁ L₂ e) := by
  unfold firstOrderMassSlope chiralCondDensity
  rw [primedDetZeta_one]
  have hA : L₁ * L₂ ≠ 0 := (mul_pos hL₁ hL₂).ne'
  have hZ : flatPartitionRect L₁ L₂ ≠ 0 := (flatPartitionRect_pos hL₁ hL₂).ne'
  field_simp [hA, hZ]

/-- Exact fixed-volume quadratic remainder decomposition of `qed2LeadingSectorPartition` for
`|m_f| ≤ 1`: separates `Q = 0`, `Q = ±1`, and `|Q| ≥ 2` with uniform bound `‖R(m_f)‖ ≤ B m_f²`. -/
theorem qed2LeadingSectorPartition_firstOrder_expansion {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m_f : ℝ, |m_f| ≤ 1 →
      ‖qed2LeadingSectorPartition L₁ L₂ e θ m_f -
        ((flatPartitionRect L₁ L₂ : ℂ) + (m_f : ℂ) * (firstOrderMassSlope L₁ L₂ e θ : ℂ))‖ ≤
        B * m_f ^ 2 := by
  set c : ℝ := 2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))
  have hc : 0 < c := by dsimp [c]; positivity
  set K : ℝ := Real.sqrt (max (L₁ * L₂ / 2) 1)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hsum_B : Summable (fun Q : ℤ => Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
    summable_instanton_gaussian_mul_pow hc hK
  refine ⟨∑' Q : ℤ, Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs,
    tsum_nonneg fun _ => by positivity, fun m_f hm => ?_⟩
  let f : ℤ → ℂ := fun Q =>
    Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (leadingSectorWeight L₁ L₂ e m_f Q : ℂ)
  let S₀ : Finset ℤ := {0, 1, -1}
  have hsplit : (∑' Q : ℤ, f Q) =
      (∑ Q ∈ S₀, f Q) + ∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q := by
    have hf_sub : Summable (fun Q : ℤ => if Q ∈ S₀ then 0 else f Q) :=
      (summable_qed2LeadingSectorPartition_terms hL₁ hL₂ he θ m_f).of_norm_bounded_eventually
        (Eventually.of_forall fun Q => by
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl)
    have hf_fin : Summable (fun Q : ℤ => if Q ∈ S₀ then f Q else 0) :=
      summable_of_ne_finset_zero (s := S₀) fun Q hQ => if_neg hQ
    have hadd := (hf_fin.tsum_add hf_sub).symm
    have hfun : (fun Q : ℤ => (if Q ∈ S₀ then f Q else 0) + (if Q ∈ S₀ then 0 else f Q)) = f :=
      funext fun Q => by by_cases h : Q ∈ S₀ <;> simp [h]
    rw [hfun] at hadd
    rw [← hadd, tsum_eq_sum (s := S₀) (fun Q hQ => if_neg hQ),
      Finset.sum_congr rfl fun Q hQ => if_pos hQ]
  have hS₀_eval : (∑ Q ∈ S₀, f Q) =
      (flatPartitionRect L₁ L₂ : ℂ) + (m_f : ℂ) * (firstOrderMassSlope L₁ L₂ e θ : ℂ) := by
    have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
    have h1m : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
    change ∑ Q ∈ insert (0 : ℤ) (insert (1 : ℤ) {-1}), f Q = _
    rw [Finset.sum_insert h01, Finset.sum_insert h1m, Finset.sum_singleton]
    have hf0 : f 0 = (flatPartitionRect L₁ L₂ : ℂ) := by simp [f, leadingSectorWeight]
    have hact_neg : fluxMaxwellActionRect L₁ L₂ e (-1) = fluxMaxwellActionRect L₁ L₂ e 1 := by
      unfold fluxMaxwellActionRect; simp
    have hdet1 : primedDetZeta (L₁ * L₂) 1 = Real.sqrt (L₁ * L₂ / 2) := primedDetZeta_one (L₁ * L₂)
    have hf1 : f 1 = Complex.exp (Complex.I * (θ : ℂ)) *
        ((Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) * m_f * Real.sqrt (L₁ * L₂ / 2) *
          oscZeroModeAvg L₁ L₂ e : ℝ) : ℂ) := by
      simp [f, leadingSectorWeight, hdet1]
    have hfm1 : f (-1) = Complex.exp (-(Complex.I * (θ : ℂ))) *
        ((Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) * m_f * Real.sqrt (L₁ * L₂ / 2) *
          oscZeroModeAvg L₁ L₂ e : ℝ) : ℂ) := by
      simp only [f, leadingSectorWeight, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_neg,
        Int.cast_one, mul_neg_one, Int.natAbs_neg, Int.natAbs_one, hact_neg,
        primedDetZeta_neg, hdet1]
    rw [hf0, hf1, hfm1]
    unfold firstOrderMassSlope
    push_cast
    rw [Complex.cos]
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    have he2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
    rw [he1, he2]; ring
  have hsub : qed2LeadingSectorPartition L₁ L₂ e θ m_f -
      ((flatPartitionRect L₁ L₂ : ℂ) + (m_f : ℂ) * (firstOrderMassSlope L₁ L₂ e θ : ℂ)) =
      ∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q := by
    change (∑' Q : ℤ, f Q) - _ = _
    rw [hsplit, hS₀_eval, add_sub_cancel_left]
  rw [hsub]
  have hterm_le : ∀ Q : ℤ, ‖if Q ∈ S₀ then 0 else f Q‖ ≤
      m_f ^ 2 * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) := fun Q => by
    split_ifs with hQ
    · rw [norm_zero]; positivity
    · have hQge2 : 2 ≤ Q.natAbs := by
        have h0 : Q ≠ 0 := fun h => hQ (by simp [S₀, h])
        have h1 : Q ≠ 1 := fun h => hQ (by simp [S₀, h])
        have hm1 : Q ≠ -1 := fun h => hQ (by simp [S₀, h])
        omega
      have hphase : ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (Complex.I * (θ : ℂ) * (Q : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.intCast_re, Complex.intCast_im]
        rw [hre, Real.exp_zero]
      dsimp [f]
      rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle := norm_leadingSectorWeight_ge2_le (e := e) hL₁ hL₂ (abs_nonneg m_f) le_rfl hQge2
      have hc_eq : -fluxMaxwellActionRect L₁ L₂ e Q = -c * (Q : ℝ) ^ 2 := by
        dsimp [fluxMaxwellActionRect, c]; ring
      rw [hc_eq, mul_pow] at hle
      have hpow : |m_f| ^ Q.natAbs ≤ m_f ^ 2 := by
        have hsplit_pow : Q.natAbs = 2 + (Q.natAbs - 2) := by omega
        rw [hsplit_pow, pow_add, sq_abs]
        exact mul_le_of_le_one_right (sq_nonneg m_f) (pow_le_one₀ (abs_nonneg m_f) hm)
      calc |leadingSectorWeight L₁ L₂ e m_f Q|
          ≤ Real.exp (-c * (Q : ℝ) ^ 2) * (|m_f| ^ Q.natAbs * K ^ Q.natAbs) := hle
        _ ≤ Real.exp (-c * (Q : ℝ) ^ 2) * (m_f ^ 2 * K ^ Q.natAbs) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hK _)) (Real.exp_pos _).le
        _ = m_f ^ 2 * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) := by ring
  have hsum_norm : Summable (fun Q : ℤ => ‖if Q ∈ S₀ then 0 else f Q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum_B.mul_left (m_f ^ 2))
  calc ‖∑' Q : ℤ, if Q ∈ S₀ then 0 else f Q‖
      ≤ ∑' Q : ℤ, ‖if Q ∈ S₀ then 0 else f Q‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' Q : ℤ, m_f ^ 2 * (Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
        hsum_norm.tsum_le_tsum hterm_le (hsum_B.mul_left (m_f ^ 2))
    _ = (∑' Q : ℤ, Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) * m_f ^ 2 := by
        rw [tsum_mul_left, mul_comm]

/-- **Theorem 3 — Fixed-Volume First-Order Mass Derivative at `m_f = 0` (`Q = ±1` Instanton `θ`-Breaking):**
at fixed torus dimensions `(L₁, L₂)` and coupling `e ≠ 0`:
1. `qed2LeadingSectorPartition L₁ L₂ e θ` has exact derivative
   `2 cos(θ) exp(-2π²/(e² A)) √(A/2) exp(2 e² K(L₁, L₂, e))` with respect to `m_f` at `m_f = 0`
   (strictly from `Q = ±1`, including the exact oscillating-mode factor `exp(2 e² K)`);
2. the derivative satisfies the exact Schwinger–Dyson identity
   `slope(θ) / Z_flat = A · (2 cos(θ) · chiralCondDensity)`;
3. the first-order mass slope flips sign identically between `θ = 0` and `θ = π`
   (`slope(π) = -slope(0) < 0 < slope(0)`), and for sufficiently small `m_f > 0` at fixed `(L₁, L₂)`,
   `(Z(θ = π, m_f)).re < (Z(θ = 0, m_f)).re`.
(Stated strictly as a fixed-volume derivative at `m_f = 0`; does not extend to finite `m_f` or
infinite volume.) -/
theorem massive_qed2_first_order_theta_breaking {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    HasDerivAt (fun m_f : ℝ => qed2LeadingSectorPartition L₁ L₂ e θ m_f) (firstOrderMassSlope L₁ L₂ e θ : ℂ) 0 ∧
    firstOrderMassSlope L₁ L₂ e θ / flatPartitionRect L₁ L₂ =
      (L₁ * L₂) * (2 * Real.cos θ * chiralCondDensity L₁ L₂ e) ∧
    firstOrderMassSlope L₁ L₂ e Real.pi = -firstOrderMassSlope L₁ L₂ e 0 ∧
    firstOrderMassSlope L₁ L₂ e Real.pi < 0 ∧
    0 < firstOrderMassSlope L₁ L₂ e 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ m_f ∈ Set.Ioo 0 δ,
      (qed2LeadingSectorPartition L₁ L₂ e Real.pi m_f).re <
        (qed2LeadingSectorPartition L₁ L₂ e 0 m_f).re := by
  have hderiv : ∀ θ' : ℝ, HasDerivAt (fun m_f : ℝ => qed2LeadingSectorPartition L₁ L₂ e θ' m_f)
      (firstOrderMassSlope L₁ L₂ e θ' : ℂ) 0 := fun θ' => by
    obtain ⟨B, hB0, hB⟩ := qed2LeadingSectorPartition_firstOrder_expansion hL₁ hL₂ he θ'
    rw [hasDerivAt_iff_isLittleO]
    have hZ0 : qed2LeadingSectorPartition L₁ L₂ e θ' 0 = (flatPartitionRect L₁ L₂ : ℂ) :=
      (massless_qed2_partition_theta_independent hL₁ hL₂ (0, 0) θ').2.1
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < min 1 (c / (B + 1)) := lt_min zero_lt_one (div_pos hc (by linarith))
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / (B + 1)), hpos, fun m_f hm => ?_⟩
    rw [Real.dist_eq, sub_zero] at hm
    have hm1 : |m_f| ≤ 1 := (lt_of_lt_of_le hm (min_le_left _ _)).le
    have hmc : |m_f| < c / (B + 1) := lt_of_lt_of_le hm (min_le_right _ _)
    have hrew : qed2LeadingSectorPartition L₁ L₂ e θ' m_f - qed2LeadingSectorPartition L₁ L₂ e θ' 0 -
        (m_f - 0) • (firstOrderMassSlope L₁ L₂ e θ' : ℂ) =
        qed2LeadingSectorPartition L₁ L₂ e θ' m_f -
          ((flatPartitionRect L₁ L₂ : ℂ) + (m_f : ℂ) * (firstOrderMassSlope L₁ L₂ e θ' : ℂ)) := by
      rw [hZ0, sub_zero, Complex.real_smul]; ring
    rw [hrew, sub_zero, Real.norm_eq_abs]
    calc ‖qed2LeadingSectorPartition L₁ L₂ e θ' m_f -
            ((flatPartitionRect L₁ L₂ : ℂ) + (m_f : ℂ) * (firstOrderMassSlope L₁ L₂ e θ' : ℂ))‖
        ≤ B * m_f ^ 2 := hB m_f hm1
      _ = B * |m_f| * |m_f| := by rw [← sq_abs m_f]; ring
      _ ≤ (B + 1) * (c / (B + 1)) * |m_f| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg m_f)
          have h1 : B * |m_f| ≤ (B + 1) * |m_f| := by nlinarith [abs_nonneg m_f]
          have h2 : (B + 1) * |m_f| ≤ (B + 1) * (c / (B + 1)) :=
            mul_le_mul_of_nonneg_left hmc.le (by linarith)
          exact h1.trans h2
      _ = c * |m_f| := by field_simp [show B + 1 ≠ 0 by linarith]
  have hslope0 : 0 < firstOrderMassSlope L₁ L₂ e 0 := by
    unfold firstOrderMassSlope
    rw [Real.cos_zero]
    have hA : 0 < L₁ * L₂ / 2 := by positivity
    have hosc := oscZeroModeAvg_pos hL₁ hL₂ e
    positivity
  have hslope_pi : firstOrderMassSlope L₁ L₂ e Real.pi = -firstOrderMassSlope L₁ L₂ e 0 := by
    unfold firstOrderMassSlope; rw [Real.cos_pi, Real.cos_zero]; ring
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ m_f ∈ Set.Ioo 0 δ,
      (qed2LeadingSectorPartition L₁ L₂ e Real.pi m_f).re <
        (qed2LeadingSectorPartition L₁ L₂ e 0 m_f).re := by
    obtain ⟨B₀, hB₀, h0⟩ := qed2LeadingSectorPartition_firstOrder_expansion hL₁ hL₂ he 0
    obtain ⟨Bπ, hBπ, hπ⟩ := qed2LeadingSectorPartition_firstOrder_expansion hL₁ hL₂ he Real.pi
    set s : ℝ := firstOrderMassSlope L₁ L₂ e 0
    set δ : ℝ := min 1 (s / (B₀ + Bπ + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hslope0 (by linarith))
    refine ⟨δ, hδ, fun m_f ⟨hm0, hmδ⟩ => ?_⟩
    have hm1 : |m_f| ≤ 1 := by
      rw [abs_of_pos hm0]; exact (lt_of_lt_of_le hmδ (min_le_left _ _)).le
    have hms : m_f < s / (B₀ + Bπ + 1) := lt_of_lt_of_le hmδ (min_le_right _ _)
    have hre0 : |(qed2LeadingSectorPartition L₁ L₂ e 0 m_f).re - (flatPartitionRect L₁ L₂ + m_f * s)| ≤ B₀ * m_f ^ 2 := by
      have := (Complex.abs_re_le_norm _).trans (h0 m_f hm1)
      simpa [s] using this
    have hreπ : |(qed2LeadingSectorPartition L₁ L₂ e Real.pi m_f).re - (flatPartitionRect L₁ L₂ - m_f * s)| ≤ Bπ * m_f ^ 2 := by
      have := (Complex.abs_re_le_norm _).trans (hπ m_f hm1)
      simpa [hslope_pi, s, sub_eq_add_neg] using this
    have hlow0 : flatPartitionRect L₁ L₂ + m_f * s - B₀ * m_f ^ 2 ≤ (qed2LeadingSectorPartition L₁ L₂ e 0 m_f).re :=
      by linarith [(abs_le.mp hre0).1]
    have hupπ : (qed2LeadingSectorPartition L₁ L₂ e Real.pi m_f).re ≤ flatPartitionRect L₁ L₂ - m_f * s + Bπ * m_f ^ 2 :=
      by linarith [(abs_le.mp hreπ).2]
    have hquad : (B₀ + Bπ) * m_f ^ 2 < 2 * m_f * s := by
      have h1 : m_f * (B₀ + Bπ + 1) < s := (lt_div_iff₀ (by linarith : 0 < B₀ + Bπ + 1)).mp hms
      nlinarith
    linarith
  exact ⟨hderiv θ, firstOrderMassSlope_eq_area_mul_condensate hL₁ hL₂ e θ,
    hslope_pi, by linarith, hslope0, hsep⟩

/-! ### 4. Master Packaging Theorem & Concrete Non-Vacuous Benchmark Witnesses -/

/-- **Master Theorem — Gauge-Integrated Massless & Fixed-Volume First-Order Massive `QED₂` on `T²(L₁, L₂)`:**
packages the derived flat-connection determinant and Parseval integral, the massive-photon
(`m_γ = |e|/√π`) oscillating-mode measure and continuum `L²` zero-mode expectation `e^{2e²K}`,
the spectral-zeta primed Landau determinant, exact massless `θ`-independence, the exact finite-
volume Sachs–Wipf chiral condensate density and `Q = +2` two-point correlator, and the exact
fixed-volume `O(m_f)` derivative at `m_f = 0`. -/
theorem schwinger_fullTorusGaugeIntegral_master {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (ν : ℝ × ℝ) (θ : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) :
    -- (1) Exact flat-connection holonomy integral & spin-structure independence
    (∫ α in unitSquare, detFlat L₁ L₂ ν α = flatPartitionRect L₁ L₂ ∧
      0 < flatPartitionRect L₁ L₂) ∧
    -- (2) Massive-photon (`m_γ = |e|/√π`) oscillating-mode bridge & continuum `L²` zero-mode expectation
    (schwingerMeasureRect 1 1 e = qed2TiltedMeasure e he ∧
      ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e (2 * e) x ω ∂(schwingerMeasureRect L₁ L₂ e) =
        Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) ∧
      0 < oscPointVar L₁ L₂ e) ∧
    -- (3) Spectral-zeta derivation of `det'_ζ(D_Q)` & absolute summability over `Q ∈ ℤ`
    ((∀ Q : ℤ, Q ≠ 0 → Complex.exp (-deriv (landauSpectralZeta (L₁ * L₂) Q) 0) =
        (primedDetZeta (L₁ * L₂) Q : ℂ)) ∧
      ∀ m_f : ℝ, Summable (fun Q : ℤ =>
        ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (leadingSectorWeight L₁ L₂ e m_f Q : ℂ)‖)) ∧
    -- (4) Massless `θ`-independence (`Q = 0` alone)
    (qed2LeadingSectorPartition L₁ L₂ e θ 0 = (flatPartitionRect L₁ L₂ : ℂ) ∧
      qed2LeadingSectorPartition L₁ L₂ e θ 0 = qed2LeadingSectorPartition L₁ L₂ e 0 0) ∧
    -- (5) Exact finite-volume Sachs–Wipf chiral condensate density, Pauli exclusion & `Q = +2` phase
    (qed2ChiralCondPlus L₁ L₂ e θ = Complex.exp (Complex.I * (θ : ℂ)) * (chiralCondDensity L₁ L₂ e : ℂ) ∧
      chiralCondDensity L₁ L₂ e =
        Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
          (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) *
          Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) ∧
      qed2ChiralCondPlus L₁ L₂ e θ * qed2ChiralCondMinus L₁ L₂ e θ =
        ((chiralCondDensity L₁ L₂ e ^ 2 : ℝ) : ℂ) ∧
      qed2ChiralTwoPtPlus L₁ L₂ e θ χ₁ χ₂ x x = 0 ∧
      qed2ChiralTwoPtPlus L₁ L₂ e θ χ₁ χ₂ x y =
        Complex.exp (2 * Complex.I * (θ : ℂ)) * (chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y : ℂ)) ∧
    -- (6) Exact fixed-volume `O(m_f)` derivative at `m_f = 0` & Schwinger–Dyson identity
    (HasDerivAt (fun m_f : ℝ => qed2LeadingSectorPartition L₁ L₂ e θ m_f) (firstOrderMassSlope L₁ L₂ e θ : ℂ) 0 ∧
      firstOrderMassSlope L₁ L₂ e θ / flatPartitionRect L₁ L₂ =
        (L₁ * L₂) * (2 * Real.cos θ * chiralCondDensity L₁ L₂ e) ∧
      firstOrderMassSlope L₁ L₂ e Real.pi = -firstOrderMassSlope L₁ L₂ e 0) := by
  have h1 := massless_qed2_partition_theta_independent (e := e) hL₁ hL₂ ν θ
  have h2 := massless_qed2_chiral_condensate_theta hL₁ hL₂ e θ χ₁ χ₂ x y
  have h3 := massive_qed2_first_order_theta_breaking hL₁ hL₂ he θ
  exact ⟨⟨flatPartitionRect_eq_setIntegral hL₁ hL₂ ν, flatPartitionRect_pos hL₁ hL₂⟩,
    ⟨schwingerMeasureRect_unit_eq_qed2TiltedMeasure e he,
      integral_oscZeroMode_plus hL₁ hL₂ e x, oscPointVar_pos hL₁ hL₂ e⟩,
    ⟨fun Q hQ => primedDetZeta_eq_exp_neg_deriv_zeta (mul_pos hL₁ hL₂) hQ,
      fun m_f => summable_qed2LeadingSectorPartition_terms hL₁ hL₂ he θ m_f⟩,
    ⟨h1.2.1, h1.2.2.2.1⟩,
    ⟨h2.2.2.1, chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e,
      h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h3.1, h3.2.1, h3.2.2.1⟩⟩

/-- **Concrete Non-Vacuous Benchmark Witnesses on the Unit Square Torus (`L₁ = L₂ = 1`, `e = 1`):**
verifies zero-mode vanishing & antiperiodic positivity of `detFlat`, `θ`-independence of `Z(0)`,
strict enhancement `chiralCondDensity 1 1 1 > exp(-2π²) η(i)²` from `e^{2K} > 1`, `θ = 0` vs
`θ = π` condensate sign flip, actual `Q = +2` Landau zero-mode Slater determinant normalization
`∫∫ = 2`, Pauli exclusion at coincidence `(0, 0) = (0, 0)`, strict `θ = π/2` vs `θ = 0` separation
at `(0, 0)` vs `(0, 1/2)`, and exact fixed-volume first-order mass slope. -/
theorem fullTorusGaugeIntegral_nonvacuity_benchmarks :
    detFlat 1 1 (0, 0) (0, 0) = 0 ∧
    0 < detFlat 1 1 (0, 0) (1 / 2, 0) ∧
    0 < oscPointVar 1 1 1 ∧
    qed2LeadingSectorPartition 1 1 1 0 0 = qed2LeadingSectorPartition 1 1 1 Real.pi 0 ∧
    0 < (qed2LeadingSectorPartition 1 1 1 0 0).re ∧
    Real.exp (-2 * Real.pi ^ 2) * dedekindEtaRect 1 ^ 2 < chiralCondDensity 1 1 1 ∧
    qed2ChiralCondPlus 1 1 1 0 = (chiralCondDensity 1 1 1 : ℂ) ∧
    qed2ChiralCondPlus 1 1 1 Real.pi = -(chiralCondDensity 1 1 1 : ℂ) ∧
    qed2ChiralCondPlus 1 1 1 0 ≠ qed2ChiralCondPlus 1 1 1 Real.pi ∧
    (∫ x in torusRect 1 1, ∫ y in torusRect 1 1,
      slaterDet2Avg landauQ2HolMode0 landauQ2HolMode1 x y) = 2 ∧
    qed2ChiralTwoPtPlus 1 1 1 0 landauQ2HolMode0 landauQ2HolMode1 (0, 0) (0, 0) = 0 ∧
    qed2ChiralTwoPtPlus 1 1 1 (Real.pi / 2) landauQ2HolMode0 landauQ2HolMode1 (0, 0) (0, 1 / 2) ≠
      qed2ChiralTwoPtPlus 1 1 1 0 landauQ2HolMode0 landauQ2HolMode1 (0, 0) (0, 1 / 2) ∧
    firstOrderMassSlope 1 1 1 0 =
      2 * Real.exp (-2 * Real.pi ^ 2) * Real.sqrt (1 / 2) * Real.exp (2 * oscPointVar 1 1 1) ∧
    firstOrderMassSlope 1 1 1 Real.pi = -firstOrderMassSlope 1 1 1 0 ∧
    firstOrderMassSlope 1 1 1 Real.pi < 0 ∧
    0 < firstOrderMassSlope 1 1 1 0 := by
  have h00 : detFlat 1 1 (0, 0) (0, 0) = 0 :=
    (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) (0, 0)).mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hhalf : 0 < detFlat 1 1 (0, 0) (1 / 2, 0) := by
    refine lt_of_le_of_ne (detFlat_nonneg _ _ _ _) (Ne.symm ?_)
    intro h0
    obtain ⟨⟨m, hm⟩, _⟩ := (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) (1 / 2, 0)).mp h0
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * (m : ℝ) by linarith)
    omega
  have hpart := massless_qed2_partition_theta_independent (e := 1) zero_lt_one zero_lt_one (0, 0) Real.pi
  have hcond0 := massless_qed2_chiral_condensate_theta zero_lt_one zero_lt_one 1 0
    landauQ2HolMode0 landauQ2HolMode1 (0, 0) (0, 1 / 2)
  have hmass := massive_qed2_first_order_theta_breaking zero_lt_one zero_lt_one one_ne_zero 0
  have hc0 : qed2ChiralCondPlus 1 1 1 0 = (chiralCondDensity 1 1 1 : ℂ) := by simpa using hcond0.2.2.1
  have hcπ : qed2ChiralCondPlus 1 1 1 Real.pi = -(chiralCondDensity 1 1 1 : ℂ) := by
    rw [hcond0.2.2.2.2.2.2.1, hc0]
  have hc_ne : qed2ChiralCondPlus 1 1 1 0 ≠ qed2ChiralCondPlus 1 1 1 Real.pi := by
    rw [hc0, hcπ]; intro heq
    have h0 : (chiralCondDensity 1 1 1 : ℂ) = 0 := by linear_combination heq / 2
    exact hcond0.1.ne' (Complex.ofReal_eq_zero.mp h0)
  have henh : Real.exp (-2 * Real.pi ^ 2) * dedekindEtaRect 1 ^ 2 < chiralCondDensity 1 1 1 := by
    simpa using chiralCondDensity_gt_constField zero_lt_one zero_lt_one one_ne_zero
  have hs0 : firstOrderMassSlope 1 1 1 0 =
      2 * Real.exp (-2 * Real.pi ^ 2) * Real.sqrt (1 / 2) * Real.exp (2 * oscPointVar 1 1 1) := by
    unfold firstOrderMassSlope fluxMaxwellActionRect
    rw [Real.cos_zero, oscZeroModeAvg_eq_exp zero_lt_one zero_lt_one 1]; norm_num
  refine ⟨h00, hhalf, oscPointVar_pos zero_lt_one zero_lt_one 1, hpart.2.2.2.1.symm, ?_,
    henh, hc0, hcπ, hc_ne, setIntegral_slaterDet2Avg_landauQ2Hol,
    hcond0.2.2.2.2.2.2.2.2.1,
    hcond0.2.2.2.2.2.2.2.2.2.2.2 slaterDet2Avg_landauQ2Hol_separated_pos,
    hs0, hmass.2.2.1, hmass.2.2.2.1, hmass.2.2.2.2.1⟩
  rw [← hpart.2.2.2.1]; exact hpart.2.2.2.2.1

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
