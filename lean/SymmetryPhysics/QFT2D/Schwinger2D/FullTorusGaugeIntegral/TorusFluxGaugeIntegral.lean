/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.FluxTwoSlaterDet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Three-Sector Hodge Gauge Integral on `T²(L₁, L₂)`, Spectral-Zeta Primed Determinant & Flux Sum

Combines all three orthogonal Hodge sectors of `U(1)` gauge fields on the rectangular Euclidean
2-torus `T²(L₁, L₂)` (`L₁, L₂ > 0`, area `A = L₁ L₂`, coupling `e ≠ 0`):

1. **Flat-Connection Moduli `α ∈ [0, 1)²` (`flatPartitionRect`, `flatHolonomyMeasureRect`,
   `zeroFluxGaugeMeasureRect`):** integrates the derived flat-connection determinant `detFlat` over
   `[0, 1)²` to obtain `Z_flat(L₁, L₂) = 1 / (√(2 L₂/L₁) |η(i L₂/L₁)|²) > 0` (strictly independent
   of spin structure `ν` and invariant under `L₁ ↔ L₂`), and builds the normalized zero-flux Hodge
   product probability measure `flatHolonomyMeasureRect.prod schwingerMeasureRect`.
2. **Topological Flux Sectors `Q ∈ ℤ` & Spectral-Zeta Primed Landau Determinant
   (`fluxMaxwellActionRect`, `maxwellActionRect_orthogonal_decomp`, `landauSpectralZeta`,
   `primedDetZeta_eq_exp_neg_deriv_zeta`):**
   - proves exact `L²([0, L₁] × [0, L₂])` orthogonality of constant flux curvature `2π Q / (e A)`
     and zero-mean oscillating curvature `δF`, yielding classical Maxwell instanton action
     `2π² Q² / (e² A)`;
   - derives the zeta-regularized nonzero-mode Landau determinant
     `det'_ζ(D_Q) = (A / (2 |Q|))^{|Q|/2} > 0` from `ζ_Q(s) = |Q| (4π |Q| / A)^{-s} ζ_R(s)` via
     Mathlib's `riemannZeta_zero` and `deriv_riemannZeta_zero`.
3. **Oscillating-Mode Zero-Mode Average & Flux-Sector Weights (`oscZeroModeAvg`,
   `leadingSectorWeight`, `qed2LeadingSectorPartition`, `qed2ChiralCondPlus`,
   `qed2ChiralCondMinus`, `qed2ChiralTwoPtPlus`, `summable_qed2LeadingSectorPartition_terms`):**
   - includes the exact oscillating-mode zero-mode integral
     `oscZeroModeAvg L₁ L₂ e = ∫ ω, expOscFieldL2 ... (±2e) x ω ∂schwingerMeasureRect = exp(2 e² K)`
     in the `Q = ±1` chiral condensate density and `O(m_f)` instanton weights, and both the
     flat-holonomy-averaged two-fermion Slater determinant `slaterDet2Avg χ₁ χ₂ x y` (vanishing at
     `x = y` by Pauli exclusion and integrating to `2` over `T² × T²`) and the two-point
     oscillating-mode factor `exp(4 e² (K + G(x - y)))` in the `Q = +2` two-point correlator;
   - proves absolute summability of `qed2LeadingSectorPartition` over all `Q ∈ ℤ` for every
     `L₁, L₂ > 0, e ≠ 0, θ, m_f ∈ ℝ`.

**Scope Note at Finite Fermion Mass:** `qed2LeadingSectorPartition` is exact at `m_f = 0` and gives
the exact fixed-volume first derivative `∂_{m_f}|_{m_f = 0}` (from `Q = ±1` including the exact
oscillating-mode factor `exp(2 e² K)`). At finite `m_f ≠ 0`, it retains only the leading zero-mode
power `m_f^{|Q|}` in each `|Q| ≥ 2` sector (omitting `O(m_f²)` perturbative insertions in `Q = 0`
and multi-point oscillating-mode correlations in `|Q| ≥ 2`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

noncomputable section

/-! ### 1. Flat-Connection Moduli Integration & Full Zero-Flux Hodge Product Measure -/

/-- Exact flat-connection torus partition function `Z_flat(L₁, L₂) = 1 / (√(2 L₂/L₁) |η(i L₂/L₁)|²)`. -/
def flatPartitionRect (L₁ L₂ : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * (L₂ / L₁)) * (dedekindEtaRect (L₂ / L₁)) ^ 2)

theorem flatPartitionRect_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    0 < flatPartitionRect L₁ L₂ := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  have hη : 0 < dedekindEtaRect (L₂ / L₁) := dedekindEtaRect_pos hρ
  unfold flatPartitionRect; positivity

/-- **Exact Spin-Structure Independence of the Flat-Connection Integral:**
for every `L₁, L₂ > 0` and EVERY spin structure `ν = (ν₁, ν₂) ∈ ℝ²`,
`∫ α in [0, 1]², detFlat L₁ L₂ ν α = flatPartitionRect L₁ L₂`. -/
theorem flatPartitionRect_eq_setIntegral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) :
    ∫ α in unitSquare, detFlat L₁ L₂ ν α = flatPartitionRect L₁ L₂ := by
  have hcont : Continuous (detFlat L₁ L₂ ν) := continuous_detFlat hL₁ hL₂ ν
  have hint : IntegrableOn (detFlat L₁ L₂ ν) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_detFlat_unitSquare hL₁ hL₂ ν

/-- **Exact Modular `S`-Invariance (`L₁ ↔ L₂`) of `flatPartitionRect`:**
`flatPartitionRect L₁ L₂ = flatPartitionRect L₂ L₁`. -/
theorem flatPartitionRect_modular_S {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    flatPartitionRect L₁ L₂ = flatPartitionRect L₂ L₁ := by
  unfold flatPartitionRect
  rw [← integral_detFlat_unitSquare hL₁ hL₂ (0, 0), ← integral_detFlat_unitSquare hL₂ hL₁ (0, 0)]
  have hswap : ∫ α₁ in (0 : ℝ)..1, ∫ α₂ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (α₁, α₂) =
      ∫ α₂ in (0 : ℝ)..1, ∫ α₁ in (0 : ℝ)..1, detFlat L₁ L₂ (0, 0) (α₁, α₂) := by
    have hcont : Continuous (detFlat L₁ L₂ (0, 0)) := continuous_detFlat hL₁ hL₂ (0, 0)
    have hint : Integrable (Function.uncurry fun α₁ α₂ => detFlat L₁ L₂ (0, 0) (α₁, α₂))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have h1 : IntegrableOn (detFlat L₁ L₂ (0, 0)) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
        (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at h1
      exact h1
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hint
  rw [hswap]
  refine intervalIntegral.integral_congr fun α₂ _ => intervalIntegral.integral_congr fun α₁ _ => ?_
  exact detFlat_modular_S_invariance hL₁ hL₂ (0, 0) (α₁, α₂)

/-- Normalized flat-connection holonomy probability measure on `T²_flat = [0, 1]²` for `T²(L₁, L₂)`. -/
def flatHolonomyMeasureRect (L₁ L₂ : ℝ) (ν : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (flatPartitionRect L₁ L₂)⁻¹) •
    (volume.restrict unitSquare).withDensity (fun α => ENNReal.ofReal (detFlat L₁ L₂ ν α))

lemma isProbabilityMeasure_flatHolonomyMeasureRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) : IsProbabilityMeasure (flatHolonomyMeasureRect L₁ L₂ ν) := by
  constructor
  have hint : IntegrableOn (detFlat L₁ L₂ ν) unitSquare volume :=
    (continuous_detFlat hL₁ hL₂ ν).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [flatHolonomyMeasureRect, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun α => detFlat_nonneg L₁ L₂ ν α),
    flatPartitionRect_eq_setIntegral hL₁ hL₂ ν]
  have hZ := flatPartitionRect_pos hL₁ hL₂
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Full `Q = 0` gauge-integrated probability measure on `T²_flat × Ω_osc` for `T²(L₁, L₂)`:
product of the derived flat-connection holonomy law and the massive-photon (`m_γ = |e|/√π`)
oscillating-mode measure. -/
def zeroFluxGaugeMeasureRect (L₁ L₂ : ℝ) (ν : ℝ × ℝ) (e : ℝ) : Measure ((ℝ × ℝ) × GFFSample) :=
  (flatHolonomyMeasureRect L₁ L₂ ν).prod (schwingerMeasureRect L₁ L₂ e)

lemma isProbabilityMeasure_zeroFluxGaugeMeasureRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) (e : ℝ) : IsProbabilityMeasure (zeroFluxGaugeMeasureRect L₁ L₂ ν e) := by
  have := isProbabilityMeasure_flatHolonomyMeasureRect hL₁ hL₂ ν
  unfold zeroFluxGaugeMeasureRect; infer_instance

/-! ### 2. Topological Flux Sectors `Q ∈ ℤ`: Maxwell Action & Spectral-Zeta Primed Determinant -/

/-- Exact classical Euclidean Maxwell instanton action on `T²(L₁, L₂)` of area `A = L₁ L₂`:
`S_M(Q) = (1/2) ∫_{T²} (2π Q / (e A))² = 2π² Q² / (e² A)`. -/
def fluxMaxwellActionRect (L₁ L₂ e : ℝ) (Q : ℤ) : ℝ :=
  2 * Real.pi ^ 2 * (Q : ℝ) ^ 2 / (e ^ 2 * (L₁ * L₂))

theorem fluxMaxwellActionRect_nonneg {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) (Q : ℤ) :
    0 ≤ fluxMaxwellActionRect L₁ L₂ e Q := by
  unfold fluxMaxwellActionRect; positivity

theorem fluxMaxwellActionRect_pos {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0)
    {Q : ℤ} (hQ : Q ≠ 0) : 0 < fluxMaxwellActionRect L₁ L₂ e Q := by
  unfold fluxMaxwellActionRect
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hQ)
  positivity

/-- **Exact `L²([0, L₁] × [0, L₂])` Orthogonality of Constant Flux and Oscillating Curvature:**
`(1/2) ∫₀^{L₁} ∫₀^{L₂} (2π Q / (e L₁ L₂) + δF)² = 2π² Q² / (e² L₁ L₂) + (1/2) ∫₀^{L₁} ∫₀^{L₂} δF²`
for every zero-mean oscillating curvature fluctuation `δF`. -/
theorem maxwellActionRect_orthogonal_decomp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Q : ℤ) (δF : ℝ → ℝ → ℝ)
    (hδF_int : ∀ x₀, IntervalIntegrable (δF x₀) volume 0 L₂)
    (hδF_sq_int : ∀ x₀, IntervalIntegrable (fun x₁ => (δF x₀ x₁) ^ 2) volume 0 L₂)
    (hδF_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..L₂, δF x₀ x₁) volume 0 L₁)
    (hδF_sq_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..L₂, (δF x₀ x₁) ^ 2) volume 0 L₁)
    (hδF_zero : ∫ x₀ in (0 : ℝ)..L₁, ∫ x₁ in (0 : ℝ)..L₂, δF x₀ x₁ = 0) :
    (1 / 2) * ∫ x₀ in (0 : ℝ)..L₁, ∫ x₁ in (0 : ℝ)..L₂,
        (2 * Real.pi * (Q : ℝ) / (e * (L₁ * L₂)) + δF x₀ x₁) ^ 2 =
      fluxMaxwellActionRect L₁ L₂ e Q +
        (1 / 2) * ∫ x₀ in (0 : ℝ)..L₁, ∫ x₁ in (0 : ℝ)..L₂, (δF x₀ x₁) ^ 2 := by
  set F₀ : ℝ := 2 * Real.pi * (Q : ℝ) / (e * (L₁ * L₂))
  have hinner : ∀ x₀, ∫ x₁ in (0 : ℝ)..L₂, (F₀ + δF x₀ x₁) ^ 2 =
      L₂ * F₀ ^ 2 + 2 * F₀ * (∫ x₁ in (0 : ℝ)..L₂, δF x₀ x₁) +
        ∫ x₁ in (0 : ℝ)..L₂, (δF x₀ x₁) ^ 2 := fun x₀ => by
    have hexp : (fun x₁ => (F₀ + δF x₀ x₁) ^ 2) =
        fun x₁ => (F₀ ^ 2 + 2 * F₀ * δF x₀ x₁) + (δF x₀ x₁) ^ 2 := funext fun _ => by ring
    rw [hexp, intervalIntegral.integral_add
        (intervalIntegrable_const.add ((hδF_int x₀).const_mul (2 * F₀))) (hδF_sq_int x₀),
      intervalIntegral.integral_add intervalIntegrable_const ((hδF_int x₀).const_mul (2 * F₀)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add (hδF_outer.const_mul (2 * F₀))) hδF_sq_outer,
    intervalIntegral.integral_add intervalIntegrable_const (hδF_outer.const_mul (2 * F₀)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hδF_zero,
    sub_zero, smul_eq_mul, mul_zero, add_zero]
  dsimp [F₀, fluxMaxwellActionRect]
  field_simp [hL₁.ne', hL₂.ne']

/-- Spectral zeta function `ζ_Q(s) = |Q| · (4π |Q| / A)^{-s} · ζ_R(s)` of the nonzero Landau
eigenvalues `λ_n = 4π |Q| n / A` (`n ≥ 1`, degeneracy `|Q|`) on `T²(L₁, L₂)` of area `A = L₁ L₂`. -/
def landauSpectralZeta (A : ℝ) (Q : ℤ) (s : ℂ) : ℂ :=
  ((Q.natAbs : ℝ) : ℂ) * (((4 * Real.pi * (Q.natAbs : ℝ) / A : ℝ) : ℂ) ^ (-s)) * riemannZeta s

/-- Spectral-zeta regularized nonzero-mode Landau determinant `det'_ζ(D_Q) = (A / (2 |Q|))^{|Q|/2}`. -/
def primedDetZeta (A : ℝ) (Q : ℤ) : ℝ :=
  (A / (2 * (Q.natAbs : ℝ))) ^ ((Q.natAbs : ℝ) / 2)

theorem primedDetZeta_pos {A : ℝ} (hA : 0 < A) {Q : ℤ} (hQ : Q ≠ 0) : 0 < primedDetZeta A Q := by
  unfold primedDetZeta
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
  exact Real.rpow_pos_of_pos (div_pos hA (by positivity)) _

theorem primedDetZeta_neg (A : ℝ) (Q : ℤ) : primedDetZeta A (-Q) = primedDetZeta A Q := by
  simp [primedDetZeta]

theorem primedDetZeta_one (A : ℝ) : primedDetZeta A 1 = Real.sqrt (A / 2) := by
  unfold primedDetZeta
  simp [Real.sqrt_eq_rpow]

/-- **First-Principles Spectral-Zeta Derivation of `det'_ζ(D_Q)`:**
for every torus area `A > 0` and nonzero flux `Q ≠ 0`, differentiating
`ζ_Q(s) = |Q| (4π |Q| / A)^{-s} ζ_R(s)` at `s = 0` via `riemannZeta_zero` and
`deriv_riemannZeta_zero` yields `exp(-ζ'_Q(0)) = (A / (2 |Q|))^{|Q|/2} = primedDetZeta A Q`. -/
theorem primedDetZeta_eq_exp_neg_deriv_zeta {A : ℝ} (hA : 0 < A) {Q : ℤ} (hQ : Q ≠ 0) :
    Complex.exp (-deriv (landauSpectralZeta A Q) 0) = (primedDetZeta A Q : ℂ) := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
  set c : ℝ := 4 * Real.pi * (Q.natAbs : ℝ) / A
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : (c : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hc]))
  have hd_cpow : HasDerivAt (fun s : ℂ => ((c : ℂ) ^ (-s))) (-(Complex.log (c : ℂ))) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (c : ℂ)).cpow (hasDerivAt_id (0 : ℂ)).neg hcC
    simpa [Complex.cpow_zero] using h
  have hd_zeta : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  have hd_all : HasDerivAt (landauSpectralZeta A Q)
      (((Q.natAbs : ℝ) : ℂ) * (-(Complex.log (c : ℂ)) * riemannZeta 0 + 1 * deriv riemannZeta 0)) 0 := by
    have hmul := (hd_cpow.const_mul ((Q.natAbs : ℝ) : ℂ)).mul hd_zeta
    have hval : ((Q.natAbs : ℝ) : ℂ) * -(Complex.log (c : ℂ)) * riemannZeta 0 +
        ((Q.natAbs : ℝ) : ℂ) * (c : ℂ) ^ (-(0 : ℂ)) * deriv riemannZeta 0 =
        ((Q.natAbs : ℝ) : ℂ) * (-(Complex.log (c : ℂ)) * riemannZeta 0 + 1 * deriv riemannZeta 0) := by
      rw [neg_zero, Complex.cpow_zero]; ring
    rw [hval] at hmul
    exact hmul
  rw [hd_all.deriv, riemannZeta_zero, deriv_riemannZeta_zero]
  have hlogc : Complex.log (c : ℂ) = (Real.log c : ℂ) := (Complex.ofReal_log hc.le).symm
  have hlog2pi : Complex.log ((2 * Real.pi : ℝ) : ℂ) = (Real.log (2 * Real.pi) : ℂ) :=
    (Complex.ofReal_log (by positivity)).symm
  have harg : -(((Q.natAbs : ℝ) : ℂ) * (-(Complex.log (c : ℂ)) * (-1 / 2) + 1 * (-Complex.log (2 * Real.pi) / 2))) =
      (((Q.natAbs : ℝ) / 2 * Real.log (A / (2 * (Q.natAbs : ℝ))) : ℝ) : ℂ) := by
    rw [hlogc]
    have h2pi_eq : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
      simpa using hlog2pi
    rw [h2pi_eq]
    have hratio : A / (2 * (Q.natAbs : ℝ)) = 2 * Real.pi / c := by
      dsimp [c]; field_simp [hA.ne', hq.ne', Real.pi_ne_zero]; ring
    rw [hratio, Real.log_div (by positivity) hc.ne']
    push_cast; ring
  rw [harg, ← Complex.ofReal_exp]
  congr 1
  unfold primedDetZeta
  rw [Real.rpow_def_of_pos (div_pos hA (by positivity)), mul_comm]

/-! ### 3. Oscillating-Mode Zero-Mode Average, Chiral Condensate Weights & Flux Sum -/

/-- Exact `Q = ±1` oscillating-mode zero-mode integral under `schwingerMeasureRect L₁ L₂ e`:
`𝔼[e^{±2eφ(x)}] = ∫ ω, expOscFieldL2 ... (2 e) (0, 0) ω ∂schwingerMeasureRect`. -/
def oscZeroModeAvg (L₁ L₂ e : ℝ) : ℝ :=
  if h : 0 < L₁ ∧ 0 < L₂ then
    ∫ ω, expOscFieldL2 L₁ L₂ h.1 h.2 e (2 * e) (0, 0) ω ∂(schwingerMeasureRect L₁ L₂ e)
  else 1

theorem oscZeroModeAvg_eq_exp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    oscZeroModeAvg L₁ L₂ e = Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by
  unfold oscZeroModeAvg
  rw [dif_pos ⟨hL₁, hL₂⟩]
  exact integral_oscZeroMode_plus hL₁ hL₂ e (0, 0)

theorem oscZeroModeAvg_eq_integral_plus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x : ℝ × ℝ) :
    oscZeroModeAvg L₁ L₂ e =
      ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e (2 * e) x ω ∂(schwingerMeasureRect L₁ L₂ e) := by
  rw [oscZeroModeAvg_eq_exp hL₁ hL₂ e, integral_oscZeroMode_plus hL₁ hL₂ e x]

theorem oscZeroModeAvg_eq_integral_minus {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x : ℝ × ℝ) :
    oscZeroModeAvg L₁ L₂ e =
      ∫ ω, expOscFieldL2 L₁ L₂ hL₁ hL₂ e (-(2 * e)) x ω ∂(schwingerMeasureRect L₁ L₂ e) := by
  rw [oscZeroModeAvg_eq_exp hL₁ hL₂ e, integral_oscZeroMode_minus hL₁ hL₂ e x]

theorem oscZeroModeAvg_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    0 < oscZeroModeAvg L₁ L₂ e := by
  rw [oscZeroModeAvg_eq_exp hL₁ hL₂ e]; exact Real.exp_pos _

theorem oscZeroModeAvg_modular_S {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    oscZeroModeAvg L₁ L₂ e = oscZeroModeAvg L₂ L₁ e := by
  rw [oscZeroModeAvg_eq_exp hL₁ hL₂ e, oscZeroModeAvg_eq_exp hL₂ hL₁ e, oscPointVar_modular_S]

/-- Leading-order-in-`m_f` per-flux-sector weight on `T²(L₁, L₂)`:
- `Q = 0`: exact massless weight `flatPartitionRect L₁ L₂` (with oscillating-mode integral `1`);
- `|Q| = 1`: exact `O(m_f)` weight `exp(-2π²/(e² A)) · m_f · det'_ζ(D_1) · 𝔼[e^{±2eφ(x)}]`,
  including the full oscillating-mode zero-mode average `oscZeroModeAvg L₁ L₂ e = exp(2 e² K)`;
- `|Q| ≥ 2`: lowest zero-mode power `exp(-2π² Q²/(e² A)) · m_f^{|Q|} · det'_ζ(D_Q)` without
  multi-point oscillating correlations (contributes `O(m_f²)` at `m_f → 0`, zero to both `Z(0)`
  and `∂_{m_f}|_{m_f = 0} Z`). -/
def leadingSectorWeight (L₁ L₂ e m_f : ℝ) (Q : ℤ) : ℝ :=
  if Q = 0 then flatPartitionRect L₁ L₂
  else if Q.natAbs = 1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) * m_f *
      primedDetZeta (L₁ * L₂) Q * oscZeroModeAvg L₁ L₂ e
  else
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) * m_f ^ Q.natAbs * primedDetZeta (L₁ * L₂) Q

/-- Flux-sector generating partition function `Z_{QED₂}^{(lead)}(L₁, L₂, e, θ, m_f)` summed over
all `Q ∈ ℤ`. Exact at `m_f = 0` and exact for the fixed-volume first mass derivative
`∂_{m_f}|_{m_f = 0}`; at finite `m_f ≠ 0`, keeps only the leading `m_f^{|Q|}` power per `|Q| ≥ 2`
sector (omitting `O(m_f²)` insertions in `Q = 0` and multi-point oscillating correlations in `|Q| ≥ 2`). -/
def qed2LeadingSectorPartition (L₁ L₂ e θ m_f : ℝ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (leadingSectorWeight L₁ L₂ e m_f Q : ℂ)

/-- Sector-`Q` weight for the local chiral bilinear density `ψ̄_L(x) ψ_R(x)` (per unit area,
supported strictly at `Q = +1`, with flat-holonomy zero-mode density `1 / (L₁ L₂)` and exact
oscillating-mode zero-mode expectation `oscZeroModeAvg L₁ L₂ e = exp(2 e² K)`). -/
def chiralPlusDensityWeight (L₁ L₂ e : ℝ) (Q : ℤ) : ℝ :=
  if Q = 1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
      (primedDetZeta (L₁ * L₂) 1 / (L₁ * L₂)) *
      oscZeroModeAvg L₁ L₂ e
  else 0

/-- Sector-`Q` weight for the local conjugate chiral bilinear density `ψ̄_R(x) ψ_L(x)` (per unit
area, supported strictly at `Q = -1`, including `1 / (L₁ L₂)` and `oscZeroModeAvg L₁ L₂ e`). -/
def chiralMinusDensityWeight (L₁ L₂ e : ℝ) (Q : ℤ) : ℝ :=
  if Q = -1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e (-1)) *
      (primedDetZeta (L₁ * L₂) (-1) / (L₁ * L₂)) *
      oscZeroModeAvg L₁ L₂ e
  else 0

/-- Sector-`Q` weight for the same-chirality two-point insertion `(ψ̄_L ψ_R)(x) (ψ̄_L ψ_R)(y)`
(supported strictly at `Q = +2`), parameterized by any pair of holonomy-indexed functions
`χ₁, χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ` via their averaged Slater determinant `slaterDet2Avg χ₁ χ₂ x y`
(which vanishes at `x = y` for all `χ₁, χ₂`, and integrates to `2` over `T² × T²` when `(χ₁ α, χ₂ α)`
is `L²`-orthonormal) times the oscillating-mode expectation `exp(4 e² (K + G(x - y)))`.
The physical continuum `Q = +2` Dirac Landau zero-mode instantiation `(landauQ2HolMode0,
landauQ2HolMode1)` is proved on the unit square torus `L₁ = L₂ = 1` in `FluxTwoSlaterDet.lean`. -/
def chiralTwoPtPlusWeight (L₁ L₂ e : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (x y : ℝ × ℝ) (Q : ℤ) : ℝ :=
  if Q = 2 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e 2) *
      primedDetZeta (L₁ * L₂) 2 *
      slaterDet2Avg χ₁ χ₂ x y *
      Real.exp (4 * e ^ 2 * (oscPointVar L₁ L₂ e + oscGreen L₁ L₂ e (x - y)))
  else 0

/-- Massless `θ`-vacuum local chiral condensate density `⟨ψ̄_L(x) ψ_R(x)⟩_θ` on `T²(L₁, L₂)`. -/
def qed2ChiralCondPlus (L₁ L₂ e θ : ℝ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (chiralPlusDensityWeight L₁ L₂ e Q : ℂ)) /
    qed2LeadingSectorPartition L₁ L₂ e θ 0

/-- Massless `θ`-vacuum local conjugate chiral condensate density `⟨ψ̄_R(x) ψ_L(x)⟩_θ` on `T²(L₁, L₂)`. -/
def qed2ChiralCondMinus (L₁ L₂ e θ : ℝ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (chiralMinusDensityWeight L₁ L₂ e Q : ℂ)) /
    qed2LeadingSectorPartition L₁ L₂ e θ 0

/-- Massless `θ`-vacuum same-chirality two-point expectation `⟨(ψ̄_L ψ_R)(x) (ψ̄_L ψ_R)(y)⟩_θ`,
defined for any pair of functions `χ₁, χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ`; the physical continuum
`Q = +2` Dirac Landau zero modes `(landauQ2HolMode0, landauQ2HolMode1)` are instantiated on the
unit square torus `L₁ = L₂ = 1` in `FluxTwoSlaterDet.lean`. -/
def qed2ChiralTwoPtPlus (L₁ L₂ e θ : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (x y : ℝ × ℝ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) *
      (chiralTwoPtPlusWeight L₁ L₂ e χ₁ χ₂ x y Q : ℂ)) /
    qed2LeadingSectorPartition L₁ L₂ e θ 0

/-- Uniform exponential bound for the `|Q| ≥ 2` instanton sector terms on any compact ball `|m_f| ≤ M`. -/
lemma norm_leadingSectorWeight_ge2_le {L₁ L₂ e M : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hM : 0 ≤ M)
    {m_f : ℝ} (hm : |m_f| ≤ M) {Q : ℤ} (hQ : 2 ≤ Q.natAbs) :
    |leadingSectorWeight L₁ L₂ e m_f Q| ≤
      Real.exp (-fluxMaxwellActionRect L₁ L₂ e Q) * (M * Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Q.natAbs := by
  have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
  have hQ1 : Q.natAbs ≠ 1 := by omega
  unfold leadingSectorWeight
  rw [if_neg hQ0, if_neg hQ1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_pos (primedDetZeta_pos (mul_pos hL₁ hL₂) hQ0), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hbase : L₁ * L₂ / (2 * (Q.natAbs : ℝ)) ≤ max (L₁ * L₂ / 2) 1 := by
    have hq1 : (1 : ℝ) ≤ (Q.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ Q.natAbs by omega)
    exact (div_le_div_of_nonneg_left (mul_pos hL₁ hL₂).le (by norm_num) (by linarith)).trans (le_max_left _ _)
  have hdet : primedDetZeta (L₁ * L₂) Q ≤ (Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Q.natAbs := by
    unfold primedDetZeta
    have hq : (0 : ℝ) < (Q.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hQ0
    have hpos : 0 < L₁ * L₂ / (2 * (Q.natAbs : ℝ)) := div_pos (mul_pos hL₁ hL₂) (by positivity)
    calc (L₁ * L₂ / (2 * (Q.natAbs : ℝ))) ^ ((Q.natAbs : ℝ) / 2)
        ≤ (max (L₁ * L₂ / 2) 1) ^ ((Q.natAbs : ℝ) / 2) :=
          Real.rpow_le_rpow hpos.le hbase (by positivity)
      _ = (Real.sqrt (max (L₁ * L₂ / 2) 1)) ^ Q.natAbs := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg m_f) hm Q.natAbs) hdet
    (primedDetZeta_pos (mul_pos hL₁ hL₂) hQ0).le (by positivity)

lemma summable_instanton_gaussian_mul_pow {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    Summable (fun Q : ℤ => Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2) * K ^ n) := by
    have hlim : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ)) * K) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)
      simpa [zero_mul] using h1.mul_const K
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N₀))
    have hle : Real.exp (-c * ((m + N₀ : ℕ) : ℝ)) * K ≤ 1 / 2 := by
      have hd := hN₀ (m + N₀) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd; exact hd.le
    calc Real.exp (-c * ((m + N₀ : ℕ) : ℝ) ^ 2) * K ^ (m + N₀)
        = (Real.exp (-c * ((m + N₀ : ℕ) : ℝ)) * K) ^ (m + N₀) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (1 / 2) ^ (m + N₀) := pow_le_pow_left₀ (by positivity) hle _
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩

/-- **Absolute Summability of `qed2LeadingSectorPartition` over all `Q ∈ ℤ`:**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, and `m_f ∈ ℝ`, the topological flux sum converges
absolutely. -/
theorem summable_qed2LeadingSectorPartition_terms {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ m_f : ℝ) :
    Summable (fun Q : ℤ =>
      ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (leadingSectorWeight L₁ L₂ e m_f Q : ℂ)‖) := by
  set c : ℝ := 2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))
  have hc : 0 < c := by dsimp [c]; positivity
  set K : ℝ := |m_f| * Real.sqrt (max (L₁ * L₂ / 2) 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let S₀ : Finset ℤ := {0, 1, -1}
  have hdom : Summable (fun Q : ℤ =>
      (if Q ∈ S₀ then |leadingSectorWeight L₁ L₂ e m_f Q| else 0) +
        Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs) :=
    (summable_of_ne_finset_zero (s := S₀) fun Q hQ => if_neg hQ).add
      (summable_instanton_gaussian_mul_pow hc hK)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Q => ?_) hdom
  have hphase : ‖Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (θ : ℂ) * (Q : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im]
    rw [hre, Real.exp_zero]
  rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hQ : Q ∈ S₀
  · rw [if_pos hQ]; linarith [show 0 ≤ Real.exp (-c * (Q : ℝ) ^ 2) * K ^ Q.natAbs by positivity]
  · rw [if_neg hQ, zero_add]
    have hge2 : 2 ≤ Q.natAbs := by
      have h0 : Q ≠ 0 := fun h => hQ (by simp [S₀, h])
      have h1 : Q ≠ 1 := fun h => hQ (by simp [S₀, h])
      have hm1 : Q ≠ -1 := fun h => hQ (by simp [S₀, h])
      omega
    have hle := norm_leadingSectorWeight_ge2_le (e := e) hL₁ hL₂ (abs_nonneg m_f) le_rfl hge2
    have hc_eq : -fluxMaxwellActionRect L₁ L₂ e Q = -c * (Q : ℝ) ^ 2 := by
      dsimp [fluxMaxwellActionRect, c]; ring
    rwa [hc_eq] at hle

/-! ### 4. Exact Finite-Volume Sachs–Wipf Condensate Density & `Q = +2` Two-Point Amplitude -/

/-- Exact finite-volume single-instanton (`|Q| = 1`) chiral condensate density (per unit area):
`C_dens(L₁, L₂, e) = exp(-2π²/(e² A)) · (det'_ζ(D_1) / A) · 𝔼[e^{±2eφ(x)}] / Z_flat(L₁, L₂)`. -/
def chiralCondDensity (L₁ L₂ e : ℝ) : ℝ :=
  Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
    (primedDetZeta (L₁ * L₂) 1 / (L₁ * L₂)) *
    oscZeroModeAvg L₁ L₂ e / flatPartitionRect L₁ L₂

/-- Exact finite-volume two-instanton (`Q = +2`) same-chirality two-point density amplitude
combining the flat-holonomy-averaged fermionic Slater determinant `slaterDet2Avg χ₁ χ₂ x y`
(vanishing at coincidence `x = y` by Pauli exclusion and integrating to `2` over `T² × T²`) with
the oscillating-mode two-point expectation `exp(4 e² (K + G(x - y)))`. -/
def chiralTwoPtDensity (L₁ L₂ e : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) : ℝ :=
  Real.exp (-fluxMaxwellActionRect L₁ L₂ e 2) *
    primedDetZeta (L₁ * L₂) 2 *
    slaterDet2Avg χ₁ χ₂ x y *
    Real.exp (4 * e ^ 2 * (oscPointVar L₁ L₂ e + oscGreen L₁ L₂ e (x - y))) /
    flatPartitionRect L₁ L₂

theorem chiralCondDensity_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    0 < chiralCondDensity L₁ L₂ e :=
  div_pos (mul_pos (mul_pos (Real.exp_pos _) (div_pos (primedDetZeta_pos (mul_pos hL₁ hL₂) one_ne_zero)
    (mul_pos hL₁ hL₂))) (oscZeroModeAvg_pos hL₁ hL₂ e)) (flatPartitionRect_pos hL₁ hL₂)

theorem chiralTwoPtDensity_nonneg {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ)
    (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) :
    0 ≤ chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (primedDetZeta_pos (mul_pos hL₁ hL₂) (by decide)).le)
    (slaterDet2Avg_nonneg χ₁ χ₂ x y)) (Real.exp_pos _).le) (flatPartitionRect_pos hL₁ hL₂).le

/-- **Exact Pauli Exclusion at Coincidence `x = y`:** `chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x x = 0`. -/
theorem chiralTwoPtDensity_self (L₁ L₂ e : ℝ) (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x : ℝ × ℝ) :
    chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x x = 0 := by
  simp [chiralTwoPtDensity, slaterDet2Avg_self]

theorem chiralTwoPtDensity_pos_of_slater_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ)
    {χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ} {x y : ℝ × ℝ} (hs : 0 < slaterDet2Avg χ₁ χ₂ x y) :
    0 < chiralTwoPtDensity L₁ L₂ e χ₁ χ₂ x y :=
  div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _)
    (primedDetZeta_pos (mul_pos hL₁ hL₂) (by decide))) hs) (Real.exp_pos _))
    (flatPartitionRect_pos hL₁ hL₂)

/-- **Exact Finite-Volume Sachs–Wipf Chiral Condensate Formula (`hep-th/9110085` / `arXiv:1005.1822`):**
`chiralCondDensity L₁ L₂ e = exp(-2π²/(e² A)) · (η(i L₂/L₁)² / L₁) · exp(2 e² K(L₁, L₂, e))`,
where `exp(2 e² K)` is derived directly as `∫ exp(±2eφ(x)) ∂schwingerMeasureRect`. -/
theorem chiralCondDensity_eq_sachs_wipf {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    chiralCondDensity L₁ L₂ e =
      Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) *
        Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by
  unfold chiralCondDensity flatPartitionRect fluxMaxwellActionRect
  rw [primedDetZeta_one, oscZeroModeAvg_eq_exp hL₁ hL₂ e]
  have hact : -(2 * Real.pi ^ 2 * ((1 : ℤ) : ℝ) ^ 2 / (e ^ 2 * (L₁ * L₂))) =
      -2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by simp; ring
  have hsqrt : Real.sqrt (L₁ * L₂ / 2) * Real.sqrt (2 * (L₂ / L₁)) = L₂ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : L₁ * L₂ / 2 * (2 * (L₂ / L₁)) = L₂ ^ 2 := by field_simp [hL₁.ne']
    rw [hprod, Real.sqrt_sq hL₂.le]
  rw [hact, one_div, div_inv_eq_mul]
  calc Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * (Real.sqrt (L₁ * L₂ / 2) / (L₁ * L₂)) *
        Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) *
        (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2)
      = Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
        ((Real.sqrt (L₁ * L₂ / 2) * Real.sqrt (2 * (L₂ / L₁))) / (L₁ * L₂) * dedekindEtaRect (L₂ / L₁) ^ 2) *
        Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by ring
    _ = Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) *
        Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := by
        rw [hsqrt]; congr 1; congr 1; field_simp [hL₁.ne', hL₂.ne']

/-- Exact modular `S`-invariance (`L₁ ↔ L₂`) of `chiralCondDensity`. -/
theorem chiralCondDensity_modular_S {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    chiralCondDensity L₁ L₂ e = chiralCondDensity L₂ L₁ e := by
  unfold chiralCondDensity fluxMaxwellActionRect
  rw [mul_comm L₂ L₁, oscZeroModeAvg_modular_S hL₁ hL₂ e, flatPartitionRect_modular_S hL₁ hL₂]

/-- Strict enhancement of the full oscillating-mode condensate density over the constant-field-only
value `e^{-2π²/(e²A)} η(i L₂/L₁)² / L₁` whenever `e ≠ 0`. -/
theorem chiralCondDensity_gt_constField {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0) :
    Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) <
      chiralCondDensity L₁ L₂ e := by
  rw [chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e]
  have hbase : 0 < Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) := by
    have hη := dedekindEtaRect_pos (div_pos hL₂ hL₁)
    positivity
  have hK : 0 < 2 * e ^ 2 * oscPointVar L₁ L₂ e :=
    mul_pos (mul_pos two_pos (sq_pos_of_ne_zero he)) (oscPointVar_pos hL₁ hL₂ e)
  have hexp : 1 < Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) := Real.one_lt_exp_iff.mpr hK
  nlinarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
