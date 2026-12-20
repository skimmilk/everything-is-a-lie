/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.SchwingerModel2DAnomaly
import EverythingIsALie.Bridge.YangMills2DU1ThetaVacuum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# 2D Schwinger Model (`QED₂`): Bosonized Effective Action, Charge Screening, Fractional Confinement, and Chiral Condensate

Builds on `SchwingerModel2DAnomaly` and `YangMills2DU1ThetaVacuum` to formalize the bosonized
effective action (assembled from the 2D axial anomaly rather than derived directly from the
fermionic path integral) and classical/semiclassical consequences of the 2D Schwinger model:

1. **Bosonized Effective Action, Strict Mass Gap, and 1D Yukawa Green's Function:**
   Combines the Maxwell action `(1/2) k⁴ |φ̂|²` with the Fujikawa anomaly `(1/2) m_γ² k² |φ̂|²` via
   the partial-fraction identity `1 / (k² (k² + m_γ²)) = (1 / m_γ²)(1/k² - 1/(k² + m_γ²))`
   and Gaussian auxiliary-field completion of the square to a free massive scalar of mass
   `m_γ = |e| / √π > 0` with dispersion `E(p) = √(p² + e² / π)` and 1D screened Yukawa
   Green's function `G(x) = exp(-m_γ |x|) / (2 m_γ)`.
2. **Charge Screening vs. Fractional-Charge Confinement & Classical Bosonized Potential (Coleman 1976):**
   - In the massless Schwinger model (`m_f = 0`), static probes of charge `q_ext` have Yukawa
     potential `V(L) = (q_ext² / (2 m_γ)) (1 - exp(-m_γ L))`: short-distance linear slope
     `V'(0) = q_ext² / 2`, bounded plateau `V(L) → q_ext² / (2 m_γ)`, and vanishing string tension
     `V(L) / L → 0` (perimeter law, contrasting with pure 2D `U(1)` Yang–Mills where
     `u1ThetaStringTension 1 0 = 1 / 2 > 0`).
   - To first order in `m_f > 0`, `E_vac(θ) = -Σ m_f cos θ` shifts under a probe `q_ext` by
     `θ ↦ θ + 2π q_ext / e`, yielding `σ(e, m_f, q_ext, θ) = Σ m_f (cos θ - cos(θ + 2π q_ext / e))`:
     zero for ALL integer charges `q_ext = n e` (`n ∈ ℤ`), and at `θ = 0` strictly positive
     if and only if `q_ext / e ∉ ℤ` (integer charges screen; fractional charges confine).
   - Proves spontaneous CP breaking of the **classical bosonized potential** at `θ = π` above the
     **semiclassical (mean-field) threshold** `m_f > m_γ / (2 e^γ)` (`m_f / |e| > 1 / (2 e^γ √π) ≈ 0.158`;
     the quantum critical point is `m / e ≈ 0.3335`, Byrnes–Sriganesh–Bursill–Hamer 2002):
     `V_Coleman(Φ; π) = (1/2) m_γ² Φ² + Σ m_f cos(2√π Φ)` is CP-even and attains its global minimum
     on `ℝ` at two distinct nonzero CP-conjugate vacua `±Φ_* ≠ 0`.
3. **Exact Chiral Condensate & Cluster Decomposition (`besselK0`, `schwingerChiralCorrelator`):**
   - Defines `⟨ψ̄ψ⟩_θ = -(e^γ / (2π)) m_γ cos θ` using `Real.eulerMascheroniConstant` (proved equal
     to `lim_{N → ∞} (H_N - log N)` with `1/2 < γ < 2/3`), proving `2π`-periodicity, CP invariance,
     vanishing at `θ = π/2`, and strict negativity at `θ = 0`.
   - Defines the exact 2D modified Bessel function `K_0(z) = ∫₀^∞ exp(-z cosh t) dt` and proves
     `0 < K_0(z) ≤ exp(-z) √(π / (2 z)) → 0` as `z → ∞`.
   - Taking the exact bosonization dictionary input for the 2-point chiral bilinear correlator
     `G_{+-}(r; e) = (e^γ m_γ / (4π))² exp(4π Δ(r; m_γ))` with `Δ(r; m) = K_0(m r) / (2π)`, proves
     exact long-distance clustering `G_{+-}(r; e) → (e^γ m_γ / (4π))² = (|⟨ψ̄ψ⟩_0| / 2)² > 0`.
-/

namespace EverythingIsALie.Bridge.SchwingerModel2D

open scoped Real BigOperators
open MeasureTheory Filter Topology EverythingIsALie.Bridge.YangMills2DU1ThetaVacuum

noncomputable section

/-! ### 1. Exact Bosonized Effective Action, Strict Mass Gap & 1D Yukawa Green's Function -/

/-- Momentum-space effective Hodge-scalar inverse propagator `k² (k² + m_γ²)`. -/
def schwingerEffectiveKernel (e ksq : ℝ) : ℝ := ksq * (ksq + schwingerMass e ^ 2)

/-- Massive Schwinger boson Euclidean propagator `(k² + m_γ²)⁻¹`. -/
def schwingerBosonProp (e ksq : ℝ) : ℝ := (ksq + schwingerMass e ^ 2)⁻¹

/-- Exact relativistic dispersion relation `E(p) = √(p² + m_γ²)` of the Schwinger boson. -/
def schwingerDispersion (e p : ℝ) : ℝ := Real.sqrt (p ^ 2 + schwingerMass e ^ 2)

/-- Exact partial-fraction decomposition of the 2D Schwinger Hodge-scalar propagator:
`1 / (k² (k² + m_γ²)) = (1 / m_γ²) (1 / k² - 1 / (k² + m_γ²))`. -/
theorem schwinger_propagator_partial_fraction {e ksq : ℝ} (he : e ≠ 0)
    (hk : ksq ≠ 0) (hkm : ksq + schwingerMass e ^ 2 ≠ 0) :
    (schwingerEffectiveKernel e ksq)⁻¹ =
      (schwingerMass e ^ 2)⁻¹ * (ksq⁻¹ - schwingerBosonProp e ksq) := by
  have hm : schwingerMass e ≠ 0 := (schwingerMass_pos he).ne'
  unfold schwingerEffectiveKernel schwingerBosonProp
  field_simp [hm, hk, hkm]; ring

/-- Exact auxiliary-field Gaussian completion of the square in 2D Euclidean bosonization:
`(1/2) F² - i (e/√π) F Φ + (1/2) k² Φ² = (1/2) (F - i (e/√π) Φ)² + (1/2) (k² + m_γ²) Φ²`. -/
theorem schwinger_bosonization_complete_square (e ksq : ℝ) (F Φ : ℂ) :
    (1 / 2 : ℂ) * F ^ 2 - Complex.I * ((e / Real.sqrt Real.pi : ℝ) : ℂ) * F * Φ +
        (1 / 2 : ℂ) * (ksq : ℂ) * Φ ^ 2 =
      (1 / 2 : ℂ) * (F - Complex.I * ((e / Real.sqrt Real.pi : ℝ) : ℂ) * Φ) ^ 2 +
        (1 / 2 : ℂ) * ((ksq + schwingerMass e ^ 2 : ℝ) : ℂ) * Φ ^ 2 := by
  have hsq : (((e / Real.sqrt Real.pi : ℝ) : ℂ) ^ 2) = ((schwingerMass e ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, schwingerMass_sq]
  rw [Complex.ofReal_add]
  linear_combination ((1 / 2 : ℂ) * Φ ^ 2) * hsq +
    ((1 / 2 : ℂ) * ((e / Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 * Φ ^ 2) * Complex.I_mul_I.symm

/-- Exact ratio `(1/2) (k⁴ + m_γ² k²) / k² = (1/2) (k² + m_γ²)` identifying the physical massive
Klein–Gordon kernel of the bosonized Schwinger field `Φ = (e / √π) φ`. -/
theorem schwinger_boson_kinetic_kernel (e : ℝ) {ksq : ℝ} (hk : ksq ≠ 0) :
    (1 / 2 : ℝ) * ((ksq ^ 2 + schwingerMass e ^ 2 * ksq) / ksq) =
      (1 / 2 : ℝ) * (ksq + schwingerMass e ^ 2) := by
  field_simp [hk]

theorem schwingerDispersion_zero (e : ℝ) : schwingerDispersion e 0 = schwingerMass e := by
  unfold schwingerDispersion; rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (schwingerMass_nonneg e)]
theorem schwingerDispersion_sq (e p : ℝ) : schwingerDispersion e p ^ 2 = p ^ 2 + e ^ 2 / Real.pi := by
  unfold schwingerDispersion; rw [Real.sq_sqrt (by positivity), schwingerMass_sq]
theorem schwingerMass_le_dispersion (e p : ℝ) : schwingerMass e ≤ schwingerDispersion e p := by
  unfold schwingerDispersion
  calc schwingerMass e = Real.sqrt (schwingerMass e ^ 2) := (Real.sqrt_sq (schwingerMass_nonneg e)).symm
    _ ≤ Real.sqrt (p ^ 2 + schwingerMass e ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
theorem schwingerDispersion_pos {e : ℝ} (he : e ≠ 0) (p : ℝ) : 0 < schwingerDispersion e p :=
  lt_of_lt_of_le (schwingerMass_pos he) (schwingerMass_le_dispersion e p)

/-- Exact 1D static Yukawa Green's function `G_m(x) = exp(-m |x|) / (2 m)` solving
`(-∂_x² + m²) G_m(x) = δ(x)`. -/
def yukawaGreen1D (m x : ℝ) : ℝ := Real.exp (-m * |x|) / (2 * m)

theorem yukawaGreen1D_zero (m : ℝ) : yukawaGreen1D m 0 = 1 / (2 * m) := by
  simp [yukawaGreen1D]

/-- On `(0, ∞)`, `G_m(x) = exp(-m x) / (2 m)` solves the screened Helmholtz ODE `G''(x) = m² G(x)`
with right derivative `-1 / 2` at `x = 0⁺` and left derivative `+1 / 2` at `x = 0⁻` (unit jump). -/
theorem yukawaGreen1D_ode_and_jump {m : ℝ} (hm : 0 < m) :
    (∀ x > 0, HasDerivAt (yukawaGreen1D m) (-(Real.exp (-m * x) / 2)) x ∧
      HasDerivAt (fun t => -(Real.exp (-m * t) / 2)) (m ^ 2 * yukawaGreen1D m x) x) ∧
    HasDerivWithinAt (yukawaGreen1D m) (-(1 / 2 : ℝ)) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (yukawaGreen1D m) (1 / 2 : ℝ) (Set.Iic 0) 0 := by
  have hd_pos : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-m * t) / (2 * m))
      (-(Real.exp (-m * x) / 2)) x := fun x => by
    have h1 := (((hasDerivAt_id x).const_mul (-m)).exp).div_const (2 * m)
    refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [hm.ne']
  have hd_neg : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (m * t) / (2 * m))
      (Real.exp (m * x) / 2) x := fun x => by
    have h1 := (((hasDerivAt_id x).const_mul m).exp).div_const (2 * m)
    refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [hm.ne']
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hd_pos x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [yukawaGreen1D, abs_of_pos (Set.mem_Ioi.mp ht)]
  · have h2 := ((((hasDerivAt_id x).const_mul (-m)).exp).div_const 2).neg
    refine h2.congr_deriv ?_
    unfold yukawaGreen1D; simp only [id_eq, abs_of_pos hx]; field_simp [hm.ne']
  · have h0 := (hd_pos 0).hasDerivWithinAt (s := Set.Ici 0)
    simp only [mul_zero, Real.exp_zero] at h0
    refine h0.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [yukawaGreen1D, abs_of_nonneg (Set.mem_Ici.mp ht)]
  · have h0 := (hd_neg 0).hasDerivWithinAt (s := Set.Iic 0)
    simp only [mul_zero, Real.exp_zero] at h0
    refine h0.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [yukawaGreen1D, abs_of_nonpos (Set.mem_Iic.mp ht)]

/-! ### 2. Exact Chiral Condensate Scale, Charge Screening & Fractional-Charge Confinement -/

/-- Exact massless Schwinger chiral condensate magnitude `Σ(e) = (e^γ / (2π)) m_γ`. -/
def chiralCondensateScale (e : ℝ) : ℝ :=
  (Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) * schwingerMass e

/-- Exact `θ`-dependent chiral condensate `⟨ψ̄ψ⟩_θ = -(e^γ / (2π)) m_γ cos θ`. -/
def schwingerChiralCondensate (e θ : ℝ) : ℝ := -chiralCondensateScale e * Real.cos θ

theorem chiralCondensateScale_pos {e : ℝ} (he : e ≠ 0) : 0 < chiralCondensateScale e :=
  mul_pos (div_pos (Real.exp_pos _) (by positivity)) (schwingerMass_pos he)
theorem schwingerChiralCondensate_periodic (e θ : ℝ) :
    schwingerChiralCondensate e (θ + 2 * Real.pi) = schwingerChiralCondensate e θ := by
  unfold schwingerChiralCondensate; rw [Real.cos_add_two_pi]
theorem schwingerChiralCondensate_cp (e θ : ℝ) :
    schwingerChiralCondensate e (-θ) = schwingerChiralCondensate e θ := by
  unfold schwingerChiralCondensate; rw [Real.cos_neg]
theorem schwingerChiralCondensate_pi_div_two (e : ℝ) :
    schwingerChiralCondensate e (Real.pi / 2) = 0 := by
  unfold schwingerChiralCondensate; rw [Real.cos_pi_div_two, mul_zero]
theorem schwingerChiralCondensate_zero_neg {e : ℝ} (he : e ≠ 0) :
    schwingerChiralCondensate e 0 < 0 := by
  unfold schwingerChiralCondensate; rw [Real.cos_zero, mul_one]; linarith [chiralCondensateScale_pos he]
theorem schwingerChiralCondensate_pi_pos {e : ℝ} (he : e ≠ 0) :
    0 < schwingerChiralCondensate e Real.pi := by
  unfold schwingerChiralCondensate; rw [Real.cos_pi]; linarith [chiralCondensateScale_pos he]

/-- Exact static Yukawa-screened quark–antiquark potential in the massless Schwinger model:
`V(L) = (q_ext² / (2 m_γ)) (1 - exp(-m_γ L))`. -/
def schwingerStaticPotential (e q_ext L : ℝ) : ℝ :=
  q_ext ^ 2 / (2 * schwingerMass e) * (1 - Real.exp (-schwingerMass e * L))

/-- Exact Euclidean rectangular `L × T` Wilson loop expectation in the massless Schwinger model. -/
def schwingerWilsonLoopMassless (e q_ext L T : ℝ) : ℝ :=
  Real.exp (-T * schwingerStaticPotential e q_ext L)

/-- Identification of `V(L)` with the screened 1D Green's function `q_ext² (G(0) - G(L))`. -/
theorem schwingerStaticPotential_eq_yukawaGreen (e q_ext : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    schwingerStaticPotential e q_ext L =
      q_ext ^ 2 * (yukawaGreen1D (schwingerMass e) 0 - yukawaGreen1D (schwingerMass e) L) := by
  unfold schwingerStaticPotential yukawaGreen1D
  rw [abs_zero, mul_zero, Real.exp_zero, abs_of_nonneg hL]; ring

theorem schwingerStaticPotential_bounds {e : ℝ} (he : e ≠ 0) (q_ext : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ schwingerStaticPotential e q_ext L ∧
      schwingerStaticPotential e q_ext L ≤ q_ext ^ 2 / (2 * schwingerMass e) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have h1 : Real.exp (-schwingerMass e * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 < Real.exp (-schwingerMass e * L) := Real.exp_pos _
  have hq : 0 ≤ q_ext ^ 2 / (2 * schwingerMass e) := by positivity
  unfold schwingerStaticPotential
  exact ⟨mul_nonneg hq (by linarith), by nlinarith⟩

/-- Short-distance (`L → 0`) linear slope `V'(0) = q_ext² / 2`, matching pure 2D `U(1)` Coulomb
confinement before dynamical screening sets in at `L ~ 1 / m_γ`. -/
theorem hasDerivAt_schwingerStaticPotential_zero {e : ℝ} (he : e ≠ 0) (q_ext : ℝ) :
    HasDerivAt (schwingerStaticPotential e q_ext) (q_ext ^ 2 / 2) 0 := by
  have hm : schwingerMass e ≠ 0 := (schwingerMass_pos he).ne'
  have hexp : HasDerivAt (fun L : ℝ => Real.exp (-schwingerMass e * L)) (-schwingerMass e) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-schwingerMass e)).exp).congr_deriv (by simp)
  have hsub := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).const_mul (q_ext ^ 2 / (2 * schwingerMass e))
  refine hsub.congr_deriv ?_; field_simp [hm]; ring

/-- **Exact Perimeter-Law Plateau in the Massless Schwinger Model:**
`V(L) → q_ext² / (2 m_γ)` (finite plateau) and `V(L) / L → 0` (vanishing string tension, NO area law). -/
theorem tendsto_schwingerStaticPotential_screening {e : ℝ} (he : e ≠ 0) (q_ext : ℝ) :
    Tendsto (schwingerStaticPotential e q_ext) atTop (nhds (q_ext ^ 2 / (2 * schwingerMass e))) ∧
    Tendsto (fun L : ℝ => schwingerStaticPotential e q_ext L / L) atTop (nhds 0) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hexp : Tendsto (fun L : ℝ => Real.exp (-schwingerMass e * L)) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hm)).congr fun L => by
        dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  have hplat : Tendsto (schwingerStaticPotential e q_ext) atTop
      (nhds (q_ext ^ 2 / (2 * schwingerMass e))) := by
    unfold schwingerStaticPotential
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (q_ext ^ 2 / (2 * schwingerMass e))
  exact ⟨hplat, hplat.div_atTop tendsto_id⟩

/-- First-order massive Schwinger `θ`-vacuum energy density `E_vac(θ) = -Σ(e) m_f cos θ`. -/
def schwingerVacEnergyPert (e m_f θ : ℝ) : ℝ := m_f * schwingerChiralCondensate e θ

/-- Exact first-order massive Schwinger string tension for probe charge `q_ext` in a `θ`-vacuum:
`σ(e, m_f, q_ext, θ) = E_vac(θ + 2π q_ext / e) - E_vac(θ) = Σ(e) m_f (cos θ - cos(θ + 2π q_ext / e))`. -/
def schwingerStringTension (e m_f q_ext θ : ℝ) : ℝ :=
  schwingerVacEnergyPert e m_f (θ + 2 * Real.pi * q_ext / e) - schwingerVacEnergyPert e m_f θ

theorem schwingerStringTension_eq_cos_diff (e m_f q_ext θ : ℝ) :
    schwingerStringTension e m_f q_ext θ =
      chiralCondensateScale e * m_f * (Real.cos θ - Real.cos (θ + 2 * Real.pi * q_ext / e)) := by
  unfold schwingerStringTension schwingerVacEnergyPert schwingerChiralCondensate; ring

theorem schwingerStringTension_massless (e q_ext θ : ℝ) :
    schwingerStringTension e 0 q_ext θ = 0 := by
  rw [schwingerStringTension_eq_cos_diff]; ring

/-- **Exact Charge Screening for All Integer External Charges (`q_ext ∈ e ℤ`):**
for every `n : ℤ`, `e ≠ 0`, `m_f`, and `θ`, `σ(e, m_f, n e, θ) = 0`. -/
theorem schwingerStringTension_int_eq_zero {e : ℝ} (he : e ≠ 0) (m_f : ℝ) (n : ℤ) (θ : ℝ) :
    schwingerStringTension e m_f ((n : ℝ) * e) θ = 0 := by
  rw [schwingerStringTension_eq_cos_diff,
    show θ + 2 * Real.pi * ((n : ℝ) * e) / e = θ + (n : ℤ) * (2 * Real.pi) by field_simp [he],
    Real.cos_add_int_mul_two_pi, sub_self, mul_zero]

/-- **Exact Fractional-Charge Confinement Criterion at `θ = 0` (Coleman 1976):**
for `e ≠ 0` and `m_f > 0`, `σ(e, m_f, q_ext, 0) ≥ 0`, vanishes iff `q_ext / e ∈ ℤ` (integer charges
screen), and is strictly positive iff `q_ext / e ∉ ℤ` (fractional charges confine linearly). -/
theorem schwingerStringTension_zero_theta_iff {e m_f : ℝ} (he : e ≠ 0) (hm : 0 < m_f) (q_ext : ℝ) :
    0 ≤ schwingerStringTension e m_f q_ext 0 ∧
    (schwingerStringTension e m_f q_ext 0 = 0 ↔ ∃ n : ℤ, q_ext = (n : ℝ) * e) ∧
    (0 < schwingerStringTension e m_f q_ext 0 ↔ ¬ ∃ n : ℤ, q_ext = (n : ℝ) * e) := by
  have hC : 0 < chiralCondensateScale e * m_f := mul_pos (chiralCondensateScale_pos he) hm
  have hval : schwingerStringTension e m_f q_ext 0 =
      chiralCondensateScale e * m_f * (1 - Real.cos (2 * Real.pi * q_ext / e)) := by
    rw [schwingerStringTension_eq_cos_diff, Real.cos_zero, zero_add]
  have hnn : 0 ≤ schwingerStringTension e m_f q_ext 0 := by
    rw [hval]; exact mul_nonneg hC.le (by linarith [Real.cos_le_one (2 * Real.pi * q_ext / e)])
  have hiff : schwingerStringTension e m_f q_ext 0 = 0 ↔ ∃ n : ℤ, q_ext = (n : ℝ) * e := by
    rw [hval, mul_eq_zero, or_iff_right hC.ne', sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : (n : ℝ) * (2 * Real.pi) * e = 2 * Real.pi * q_ext := by
        have h := congr_arg (· * e) hn; rwa [div_mul_cancel₀ _ he] at h
      have hdiv := congr_arg (· / (2 * Real.pi)) hmul
      field_simp [h2pi] at hdiv; linarith
    · rintro ⟨n, rfl⟩; exact ⟨n, by field_simp [he]⟩
  exact ⟨hnn, hiff, ⟨fun hpos h => hiff.mpr h ▸ hpos.ne' |>.elim rfl,
    fun h => lt_of_le_of_ne hnn (Ne.symm (mt hiff.mp h))⟩⟩

/-- Maximal fractional-charge confinement at half-integer probe `q_ext = e / 2`:
`σ(e, m_f, e / 2, 0) = 2 Σ(e) m_f > 0`, contrasting with `σ(e, m_f, e, 0) = 0` and pure 2D `U(1)`
Yang–Mills confinement `u1ThetaStringTension 1 0 = 1 / 2 > 0`. -/
theorem schwinger_vs_pure_u1_ym_contrast {e m_f : ℝ} (he : e ≠ 0) (hm : 0 < m_f) :
    schwingerStringTension e m_f (e / 2) 0 = 2 * chiralCondensateScale e * m_f ∧
    0 < schwingerStringTension e m_f (e / 2) 0 ∧
    schwingerStringTension e m_f ((1 : ℤ) * e) 0 = 0 ∧
    u1ThetaStringTension 1 0 = 1 / 2 := by
  have hhalf : schwingerStringTension e m_f (e / 2) 0 = 2 * chiralCondensateScale e * m_f := by
    rw [schwingerStringTension_eq_cos_diff, Real.cos_zero, zero_add,
      show 2 * Real.pi * (e / 2) / e = Real.pi by field_simp [he], Real.cos_pi]
    ring
  exact ⟨hhalf, by rw [hhalf]; linarith [mul_pos (chiralCondensateScale_pos he) hm],
    schwingerStringTension_int_eq_zero he m_f 1 0, u1Theta_string_tension_vanishing.1⟩

/-- Coleman's bosonized massive Schwinger potential `V_Coleman(Φ; θ) = (1/2) m_γ² Φ² - Σ m_f cos(2√π Φ - θ)`. -/
def colemanPotential (e m_f θ Φ : ℝ) : ℝ :=
  (1 / 2) * schwingerMass e ^ 2 * Φ ^ 2 -
    chiralCondensateScale e * m_f * Real.cos (2 * Real.sqrt Real.pi * Φ - θ)

theorem colemanPotential_pi_even (e m_f Φ : ℝ) :
    colemanPotential e m_f Real.pi (-Φ) = colemanPotential e m_f Real.pi Φ := by
  unfold colemanPotential
  rw [show 2 * Real.sqrt Real.pi * (-Φ) - Real.pi = -(2 * Real.sqrt Real.pi * Φ + Real.pi) by ring,
    Real.cos_neg, show 2 * Real.sqrt Real.pi * Φ + Real.pi = (2 * Real.sqrt Real.pi * Φ - Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]
  ring

/-- **Classical Spontaneous CP Breaking at `θ = π` for the Bosonized Schwinger Potential:**
above the semiclassical (mean-field) threshold `m_f > m_γ / (2 e^γ)` (i.e. `m_f / |e| > 1/(2 e^γ √π) ≈ 0.158`,
distinct from the quantum critical value `m / e ≈ 0.3335`), `Φ = 0` becomes a local maximum
(`V''(0; π) < 0`) and `colemanPotential e m_f π` attains its global minimum on `ℝ` at two distinct
nonzero CP-conjugate vacua `±Φ_*` (`Φ_* > 0`). -/
theorem coleman_cp_breaking_at_pi {e m_f : ℝ} (he : e ≠ 0)
    (hcrit : schwingerMass e < 2 * Real.exp Real.eulerMascheroniConstant * m_f) :
    ∃ Φ_star : ℝ, 0 < Φ_star ∧
      colemanPotential e m_f Real.pi Φ_star = colemanPotential e m_f Real.pi (-Φ_star) ∧
      colemanPotential e m_f Real.pi Φ_star < colemanPotential e m_f Real.pi 0 ∧
      (∀ Φ : ℝ, colemanPotential e m_f Real.pi Φ_star ≤ colemanPotential e m_f Real.pi Φ) ∧
      (∀ Φ : ℝ, colemanPotential e m_f Real.pi (-Φ_star) ≤ colemanPotential e m_f Real.pi Φ) := by
  let V : ℝ → ℝ := colemanPotential e m_f Real.pi
  let V' : ℝ → ℝ := fun Φ => schwingerMass e ^ 2 * Φ -
    2 * Real.sqrt Real.pi * chiralCondensateScale e * m_f * Real.sin (2 * Real.sqrt Real.pi * Φ)
  have hV_eq : ∀ Φ, V Φ = (1 / 2) * schwingerMass e ^ 2 * Φ ^ 2 +
      chiralCondensateScale e * m_f * Real.cos (2 * Real.sqrt Real.pi * Φ) := fun Φ => by
    simp only [V, colemanPotential, Real.cos_sub_pi]; ring
  have hV_deriv : ∀ Φ, HasDerivAt V (V' Φ) Φ := fun Φ => by
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * schwingerMass e ^ 2 * t ^ 2)
        (schwingerMass e ^ 2 * Φ) Φ :=
      (((hasDerivAt_pow 2 Φ).const_mul ((1 / 2) * schwingerMass e ^ 2))).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun t : ℝ => chiralCondensateScale e * m_f * Real.cos (2 * Real.sqrt Real.pi * t))
        (-(2 * Real.sqrt Real.pi * chiralCondensateScale e * m_f * Real.sin (2 * Real.sqrt Real.pi * Φ))) Φ :=
      ((((hasDerivAt_id Φ).const_mul (2 * Real.sqrt Real.pi)).cos).const_mul
        (chiralCondensateScale e * m_f)).congr_deriv (by simp; ring)
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hV_eq) |>.congr_deriv (by simp [V']; ring)
  have hV''0 : HasDerivAt V' (schwingerMass e * (schwingerMass e - 2 * Real.exp Real.eulerMascheroniConstant * m_f)) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (schwingerMass e ^ 2)
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.sqrt Real.pi)).sin).const_mul
      (2 * Real.sqrt Real.pi * chiralCondensateScale e * m_f))
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq, mul_zero, Real.cos_zero, mul_one, chiralCondensateScale]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_ne_zero]; rw [hsq]; ring
  have hneg_d2 : schwingerMass e * (schwingerMass e - 2 * Real.exp Real.eulerMascheroniConstant * m_f) < 0 :=
    mul_neg_of_pos_of_neg (schwingerMass_pos he) (by linarith)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hV''0
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, slope V' 0 t < 0 :=
    hslope.eventually (Iio_mem_nhds hneg_d2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hV_drop : V (δ / 2) < V 0 := by
    have hlt : (0 : ℝ) < δ / 2 := half_pos hδpos
    obtain ⟨c, ⟨hc0, hcδ⟩, hmc⟩ := exists_hasDerivAt_eq_slope V V' hlt
      (fun x _ => (hV_deriv x).continuousAt.continuousWithinAt) (fun x _ => hV_deriv x)
    have hc_neg : V' c < 0 := by
      have hsc : slope V' 0 c < 0 := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hc0]; linarith) hc0.ne'
      rw [slope_def_field, show V' 0 = 0 by simp [V'], sub_zero, sub_zero, div_lt_iff₀ hc0] at hsc
      linarith
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmc
    nlinarith
  have hm2 : 0 < schwingerMass e ^ 2 := sq_pos_of_pos (schwingerMass_pos he)
  have hC_pos : 0 < chiralCondensateScale e * m_f := by
    have hm_pos : 0 < m_f := by nlinarith [schwingerMass_pos he, Real.exp_pos Real.eulerMascheroniConstant]
    exact mul_pos (chiralCondensateScale_pos he) hm_pos
  let R : ℝ := max (δ / 2) (Real.sqrt (4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hδpos) (le_max_left _ _)
  have hcont : Continuous V := continuous_iff_continuousAt.mpr fun x => (hV_deriv x).continuousAt
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  have hΦ₀_lt0 : V Φ₀ < V 0 :=
    lt_of_le_of_lt (hΦ₀_min ⟨by linarith, le_max_left _ _⟩) hV_drop
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h => by subst h; exact lt_irrefl _ hΦ₀_lt0
  have hglobal : ∀ Φ : ℝ, V Φ₀ ≤ V Φ := fun Φ => by
    by_cases hmem : Φ ∈ Set.Icc (-R) R
    · exact hΦ₀_min hmem
    · have habs : R < |Φ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hR_ge : Real.sqrt (4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2) < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hsq_gt : 4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2 < Φ ^ 2 := by
        have h1 : Real.sqrt (4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2) < |Φ| :=
          hR_ge.trans habs
        rw [← sq_abs Φ, ← Real.sq_sqrt (by positivity : 0 ≤ 4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2)]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (4 * (chiralCondensateScale e * m_f) / schwingerMass e ^ 2)]) h1
      have hV0_val : V 0 = chiralCondensateScale e * m_f := by simp [hV_eq]
      have hVΦ_gt : V 0 < V Φ := by
        rw [hV0_val, hV_eq Φ]
        have hmul : 4 * (chiralCondensateScale e * m_f) < schwingerMass e ^ 2 * Φ ^ 2 := by
          have h := (div_lt_iff₀ hm2).mp hsq_gt; linarith
        nlinarith [Real.neg_one_le_cos (2 * Real.sqrt Real.pi * Φ)]
      exact (hΦ₀_lt0.trans hVΦ_gt).le
  refine ⟨|Φ₀|, abs_pos.mpr hΦ₀_ne, (colemanPotential_pi_even e m_f |Φ₀|).symm, ?_, ?_, ?_⟩
  · rcases le_or_gt 0 Φ₀ with h | h <;> (simp [abs_of_nonneg, abs_of_neg, colemanPotential_pi_even, h]; exact hΦ₀_lt0)
  · intro Φ; rcases le_or_gt 0 Φ₀ with h | h
    · rw [abs_of_nonneg h]; exact hglobal Φ
    · rw [abs_of_neg h, colemanPotential_pi_even]; exact hglobal Φ
  · intro Φ; rw [colemanPotential_pi_even]; rcases le_or_gt 0 Φ₀ with h | h
    · rw [abs_of_nonneg h]; exact hglobal Φ
    · rw [abs_of_neg h, colemanPotential_pi_even]; exact hglobal Φ

/-! ### 3. Exact Modified Bessel `K_0`, 2D Massive Propagator & Chiral Correlator Clustering -/

/-- Exact modified Bessel function of the second kind `K_0(z) = ∫₀^∞ exp(-z cosh t) dt`. -/
def besselK0 (z : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)

/-- Exact 2D Euclidean massive scalar propagator `Δ(r; m) = K_0(m r) / (2π)`. -/
def massiveScalarProp2D (m r : ℝ) : ℝ := besselK0 (m * r) / (2 * Real.pi)

/-- Exact massless Schwinger 2-point chiral bilinear correlator from the bosonization dictionary:
`G_{+-}(r; e) = ⟨(ψ̄ P_+ ψ)(x) (ψ̄ P_- ψ)(0)⟩ = (e^γ m_γ / (4π))² exp(4π Δ(r; m_γ))`. -/
def schwingerChiralCorrelator (e r : ℝ) : ℝ :=
  (chiralCondensateScale e / 2) ^ 2 * Real.exp (4 * Real.pi * massiveScalarProp2D (schwingerMass e) r)

private lemma one_add_half_sq_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 + u ^ 2 / 2 ≤ Real.cosh u by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have hneg := h (-t) (by linarith)
      rwa [neg_sq, Real.cosh_neg] at hneg
  intro u hu
  have hcosh_ge : ∀ x : ℝ, 1 ≤ Real.cosh x := fun x => by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hinv]; field_simp [hpos.ne']; nlinarith [sq_nonneg (Real.exp x - 1)]
  have hsinh_ge : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := fun x hx => by
    have hf : ∀ y : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh y - 1) y := fun y => by
      have h1 : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2) (Real.cosh y) y :=
        (((Real.hasDerivAt_exp y).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div_const 2).congr_deriv
          (by rw [Real.cosh_eq]; ring)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => Real.sinh_eq s)).sub (hasDerivAt_id y)
    have hmono : Monotone (fun s => Real.sinh s - s) :=
      monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt) fun y => by
        rw [(hf y).deriv]; linarith [hcosh_ge y]
    have h0 := hmono hx; simp only [Real.sinh_zero, sub_zero] at h0; linarith
  have hg : ∀ y : ℝ, HasDerivAt (fun s => Real.cosh s - (1 + s ^ 2 / 2)) (Real.sinh y - y) y := fun y => by
    have h1 : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2) (Real.sinh y) y :=
      (((Real.hasDerivAt_exp y).add ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div_const 2).congr_deriv
        (by rw [Real.sinh_eq]; ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 2) y y :=
      (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by simp)).const_add 1
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => Real.cosh_eq s)).sub h2
  have hmono2 : MonotoneOn (fun s => Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt).continuousOn
      (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hg y).deriv]; linarith [hsinh_ge y (interior_subset hy)])
  have h0 := hmono2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [Real.cosh_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at h0
  linarith

private lemma integrableOn_besselK0 {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-z) * Real.exp (-(z / 2) * t ^ 2)) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (half_pos hz)).const_mul (Real.exp (-z))
  refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [one_add_half_sq_le_cosh t])

/-- Strict positivity and exact exponential Gaussian upper bound
`0 < K_0(z) ≤ exp(-z) √(π / (2 z))` for all `z > 0`. -/
theorem besselK0_bounds {z : ℝ} (hz : 0 < z) :
    0 < besselK0 z ∧ besselK0 z ≤ Real.exp (-z) * Real.sqrt (Real.pi / (2 * z)) := by
  have hint := integrableOn_besselK0 hz
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-z) * Real.exp (-(z / 2) * t ^ 2)) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (half_pos hz)).const_mul (Real.exp (-z))
  have hpos : 0 < besselK0 z := by
    unfold besselK0
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun t : ℝ => Real.exp (-z * Real.cosh t)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun t => (Real.exp_pos _).ne'
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]; simp
  have hle : besselK0 z ≤ Real.exp (-z) * Real.sqrt (Real.pi / (2 * z)) := by
    unfold besselK0
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)
        ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z) * Real.exp (-(z / 2) * t ^ 2) :=
          setIntegral_mono_on hint hdom measurableSet_Ioi fun t _ => by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [one_add_half_sq_le_cosh t])
      _ = Real.exp (-z) * (Real.sqrt (Real.pi / (z / 2)) / 2) := by
          rw [integral_const_mul, integral_gaussian_Ioi (z / 2)]
      _ = Real.exp (-z) * Real.sqrt (Real.pi / (2 * z)) := by
          congr 1
          rw [show Real.pi / (z / 2) = 4 * (Real.pi / (2 * z)) by field_simp [hz.ne']; ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
  exact ⟨hpos, hle⟩

/-- Exact long-distance exponential decay `K_0(z) → 0` as `z → ∞`. -/
theorem tendsto_besselK0_zero : Tendsto besselK0 atTop (nhds 0) := by
  have hhi : Tendsto (fun z : ℝ => Real.exp (-z) * Real.sqrt (Real.pi / 2)) atTop (nhds 0) := by
    simpa [zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_id)).mul_const
        (Real.sqrt (Real.pi / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (eventually_atTop.mpr ⟨1, fun z hz => (besselK0_bounds (lt_of_lt_of_le zero_lt_one hz)).1.le⟩)
    (eventually_atTop.mpr ⟨1, fun z hz => ?_⟩)
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  calc besselK0 z ≤ Real.exp (-z) * Real.sqrt (Real.pi / (2 * z)) := (besselK0_bounds hzpos).2
    _ ≤ Real.exp (-z) * Real.sqrt (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le
          (by norm_num) (by linarith))) (Real.exp_pos _).le

/-- **Exact Cluster Decomposition of the 2-Point Chiral Bilinear Correlator:**
as `r → ∞`, `Δ(r; m_γ) = K_0(m_γ r) / (2π) → 0`, so
`G_{+-}(r; e) → (e^γ m_γ / (4π))² = (|⟨ψ̄ψ⟩_0| / 2)² > 0`, fixing the exact condensate magnitude. -/
theorem tendsto_schwingerChiralCorrelator {e : ℝ} (he : e ≠ 0) :
    Tendsto (schwingerChiralCorrelator e) atTop (nhds ((chiralCondensateScale e / 2) ^ 2)) ∧
    (∀ r > 0, (chiralCondensateScale e / 2) ^ 2 < schwingerChiralCorrelator e r) ∧
    2 * Real.sqrt ((chiralCondensateScale e / 2) ^ 2) = |schwingerChiralCondensate e 0| := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hprop : Tendsto (massiveScalarProp2D (schwingerMass e)) atTop (nhds 0) := by
    have hcomp := tendsto_besselK0_zero.comp (tendsto_id.const_mul_atTop hm)
    unfold massiveScalarProp2D
    simpa [zero_div] using hcomp.div_const (2 * Real.pi)
  have hexp : Tendsto (fun r : ℝ => Real.exp (4 * Real.pi * massiveScalarProp2D (schwingerMass e) r))
      atTop (nhds 1) := by
    have h4 : Tendsto (fun r : ℝ => 4 * Real.pi * massiveScalarProp2D (schwingerMass e) r)
        atTop (nhds 0) := by simpa [mul_zero] using hprop.const_mul (4 * Real.pi)
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h4
  have hlim : Tendsto (schwingerChiralCorrelator e) atTop (nhds ((chiralCondensateScale e / 2) ^ 2)) := by
    unfold schwingerChiralCorrelator
    simpa [mul_one] using hexp.const_mul ((chiralCondensateScale e / 2) ^ 2)
  refine ⟨hlim, fun r hr => ?_, ?_⟩
  · unfold schwingerChiralCorrelator massiveScalarProp2D
    have hK : 0 < besselK0 (schwingerMass e * r) := (besselK0_bounds (mul_pos hm hr)).1
    have hexp_gt : 1 < Real.exp (4 * Real.pi * (besselK0 (schwingerMass e * r) / (2 * Real.pi))) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hC2 : 0 < (chiralCondensateScale e / 2) ^ 2 := sq_pos_of_pos (half_pos (chiralCondensateScale_pos he))
    nlinarith
  · rw [Real.sqrt_sq (half_pos (chiralCondensateScale_pos he)).le, schwingerChiralCondensate,
      Real.cos_zero, mul_one, abs_neg, abs_of_pos (chiralCondensateScale_pos he)]
    ring

/-! ### 4. Master Summary Theorem & Explicit Non-Vacuity Checks -/

/-- **Master Summary Theorem for the 2D Schwinger Model (`QED₂`) Anomaly and Bosonized Effective Theory:**
packages the 2D Dirac–Clifford & spinor duality algebra, 1-loop Schwinger photon mass pole,
Fujikawa chiral anomaly limit, bosonized partial-fraction & massive dispersion spectrum, massless
charge screening (perimeter law), massive integer-charge screening vs. fractional-charge
confinement, classical bosonized potential CP breaking at `θ = π` above the semiclassical
threshold `m_f > m_γ / (2 e^γ)`, and chiral condensate clustering. -/
theorem schwinger_model_2d_master :
    (∀ μ : Fin 2, γ52E * γ2E μ = Complex.I • ∑ ν : Fin 2, eps2D μ ν • γ2E ν) ∧
    (∀ (e ksq : ℝ), ksq ≠ 0 →
      ksq + ksq * vacuumPolScalar e ksq 0 = ksq + schwingerMass e ^ 2) ∧
    (∀ (e : ℝ), e ≠ 0 → 0 < schwingerMass e ∧ ∀ p : ℝ, schwingerMass e ≤ schwingerDispersion e p) ∧
    (∀ (e q_ext : ℝ), e ≠ 0 →
      Tendsto (schwingerStaticPotential e q_ext) atTop (nhds (q_ext ^ 2 / (2 * schwingerMass e))) ∧
      Tendsto (fun L : ℝ => schwingerStaticPotential e q_ext L / L) atTop (nhds 0)) ∧
    (∀ (e m_f θ : ℝ) (n : ℤ), e ≠ 0 → schwingerStringTension e m_f ((n : ℝ) * e) θ = 0) ∧
    (∀ (e m_f q_ext : ℝ), e ≠ 0 → 0 < m_f →
      (0 < schwingerStringTension e m_f q_ext 0 ↔ ¬ ∃ n : ℤ, q_ext = (n : ℝ) * e)) ∧
    (∀ (e m_f : ℝ), e ≠ 0 → schwingerMass e < 2 * Real.exp Real.eulerMascheroniConstant * m_f →
      ∃ Φ_star > 0, colemanPotential e m_f Real.pi Φ_star < colemanPotential e m_f Real.pi 0 ∧
        ∀ Φ : ℝ, colemanPotential e m_f Real.pi Φ_star ≤ colemanPotential e m_f Real.pi Φ) ∧
    (∀ (e : ℝ), e ≠ 0 →
      schwingerChiralCondensate e 0 < 0 ∧
      Tendsto (schwingerChiralCorrelator e) atTop (nhds ((chiralCondensateScale e / 2) ^ 2))) ∧
    (Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop (nhds Real.eulerMascheroniConstant) ∧
      (1 / 2 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 2 / 3) :=
  ⟨γ52E_mul_γ2E_duality, fun e _ hk => dressed_photon_inv_prop_massless e hk,
    fun _ he => ⟨schwingerMass_pos he, schwingerMass_le_dispersion _⟩,
    fun _ q he => tendsto_schwingerStaticPotential_screening he q,
    fun _ m_f θ n he => schwingerStringTension_int_eq_zero he m_f n θ,
    fun _ _ q he hm => (schwingerStringTension_zero_theta_iff he hm q).2.2,
    fun _ _ he hc => by
      obtain ⟨Φ, hpos, _, hlt, hmin, _⟩ := coleman_cp_breaking_at_pi he hc
      exact ⟨Φ, hpos, hlt, hmin⟩,
    fun _ he => ⟨schwingerChiralCondensate_zero_neg he, (tendsto_schwingerChiralCorrelator he).1⟩,
    ⟨Real.tendsto_harmonic_sub_log, Real.one_half_lt_eulerMascheroniConstant,
      Real.eulerMascheroniConstant_lt_two_thirds⟩⟩

/-- Explicit non-vacuity sanity check at `e = 1, m_f = 1`: verifies concrete coupling witness,
strict mass gap, integer-charge screening, half-charge confinement, Coleman CP-breaking threshold,
and chiral condensate negativity. -/
theorem schwinger_model_2d_nonvacuity_check :
    0 < schwingerMass 1 ∧
    schwingerStringTension 1 1 ((1 : ℤ) * 1) 0 = 0 ∧
    0 < schwingerStringTension 1 1 (1 / 2) 0 ∧
    schwingerMass 1 < 2 * Real.exp Real.eulerMascheroniConstant * 1 ∧
    schwingerChiralCondensate 1 0 < 0 := by
  have hmass_lt : schwingerMass 1 < 1 := by
    unfold schwingerMass
    rw [abs_one, div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)]
    have h1 : (1 : ℝ) < Real.pi := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi
    exact (Real.sqrt_lt_sqrt zero_le_one h1).trans_eq' (by simp)
  have hexp_gt : (1 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.one_lt_exp_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  exact ⟨schwingerMass_pos one_ne_zero, schwingerStringTension_int_eq_zero one_ne_zero 1 1 0,
    (schwinger_vs_pure_u1_ym_contrast one_ne_zero zero_lt_one).2.1,
    by linarith, schwingerChiralCondensate_zero_neg one_ne_zero⟩

end

end EverythingIsALie.Bridge.SchwingerModel2D
