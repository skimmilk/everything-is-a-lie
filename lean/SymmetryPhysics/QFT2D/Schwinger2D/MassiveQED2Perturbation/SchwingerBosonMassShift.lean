/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Bosonization
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.InfiniteVolumeCondensateMaster

/-!
# First-Order `O(m_f)` Curvature Shift in the Bosonized Massive Schwinger Potential

Analyzes the effective bosonized massive Schwinger potential
`V_bos(m_γ, m_f, θ; φ) = (1/2) m_γ² φ² - m_f · (m_γ e^γ / (2π)) cos(2√π φ - θ)`,
using the proved infinite-volume chiral condensate coefficient `m_γ e^γ / (2π) = 2 · infiniteVolumeChiralCondensate e`
(identical to `colemanPotential e m_f θ φ` when `m_γ = schwingerMass e`):

1. **Unique Vacuum Field Below the Dashen Threshold (`dashenThresholdMass`,
   `existsUnique_bosonVacuumField`, `bosonVacuumField`):**
   for every `m_γ > 0`, `θ ∈ ℝ`, and `|m_f| < m_γ / (2 e^γ)`, proves `V_bos''(φ) > 0` globally
   on `ℝ`, so `V_bos` has a unique critical point and unique global minimizer `φ_*(m_γ, m_f, θ)`.
   Proves `φ_*(m_γ, m_f, 0) = 0` and `φ_*(m_γ, m_f, π) = 0` identically for `|m_f| < m_γ / (2 e^γ)`,
   derives the explicit quadratic remainder bound
   `|φ_* - (m_f e^γ / (m_γ √π)) sin θ| ≤ (2 e^{2γ} / m_γ²) m_f²`, and deduces the exact first-order
   derivative `∂_{m_f}|_0 φ_* = (e^γ / (m_γ √π)) sin θ`.
2. **Exact First-Order Curvature Coefficient `2 m_γ e^γ cos θ` (`bosonMassSq`,
   `hasDerivAt_bosonMassSq_zero`):**
   defines `bosonMassSq m_γ m_f θ := V_bos''(φ_*(m_γ, m_f, θ))`, proves the explicit quadratic
   remainder bound `|bosonMassSq - (m_γ² + 2 m_f m_γ e^γ cos θ)| ≤ 4 e^{2γ} m_f²`, deduces the
   exact first-order derivative
   `HasDerivAt (fun m_f => bosonMassSq m_γ m_f θ) (2 * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) 0`,
   identifies `2 m_γ e^γ cos θ = 4π · (2 · infiniteVolumeChiralCondensate e · cos θ)`, and verifies
   strict positivity at `θ = 0`, strict negativity at `θ = π`, and vanishing at `θ = π / 2`.
3. **Consistency with the Dashen Semiclassical CP-Breaking Threshold at `θ = π`
   (`dashen_instability_threshold_iff`, `dashen_threshold_triggers_cp_breaking`):**
   proves `V_bos''(0; θ = π) < 0 ↔ m_f / m_γ > 1 / (2 e^γ) ↔ m_f / |e| > 1 / (2 e^γ √π)` and
   connects directly to `coleman_cp_breaking_at_pi` in `Bosonization.lean`.

**Explicit Scope Note:** The coefficient `2 m_γ e^γ cos θ` is the exact first-order `O(m_f)` shift
of the mass-squared curvature `V_bos''(φ_*)` derived from the second derivative of the effective
bosonized cosine potential `V_bos`. Identifying the physical particle mass of the massive Schwinger
boson requires locating the pole of the full two-point correlation function in a non-perturbatively
constructed massive `QED₂` Hilbert space, which remains open and is not claimed here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-! ### 1. Effective Bosonized Potential & Derivatives -/

/-- Effective bosonized massive Schwinger potential with the proved infinite-volume condensate
coefficient `m_γ e^γ / (2π)`:
`V_bos(m_γ, m_f, θ; φ) = (1/2) m_γ² φ² - m_f · (m_γ e^γ / (2π)) cos(2√π φ - θ)`. -/
def bosonizedPotential (m_γ m_f θ φ : ℝ) : ℝ :=
  (1 / 2) * m_γ ^ 2 * φ ^ 2 -
    m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) *
      Real.cos (2 * Real.sqrt Real.pi * φ - θ)

/-- First derivative of `bosonizedPotential` with respect to `φ`:
`V_bos'(φ) = m_γ² φ + m_f · (m_γ e^γ / √π) sin(2√π φ - θ)`. -/
def bosonizedPotentialDeriv (m_γ m_f θ φ : ℝ) : ℝ :=
  m_γ ^ 2 * φ +
    m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi) *
      Real.sin (2 * Real.sqrt Real.pi * φ - θ)

/-- Second derivative (curvature) of `bosonizedPotential` with respect to `φ`:
`V_bos''(φ) = m_γ² + 2 m_f m_γ e^γ cos(2√π φ - θ)`. -/
def bosonizedPotentialDeriv2 (m_γ m_f θ φ : ℝ) : ℝ :=
  m_γ ^ 2 +
    2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant *
      Real.cos (2 * Real.sqrt Real.pi * φ - θ)

/-- Semiclassical Dashen instability threshold mass `m_γ / (2 e^γ)`. -/
def dashenThresholdMass (m_γ : ℝ) : ℝ :=
  m_γ / (2 * Real.exp Real.eulerMascheroniConstant)

/-- Exact identification of `bosonizedPotential (schwingerMass e)` with `colemanPotential e`. -/
theorem bosonizedPotential_eq_colemanPotential (e m_f θ φ : ℝ) :
    bosonizedPotential (schwingerMass e) m_f θ φ = colemanPotential e m_f θ φ := by
  unfold bosonizedPotential colemanPotential chiralCondensateScale
  ring

/-- Exact identification of the bosonized cosine amplitude with `2 · infiniteVolumeChiralCondensate e`. -/
theorem condensate_coeff_eq_two_mul_infVol (e : ℝ) :
    schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) =
      2 * infiniteVolumeChiralCondensate e := by
  unfold infiniteVolumeChiralCondensate; ring

theorem hasDerivAt_bosonizedPotential (m_γ m_f θ φ : ℝ) :
    HasDerivAt (bosonizedPotential m_γ m_f θ) (bosonizedPotentialDeriv m_γ m_f θ φ) φ := by
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * m_γ ^ 2 * t ^ 2) (m_γ ^ 2 * φ) φ :=
    ((hasDerivAt_pow 2 φ).const_mul ((1 / 2) * m_γ ^ 2)).congr_deriv (by simp; ring)
  have harg : HasDerivAt (fun t : ℝ => 2 * Real.sqrt Real.pi * t - θ) (2 * Real.sqrt Real.pi) φ := by
    simpa using ((hasDerivAt_id φ).const_mul (2 * Real.sqrt Real.pi)).sub_const θ
  have h2 := (harg.cos).const_mul (m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)))
  refine (h1.sub h2).congr_deriv ?_
  unfold bosonizedPotentialDeriv
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsin : Real.sin (φ * 2 * Real.sqrt Real.pi - θ) = Real.sin (2 * Real.sqrt Real.pi * φ - θ) := by
    congr 1; ring
  field_simp [Real.pi_ne_zero, hrt]
  rw [hsin]
  linear_combination (m_f * Real.exp Real.eulerMascheroniConstant * Real.sin (2 * Real.sqrt Real.pi * φ - θ) * m_γ) * hsq

theorem hasDerivAt_bosonizedPotentialDeriv (m_γ m_f θ φ : ℝ) :
    HasDerivAt (bosonizedPotentialDeriv m_γ m_f θ) (bosonizedPotentialDeriv2 m_γ m_f θ φ) φ := by
  have h1 : HasDerivAt (fun t : ℝ => m_γ ^ 2 * t) (m_γ ^ 2) φ := by
    simpa using (hasDerivAt_id φ).const_mul (m_γ ^ 2)
  have harg : HasDerivAt (fun t : ℝ => 2 * Real.sqrt Real.pi * t - θ) (2 * Real.sqrt Real.pi) φ := by
    simpa using ((hasDerivAt_id φ).const_mul (2 * Real.sqrt Real.pi)).sub_const θ
  have h2 := (harg.sin).const_mul (m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi))
  refine (h1.add h2).congr_deriv ?_
  unfold bosonizedPotentialDeriv2
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hrt]

/-! ### 2. Global Strict Convexity & Unique Vacuum Field Below the Dashen Threshold -/

/-- Below the Dashen threshold `|m_f| < m_γ / (2 e^γ)`, `V_bos''(φ) > 0` everywhere on `ℝ`. -/
theorem bosonizedPotentialDeriv2_pos {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ φ : ℝ) :
    0 < bosonizedPotentialDeriv2 m_γ m_f θ φ := by
  unfold bosonizedPotentialDeriv2 dashenThresholdMass at *
  have hlt : 2 * |m_f| * Real.exp Real.eulerMascheroniConstant < m_γ := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp Real.eulerMascheroniConstant)).mp hsub
    linarith
  have hmul : 2 * |m_f| * m_γ * Real.exp Real.eulerMascheroniConstant < m_γ ^ 2 := by
    nlinarith
  have habs : |2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant *
      Real.cos (2 * Real.sqrt Real.pi * φ - θ)| ≤
      2 * |m_f| * m_γ * Real.exp Real.eulerMascheroniConstant := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hm,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp habs).1]

/-- Strict monotonicity of `V_bos'` below the Dashen threshold. -/
theorem strictMono_bosonizedPotentialDeriv {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    StrictMono (bosonizedPotentialDeriv m_γ m_f θ) :=
  strictMono_of_deriv_pos fun φ => by
    rw [(hasDerivAt_bosonizedPotentialDeriv m_γ m_f θ φ).deriv]
    exact bosonizedPotentialDeriv2_pos hm hsub θ φ

/-- **Existence and Uniqueness of the Critical Point / Global Minimizer Below the Dashen Threshold:**
for every `m_γ > 0`, `|m_f| < m_γ / (2 e^γ)`, and `θ ∈ ℝ`, `V_bos'` has a unique root `φ_* ∈ ℝ`. -/
theorem existsUnique_bosonVacuumField {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    ∃! φ : ℝ, bosonizedPotentialDeriv m_γ m_f θ φ = 0 := by
  have hmono := strictMono_bosonizedPotentialDeriv hm hsub θ
  have hcont : Continuous (bosonizedPotentialDeriv m_γ m_f θ) :=
    continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_bosonizedPotentialDeriv m_γ m_f θ φ).continuousAt
  set R : ℝ := |m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hbound : ∀ φ : ℝ,
      |m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi) *
        Real.sin (2 * Real.sqrt Real.pi * φ - θ)| ≤
      |m_f| * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi) := fun φ => by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hmR : m_γ ^ 2 * R = |m_f| * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi) + m_γ ^ 2 := by
    dsimp [R]; field_simp [hm.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hneg : bosonizedPotentialDeriv m_γ m_f θ (-R) ≤ 0 := by
    unfold bosonizedPotentialDeriv
    have hb := (abs_le.mp (hbound (-R))).2
    have hsq : 0 < m_γ ^ 2 := sq_pos_of_pos hm
    nlinarith
  have hpos : 0 ≤ bosonizedPotentialDeriv m_γ m_f θ R := by
    unfold bosonizedPotentialDeriv
    have hb := (abs_le.mp (hbound R)).1
    have hsq : 0 < m_γ ^ 2 := sq_pos_of_pos hm
    nlinarith
  have hmem : (0 : ℝ) ∈ Set.Icc (bosonizedPotentialDeriv m_γ m_f θ (-R))
      (bosonizedPotentialDeriv m_γ m_f θ R) := ⟨hneg, hpos⟩
  obtain ⟨φ₀, _, hφ₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn hmem
  exact ⟨φ₀, hφ₀, fun φ hφ => hmono.injective (hφ.trans hφ₀.symm)⟩

/-- Vacuum expectation value `φ_*(m_γ, m_f, θ)` defined as the critical point of `V_bos(m_γ, m_f, θ; ·)`.
Below the Dashen threshold `|m_f| < m_γ / (2 e^γ)`, this is the unique critical point and unique
global minimizer of `bosonizedPotential m_γ m_f θ`. -/
def bosonVacuumField (m_γ m_f θ : ℝ) : ℝ :=
  Classical.epsilon (fun φ : ℝ => bosonizedPotentialDeriv m_γ m_f θ φ = 0)

theorem bosonizedPotentialDeriv_bosonVacuumField {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    bosonizedPotentialDeriv m_γ m_f θ (bosonVacuumField m_γ m_f θ) = 0 :=
  Classical.epsilon_spec (existsUnique_bosonVacuumField hm hsub θ).exists

theorem eq_bosonVacuumField_of_deriv_eq_zero {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ φ : ℝ)
    (hφ : bosonizedPotentialDeriv m_γ m_f θ φ = 0) :
    φ = bosonVacuumField m_γ m_f θ :=
  (strictMono_bosonizedPotentialDeriv hm hsub θ).injective
    (hφ.trans (bosonizedPotentialDeriv_bosonVacuumField hm hsub θ).symm)

/-- Global minimization property of `bosonVacuumField m_γ m_f θ` below the Dashen threshold. -/
theorem bosonVacuumField_isGlobalMin {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ φ : ℝ) :
    bosonizedPotential m_γ m_f θ (bosonVacuumField m_γ m_f θ) ≤ bosonizedPotential m_γ m_f θ φ := by
  set φ₀ := bosonVacuumField m_γ m_f θ
  have hmono := strictMono_bosonizedPotentialDeriv hm hsub θ
  have h0 : bosonizedPotentialDeriv m_γ m_f θ φ₀ = 0 :=
    bosonizedPotentialDeriv_bosonVacuumField hm hsub θ
  rcases lt_trichotomy φ φ₀ with hlt | rfl | hgt
  · obtain ⟨c, ⟨_, hc2⟩, hmc⟩ := exists_hasDerivAt_eq_slope (bosonizedPotential m_γ m_f θ)
      (bosonizedPotentialDeriv m_γ m_f θ) hlt
      (fun x _ => (hasDerivAt_bosonizedPotential m_γ m_f θ x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_bosonizedPotential m_γ m_f θ x)
    have hneg : bosonizedPotentialDeriv m_γ m_f θ c < 0 := h0 ▸ hmono hc2
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmc
    nlinarith
  · exact le_rfl
  · obtain ⟨c, ⟨hc1, _⟩, hmc⟩ := exists_hasDerivAt_eq_slope (bosonizedPotential m_γ m_f θ)
      (bosonizedPotentialDeriv m_γ m_f θ) hgt
      (fun x _ => (hasDerivAt_bosonizedPotential m_γ m_f θ x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_bosonizedPotential m_γ m_f θ x)
    have hpos : 0 < bosonizedPotentialDeriv m_γ m_f θ c := h0 ▸ hmono hc1
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmc
    nlinarith

/-- Exact vanishing of the vacuum shift at `m_f = 0`, `θ = 0`, and `θ = π` below the Dashen threshold. -/
theorem bosonVacuumField_special_zero {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    bosonVacuumField m_γ 0 θ = 0 ∧
    bosonVacuumField m_γ m_f 0 = 0 ∧
    bosonVacuumField m_γ m_f Real.pi = 0 := by
  have h0sub : |(0 : ℝ)| < dashenThresholdMass m_γ := by
    rw [abs_zero]; unfold dashenThresholdMass; positivity
  refine ⟨(eq_bosonVacuumField_of_deriv_eq_zero hm h0sub θ 0 (by simp [bosonizedPotentialDeriv])).symm,
    (eq_bosonVacuumField_of_deriv_eq_zero hm hsub 0 0 (by simp [bosonizedPotentialDeriv])).symm,
    (eq_bosonVacuumField_of_deriv_eq_zero hm hsub Real.pi 0 (by
      simp [bosonizedPotentialDeriv])).symm⟩

/-- Exact fixed-point identity for `φ_*` below the Dashen threshold:
`φ_* = -(m_f e^γ / (m_γ √π)) sin(2√π φ_* - θ)`. -/
lemma bosonVacuumField_fixedPt {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    bosonVacuumField m_γ m_f θ =
      -(m_f * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi)) *
        Real.sin (2 * Real.sqrt Real.pi * bosonVacuumField m_γ m_f θ - θ) := by
  have h := bosonizedPotentialDeriv_bosonVacuumField hm hsub θ
  unfold bosonizedPotentialDeriv at h
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsolve : m_γ ^ 2 * bosonVacuumField m_γ m_f θ =
      -(m_f * (m_γ * Real.exp Real.eulerMascheroniConstant / Real.sqrt Real.pi) *
        Real.sin (2 * Real.sqrt Real.pi * bosonVacuumField m_γ m_f θ - θ)) := by linarith
  have hdiv := congrArg (· / m_γ ^ 2) hsolve
  field_simp [hm.ne', hrt] at hdiv ⊢
  linarith

/-- Uniform linear bound `|φ_*| ≤ |m_f| e^γ / (m_γ √π)` below the Dashen threshold. -/
lemma abs_bosonVacuumField_le {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    |bosonVacuumField m_γ m_f θ| ≤
      |m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi) := by
  rw [bosonVacuumField_fixedPt hm hsub θ, abs_mul, abs_neg, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos hm (Real.sqrt_pos.mpr Real.pi_pos))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- **Explicit `O(m_f²)` Approximation of the Vacuum Field Shift:**
`|φ_*(m_γ, m_f, θ) - (m_f e^γ / (m_γ √π)) sin θ| ≤ (2 e^{2γ} / m_γ²) m_f²` for `|m_f| < m_γ / (2 e^γ)`. -/
theorem abs_bosonVacuumField_sub_linear_le {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    |bosonVacuumField m_γ m_f θ -
        m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi)| ≤
      2 * Real.exp (2 * Real.eulerMascheroniConstant) / m_γ ^ 2 * m_f ^ 2 := by
  have hfp := bosonVacuumField_fixedPt hm hsub θ
  have habs := abs_bosonVacuumField_le hm hsub θ
  set φ₀ := bosonVacuumField m_γ m_f θ
  have hdiff : φ₀ - m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi) =
      -(m_f * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi)) *
        (Real.sin (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.sin (-θ)) := by
    rw [Real.sin_neg]
    have h1 : φ₀ = -(m_f * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi)) *
        Real.sin (2 * Real.sqrt Real.pi * φ₀ - θ) := hfp
    calc φ₀ - m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi)
        = -(m_f * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi)) *
            Real.sin (2 * Real.sqrt Real.pi * φ₀ - θ) -
          m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi) := by rw [← h1]
      _ = _ := by ring
  rw [hdiff, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (mul_pos hm (Real.sqrt_pos.mpr Real.pi_pos))]
  have hlip : |Real.sin (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.sin (-θ)| ≤
      2 * Real.sqrt Real.pi * |φ₀| := by
    have h1 := Real.abs_sin_sub_sin_le (2 * Real.sqrt Real.pi * φ₀ - θ) (-θ)
    rw [show 2 * Real.sqrt Real.pi * φ₀ - θ - -θ = 2 * Real.sqrt Real.pi * φ₀ by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt Real.pi)] at h1
    exact h1
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp2 : Real.exp Real.eulerMascheroniConstant * Real.exp Real.eulerMascheroniConstant =
      Real.exp (2 * Real.eulerMascheroniConstant) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi) *
        |Real.sin (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.sin (-θ)|
      ≤ |m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi) *
        (2 * Real.sqrt Real.pi * (|m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi))) := by
          gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left habs (by positivity))
    _ = 2 * Real.exp (2 * Real.eulerMascheroniConstant) / (m_γ ^ 2 * Real.sqrt Real.pi) * m_f ^ 2 := by
          rw [← sq_abs m_f, ← hexp2]; field_simp [hm.ne', hrt]
    _ ≤ 2 * Real.exp (2 * Real.eulerMascheroniConstant) / m_γ ^ 2 * m_f ^ 2 := by
          have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
            rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
          have hle : m_γ ^ 2 ≤ m_γ ^ 2 * Real.sqrt Real.pi := by nlinarith [sq_pos_of_pos hm]
          gcongr

/-- **Exact First-Order Vacuum Field Shift Derivative at `m_f = 0`:**
`HasDerivAt (fun m_f => bosonVacuumField m_γ m_f θ) (e^γ sin θ / (m_γ √π)) 0`. -/
theorem hasDerivAt_bosonVacuumField_zero {m_γ : ℝ} (hm : 0 < m_γ) (θ : ℝ) :
    HasDerivAt (fun m_f : ℝ => bosonVacuumField m_γ m_f θ)
      (Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi)) 0 := by
  have hthresh : 0 < dashenThresholdMass m_γ := by unfold dashenThresholdMass; positivity
  have h0 : bosonVacuumField m_γ 0 θ = 0 :=
    (bosonVacuumField_special_zero hm (by rw [abs_zero]; exact hthresh) θ).1
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set B : ℝ := 2 * Real.exp (2 * Real.eulerMascheroniConstant) / m_γ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min (dashenThresholdMass m_γ) (c / (B + 1)),
    lt_min hthresh (div_pos hc (by linarith)), fun m_f hm_f => ?_⟩
  rw [Real.dist_eq, sub_zero] at hm_f
  have hsub : |m_f| < dashenThresholdMass m_γ := lt_of_lt_of_le hm_f (min_le_left _ _)
  have hmc : |m_f| < c / (B + 1) := lt_of_lt_of_le hm_f (min_le_right _ _)
  rw [h0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hrew : m_f * (Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi)) =
      m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi) := by ring
  rw [hrew]
  calc |bosonVacuumField m_γ m_f θ -
          m_f * Real.exp Real.eulerMascheroniConstant * Real.sin θ / (m_γ * Real.sqrt Real.pi)|
      ≤ B * m_f ^ 2 := abs_bosonVacuumField_sub_linear_le hm hsub θ
    _ = B * |m_f| * |m_f| := by rw [← sq_abs m_f]; ring
    _ ≤ (B + 1) * (c / (B + 1)) * |m_f| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg m_f)
        have h1 : B * |m_f| ≤ (B + 1) * |m_f| := by nlinarith [abs_nonneg m_f]
        have h2 : (B + 1) * |m_f| ≤ (B + 1) * (c / (B + 1)) :=
          mul_le_mul_of_nonneg_left hmc.le (by linarith)
        exact h1.trans h2
    _ = c * |m_f| := by field_simp [show B + 1 ≠ 0 by linarith]

/-! ### 3. Exact First-Order Curvature Shift `bosonMassSq` & Dashen Threshold Consistency -/

/-- Curvature (effective bosonized mass-squared) at the vacuum minimum `φ_*(m_γ, m_f, θ)`:
`bosonMassSq m_γ m_f θ := V_bos''(φ_*(m_γ, m_f, θ)) = m_γ² + 2 m_f m_γ e^γ cos(2√π φ_* - θ)`. -/
def bosonMassSq (m_γ m_f θ : ℝ) : ℝ :=
  bosonizedPotentialDeriv2 m_γ m_f θ (bosonVacuumField m_γ m_f θ)

/-- Exact evaluations of `bosonMassSq` at `m_f = 0`, `θ = 0`, and `θ = π` below the Dashen threshold. -/
theorem bosonMassSq_special {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    bosonMassSq m_γ 0 θ = m_γ ^ 2 ∧
    bosonMassSq m_γ m_f 0 = m_γ ^ 2 + 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant ∧
    bosonMassSq m_γ m_f Real.pi = m_γ ^ 2 - 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant := by
  have hsp := bosonVacuumField_special_zero hm hsub θ
  unfold bosonMassSq bosonizedPotentialDeriv2
  refine ⟨by simp, ?_, ?_⟩
  · rw [hsp.2.1]; simp
  · rw [hsp.2.2]; simp; ring

/-- **Explicit `O(m_f²)` Bound for `bosonMassSq`:**
`|bosonMassSq m_γ m_f θ - (m_γ² + 2 m_f m_γ e^γ cos θ)| ≤ 4 e^{2γ} m_f²` for `|m_f| < m_γ / (2 e^γ)`. -/
theorem abs_bosonMassSq_sub_linear_le {m_γ m_f : ℝ} (hm : 0 < m_γ)
    (hsub : |m_f| < dashenThresholdMass m_γ) (θ : ℝ) :
    |bosonMassSq m_γ m_f θ -
        (m_γ ^ 2 + 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ)| ≤
      4 * Real.exp (2 * Real.eulerMascheroniConstant) * m_f ^ 2 := by
  set φ₀ := bosonVacuumField m_γ m_f θ
  have habs := abs_bosonVacuumField_le hm hsub θ
  have hdiff : bosonMassSq m_γ m_f θ -
      (m_γ ^ 2 + 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) =
      (2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant) *
        (Real.cos (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.cos (-θ)) := by
    unfold bosonMassSq bosonizedPotentialDeriv2
    rw [Real.cos_neg]; ring
  rw [hdiff, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hm,
    abs_of_pos (Real.exp_pos _)]
  have hlip : |Real.cos (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.cos (-θ)| ≤
      2 * Real.sqrt Real.pi * |φ₀| := by
    have h1 := Real.abs_cos_sub_cos_le (2 * Real.sqrt Real.pi * φ₀ - θ) (-θ)
    rw [show 2 * Real.sqrt Real.pi * φ₀ - θ - -θ = 2 * Real.sqrt Real.pi * φ₀ by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt Real.pi)] at h1
    exact h1
  have hrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp2 : Real.exp Real.eulerMascheroniConstant * Real.exp Real.eulerMascheroniConstant =
      Real.exp (2 * Real.eulerMascheroniConstant) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * |m_f| * m_γ * Real.exp Real.eulerMascheroniConstant *
        |Real.cos (2 * Real.sqrt Real.pi * φ₀ - θ) - Real.cos (-θ)|
      ≤ 2 * |m_f| * m_γ * Real.exp Real.eulerMascheroniConstant *
        (2 * Real.sqrt Real.pi * (|m_f| * Real.exp Real.eulerMascheroniConstant / (m_γ * Real.sqrt Real.pi))) := by
          gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left habs (by positivity))
    _ = 4 * Real.exp (2 * Real.eulerMascheroniConstant) * m_f ^ 2 := by
          rw [← sq_abs m_f, ← hexp2]; field_simp [hm.ne', hrt]; ring

/-- **Exact First-Order Curvature Shift Derivative at `m_f = 0`:**
`HasDerivAt (fun m_f => bosonMassSq m_γ m_f θ) (2 * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) 0`.
(Exact first-order coefficient of `V_bos''(φ_*)` in the effective bosonized potential; the physical
pole mass of the massive Schwinger boson remains open.) -/
theorem hasDerivAt_bosonMassSq_zero {m_γ : ℝ} (hm : 0 < m_γ) (θ : ℝ) :
    HasDerivAt (fun m_f : ℝ => bosonMassSq m_γ m_f θ)
      (2 * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) 0 := by
  have hthresh : 0 < dashenThresholdMass m_γ := by unfold dashenThresholdMass; positivity
  have h0 : bosonMassSq m_γ 0 θ = m_γ ^ 2 :=
    (bosonMassSq_special hm (by rw [abs_zero]; exact hthresh) θ).1
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set B : ℝ := 4 * Real.exp (2 * Real.eulerMascheroniConstant)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min (dashenThresholdMass m_γ) (c / (B + 1)),
    lt_min hthresh (div_pos hc (by linarith)), fun m_f hm_f => ?_⟩
  rw [Real.dist_eq, sub_zero] at hm_f
  have hsub : |m_f| < dashenThresholdMass m_γ := lt_of_lt_of_le hm_f (min_le_left _ _)
  have hmc : |m_f| < c / (B + 1) := lt_of_lt_of_le hm_f (min_le_right _ _)
  rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hrew : bosonMassSq m_γ m_f θ - m_γ ^ 2 -
      m_f * (2 * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) =
      bosonMassSq m_γ m_f θ -
        (m_γ ^ 2 + 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ) := by ring
  rw [hrew]
  calc |bosonMassSq m_γ m_f θ -
          (m_γ ^ 2 + 2 * m_f * m_γ * Real.exp Real.eulerMascheroniConstant * Real.cos θ)|
      ≤ B * m_f ^ 2 := abs_bosonMassSq_sub_linear_le hm hsub θ
    _ = B * |m_f| * |m_f| := by rw [← sq_abs m_f]; ring
    _ ≤ (B + 1) * (c / (B + 1)) * |m_f| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg m_f)
        have h1 : B * |m_f| ≤ (B + 1) * |m_f| := by nlinarith [abs_nonneg m_f]
        have h2 : (B + 1) * |m_f| ≤ (B + 1) * (c / (B + 1)) :=
          mul_le_mul_of_nonneg_left hmc.le (by linarith)
        exact h1.trans h2
    _ = c * |m_f| := by field_simp [show B + 1 ≠ 0 by linarith]

/-- Exact match between the first-order curvature shift coefficient and `4π` times the proved
infinite-volume scalar condensate `2 · infiniteVolumeChiralCondensate e · cos θ`, together with
its signs at `θ = 0`, `θ = π`, and `θ = π / 2`. -/
theorem bosonMassSq_firstOrder_condensate_match {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos θ =
      4 * Real.pi * (2 * infiniteVolumeChiralCondensate e * Real.cos θ) ∧
    0 < 2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos 0 ∧
    2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos Real.pi < 0 ∧
    2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos (Real.pi / 2) = 0 := by
  have hm := schwingerMass_pos he
  have hmatch : 2 * schwingerMass e * Real.exp Real.eulerMascheroniConstant * Real.cos θ =
      4 * Real.pi * (2 * infiniteVolumeChiralCondensate e * Real.cos θ) := by
    unfold infiniteVolumeChiralCondensate
    field_simp [Real.pi_ne_zero]
  refine ⟨hmatch, ?_, ?_, ?_⟩
  · rw [Real.cos_zero, mul_one]; positivity
  · rw [Real.cos_pi]; nlinarith [Real.exp_pos Real.eulerMascheroniConstant]
  · rw [Real.cos_pi_div_two, mul_zero]

/-- **Exact Consistency with the Dashen Semiclassical CP-Breaking Instability Threshold at `θ = π`:**
for every `e ≠ 0` and `m_f ∈ ℝ`,
`V_bos''(0; θ = π) < 0 ↔ m_f > m_γ / (2 e^γ) ↔ m_f / |e| > 1 / (2 e^γ √π)`.
When this threshold holds, `coleman_cp_breaking_at_pi` produces two distinct CP-conjugate global
vacua `±Φ_* ≠ 0` of `bosonizedPotential (schwingerMass e) m_f π`. -/
theorem dashen_instability_threshold_iff {e : ℝ} (he : e ≠ 0) (m_f : ℝ) :
    (bosonizedPotentialDeriv2 (schwingerMass e) m_f Real.pi 0 < 0 ↔
      dashenThresholdMass (schwingerMass e) < m_f) ∧
    (dashenThresholdMass (schwingerMass e) < m_f ↔
      1 / (2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi) < m_f / |e|) ∧
    (dashenThresholdMass (schwingerMass e) < m_f →
      ∃ Φ_star : ℝ, 0 < Φ_star ∧
        bosonizedPotential (schwingerMass e) m_f Real.pi Φ_star =
          bosonizedPotential (schwingerMass e) m_f Real.pi (-Φ_star) ∧
        bosonizedPotential (schwingerMass e) m_f Real.pi Φ_star <
          bosonizedPotential (schwingerMass e) m_f Real.pi 0 ∧
        (∀ φ : ℝ, bosonizedPotential (schwingerMass e) m_f Real.pi Φ_star ≤
          bosonizedPotential (schwingerMass e) m_f Real.pi φ)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have habs : 0 < |e| := abs_pos.mpr he
  have h2e : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
  have h1 : bosonizedPotentialDeriv2 (schwingerMass e) m_f Real.pi 0 < 0 ↔
      dashenThresholdMass (schwingerMass e) < m_f := by
    unfold bosonizedPotentialDeriv2 dashenThresholdMass
    simp only [mul_zero, zero_sub, Real.cos_neg, Real.cos_pi, mul_neg_one]
    rw [div_lt_iff₀ h2e]
    constructor <;> intro h <;> nlinarith
  have h2 : dashenThresholdMass (schwingerMass e) < m_f ↔
      1 / (2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi) < m_f / |e| := by
    unfold dashenThresholdMass schwingerMass
    rw [div_lt_div_iff₀ (by positivity) habs, div_lt_iff₀ h2e]
    have hrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_lt_iff₀ hrt]
    constructor <;> intro h <;> nlinarith
  refine ⟨h1, h2, fun hgt => ?_⟩
  have hcrit : schwingerMass e < 2 * Real.exp Real.eulerMascheroniConstant * m_f := by
    unfold dashenThresholdMass at hgt
    have := (div_lt_iff₀ h2e).mp hgt; linarith
  obtain ⟨Φ_star, hpos, heven, hlt, hmin, _⟩ := coleman_cp_breaking_at_pi he hcrit
  simp_rw [← bosonizedPotential_eq_colemanPotential] at heven hlt hmin
  exact ⟨Φ_star, hpos, heven, hlt, hmin⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
