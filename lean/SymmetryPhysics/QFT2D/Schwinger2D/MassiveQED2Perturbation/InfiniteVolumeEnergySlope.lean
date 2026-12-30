/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.SchwingerThetaVacuumMaster
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.InfiniteVolumeCondensateMaster
import SymmetryPhysics.QFT2D.Schwinger2D.Bosonization

/-!
# Infinite-Volume `O(m_f)` Vacuum Energy-Density Slope in the Massive 2D Schwinger Model

Derives the exact `O(m_f)` vacuum free-energy density slope of the 2D massive Schwinger model
(`QED₂`) from the finite-volume gauge-integrated partition function `qed2LeadingSectorPartition`
on rectangular tori `T²(L₁, L₂)` (`L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`):

1. **Reality of the Partition Function & Finite-Volume Free-Energy Density
   (`qed2LeadingSectorPartition_im_eq_zero`, `finiteVolFreeEnergyDensity`):**
   proves that `qed2LeadingSectorPartition L₁ L₂ e θ m_f` is strictly real-valued for all
   parameters by `Q ↔ -Q` flux pairing, and defines the finite-volume free-energy density
   `f(L₁, L₂, e, θ; m_f) = -(1 / (L₁ L₂)) log(Z(L₁, L₂, e, θ, m_f) / Z(L₁, L₂, e, θ, 0))`
   matching the `+m_f ∫ ψ̄ ψ` sign convention of `SchwingerThetaVacuumMaster.lean`.
2. **Exact Fixed-Volume Mass Derivative at `m_f = 0` (`finiteVolEnergySlope`,
   `hasDerivAt_finiteVolFreeEnergyDensity_zero`):**
   proves `HasDerivAt (finiteVolFreeEnergyDensity L₁ L₂ e θ) (-2 cos(θ) chiralCondDensity L₁ L₂ e) 0`,
   equaling `-(⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ)` at every finite torus `T²(L₁, L₂)`.
3. **Exact Infinite-Volume Limit (`tendsto_finiteVolEnergySlope_atTop`):**
   taking the **`m_f = 0` derivative at fixed volume first, and ONLY THEN scaling the torus
   `(s L₁, s L₂)` as `s → ∞`**, proves convergence for EVERY aspect ratio `L₁, L₂ > 0`, `e ≠ 0`,
   and `θ ∈ ℝ` to the aspect-ratio-independent infinite-volume vacuum energy-density slope
   `-(m_γ e^γ / (2π)) cos θ = schwingerChiralCondensate e θ`.
4. **Dashen / Coleman `θ`-Extrema (`infVolFirstOrderVacEnergy_extrema`,
   `finiteVolEnergySlope_extrema`):**
   proves that for `m_f > 0`, `θ = 0` uniquely minimizes (mod `2π`) and `θ = π` uniquely maximizes
   (mod `2π`) the `O(m_f)` vacuum energy density `E_vac(θ) = -(m_f m_γ e^γ / (2π)) cos θ`.

**Explicit Scope Note:** The value `-(m_γ e^γ / (2π)) cos θ` is proved strictly as the
**infinite-volume limit (`s → ∞` on `T²(s L₁, s L₂)`) of the finite-volume derivative at `m_f = 0`**
(`∂_{m_f}|_{m_f = 0}` taken at fixed volume first, then `s → ∞`). Showing that this limit equals the
`m_f = 0` derivative of the infinite-volume energy density (exchanging `∂_{m_f}|_0` and `s → ∞`)
would require a volume-uniform `O(m_f²)` bound after UV subtraction, which is not proved here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real BigOperators ComplexConjugate
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-! ### 1. Flux-Parity Symmetry & Reality of `qed2LeadingSectorPartition` -/

/-- Exact charge-conjugation / flux-reflection symmetry `leadingSectorWeight (-Q) = leadingSectorWeight Q`. -/
lemma leadingSectorWeight_neg (L₁ L₂ e m_f : ℝ) (Q : ℤ) :
    leadingSectorWeight L₁ L₂ e m_f (-Q) = leadingSectorWeight L₁ L₂ e m_f Q := by
  unfold leadingSectorWeight fluxMaxwellActionRect
  have h0 : (-Q = 0) ↔ (Q = 0) := neg_eq_zero
  simp only [h0, Int.natAbs_neg, Int.cast_neg, neg_sq, primedDetZeta_neg]

/-- **Exact Reality of `qed2LeadingSectorPartition`:**
pairing `Q` with `-Q` shows `(qed2LeadingSectorPartition L₁ L₂ e θ m_f).im = 0` for all
`L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, and `m_f ∈ ℝ`. -/
theorem qed2LeadingSectorPartition_im_eq_zero {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ m_f : ℝ) :
    (qed2LeadingSectorPartition L₁ L₂ e θ m_f).im = 0 := by
  let f : ℤ → ℂ := fun Q =>
    Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (leadingSectorWeight L₁ L₂ e m_f Q : ℂ)
  have hf_sum : Summable f :=
    (summable_qed2LeadingSectorPartition_terms hL₁ hL₂ he θ m_f).of_norm
  have him_sum : Summable (fun Q : ℤ => (f Q).im) :=
    (Complex.imCLM.hasSum hf_sum.hasSum).summable
  have him_eq : (qed2LeadingSectorPartition L₁ L₂ e θ m_f).im = ∑' Q : ℤ, (f Q).im :=
    (Complex.imCLM.hasSum hf_sum.hasSum).tsum_eq.symm
  have hodd : ∀ Q : ℤ, (f (-Q)).im = -(f Q).im := fun Q => by
    dsimp [f]
    rw [leadingSectorWeight_neg, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_zero, zero_add, zero_add]
    have h1 : Complex.I * (θ : ℂ) * ((-Q : ℤ) : ℂ) = (((-(θ * (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : Complex.I * (θ : ℂ) * (Q : ℂ) = (((θ * (Q : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hflip : (∑' Q : ℤ, (f (-Q)).im) = ∑' Q : ℤ, (f Q).im := by
    simpa [Equiv.neg_apply] using (Equiv.neg ℤ).tsum_eq (fun Q : ℤ => (f Q).im)
  have hneg : (∑' Q : ℤ, (f (-Q)).im) = -(∑' Q : ℤ, (f Q).im) := by
    simp_rw [hodd, tsum_neg]
  rw [him_eq]
  linarith

/-! ### 2. Finite-Volume Free-Energy Density & Exact `m_f = 0` Derivative -/

/-- Finite-volume vacuum free-energy density difference on `T²(L₁, L₂)` in the convention of
`SchwingerThetaVacuumMaster.lean` (`Z(m_f) = Z(0) (1 + m_f A · 2 cos(θ) C_dens + O(m_f²))`):
`f(L₁, L₂, e, θ; m_f) = -(1 / (L₁ L₂)) log(Re Z(L₁, L₂, e, θ, m_f) / Re Z(L₁, L₂, e, θ, 0))`. -/
def finiteVolFreeEnergyDensity (L₁ L₂ e θ m_f : ℝ) : ℝ :=
  -(1 / (L₁ * L₂)) *
    Real.log ((qed2LeadingSectorPartition L₁ L₂ e θ m_f).re /
      (qed2LeadingSectorPartition L₁ L₂ e θ 0).re)

/-- Exact finite-volume `O(m_f)` vacuum energy-density slope on `T²(L₁, L₂)`:
`∂_{m_f}|_{m_f = 0} f(L₁, L₂, e, θ; m_f) = -2 cos(θ) · chiralCondDensity L₁ L₂ e`. -/
def finiteVolEnergySlope (L₁ L₂ e θ : ℝ) : ℝ :=
  -2 * Real.cos θ * chiralCondDensity L₁ L₂ e

/-- Exact finite-volume Schwinger–Dyson identification of the energy-density slope with minus the
total massless scalar condensate `-(⟨ψ̄_L ψ_R⟩_θ + ⟨ψ̄_R ψ_L⟩_θ)` on `T²(L₁, L₂)`. -/
theorem finiteVolEnergySlope_eq_neg_scalarCondensate {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) :
    finiteVolEnergySlope L₁ L₂ e θ =
      -((qed2ChiralCondPlus L₁ L₂ e θ + qed2ChiralCondMinus L₁ L₂ e θ).re) := by
  have hcond := (massless_qed2_chiral_condensate_theta hL₁ hL₂ e θ
    (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.2.2.1
  rw [hcond, Complex.ofReal_re]
  unfold finiteVolEnergySlope
  ring

/-- **Exact Fixed-Volume Derivative of `finiteVolFreeEnergyDensity` at `m_f = 0`:**
for every `L₁, L₂ > 0`, `e ≠ 0`, and `θ ∈ ℝ`,
`HasDerivAt (finiteVolFreeEnergyDensity L₁ L₂ e θ) (-2 cos(θ) chiralCondDensity L₁ L₂ e) 0`. -/
theorem hasDerivAt_finiteVolFreeEnergyDensity_zero {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    HasDerivAt (finiteVolFreeEnergyDensity L₁ L₂ e θ) (finiteVolEnergySlope L₁ L₂ e θ) 0 := by
  have hZ0_eq : qed2LeadingSectorPartition L₁ L₂ e θ 0 = (flatPartitionRect L₁ L₂ : ℂ) :=
    (massless_qed2_partition_theta_independent hL₁ hL₂ (0, 0) θ).2.1
  have hZ0_re : (qed2LeadingSectorPartition L₁ L₂ e θ 0).re = flatPartitionRect L₁ L₂ := by
    rw [hZ0_eq, Complex.ofReal_re]
  have hZ0_pos : 0 < flatPartitionRect L₁ L₂ := flatPartitionRect_pos hL₁ hL₂
  have hZ_deriv_C : HasDerivAt (fun m_f : ℝ => qed2LeadingSectorPartition L₁ L₂ e θ m_f)
      (firstOrderMassSlope L₁ L₂ e θ : ℂ) 0 :=
    (massive_qed2_first_order_theta_breaking hL₁ hL₂ he θ).1
  have hZ_deriv_re : HasDerivAt (fun m_f : ℝ => (qed2LeadingSectorPartition L₁ L₂ e θ m_f).re)
      (firstOrderMassSlope L₁ L₂ e θ) 0 := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hZ_deriv_C
    exact hcomp.congr_deriv (by simp)
  have hratio_deriv : HasDerivAt
      (fun m_f : ℝ => (qed2LeadingSectorPartition L₁ L₂ e θ m_f).re /
        (qed2LeadingSectorPartition L₁ L₂ e θ 0).re)
      (firstOrderMassSlope L₁ L₂ e θ / flatPartitionRect L₁ L₂) 0 := by
    rw [hZ0_re]
    exact hZ_deriv_re.div_const (flatPartitionRect L₁ L₂)
  have hratio_zero : (qed2LeadingSectorPartition L₁ L₂ e θ 0).re /
      (qed2LeadingSectorPartition L₁ L₂ e θ 0).re = 1 :=
    div_self (by rw [hZ0_re]; exact hZ0_pos.ne')
  have hlog_deriv : HasDerivAt
      (fun m_f : ℝ => Real.log ((qed2LeadingSectorPartition L₁ L₂ e θ m_f).re /
        (qed2LeadingSectorPartition L₁ L₂ e θ 0).re))
      ((firstOrderMassSlope L₁ L₂ e θ / flatPartitionRect L₁ L₂) / 1) 0 := by
    have hne : (qed2LeadingSectorPartition L₁ L₂ e θ 0).re /
        (qed2LeadingSectorPartition L₁ L₂ e θ 0).re ≠ 0 := by
      rw [hratio_zero]; exact one_ne_zero
    simpa [hratio_zero] using hratio_deriv.log hne
  have hfull := hlog_deriv.const_mul (-(1 / (L₁ * L₂)))
  refine hfull.congr_deriv ?_
  rw [div_one, firstOrderMassSlope_eq_area_mul_condensate hL₁ hL₂ e θ]
  unfold finiteVolEnergySlope
  have hA : L₁ * L₂ ≠ 0 := (mul_pos hL₁ hL₂).ne'
  field_simp [hA]

/-- Exact vanishing of `finiteVolFreeEnergyDensity` at `m_f = 0`. -/
theorem finiteVolFreeEnergyDensity_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) :
    finiteVolFreeEnergyDensity L₁ L₂ e θ 0 = 0 := by
  have hZ0_eq : qed2LeadingSectorPartition L₁ L₂ e θ 0 = (flatPartitionRect L₁ L₂ : ℂ) :=
    (massless_qed2_partition_theta_independent hL₁ hL₂ (0, 0) θ).2.1
  have hZ0_pos : 0 < (qed2LeadingSectorPartition L₁ L₂ e θ 0).re := by
    rw [hZ0_eq, Complex.ofReal_re]; exact flatPartitionRect_pos hL₁ hL₂
  unfold finiteVolFreeEnergyDensity
  rw [div_self hZ0_pos.ne', Real.log_one, mul_zero]

/-! ### 3. Infinite-Volume Limit (`m_f = 0` Derivative First, Then `s → ∞`) & `θ`-Extrema -/

/-- Exact identification of the infinite-volume `O(m_f)` vacuum energy-density slope
`-(m_γ e^γ / (2π)) cos θ` with `schwingerChiralCondensate e θ`. -/
lemma infVolEnergySlope_eq_schwingerChiralCondensate (e θ : ℝ) :
    -(schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi) * Real.cos θ) =
      schwingerChiralCondensate e θ := by
  unfold schwingerChiralCondensate chiralCondensateScale
  ring

/-- **Exact Infinite-Volume Limit of the `O(m_f)` Vacuum Energy-Density Slope:**
with the `m_f = 0` derivative taken at fixed volume first and volume scaling `s → ∞` on
`T²(s L₁, s L₂)` taken second, for EVERY aspect ratio `L₁, L₂ > 0`, coupling `e ≠ 0`, and
vacuum angle `θ ∈ ℝ`:
`finiteVolEnergySlope (s L₁) (s L₂) e θ → -(m_γ e^γ / (2π)) cos θ = schwingerChiralCondensate e θ`,
strictly independent of the aspect ratio `L₂ / L₁`. -/
theorem tendsto_finiteVolEnergySlope_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => finiteVolEnergySlope (s * L₁) (s * L₂) e θ)
      atTop (nhds (-(schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) *
        Real.cos θ)) := by
  have hcond := tendsto_chiralCondDensity_atTop hL₁ hL₂ he
  have hmul := hcond.const_mul (-2 * Real.cos θ)
  have hfun : (fun s : ℝ => -2 * Real.cos θ * chiralCondDensity (s * L₁) (s * L₂) e) =
      (fun s : ℝ => finiteVolEnergySlope (s * L₁) (s * L₂) e θ) := rfl
  have hlim : -2 * Real.cos θ * infiniteVolumeChiralCondensate e =
      -(schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) * Real.cos θ := by
    unfold infiniteVolumeChiralCondensate; ring
  rwa [hfun, hlim] at hmul

/-- Equivalent statement targeting `schwingerChiralCondensate e θ` directly. -/
theorem tendsto_finiteVolEnergySlope_atTop_eq_condensate {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℝ => finiteVolEnergySlope (s * L₁) (s * L₂) e θ)
      atTop (nhds (schwingerChiralCondensate e θ)) := by
  have h := tendsto_finiteVolEnergySlope_atTop hL₁ hL₂ he θ
  have hEq : -(schwingerMass e * Real.exp Real.eulerMascheroniConstant / (2 * Real.pi)) * Real.cos θ =
      schwingerChiralCondensate e θ := by
    unfold schwingerChiralCondensate chiralCondensateScale; ring
  rwa [hEq] at h

/-- **Finite-Volume `θ`-Extrema of the `O(m_f)` Energy-Density Slope:**
at every finite torus `T²(L₁, L₂)`, `θ = 0` minimizes and `θ = π` maximizes the energy-density slope. -/
theorem finiteVolEnergySlope_extrema {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e θ : ℝ) :
    finiteVolEnergySlope L₁ L₂ e 0 ≤ finiteVolEnergySlope L₁ L₂ e θ ∧
    finiteVolEnergySlope L₁ L₂ e θ ≤ finiteVolEnergySlope L₁ L₂ e Real.pi ∧
    finiteVolEnergySlope L₁ L₂ e 0 < 0 ∧
    0 < finiteVolEnergySlope L₁ L₂ e Real.pi ∧
    finiteVolEnergySlope L₁ L₂ e (Real.pi / 2) = 0 := by
  have hC : 0 < chiralCondDensity L₁ L₂ e := chiralCondDensity_pos hL₁ hL₂ e
  unfold finiteVolEnergySlope
  rw [Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two]
  refine ⟨?_, ?_, by linarith, by linarith, by ring⟩
  · nlinarith [Real.cos_le_one θ]
  · nlinarith [Real.neg_one_le_cos θ]

/-- **Dashen / Coleman `θ`-Extrema of the Infinite-Volume `O(m_f)` Vacuum Energy Density:**
for every coupling `e ≠ 0` and positive fermion mass `m_f > 0`, the infinite-volume `O(m_f)`
vacuum energy density `E_vac(e, m_f, θ) = m_f * (-(m_γ e^γ / (2π)) cos θ) = schwingerVacEnergyPert e m_f θ`
satisfies:
- `E_vac(0) ≤ E_vac(θ) ≤ E_vac(π)` for all `θ ∈ ℝ`;
- `E_vac(0) < 0 < E_vac(π)` and `E_vac(π/2) = 0`;
- strict minimization at `θ = 0` (`E_vac(0) < E_vac(θ)` iff `Real.cos θ < 1`) and strict
  maximization at `θ = π` (`E_vac(θ) < E_vac(π)` iff `-1 < Real.cos θ`);
- exact `2π`-periodicity and CP-evenness `E_vac(-θ) = E_vac(θ)`. -/
theorem infVolFirstOrderVacEnergy_extrema {e m_f : ℝ} (he : e ≠ 0) (hm : 0 < m_f) (θ : ℝ) :
    schwingerVacEnergyPert e m_f 0 ≤ schwingerVacEnergyPert e m_f θ ∧
    schwingerVacEnergyPert e m_f θ ≤ schwingerVacEnergyPert e m_f Real.pi ∧
    schwingerVacEnergyPert e m_f 0 < 0 ∧
    0 < schwingerVacEnergyPert e m_f Real.pi ∧
    schwingerVacEnergyPert e m_f (Real.pi / 2) = 0 ∧
    (schwingerVacEnergyPert e m_f 0 < schwingerVacEnergyPert e m_f θ ↔ Real.cos θ < 1) ∧
    (schwingerVacEnergyPert e m_f θ < schwingerVacEnergyPert e m_f Real.pi ↔ -1 < Real.cos θ) ∧
    schwingerVacEnergyPert e m_f (θ + 2 * Real.pi) = schwingerVacEnergyPert e m_f θ ∧
    schwingerVacEnergyPert e m_f (-θ) = schwingerVacEnergyPert e m_f θ := by
  have hS : 0 < m_f * chiralCondensateScale e := mul_pos hm (chiralCondensateScale_pos he)
  have hval : ∀ θ' : ℝ, schwingerVacEnergyPert e m_f θ' =
      -(m_f * chiralCondensateScale e) * Real.cos θ' := fun θ' => by
    unfold schwingerVacEnergyPert schwingerChiralCondensate; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval 0, hval θ, Real.cos_zero]; nlinarith [Real.cos_le_one θ]
  · rw [hval θ, hval Real.pi, Real.cos_pi]; nlinarith [Real.neg_one_le_cos θ]
  · rw [hval 0, Real.cos_zero]; linarith
  · rw [hval Real.pi, Real.cos_pi]; linarith
  · rw [hval (Real.pi / 2), Real.cos_pi_div_two]; ring
  · rw [hval 0, hval θ, Real.cos_zero]
    constructor <;> intro h <;> nlinarith
  · rw [hval θ, hval Real.pi, Real.cos_pi]
    constructor <;> intro h <;> nlinarith
  · rw [hval, hval, Real.cos_add_two_pi]
  · rw [hval, hval, Real.cos_neg]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
