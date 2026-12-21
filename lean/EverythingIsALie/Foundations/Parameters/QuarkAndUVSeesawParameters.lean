/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank
import EverythingIsALie.Gauge.Predictivity.JacobianPredictivityRank

/-!
# Output-Side Parameter Counts for Quark-Flavor, `SO(10)` Yukawa, and Seesaw Models

Bridges four concrete quark-flavor, GUT-Yukawa, and UV-seesaw models into
`Foundations/Parameter.lean`'s output-side `paramsOn`, `predictionsOn`, and Lebesgue-null
framework, reporting tested predictions (already-measured observables) separately from
future predictions (unmeasured neutrino observables):

1. **Gatto–Sartori–Tonin (GST) Quark Relation (`Obs 3` = `(m_d, m_s, sin²θ_C)`):**
   `paramsOn = 2`, `predictionsOn = 1` (tested), `volume = 0`, exact algebraic relation
   `sin²θ_C · m_s = m_d`, and PDG-compatible witness (`m_d = 4.7 MeV`, `m_s = 93.4 MeV`,
   `sin²θ_C ≈ 0.0503`, `|V_us| ≈ 0.224`).
2. **Minimal `SO(10)` `10_H` vs. `10_H + 126_H` Third-Generation Yukawa (`Obs 4`):**
   Single-Higgs `10_H` (`m_t = m_b = m_τ = m_{ν_D}`) has `paramsOn = 1`, `predictionsOn = 3`
   (`2` on measured charged fermions `(m_t, m_b, m_τ)` plus `m_{ν_D} = m_t`; falsified by
   PDG 2024 `m_t ≠ m_b`), `volume = 0`. Full `10_H + 126_H` has `paramsOn = 4`,
   `predictionsOn = 0`, and nonzero volume in `ℝ⁴`.
3. **Minimal `2 ν_R` Type-I Seesaw (`Obs 9` vs. `Obs 5` Measured Oscillations):**
   Rank-2 seesaw forces `det M_ν = 0` (`m₁ = 0`) and decouples `α₂₁`, giving `paramsOn = 7`,
   `predictionsOn = 2` (future), `volume = 0` on `Obs 9`. Projected onto the `5` measured
   oscillation observables `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`, `paramsOn = 5`,
   `predictionsOn = 0` (no tested predictions), and nonzero volume in `ℝ⁵`.
4. **UV-Complete 11-Input Grimus–Lavoura `A₁` Seesaw (`Fin 11 → Obs 9`):**
   On the open physical stratum `D_GJL` around the NuFIT 6.0 IC24 + DESI witness
   `Gauge.Predictivity.gjlMassA1Preimage`, `paramsOn = 5`, `predictionsOn = 4` (future), `volume = 0`,
   proving `11 - 5 = 6` UV input parameters are output-side redundancies.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 0. Shared Open-Set, Projection-Sandwich, and Smoothness Helpers -/

private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma paramsOn_eq_of_left_proj {r n : ℕ} {f : (Fin r → ℝ) → Obs n} {D : Set (Fin r → ℝ)}
    (hf : DifferentiableOn ℝ f D) (π : Obs n → Obs r) (hπ : Differentiable ℝ π)
    (hInv : ∀ p ∈ D, π (f p) = p) {x₀ : Fin r → ℝ} (hD : D ∈ 𝓝 x₀) :
    paramsOn f D = r := by
  have hImg : π '' (f '' D) = D := by
    ext p; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hInv q hq]
    · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hInv p hp⟩
  exact le_antisymm (paramsOn_le_of_factorOn f hf id fun _ hx => hx)
    (calc r = paramDim (π '' (f '' D)) := by rw [hImg]; exact (paramDim_eq_of_mem_nhds hD).symm
      _ ≤ paramDim (f '' D) := paramDim_image_le _ hπ)

private lemma contDiff_det_fin3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix (Fin 3) (Fin 3) ℂ} (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  have hEq : (fun x => (M x).det) = fun x =>
      M x 0 0 * M x 1 1 * M x 2 2 - M x 0 0 * M x 1 2 * M x 2 1 -
      M x 0 1 * M x 1 0 * M x 2 2 + M x 0 1 * M x 1 2 * M x 2 0 +
      M x 0 2 * M x 1 0 * M x 2 1 - M x 0 2 * M x 1 1 * M x 2 0 := by
    funext x; rw [Matrix.det_fin_three]
  rw [hEq]
  exact (((((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).sub
    (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).sub
    (((hM 0 1).mul (hM 1 0)).mul (hM 2 2))).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub
    (((hM 0 2).mul (hM 1 1)).mul (hM 2 0))

private lemma contDiff_adjugate_fin3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix (Fin 3) (Fin 3) ℂ} (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j))
    (i j : Fin 3) : ContDiff ℝ 1 (fun x => (M x).adjugate i j) := by
  have hEq : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i (1 : ℂ) : Fin 3 → ℂ)).det := by
    funext x; rw [Matrix.adjugate_apply]
  rw [hEq]
  refine contDiff_det_fin3 fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simpa [Matrix.updateRow_self] using (contDiff_const (c := (Pi.single i (1 : ℂ) : Fin 3 → ℂ) b))
  · simpa [Matrix.updateRow_ne ha] using hM a b

/-! ## 1. Gatto–Sartori–Tonin (GST) Quark Relation (`Obs 3` = `(m_d, m_s, sin²θ_C)`) -/

/-- Physical quark-mass domain `0 < m_d < m_s` for the GST Cabibbo relation. -/
def D_GST : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ p 0 < p 1}

/-- GST observable map `(m_d, m_s) ↦ (m_d, m_s, m_d / m_s)` into `(m_d, m_s, sin²θ_C)`. -/
def gstMap (p : Fin 2 → ℝ) : Obs 3 := ![p 0, p 1, p 0 / p 1]

/-- PDG-compatible light down-quark mass witness (in MeV): `m_d = 4.7 MeV`, `m_s = 93.4 MeV`. -/
def gstPDGWitness : Fin 2 → ℝ := ![47 / 10, 934 / 10]

theorem isOpen_D_GST : IsOpen D_GST :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0))
    (isOpen_lt (continuous_apply 0) (continuous_apply 1))

theorem gstPDGWitness_mem_and_cabibbo :
    gstPDGWitness ∈ D_GST ∧ gstMap gstPDGWitness 2 = 47 / 934 ∧
    (503 / 10000 : ℝ) < gstMap gstPDGWitness 2 ∧ gstMap gstPDGWitness 2 < 504 / 10000 ∧
    (224 / 1000 : ℝ) < Real.sqrt (gstMap gstPDGWitness 2) ∧
    Real.sqrt (gstMap gstPDGWitness 2) < 225 / 1000 := by
  have hVal : gstMap gstPDGWitness 2 = 47 / 934 := by simp [gstMap, gstPDGWitness]; norm_num
  have hLo : (224 / 1000 : ℝ) < Real.sqrt (gstMap gstPDGWitness 2) := by
    rw [hVal, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hHi : Real.sqrt (gstMap gstPDGWitness 2) < 225 / 1000 := by
    rw [hVal, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 225 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by simp [D_GST, gstPDGWitness]; norm_num, hVal,
    by rw [hVal]; norm_num, by rw [hVal]; norm_num, hLo, hHi⟩

/-- **Model 1 Main Theorem (`gst_exact_params_predictions_and_witness`):**
The GST relation on `D_GST` has `paramsOn = 2`, `predictionsOn = 1` (tested), Lebesgue measure
zero in `ℝ³`, obeys `sin²θ_C · m_s = m_d`, and admits the PDG-compatible witness
`m_d = 4.7 MeV, m_s = 93.4 MeV ⇒ sin²θ_C ≈ 0.0503, |V_us| ≈ 0.224`. -/
theorem gst_exact_params_predictions_and_witness :
    paramsOn gstMap D_GST = 2 ∧ predictionsOn gstMap D_GST = 1 ∧
    volume (gstMap '' D_GST) = 0 ∧
    (∀ p ∈ D_GST, gstMap p 2 * gstMap p 1 = gstMap p 0) ∧
    (gstPDGWitness ∈ D_GST ∧
      (503 / 10000 : ℝ) < gstMap gstPDGWitness 2 ∧ gstMap gstPDGWitness 2 < 504 / 10000 ∧
      (224 / 1000 : ℝ) < Real.sqrt (gstMap gstPDGWitness 2) ∧
      Real.sqrt (gstMap gstPDGWitness 2) < 225 / 1000) := by
  have hDiff : DifferentiableOn ℝ gstMap D_GST := fun p hp => by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt (x := p)
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt (x := p)
    have hp1 : p 1 ≠ 0 := by rcases hp with ⟨h0p, h01⟩; linarith
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by
      fin_cases i
      · exact h0
      · exact h1
      · exact (h0.mul (h1.inv hp1)).congr_of_eventuallyEq
          (Eventually.of_forall fun q => by simp [gstMap, div_eq_mul_inv]))
  let π : Obs 3 →L[ℝ] Obs 2 :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (![(0 : Fin 3), 1] i)
  have hPar : paramsOn gstMap D_GST = 2 :=
    paramsOn_eq_of_left_proj hDiff π π.differentiable
      (fun p _ => by funext i; fin_cases i <;> rfl)
      (isOpen_D_GST.mem_nhds gstPDGWitness_mem_and_cabibbo.1)
  have hPred : predictionsOn gstMap D_GST = 1 := by unfold predictionsOn; omega
  have hRel : ∀ p ∈ D_GST, gstMap p 2 * gstMap p 1 = gstMap p 0 := fun p ⟨h0, h01⟩ => by
    simp only [gstMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact div_mul_cancel₀ (p 0) (by linarith)
  have hW := gstPDGWitness_mem_and_cabibbo
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega), hRel,
    ⟨hW.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩⟩

/-! ## 2. Minimal `SO(10)` `10_H` Yukawa Unification vs. `10_H + 126_H` (`Obs 4`) -/

/-- Positive third-generation common mass domain `y v > 0` for minimal `SO(10)` `10_H`. -/
def D_SO10_10H : Set (Fin 1 → ℝ) := {y | 0 < y 0}

/-- Physical domain of four bi-doublet VEV couplings in `SO(10)` `10_H + 126_H` producing
strictly positive third-generation fermion masses `(m_t, m_b, m_τ, m_{ν_D})`. -/
def D_SO10_126H : Set (Fin 4 → ℝ) :=
  {p | 0 < p 0 + p 3 ∧ 0 < p 1 + p 2 ∧ 0 < p 1 - 3 * p 2 ∧ 0 < p 0 - 3 * p 3}

/-- Charged-fermion projection `(m_t, m_b, m_τ)` of minimal `SO(10)` `10_H`. -/
def so10Min10HChargedMap (y : Fin 1 → ℝ) : Obs 3 := ![y 0, y 0, y 0]

/-- **Model 2 Main Theorem (`so10_yukawa_10H_vs_126H_params_and_volume`):**
1. Minimal `10_H` on `Obs 4 = (m_t, m_b, m_τ, m_{ν_D})`: `paramsOn = 1`, `predictionsOn = 3`,
   `volume = 0`, falsified by PDG 2024 `m_t ≠ m_b` (`172.57 GeV` vs. `4.183 GeV`).
2. Projected to the `3` directly measured charged-fermion masses `(m_t, m_b, m_τ)`:
   `paramsOn = 1`, `predictionsOn = 2` (tested), `volume = 0`.
3. Full `10_H + 126_H` on `Obs 4`: `paramsOn = 4`, `predictionsOn = 0`, nonzero volume in `ℝ⁴`,
   with an explicit PDG-compatible witness. -/
theorem so10_yukawa_10H_vs_126H_params_and_volume :
    (paramsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 1 ∧
      predictionsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 3 ∧
      volume (Gauge.Predictivity.so10Min10HYukawaMap '' D_SO10_10H) = 0 ∧
      (∀ y ∈ D_SO10_10H, ¬ (Gauge.Predictivity.so10Min10HYukawaMap y 0 = (pdg2024TopMassGeV : ℝ) ∧
        Gauge.Predictivity.so10Min10HYukawaMap y 1 = (pdg2024BottomMassGeV : ℝ)))) ∧
    (paramsOn so10Min10HChargedMap D_SO10_10H = 1 ∧
      predictionsOn so10Min10HChargedMap D_SO10_10H = 2 ∧
      volume (so10Min10HChargedMap '' D_SO10_10H) = 0) ∧
    (paramsOn Gauge.Predictivity.so10Ext126HYukawaMap D_SO10_126H = 4 ∧
      predictionsOn Gauge.Predictivity.so10Ext126HYukawaMap D_SO10_126H = 0 ∧
      volume (Gauge.Predictivity.so10Ext126HYukawaMap '' D_SO10_126H) ≠ 0 ∧
      (![17257 / 100, 4183 / 1000, 1777 / 1000, 100] : Obs 4) ∈
        Gauge.Predictivity.so10Ext126HYukawaMap '' D_SO10_126H) := by
  have h10Nhds : D_SO10_10H ∈ 𝓝 (![1] : Fin 1 → ℝ) :=
    (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
  have hDiff10 : Differentiable ℝ Gauge.Predictivity.so10Min10HYukawaMap := by
    let L : (Fin 1 → ℝ) →L[ℝ] Obs 4 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
    rw [show Gauge.Predictivity.so10Min10HYukawaMap = L by funext y i; fin_cases i <;> rfl]; exact L.differentiable
  let π0 : Obs 4 →L[ℝ] Obs 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
  have hPar10 : paramsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 1 :=
    paramsOn_eq_of_left_proj hDiff10.differentiableOn π0 π0.differentiable
      (fun y _ => by funext i; fin_cases i; rfl) h10Nhds
  have hPred10 : predictionsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 3 := by
    unfold predictionsOn; omega
  have hFals10 : ∀ y ∈ D_SO10_10H,
      ¬ (Gauge.Predictivity.so10Min10HYukawaMap y 0 = (pdg2024TopMassGeV : ℝ) ∧
        Gauge.Predictivity.so10Min10HYukawaMap y 1 = (pdg2024BottomMassGeV : ℝ)) := by
    intro y _ ⟨ht, hb⟩
    simp only [Gauge.Predictivity.so10Min10HYukawaMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      pdg2024TopMassGeV, pdg2024BottomMassGeV] at ht hb
    norm_num [ht] at hb
  have hDiffCh : Differentiable ℝ so10Min10HChargedMap := by
    let L : (Fin 1 → ℝ) →L[ℝ] Obs 3 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
    rw [show so10Min10HChargedMap = L by funext y i; fin_cases i <;> rfl]; exact L.differentiable
  let π03 : Obs 3 →L[ℝ] Obs 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
  have hParCh : paramsOn so10Min10HChargedMap D_SO10_10H = 1 :=
    paramsOn_eq_of_left_proj hDiffCh.differentiableOn π03 π03.differentiable
      (fun y _ => by funext i; fin_cases i; rfl) h10Nhds
  have hPredCh : predictionsOn so10Min10HChargedMap D_SO10_10H = 2 := by
    unfold predictionsOn; omega
  let Pos4 : Set (Obs 4) := {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3}
  have hImg126 : Gauge.Predictivity.so10Ext126HYukawaMap '' D_SO10_126H = Pos4 := by
    ext y; constructor
    · rintro ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩; exact ⟨h0, h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨![(3 * y 0 + y 3) / 4, (3 * y 1 + y 2) / 4, (y 1 - y 2) / 4, (y 0 - y 3) / 4],
        ?_, funext fun i => by fin_cases i <;> simp [Gauge.Predictivity.so10Ext126HYukawaMap] <;> ring⟩
      simp only [D_SO10_126H, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hOpenPos4 : IsOpen Pos4 :=
    isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 2))
      (isOpen_lt continuous_const (continuous_apply 3))
  let yPDG : Obs 4 := ![17257 / 100, 4183 / 1000, 1777 / 1000, 100]
  have hyPDG : yPDG ∈ Pos4 := by simp [Pos4, yPDG]
  have h126Nhds : Gauge.Predictivity.so10Ext126HYukawaMap '' D_SO10_126H ∈ 𝓝 yPDG := by
    rw [hImg126]; exact hOpenPos4.mem_nhds hyPDG
  have hPar126 : paramsOn Gauge.Predictivity.so10Ext126HYukawaMap D_SO10_126H = 4 :=
    paramDim_eq_of_mem_nhds h126Nhds
  exact ⟨⟨hPar10, hPred10, volume_image_eq_zero_of_predictionsOn_pos (by omega), hFals10⟩,
    ⟨hParCh, hPredCh, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩,
    ⟨hPar126, by unfold predictionsOn; omega,
      (Measure.measure_pos_of_mem_nhds volume h126Nhds).ne', by rw [hImg126]; exact hyPDG⟩⟩

/-! ## 3. Minimal `2 ν_R` Type-I Seesaw (`Obs 9` vs. `Obs 5` Measured Oscillations) -/

/-- Algebraic rank-2 seesaw constraint: for any `3 × 2` Dirac matrix `m_D` and `2 × 2` heavy
Majorana matrix `M_R`, the light neutrino mass matrix `M_ν = -(m_D M_R⁻¹ m_Dᵀ)` has rank at
most `2` and zero determinant, forcing a massless eigenstate (`m₁ = 0`). -/
theorem two_rhn_seesaw_det_eq_zero (mD : Matrix (Fin 3) (Fin 2) ℂ)
    (MR : Matrix (Fin 2) (Fin 2) ℂ) :
    (-(mD * MR⁻¹ * mD.transpose)).det = 0 := by
  have hRk : (mD * MR⁻¹ * mD.transpose).rank ≤ 2 :=
    calc (mD * MR⁻¹ * mD.transpose).rank
        ≤ (mD * MR⁻¹).rank := Matrix.rank_mul_le_left _ _
      _ ≤ mD.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width mD
      _ = 2 := by simp
  have hDet0 : (mD * MR⁻¹ * mD.transpose).det = 0 := by
    by_contra hne
    set A := mD * MR⁻¹ * mD.transpose
    have h3 : (A * A⁻¹).rank = 3 := by
      rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hne), Matrix.rank_one]; simp
    have hle : (A * A⁻¹).rank ≤ A.rank := Matrix.rank_mul_le_left A A⁻¹
    omega
  rw [Matrix.det_neg, hDet0, mul_zero]

/-- Physical normal-ordering parameter domain `(m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₃₁)` for the
minimal `2 ν_R` Type-I seesaw (`m₁ = 0`, `α₂₁` decoupled). -/
def D_2RHN : Set (Fin 7 → ℝ) :=
  {p | 0 < p 0 ∧ p 0 < p 1 ∧ 0 < p 2 ∧ p 2 < Real.pi / 2 ∧
    0 < p 3 ∧ p 3 < Real.pi / 2 ∧ 0 < p 4 ∧ p 4 < Real.pi / 2}

/-- Full 9-observable neutrino map of the `2 ν_R` seesaw into
`(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)` with `m₁ = 0` and `α₂₁ = 0`. -/
def twoRHNFullMap (p : Fin 7 → ℝ) : Obs 9 := ![0, p 0, p 1, p 2, p 3, p 4, p 5, 0, p 6]

/-- Projection from full `Obs 9` to the `5` measured oscillation observables
`(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`. -/
def obs9ToMeasured5 (y : Obs 9) : Obs 5 :=
  ![y 1 ^ 2 - y 0 ^ 2, y 2 ^ 2 - y 0 ^ 2, y 3, y 4, y 5]

/-- Measured 5-observable oscillation map `(m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₃₁) ↦ (m₂², m₃², θ₁₂, θ₂₃, θ₁₃)`. -/
def twoRHNMeasuredMap (p : Fin 7 → ℝ) : Obs 5 := ![p 0 ^ 2, p 1 ^ 2, p 2, p 3, p 4]

/-- NuFIT-compatible normal-ordering witness (`m₂ = 0.00865 eV`, `m₃ = 0.0501 eV`,
`θ₁₂ = 0.588`, `θ₂₃ = 0.820`, `θ₁₃ = 0.150`, `δ = 3`, `α₃₁ = 1`). -/
def twoRHNWitness : Fin 7 → ℝ :=
  ![865 / 100000, 501 / 10000, 588 / 1000, 820 / 1000, 150 / 1000, 3, 1]

theorem isOpen_D_2RHN : IsOpen D_2RHN :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
  isOpen_and (isOpen_lt (continuous_apply 0) (continuous_apply 1)) <|
  isOpen_and (isOpen_lt continuous_const (continuous_apply 2)) <|
  isOpen_and (isOpen_lt (continuous_apply 2) continuous_const) <|
  isOpen_and (isOpen_lt continuous_const (continuous_apply 3)) <|
  isOpen_and (isOpen_lt (continuous_apply 3) continuous_const) <|
  isOpen_and (isOpen_lt continuous_const (continuous_apply 4))
    (isOpen_lt (continuous_apply 4) continuous_const)

theorem twoRHNWitness_mem : twoRHNWitness ∈ D_2RHN := by
  have hpi := Real.pi_gt_three
  simp only [D_2RHN, twoRHNWitness, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith,
    by norm_num, by linarith, by norm_num, by linarith⟩

/-- **Model 3 Main Theorem (`two_rhn_seesaw_full_vs_measured_predictions`):**
1. On full `Obs 9`: `paramsOn = 7`, `predictionsOn = 2` (future: `m₁ = 0`, `α₂₁ = 0`),
   `volume = 0` in `ℝ⁹`.
2. Projected to the `5` currently measured oscillation observables `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`:
   `obs9ToMeasured5 ∘ twoRHNFullMap = twoRHNMeasuredMap`, `paramsOn = 5`, `predictionsOn = 0`
   (no tested predictions), and nonzero volume in `ℝ⁵`. -/
theorem two_rhn_seesaw_full_vs_measured_predictions :
    (paramsOn twoRHNFullMap D_2RHN = 7 ∧ predictionsOn twoRHNFullMap D_2RHN = 2 ∧
      volume (twoRHNFullMap '' D_2RHN) = 0 ∧
      (∀ p ∈ D_2RHN, twoRHNFullMap p 0 = 0 ∧ twoRHNFullMap p 7 = 0)) ∧
    ((∀ p, obs9ToMeasured5 (twoRHNFullMap p) = twoRHNMeasuredMap p) ∧
      paramsOn twoRHNMeasuredMap D_2RHN = 5 ∧ predictionsOn twoRHNMeasuredMap D_2RHN = 0 ∧
      volume (twoRHNMeasuredMap '' D_2RHN) ≠ 0) := by
  have hDiff9 : Differentiable ℝ twoRHNFullMap := by
    let L : (Fin 7 → ℝ) →L[ℝ] Obs 9 := ContinuousLinearMap.pi fun i =>
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ContinuousLinearMap.proj 0 | ⟨2, _⟩ => ContinuousLinearMap.proj 1
      | ⟨3, _⟩ => ContinuousLinearMap.proj 2 | ⟨4, _⟩ => ContinuousLinearMap.proj 3
      | ⟨5, _⟩ => ContinuousLinearMap.proj 4 | ⟨6, _⟩ => ContinuousLinearMap.proj 5
      | ⟨7, _⟩ => 0 | ⟨8, _⟩ => ContinuousLinearMap.proj 6
    rw [show twoRHNFullMap = L by funext p i; fin_cases i <;> rfl]; exact L.differentiable
  let π7 : Obs 9 →L[ℝ] Obs 7 :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (![(1 : Fin 9), 2, 3, 4, 5, 6, 8] i)
  have hPar9 : paramsOn twoRHNFullMap D_2RHN = 7 :=
    paramsOn_eq_of_left_proj hDiff9.differentiableOn π7 π7.differentiable
      (fun p _ => by funext i; fin_cases i <;> rfl) (isOpen_D_2RHN.mem_nhds twoRHNWitness_mem)
  have hPred9 : predictionsOn twoRHNFullMap D_2RHN = 2 := by unfold predictionsOn; omega
  have hComp : ∀ p, obs9ToMeasured5 (twoRHNFullMap p) = twoRHNMeasuredMap p := fun p => by
    funext i; fin_cases i <;> simp [obs9ToMeasured5, twoRHNFullMap, twoRHNMeasuredMap]
  let S5 : Set (Obs 5) :=
    {y | 0 < y 0 ∧ y 0 < y 1 ∧ 0 < y 2 ∧ y 2 < Real.pi / 2 ∧
      0 < y 3 ∧ y 3 < Real.pi / 2 ∧ 0 < y 4 ∧ y 4 < Real.pi / 2}
  have hOpenS5 : IsOpen S5 :=
    isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt (continuous_apply 0) (continuous_apply 1)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 2)) <|
    isOpen_and (isOpen_lt (continuous_apply 2) continuous_const) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 3)) <|
    isOpen_and (isOpen_lt (continuous_apply 3) continuous_const) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 4))
      (isOpen_lt (continuous_apply 4) continuous_const)
  have hSub5 : S5 ⊆ twoRHNMeasuredMap '' D_2RHN := by
    intro y ⟨h0, h01, h2a, h2b, h3a, h3b, h4a, h4b⟩
    refine ⟨![Real.sqrt (y 0), Real.sqrt (y 1), y 2, y 3, y 4, 0, 0], ?_, funext fun i => by
      fin_cases i <;>
        simp [twoRHNMeasuredMap, Real.sq_sqrt h0.le, Real.sq_sqrt (h0.trans h01).le]⟩
    simp only [D_2RHN, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨Real.sqrt_pos.mpr h0, Real.sqrt_lt_sqrt h0.le h01, h2a, h2b, h3a, h3b, h4a, h4b⟩
  have hw5 : twoRHNMeasuredMap twoRHNWitness ∈ S5 := by
    have hpi := Real.pi_gt_three
    simp only [S5, twoRHNMeasuredMap, twoRHNWitness, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by norm_num, by norm_num, by norm_num, by linarith,
      by norm_num, by linarith, by norm_num, by linarith⟩
  have hNhds5 : twoRHNMeasuredMap '' D_2RHN ∈ 𝓝 (twoRHNMeasuredMap twoRHNWitness) :=
    Filter.mem_of_superset (hOpenS5.mem_nhds hw5) hSub5
  have hPar5 : paramsOn twoRHNMeasuredMap D_2RHN = 5 := paramDim_eq_of_mem_nhds hNhds5
  exact ⟨⟨hPar9, hPred9, volume_image_eq_zero_of_predictionsOn_pos (by omega),
      fun _ _ => ⟨rfl, rfl⟩⟩,
    ⟨hComp, hPar5, by unfold predictionsOn; omega,
      (Measure.measure_pos_of_mem_nhds volume hNhds5).ne'⟩⟩

/-! ## 4. UV-Complete Grimus–Lavoura `A₁` Seesaw Output-Side Redundancy (`Fin 11 → Obs 9`) -/

/-- Open nondegenerate UV domain of the 11-parameter Grimus–Lavoura `A₁` seesaw map where
`det M_D ≠ 0` and `det M_R = -M_{R,02}² M_{R,11} ≠ 0`. -/
def D_GJL : Set (Fin 11 → ℝ) := {p | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ p 5 ≠ 0 ∧ p 6 ≠ 0}

/-- Linear embedding of the `5` nonzero rephasing-invariant `A₁` coordinates into `Obs 9`. -/
def embedA1FiveToNine (q : Fin 5 → ℝ) : Obs 9 := ![0, 0, 0, 0, q 0, q 1, q 2, q 3, q 4]

/-- Projection of `Gauge.Predictivity.gjlInvObsMap` onto its `5` nonzero invariant coordinates. -/
def gjlInvProj5 (p : Fin 11 → ℝ) : Fin 5 → ℝ := fun j => Gauge.Predictivity.gjlInvObsMap p ⟨j.1 + 4, by omega⟩

theorem isOpen_D_GJL : IsOpen D_GJL :=
  isOpen_and (isOpen_ne.preimage (continuous_apply 0)) <|
  isOpen_and (isOpen_ne.preimage (continuous_apply 1)) <|
  isOpen_and (isOpen_ne.preimage (continuous_apply 2)) <|
  isOpen_and (isOpen_ne.preimage (continuous_apply 5)) (isOpen_ne.preimage (continuous_apply 6))

theorem gjlMassA1Preimage_mem_D_GJL : Gauge.Predictivity.gjlMassA1Preimage ∈ D_GJL := by
  have hBr := Gauge.Predictivity.gjl_data_compatible_massA1_seesaw_bridge
  have hDetMR := (Gauge.Predictivity.gjl_seesaw_A1_iff_MR_zeros (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)
    Gauge.Predictivity.gjlMassA1MR hBr.1 hBr.2.1).2.2 ⟨hBr.2.2.1, hBr.2.2.2.1⟩
  refine ⟨by simp [Gauge.Predictivity.gjlMassA1Preimage], by simp [Gauge.Predictivity.gjlMassA1Preimage],
    by simp [Gauge.Predictivity.gjlMassA1Preimage], ?_, ?_⟩
  · change ‖Gauge.Predictivity.gjlMassA1MR 0 2‖ ≠ 0; exact norm_ne_zero_iff.mpr hDetMR.2.1
  · change ‖Gauge.Predictivity.gjlMassA1MR 1 1‖ ≠ 0; exact norm_ne_zero_iff.mpr hDetMR.2.2

private lemma gjlInvObsMap_factors_on_D_GJL (p : Fin 11 → ℝ) (hp : p ∈ D_GJL) :
    Gauge.Predictivity.gjlInvObsMap p = embedA1FiveToNine (gjlInvProj5 p) := by
  rcases hp with ⟨h0, h1, h2, h5, h6⟩
  have hConv := Gauge.Predictivity.gjl_seesaw_converse_A1 (Gauge.Predictivity.gjlDiracD p)
    (fun i => by fin_cases i <;> simp [Gauge.Predictivity.gjlDiracD, h0, h1, h2])
    (Gauge.Predictivity.gjlMajoranaMR p)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Gauge.Predictivity.gjlMajoranaMR])
    (by simp [Gauge.Predictivity.gjlMajoranaMR]) (by simp [Gauge.Predictivity.gjlMajoranaMR])
    (by simp [Gauge.Predictivity.gjlMajoranaMR, h5]) (by simp [Gauge.Predictivity.gjlMajoranaMR, h6])
  have h00 := hConv.2.2.2.2.1
  have h01 := hConv.2.2.2.2.2.1
  funext i; fin_cases i <;>
    simp [Gauge.Predictivity.gjlInvObsMap, Gauge.Predictivity.invObsChart9, embedA1FiveToNine, gjlInvProj5, h00, h01]

private lemma gjlInvObsMap_contDiffAt_of_mem_D_GJL (p : Fin 11 → ℝ) (hp : p ∈ D_GJL) :
    ContDiffAt ℝ 1 Gauge.Predictivity.gjlInvObsMap p := by
  rcases hp with ⟨_, _, _, h5, h6⟩
  have hP : ∀ k : Fin 11, ContDiff ℝ 1 (fun q : Fin 11 → ℝ => q k) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 => ℝ) k).contDiff
  have hC : ∀ k : Fin 11, ContDiff ℝ 1 (fun q : Fin 11 → ℝ => (q k : ℂ)) := fun k =>
    Complex.ofRealCLM.contDiff.comp (hP k)
  have hZ : ContDiff ℝ 1 (fun q : Fin 11 → ℝ =>
      (q 4 : ℂ) * ((Real.cos (q 7) : ℂ) + (Real.sin (q 7) : ℂ) * Complex.I)) :=
    (hC 4).mul ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hP 7))).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hP 7))).mul contDiff_const))
  have hMR : ∀ i j : Fin 3, ContDiff ℝ 1 (fun q : Fin 11 → ℝ => Gauge.Predictivity.gjlMajoranaMR q i j) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      first | exact hC 3 | exact hC 5 | exact hC 6 | exact hZ | exact contDiff_const
  have hDetNe : (Gauge.Predictivity.gjlMajoranaMR p).det ≠ 0 := by
    have hDetF : (Gauge.Predictivity.gjlMajoranaMR p).det = -((p 5 : ℂ) ^ 2) * (p 6 : ℂ) := by
      rw [Matrix.det_fin_three]; simp [Gauge.Predictivity.gjlMajoranaMR]; ring
    rw [hDetF]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h5)))
      (Complex.ofReal_ne_zero.mpr h6)
  have hInvDet : ContDiffAt ℝ 1 (fun q : Fin 11 → ℝ => (Gauge.Predictivity.gjlMajoranaMR q).det⁻¹) p :=
    (contDiff_det_fin3 hMR).contDiffAt.inv hDetNe
  have hD : ∀ i : Fin 3, ContDiff ℝ 1 (fun q : Fin 11 → ℝ => Gauge.Predictivity.gjlDiracD q i) := fun i => by
    fin_cases i <;> first | exact hC 0 | exact hC 1 | exact hC 2
  have hM : ∀ i j : Fin 3,
      ContDiffAt ℝ 1 (fun q : Fin 11 → ℝ =>
        Gauge.Predictivity.gjlSeesawMass (Gauge.Predictivity.gjlDiracD q) (Gauge.Predictivity.gjlMajoranaMR q) i j) p := fun i j => by
    have hEq : (fun q => Gauge.Predictivity.gjlSeesawMass (Gauge.Predictivity.gjlDiracD q) (Gauge.Predictivity.gjlMajoranaMR q) i j) =
        fun q => -(Gauge.Predictivity.gjlDiracD q i *
          ((Gauge.Predictivity.gjlMajoranaMR q).det⁻¹ * (Gauge.Predictivity.gjlMajoranaMR q).adjugate i j) *
          Gauge.Predictivity.gjlDiracD q j) := funext fun q => by
      simp only [Gauge.Predictivity.gjlSeesawMass, Matrix.neg_apply, Matrix.diagonal_transpose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv']
    rw [hEq]
    exact (((hD i).contDiffAt.mul (hInvDet.mul
      (contDiff_adjugate_fin3 hMR i j).contDiffAt)).mul (hD j).contDiffAt).neg
  have hStar : ∀ {f : (Fin 11 → ℝ) → ℂ}, ContDiffAt ℝ 1 f p →
      ContDiffAt ℝ 1 (fun q => star (f q)) p := fun hf =>
    Complex.conjCLE.contDiff.contDiffAt.comp p hf
  have hNS : ∀ {f : (Fin 11 → ℝ) → ℂ}, ContDiffAt ℝ 1 f p →
      ContDiffAt ℝ 1 (fun q => Complex.normSq (f q)) p := fun hf => by
    have hre := Complex.reCLM.contDiff.contDiffAt.comp p hf
    have him := Complex.imCLM.contDiff.contDiffAt.comp p hf
    simpa [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p (((hM 0 0).mul ((hStar (hM 0 2)).pow 2)).mul (hM 2 2))
  · exact Complex.imCLM.contDiff.contDiffAt.comp p (((hM 0 0).mul ((hStar (hM 0 2)).pow 2)).mul (hM 2 2))
  · exact Complex.reCLM.contDiff.contDiffAt.comp p ((((hM 0 1).mul (hStar (hM 0 2))).mul (hStar (hM 1 2))).mul (hM 2 2))
  · exact Complex.imCLM.contDiff.contDiffAt.comp p ((((hM 0 1).mul (hStar (hM 0 2))).mul (hStar (hM 1 2))).mul (hM 2 2))
  · exact hNS (hM 0 2)
  · exact hNS (hM 1 1)
  · exact hNS (hM 1 2)
  · exact hNS (hM 2 2)
  · exact Complex.imCLM.contDiff.contDiffAt.comp p (((hM 1 1).mul ((hStar (hM 1 2)).pow 2)).mul (hM 2 2))

/-- **Model 4 Main Theorem (`gjl_uv_seesaw_output_side_redundancy`):**
Even though the UV-complete Grimus–Lavoura `A₁` seesaw has `11` continuous Lagrangian inputs,
on `D_GJL` (and on every neighborhood `U ⊆ D_GJL` of the NuFIT 6.0 IC24 + DESI witness
`Gauge.Predictivity.gjlMassA1Preimage`): `paramsOn = 5` (upper bound via `paramsOn_le_of_factorOn`, lower
bound via `matrix_rank_le_paramsOn` and the rank-5 Jacobian from `JacobianPredictivityRank.lean`),
`predictionsOn = 4` (future predictions on `Obs 9`), `11 - 5 = 6` UV input parameters are
output-side redundancies, and `volume = 0`. -/
theorem gjl_uv_seesaw_output_side_redundancy :
    Gauge.Predictivity.gjlMassA1Preimage ∈ D_GJL ∧
    MatchesNuFIT60IC24DESI
      (Gauge.Predictivity.gjlSeesawMass (Gauge.Predictivity.gjlDiracD Gauge.Predictivity.gjlMassA1Preimage)
        (Gauge.Predictivity.gjlMajoranaMR Gauge.Predictivity.gjlMassA1Preimage))
      Gauge.Predictivity.pmnsA1Rephased Gauge.Predictivity.m1sqA1 Gauge.Predictivity.m2sqA1 Gauge.Predictivity.m3sqA1 ∧
    (∀ U : Set (Fin 11 → ℝ), U ⊆ D_GJL → U ∈ 𝓝 Gauge.Predictivity.gjlMassA1Preimage →
      paramsOn Gauge.Predictivity.gjlInvObsMap U = 5 ∧ predictionsOn Gauge.Predictivity.gjlInvObsMap U = 4 ∧
      11 - paramsOn Gauge.Predictivity.gjlInvObsMap U = 6 ∧ volume (Gauge.Predictivity.gjlInvObsMap '' U) = 0) ∧
    (paramsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 5 ∧ predictionsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 4 ∧
      11 - paramsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 6 ∧ volume (Gauge.Predictivity.gjlInvObsMap '' D_GJL) = 0) := by
  have hA1 := Gauge.Predictivity.gjlObsMap_massA1_hasFDerivAt_and_rank_five
  have hMem : Gauge.Predictivity.gjlMassA1Preimage ∈ D_GJL := gjlMassA1Preimage_mem_D_GJL
  have hStrict : HasStrictFDerivAt Gauge.Predictivity.gjlInvObsMap
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (Gauge.Predictivity.gjlNuJacobianAt Gauge.Predictivity.gjlMassA1Preimage)))
      Gauge.Predictivity.gjlMassA1Preimage := by
    have hS := (gjlInvObsMap_contDiffAt_of_mem_D_GJL Gauge.Predictivity.gjlMassA1Preimage hMem).hasStrictFDerivAt
      one_ne_zero
    rwa [hA1.2.2.2.2.2.2.1] at hS
  have hRk5 : Matrix.rank (Gauge.Predictivity.gjlNuJacobianAt Gauge.Predictivity.gjlMassA1Preimage) = 5 :=
    hA1.2.2.2.2.2.2.2.2.1
  have hEmbDiff : Differentiable ℝ embedA1FiveToNine := by
    let L : (Fin 5 → ℝ) →L[ℝ] Obs 9 := ContinuousLinearMap.pi fun i =>
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => ContinuousLinearMap.proj 0 | ⟨5, _⟩ => ContinuousLinearMap.proj 1
      | ⟨6, _⟩ => ContinuousLinearMap.proj 2 | ⟨7, _⟩ => ContinuousLinearMap.proj 3
      | ⟨8, _⟩ => ContinuousLinearMap.proj 4
    rw [show embedA1FiveToNine = L by funext q i; fin_cases i <;> rfl]; exact L.differentiable
  have hOn : ∀ U : Set (Fin 11 → ℝ), U ⊆ D_GJL → U ∈ 𝓝 Gauge.Predictivity.gjlMassA1Preimage →
      paramsOn Gauge.Predictivity.gjlInvObsMap U = 5 ∧ predictionsOn Gauge.Predictivity.gjlInvObsMap U = 4 ∧
      11 - paramsOn Gauge.Predictivity.gjlInvObsMap U = 6 ∧ volume (Gauge.Predictivity.gjlInvObsMap '' U) = 0 := by
    intro U hUD hUnhds
    have hLow : 5 ≤ paramsOn Gauge.Predictivity.gjlInvObsMap U := by
      rw [← hRk5]; exact matrix_rank_le_paramsOn hStrict hUnhds
    have hUp : paramsOn Gauge.Predictivity.gjlInvObsMap U ≤ 5 := by
      have hImg : Gauge.Predictivity.gjlInvObsMap '' U = (embedA1FiveToNine ∘ gjlInvProj5) '' U :=
        Set.image_congr fun p hp => gjlInvObsMap_factors_on_D_GJL p (hUD hp)
      unfold paramsOn; rw [hImg]
      exact paramsOn_le_of_factorOn embedA1FiveToNine hEmbDiff.differentiableOn gjlInvProj5
        (fun _ _ => mem_univ _)
    have hPar : paramsOn Gauge.Predictivity.gjlInvObsMap U = 5 := le_antisymm hUp hLow
    have hPred : predictionsOn Gauge.Predictivity.gjlInvObsMap U = 4 := by unfold predictionsOn; omega
    exact ⟨hPar, hPred, by omega, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩
  exact ⟨hMem, hA1.2.2.1, hOn, hOn D_GJL Subset.rfl (isOpen_D_GJL.mem_nhds hMem)⟩

/-! ## 5. Master Summary Theorem (Tested vs. Future Predictions Separated) -/

/-- **Master Summary Theorem (`quark_and_uv_seesaw_predictions_master`):**
Reports tested predictions (already-measured observables) separately from future predictions
(unmeasured neutrino observables) across all four models. -/
theorem quark_and_uv_seesaw_predictions_master :
    -- Tested predictions (already-measured observables)
    ((paramsOn gstMap D_GST = 2 ∧ predictionsOn gstMap D_GST = 1 ∧
        volume (gstMap '' D_GST) = 0) ∧
      (paramsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 1 ∧
        predictionsOn Gauge.Predictivity.so10Min10HYukawaMap D_SO10_10H = 3 ∧
        volume (Gauge.Predictivity.so10Min10HYukawaMap '' D_SO10_10H) = 0 ∧
        paramsOn so10Min10HChargedMap D_SO10_10H = 1 ∧
        predictionsOn so10Min10HChargedMap D_SO10_10H = 2) ∧
      (paramsOn Gauge.Predictivity.so10Ext126HYukawaMap D_SO10_126H = 4 ∧
        predictionsOn Gauge.Predictivity.so10Ext126HYukawaMap D_SO10_126H = 0 ∧
        volume (Gauge.Predictivity.so10Ext126HYukawaMap '' D_SO10_126H) ≠ 0) ∧
      (paramsOn twoRHNMeasuredMap D_2RHN = 5 ∧ predictionsOn twoRHNMeasuredMap D_2RHN = 0 ∧
        volume (twoRHNMeasuredMap '' D_2RHN) ≠ 0)) ∧
    -- Future predictions (full 9-observable Majorana neutrino space)
    ((paramsOn twoRHNFullMap D_2RHN = 7 ∧ predictionsOn twoRHNFullMap D_2RHN = 2 ∧
        volume (twoRHNFullMap '' D_2RHN) = 0) ∧
      (paramsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 5 ∧ predictionsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 4 ∧
        11 - paramsOn Gauge.Predictivity.gjlInvObsMap D_GJL = 6 ∧
        volume (Gauge.Predictivity.gjlInvObsMap '' D_GJL) = 0 ∧
        Gauge.Predictivity.gjlMassA1Preimage ∈ D_GJL)) := by
  have hGST := gst_exact_params_predictions_and_witness
  have hSO10 := so10_yukawa_10H_vs_126H_params_and_volume
  have h2RHN := two_rhn_seesaw_full_vs_measured_predictions
  have hGJL := gjl_uv_seesaw_output_side_redundancy
  exact ⟨⟨⟨hGST.1, hGST.2.1, hGST.2.2.1⟩,
      ⟨hSO10.1.1, hSO10.1.2.1, hSO10.1.2.2.1, hSO10.2.1.1, hSO10.2.1.2.1⟩,
      ⟨hSO10.2.2.1, hSO10.2.2.2.1, hSO10.2.2.2.2.1⟩,
      ⟨h2RHN.2.2.1, h2RHN.2.2.2.1, h2RHN.2.2.2.2⟩⟩,
    ⟨⟨h2RHN.1.1, h2RHN.1.2.1, h2RHN.1.2.2.1⟩,
      ⟨hGJL.2.2.2.1, hGJL.2.2.2.2.1, hGJL.2.2.2.2.2.1, hGJL.2.2.2.2.2.2, hGJL.1⟩⟩⟩

end
end EverythingIsALie.Foundations.Parameters