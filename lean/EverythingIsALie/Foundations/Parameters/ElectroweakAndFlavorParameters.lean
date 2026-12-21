/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Data.PDG2024
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Output-Side Parameter Counts for Electroweak, Higgs, `SU(5)` Yukawa, and Koide Sectors

Applies `paramsOn`, `predictionsOn`, and Lebesgue-null prediction sets (`Parameter.lean`,
`ParameterBridge.lean`) to four sectors of 4D particle physics, reporting tested predictions
separately from future predictions:

1. **Tree-Level Electroweak Custodial Symmetry (`Obs 4` = `(e², sin²θ_W, M_Z², M_W²)`):**
   `(g, g', v)` gives `paramsOn = 3`, `predictionsOn = 1` (`ρ = 1`, tested at LEP/LHC),
   `volume = 0`, with a PDG witness; adding a custodial-breaking `Y = 0` triplet VEV `v_T`
   gives `paramsOn = 4`, `predictionsOn = 0`, and positive volume.
2. **Minimal 1-Higgs-Doublet Sector (Tested vs. Future Split):**
   Yukawa proportionality `(v², m_f², y_f²)` gives `paramsOn = 2`, `predictionsOn = 1` (tested at
   LHC), `volume = 0`; trilinear self-coupling `(v², m_H², λ_hhh)` gives `paramsOn = 2`,
   `predictionsOn = 1` (future test at HL-LHC / FCC-hh), `volume = 0`; on `(v², m_H², y_f², m_f²,
   λ_hhh)`, `paramsOn = 3` and `predictionsOn = 2` splits into `1` tested + `1` future prediction.
3. **Minimal `SU(5)` vs. Tree-Level Georgi–Jarlskog `45_H` Masses (`Obs 6` at `M_GUT`):**
   Both have `paramsOn = 3`, `predictionsOn = 3` (tested), `volume = 0`; against FLAG 2024 /
   PDG 2024 (`m_s / m_d ∈ [17, 22]`, `m_μ / m_e ∈ [206, 207]`), both minimal `SU(5)` (`≤ 22`)
   and tree-level Georgi–Jarlskog `45_H` (`≤ 198`) are excluded without threshold corrections.
4. **Koide Charged-Lepton Cone (`Obs 3` = `(√m_e, √m_μ, √m_τ)`):**
   `paramsOn = 2`, `predictionsOn = 1` (tested on PDG masses), `volume = 0`, with a positive PDG witness.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Parameters
noncomputable section

private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} := hP.inter hQ
private lemma isOpen_pos2 : IsOpen ({z : Obs 2 | 0 < z 0 ∧ 0 < z 1}) :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) (isOpen_lt continuous_const (continuous_apply 1))
private lemma isOpen_pos3 : IsOpen ({z : Obs 3 | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2}) :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) (isOpen_lt continuous_const (continuous_apply 2))
private lemma exact_params_of_diff_and_proj_nhds {r n : ℕ} {f : (Fin r → ℝ) → Obs n}
    {D : Set (Fin r → ℝ)} (hf : DifferentiableOn ℝ f D) {π : Obs n → Obs r}
    (hπ : Differentiable ℝ π) {z₀ : Obs r} (hnhds : π '' (f '' D) ∈ 𝓝 z₀) :
    paramsOn f D = r ∧ predictionsOn f D = n - r := by
  have hPar : paramsOn f D = r := le_antisymm (paramsOn_le_of_factorOn f hf id fun _ hx => hx)
    (calc r = paramDim (π '' (f '' D)) := (paramDim_eq_of_mem_nhds hnhds).symm
      _ ≤ paramDim (f '' D) := paramDim_image_le _ hπ)
  exact ⟨hPar, by unfold predictionsOn; omega⟩
private lemma differentiable_coordProj {n r : ℕ} (idx : Fin r → Fin n) :
    Differentiable ℝ (fun y : Obs n => fun i : Fin r => y (idx i)) :=
  differentiable_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (idx i)).differentiable
private lemma differentiable_coord {p : ℕ} (j : Fin p) : Differentiable ℝ (fun x : Fin p → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).differentiable
private lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x :=
  (hf.mul (hg.inv hg0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [div_eq_mul_inv])
private lemma differentiableAt_div_const_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℝ) : DifferentiableAt ℝ (fun y => f y / c) x := by
  simpa [div_eq_mul_inv] using hf.mul_const c⁻¹
private lemma differentiable_div_const_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) : Differentiable ℝ (fun y => f y / c) :=
  fun x => differentiableAt_div_const_real (hf x) c

/-! ## 1. Tree-Level Electroweak Custodial Symmetry (`ρ = 1`) and Triplet Contrast -/

/-- Physical domain `g > 0, g' > 0, v > 0` for tree-level electroweak symmetry breaking. -/
def D_EW : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}

/-- Tree-level electroweak observables `(e², sin²θ_W, M_Z², M_W²)` from `(g, g', v)`. -/
def ewObsMap (x : Fin 3 → ℝ) : Obs 4 :=
  ![x 0 ^ 2 * x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2), x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2),
    (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 / 4, x 0 ^ 2 * x 2 ^ 2 / 4]

/-- Exact custodial-symmetry relation `M_W² = M_Z² (1 - sin²θ_W)` and `ρ = 1` on `D_EW`. -/
theorem ewObsMap_custodial_relation {x : Fin 3 → ℝ} (hx : x ∈ D_EW) :
    ewObsMap x 3 = ewObsMap x 2 * (1 - ewObsMap x 1) ∧
    ewObsMap x 3 / (ewObsMap x 2 * (1 - ewObsMap x 1)) = 1 := by
  rcases hx with ⟨hg, hgp, hv⟩
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
  have hmw : x 0 ^ 2 * x 2 ^ 2 / 4 ≠ 0 := by positivity
  have hrel : ewObsMap x 3 = ewObsMap x 2 * (1 - ewObsMap x 1) := by
    simp only [ewObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hsum]; ring
  exact ⟨hrel, by rw [← hrel]; exact div_self (by simpa [ewObsMap] using hmw)⟩

/-- Explicit tree-level electroweak witness `(g, g', v/GeV) = (0.653, 0.350, 246.2)`. -/
def ewWitness : Fin 3 → ℝ := ![653 / 1000, 350 / 1000, 2462 / 10]

theorem ewWitness_in_domain_and_pdg : ewWitness ∈ D_EW ∧ InPDGElectroweakBox (ewObsMap ewWitness) := by
  refine ⟨by simp [D_EW, ewWitness], ?_⟩
  simp only [InPDGElectroweakBox, ewObsMap, ewWitness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma ew_first3_inv {e2 s2 mz2 : ℝ} (he : 0 < e2) (hs : 0 < s2) (hs1 : s2 < 1) (hm : 0 < mz2) :
    let g := Real.sqrt (e2 / s2); let gp := Real.sqrt (e2 / (1 - s2))
    let v := Real.sqrt (4 * mz2 * s2 * (1 - s2) / e2)
    0 < g ∧ 0 < gp ∧ 0 < v ∧ g ^ 2 * gp ^ 2 / (g ^ 2 + gp ^ 2) = e2 ∧
      gp ^ 2 / (g ^ 2 + gp ^ 2) = s2 ∧ (g ^ 2 + gp ^ 2) * v ^ 2 / 4 = mz2 := by
  have h1s : 0 < 1 - s2 := sub_pos.mpr hs1
  have hg : Real.sqrt (e2 / s2) ^ 2 = e2 / s2 := Real.sq_sqrt (by positivity)
  have hgp : Real.sqrt (e2 / (1 - s2)) ^ 2 = e2 / (1 - s2) := Real.sq_sqrt (by positivity)
  have hv : Real.sqrt (4 * mz2 * s2 * (1 - s2) / e2) ^ 2 = 4 * mz2 * s2 * (1 - s2) / e2 := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    Real.sqrt_pos.mpr (by positivity), ?_, ?_, ?_⟩
  · rw [hg, hgp]; field_simp [he.ne', hs.ne', h1s.ne']; ring
  · rw [hg, hgp]; field_simp [he.ne', hs.ne', h1s.ne']; ring
  · rw [hg, hgp, hv]; field_simp [he.ne', hs.ne', h1s.ne']; ring

/-- **Electroweak Custodial Theorem:** minimal doublet EWSB has `paramsOn = 3`,
`predictionsOn = 1` (tested at LEP/LHC), `volume = 0`, and a PDG witness. -/
theorem ew_custodial_exact_params_and_volume :
    paramsOn ewObsMap D_EW = 3 ∧ predictionsOn ewObsMap D_EW = 1 ∧
    volume (ewObsMap '' D_EW) = 0 ∧ (∃ x ∈ D_EW, InPDGElectroweakBox (ewObsMap x)) := by
  have hDiff : DifferentiableOn ℝ ewObsMap D_EW := fun x hx => by
    have hp := fun j : Fin 3 => (differentiable_coord j).differentiableAt (x := x)
    have hsum : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rcases hx with ⟨hg, hgp, _⟩; positivity
    refine (differentiableAt_pi.mpr fun i => by
      fin_cases i <;> dsimp [ewObsMap]
      · exact differentiableAt_div_real (((hp 0).pow 2).mul ((hp 1).pow 2)) (((hp 0).pow 2).add ((hp 1).pow 2)) hsum
      · exact differentiableAt_div_real ((hp 1).pow 2) (((hp 0).pow 2).add ((hp 1).pow 2)) hsum
      · exact differentiableAt_div_const_real ((((hp 0).pow 2).add ((hp 1).pow 2)).mul ((hp 2).pow 2)) 4
      · exact differentiableAt_div_const_real (((hp 0).pow 2).mul ((hp 2).pow 2)) 4).differentiableWithinAt
  let π : Obs 4 → Obs 3 := fun y i => y (![(0 : Fin 4), 1, 2] i)
  let U : Set (Obs 3) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1 ∧ 0 < z 2}
  have hOpenU : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) <|
    isOpen_and (isOpen_lt (continuous_apply 1) continuous_const) (isOpen_lt continuous_const (continuous_apply 2))
  have hsub : U ⊆ π '' (ewObsMap '' D_EW) := fun z ⟨hz0, hz1, hz1lt, hz2⟩ => by
    have ⟨hg, hgp, hv, h0, h1, h2⟩ := ew_first3_inv hz0 hz1 hz1lt hz2
    let x : Fin 3 → ℝ := ![Real.sqrt (z 0 / z 1), Real.sqrt (z 0 / (1 - z 1)),
      Real.sqrt (4 * z 2 * z 1 * (1 - z 1) / z 0)]
    refine ⟨ewObsMap x, ⟨x, ⟨hg, hgp, hv⟩, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · simpa [π, ewObsMap, x] using h0
    · simpa [π, ewObsMap, x] using h1
    · simpa [π, ewObsMap, x] using h2
  have hnhds : π '' (ewObsMap '' D_EW) ∈ 𝓝 (![95 / 1000, 223 / 1000, 8315] : Obs 3) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) hsub
  have ⟨hPar, hPred⟩ := exact_params_of_diff_and_proj_nhds hDiff (differentiable_coordProj _) hnhds
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega), ⟨ewWitness, ewWitness_in_domain_and_pdg⟩⟩

/-- Physical domain `g > 0, g' > 0, v > 0, v_T > 0` with a custodial-breaking `Y = 0` triplet VEV. -/
def D_EWTriplet : Set (Fin 4 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}

/-- Electroweak observables `(e², sin²θ_W, M_Z², M_W²)` with a real `Y = 0` triplet VEV (`ρ > 1`). -/
def ewTripletObsMap (x : Fin 4 → ℝ) : Obs 4 :=
  ![x 0 ^ 2 * x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2), x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2),
    (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 / 4, x 0 ^ 2 * (x 2 ^ 2 + 4 * x 3 ^ 2) / 4]

/-- **Custodial-Breaking Triplet Contrast:** adding a free triplet VEV `v_T` fills an open set in
`Obs 4`, giving `paramsOn = 4`, `predictionsOn = 0`, and nonzero Lebesgue volume. -/
theorem ew_triplet_custodial_breaking_contrast :
    paramsOn ewTripletObsMap D_EWTriplet = 4 ∧ predictionsOn ewTripletObsMap D_EWTriplet = 0 ∧
    volume (ewTripletObsMap '' D_EWTriplet) ≠ 0 := by
  let U : Set (Obs 4) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 1 < 1 ∧ 0 < y 2 ∧ y 2 * (1 - y 1) < y 3}
  have hOpenU : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) <|
    isOpen_and (isOpen_lt (continuous_apply 1) continuous_const) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 2))
      (isOpen_lt ((continuous_apply 2).mul (continuous_const.sub (continuous_apply 1))) (continuous_apply 3))
  have hsub : U ⊆ ewTripletObsMap '' D_EWTriplet := fun y ⟨hy0, hy1, hy1lt, hy2, hy3⟩ => by
    have ⟨hg, hgp, hv, h0, h1, h2⟩ := ew_first3_inv hy0 hy1 hy1lt hy2
    have h1s : 0 < 1 - y 1 := sub_pos.mpr hy1lt; have hdiff : 0 < y 3 - y 2 * (1 - y 1) := sub_pos.mpr hy3
    let x : Fin 4 → ℝ := ![Real.sqrt (y 0 / y 1), Real.sqrt (y 0 / (1 - y 1)),
      Real.sqrt (4 * y 2 * y 1 * (1 - y 1) / y 0), Real.sqrt ((y 3 - y 2 * (1 - y 1)) * y 1 / y 0)]
    have hx0 : x 0 ^ 2 = y 0 / y 1 := Real.sq_sqrt (by positivity)
    have hx2 : x 2 ^ 2 = 4 * y 2 * y 1 * (1 - y 1) / y 0 := Real.sq_sqrt (by positivity)
    have hx3 : x 3 ^ 2 = (y 3 - y 2 * (1 - y 1)) * y 1 / y 0 := Real.sq_sqrt (by positivity)
    refine ⟨x, ⟨hg, hgp, hv, Real.sqrt_pos.mpr (by positivity)⟩, funext fun i => ?_⟩
    fin_cases i
    · simpa [ewTripletObsMap, x] using h0
    · simpa [ewTripletObsMap, x] using h1
    · simpa [ewTripletObsMap, x] using h2
    · change x 0 ^ 2 * (x 2 ^ 2 + 4 * x 3 ^ 2) / 4 = y 3; rw [hx0, hx2, hx3]; field_simp [hy0.ne', hy1.ne']; ring
  have hmem : ewTripletObsMap '' D_EWTriplet ∈ 𝓝 (![95 / 1000, 223 / 1000, 8315, 6500] : Obs 4) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) hsub
  have hPar : paramsOn ewTripletObsMap D_EWTriplet = 4 := paramDim_eq_of_mem_nhds hmem
  exact ⟨hPar, by unfold predictionsOn; omega, (Measure.measure_pos_of_mem_nhds volume hmem).ne'⟩

/-! ## 2. Minimal 1-Higgs-Doublet Sector — Split of Tested vs. Future Predictions -/

def D_Yukawa : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
def higgsYukawaObsMap (x : Fin 2 → ℝ) : Obs 3 := ![x 0 ^ 2, x 1 ^ 2 * x 0 ^ 2 / 2, x 1 ^ 2]
/-- Exact Yukawa proportionality `m_f² = y_f² v² / 2` (tested at LHC for `t, b, τ, μ`). -/
theorem higgsYukawaObsMap_relation (x : Fin 2 → ℝ) :
    higgsYukawaObsMap x 1 = higgsYukawaObsMap x 2 * higgsYukawaObsMap x 0 / 2 := by simp [higgsYukawaObsMap]

/-- **Higgs–Fermion Yukawa Proportionality (Tested):** `paramsOn = 2`, `predictionsOn = 1`,
`volume = 0`, with an explicit SM top-quark witness `(v = 246.2 GeV, y_t = 0.99)`. -/
theorem higgs_yukawa_tested_prediction :
    paramsOn higgsYukawaObsMap D_Yukawa = 2 ∧ predictionsOn higgsYukawaObsMap D_Yukawa = 1 ∧
    volume (higgsYukawaObsMap '' D_Yukawa) = 0 ∧
    (∃ x ∈ D_Yukawa, (29500 : ℝ) < higgsYukawaObsMap x 1 ∧ higgsYukawaObsMap x 1 < 30000) := by
  have hDiff : Differentiable ℝ higgsYukawaObsMap := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [higgsYukawaObsMap]
    · exact (differentiable_coord (0 : Fin 2)).pow 2
    · exact differentiable_div_const_real
        (((differentiable_coord (1 : Fin 2)).pow 2).mul ((differentiable_coord (0 : Fin 2)).pow 2)) 2
    · exact (differentiable_coord (1 : Fin 2)).pow 2
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 2] i)
  have hsub : {z : Obs 2 | 0 < z 0 ∧ 0 < z 1} ⊆ π '' (higgsYukawaObsMap '' D_Yukawa) := fun z ⟨hz0, hz1⟩ =>
    ⟨higgsYukawaObsMap ![Real.sqrt (z 0), Real.sqrt (z 1)],
      ⟨![Real.sqrt (z 0), Real.sqrt (z 1)], ⟨Real.sqrt_pos.mpr hz0, Real.sqrt_pos.mpr hz1⟩, rfl⟩,
      funext fun i => by fin_cases i <;> simp [π, higgsYukawaObsMap, Real.sq_sqrt hz0.le, Real.sq_sqrt hz1.le]⟩
  have ⟨hPar, hPred⟩ := exact_params_of_diff_and_proj_nhds hDiff.differentiableOn (differentiable_coordProj _)
    (Filter.mem_of_superset (isOpen_pos2.mem_nhds (by simp : (![60600, 1] : Obs 2) ∈ _)) hsub)
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    ⟨![2462 / 10, 99 / 100], by simp [D_Yukawa], by simp [higgsYukawaObsMap]; norm_num⟩⟩

def D_HiggsSelf : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
def higgsSelfObsMap (x : Fin 2 → ℝ) : Obs 3 := ![x 0 ^ 2, 2 * x 1 * x 0 ^ 2, x 1]
/-- Exact trilinear self-coupling relation `λ_hhh = m_H² / (2 v²)` (future test at HL-LHC / FCC-hh). -/
theorem higgsSelfObsMap_relation {x : Fin 2 → ℝ} (hx : x ∈ D_HiggsSelf) :
    higgsSelfObsMap x 2 = higgsSelfObsMap x 1 / (2 * higgsSelfObsMap x 0) := by
  have hv : x 0 ≠ 0 := hx.1.ne'
  simp only [higgsSelfObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hv]

/-- **Higgs Trilinear Self-Coupling (Future Prediction):** `paramsOn = 2`, `predictionsOn = 1`,
`volume = 0`, with explicit SM witness `(v = 246 GeV, m_H = 125 GeV)`. -/
theorem higgs_trilinear_future_prediction :
    paramsOn higgsSelfObsMap D_HiggsSelf = 2 ∧ predictionsOn higgsSelfObsMap D_HiggsSelf = 1 ∧
    volume (higgsSelfObsMap '' D_HiggsSelf) = 0 ∧
    (∃ x ∈ D_HiggsSelf, higgsSelfObsMap x 0 = 246 ^ 2 ∧ higgsSelfObsMap x 1 = 125 ^ 2) := by
  have hDiff : Differentiable ℝ higgsSelfObsMap := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [higgsSelfObsMap]
    · exact (differentiable_coord (0 : Fin 2)).pow 2
    · exact ((differentiable_coord (1 : Fin 2)).const_mul (2 : ℝ)).mul ((differentiable_coord (0 : Fin 2)).pow 2)
    · exact differentiable_coord (1 : Fin 2)
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 2] i)
  have hsub : {z : Obs 2 | 0 < z 0 ∧ 0 < z 1} ⊆ π '' (higgsSelfObsMap '' D_HiggsSelf) := fun z ⟨hz0, hz1⟩ =>
    ⟨higgsSelfObsMap ![Real.sqrt (z 0), z 1],
      ⟨![Real.sqrt (z 0), z 1], ⟨Real.sqrt_pos.mpr hz0, hz1⟩, rfl⟩,
      funext fun i => by fin_cases i <;> simp [π, higgsSelfObsMap, Real.sq_sqrt hz0.le]⟩
  have ⟨hPar, hPred⟩ := exact_params_of_diff_and_proj_nhds hDiff.differentiableOn (differentiable_coordProj _)
    (Filter.mem_of_superset (isOpen_pos2.mem_nhds (by simp : (![60516, 13 / 100] : Obs 2) ∈ _)) hsub)
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    ⟨![246, 125 ^ 2 / (2 * 246 ^ 2)], by simp [D_HiggsSelf],
      by simp [higgsSelfObsMap], by simp [higgsSelfObsMap]; ring⟩⟩

def D_HiggsCombined : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}
def higgsCombinedObsMap (x : Fin 3 → ℝ) : Obs 5 :=
  ![x 0 ^ 2, 2 * x 1 * x 0 ^ 2, x 2 ^ 2, x 2 ^ 2 * x 0 ^ 2 / 2, x 1]
def higgsMeasuredProj (y : Obs 5) : Obs 4 := fun i => y (![(0 : Fin 5), 1, 2, 3] i)

/-- **Tested-vs.-Future Split for the 1-Higgs-Doublet Sector:**
On measured `(v², m_H², y_f², m_f²)`, `paramsOn = 3` and `predictionsOn = 1` (tested). Adjoining
unmeasured `λ_hhh` adds `0` parameters and `1` future prediction (`2 = 1 + 1`), with `volume = 0`. -/
theorem higgs_combined_tested_vs_future_split :
    (paramsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined = 3 ∧
     predictionsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined = 1) ∧
    (paramsOn higgsCombinedObsMap D_HiggsCombined = 3 ∧
     predictionsOn higgsCombinedObsMap D_HiggsCombined = 2 ∧
     volume (higgsCombinedObsMap '' D_HiggsCombined) = 0) ∧
    predictionsOn higgsCombinedObsMap D_HiggsCombined =
      predictionsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined +
      predictionsOn higgsSelfObsMap D_HiggsSelf := by
  have hDiff5 : Differentiable ℝ higgsCombinedObsMap := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [higgsCombinedObsMap]
    · exact (differentiable_coord (0 : Fin 3)).pow 2
    · exact ((differentiable_coord (1 : Fin 3)).const_mul (2 : ℝ)).mul ((differentiable_coord (0 : Fin 3)).pow 2)
    · exact (differentiable_coord (2 : Fin 3)).pow 2
    · exact differentiable_div_const_real
        (((differentiable_coord (2 : Fin 3)).pow 2).mul ((differentiable_coord (0 : Fin 3)).pow 2)) 2
    · exact differentiable_coord (1 : Fin 3)
  have hProj : Differentiable ℝ higgsMeasuredProj := differentiable_coordProj _
  let π3 : Obs 4 → Obs 3 := fun y i => y (![(0 : Fin 4), 1, 2] i)
  have hsub : {z : Obs 3 | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2} ⊆
      π3 '' ((higgsMeasuredProj ∘ higgsCombinedObsMap) '' D_HiggsCombined) := fun z ⟨hz0, hz1, hz2⟩ => by
    let x : Fin 3 → ℝ := ![Real.sqrt (z 0), z 1 / (2 * z 0), Real.sqrt (z 2)]
    refine ⟨higgsMeasuredProj (higgsCombinedObsMap x),
      ⟨x, ⟨Real.sqrt_pos.mpr hz0, div_pos hz1 (by positivity), Real.sqrt_pos.mpr hz2⟩, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · change x 0 ^ 2 = z 0; simp [x, Real.sq_sqrt hz0.le]
    · change 2 * x 1 * x 0 ^ 2 = z 1
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hz0.le]; field_simp [hz0.ne']
    · change x 2 ^ 2 = z 2; simp [x, Real.sq_sqrt hz2.le]
  have ⟨hPar4, hPred4⟩ := exact_params_of_diff_and_proj_nhds (hProj.comp hDiff5).differentiableOn
    (differentiable_coordProj _) (Filter.mem_of_superset (isOpen_pos3.mem_nhds (by simp : (![60516, 15625, 1] : Obs 3) ∈ _)) hsub)
  have hPar5 : paramsOn higgsCombinedObsMap D_HiggsCombined = 3 :=
    le_antisymm (paramsOn_le_of_factorOn higgsCombinedObsMap hDiff5.differentiableOn id fun _ hx => hx)
      (calc 3 = paramsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined := hPar4.symm
        _ = paramDim (higgsMeasuredProj '' (higgsCombinedObsMap '' D_HiggsCombined)) := by rw [paramsOn, image_comp]
        _ ≤ paramsOn higgsCombinedObsMap D_HiggsCombined := paramDim_image_le _ hProj)
  have hPred5 : predictionsOn higgsCombinedObsMap D_HiggsCombined = 2 := by unfold predictionsOn; omega
  exact ⟨⟨hPar4, hPred4⟩, ⟨hPar5, hPred5, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩,
    by rw [hPred5, hPred4, higgs_trilinear_future_prediction.2.1]⟩

/-! ## 3. Minimal `SU(5)` vs. Georgi–Jarlskog `45_H` Down/Lepton Mass Unification (`Obs 6`) -/

def D_Yuk3 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}
def su5MinimalMassMap (x : Fin 3 → ℝ) : Obs 6 := ![x 0, x 1, x 2, x 0, x 1, x 2]
def su5GeorgiJarlskogMassMap (x : Fin 3 → ℝ) : Obs 6 := ![x 0, x 1, x 2, x 0 / 3, 3 * x 1, x 2]
/-- Observed RG-invariant light-generation mass-ratio window (FLAG 2024 / PDG 2024:
`m_s / m_d ≈ 20.0`, conservative PDG range `[17, 22]`; PDG 2024 `m_μ / m_e ≈ 206.768` in `[206, 207]`). -/
def InObservedLightMassRatioWindow (y : Obs 6) : Prop :=
  (∀ i : Fin 6, 0 < y i) ∧ ((17 : ℝ) ≤ y 1 / y 0 ∧ y 1 / y 0 ≤ 22) ∧ ((206 : ℝ) ≤ y 4 / y 3 ∧ y 4 / y 3 ≤ 207)

private theorem paramDim_eq_three_of_first3 {f : (Fin 3 → ℝ) → Obs 6} (hf : Differentiable ℝ f)
    (hfirst : ∀ x : Fin 3 → ℝ, (fun i : Fin 3 => f x (![(0 : Fin 6), 1, 2] i)) = x) :
    paramsOn f D_Yuk3 = 3 ∧ predictionsOn f D_Yuk3 = 3 ∧ volume (f '' D_Yuk3) = 0 := by
  let π : Obs 6 → Obs 3 := fun y i => y (![(0 : Fin 6), 1, 2] i)
  have himg : π '' (f '' D_Yuk3) = D_Yuk3 := by
    ext z; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [show π (f x) = x from hfirst x],
      fun hz => ⟨f z, ⟨z, hz, rfl⟩, hfirst z⟩⟩
  have hnhds : π '' (f '' D_Yuk3) ∈ 𝓝 (![1, 20, 1000] : Obs 3) := by
    rw [himg]; exact isOpen_pos3.mem_nhds (by simp)
  have ⟨hPar, hPred⟩ := exact_params_of_diff_and_proj_nhds hf.differentiableOn (differentiable_coordProj _) hnhds
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- **Minimal `SU(5)` Mass Unification (Tested & Falsified):** `paramsOn = 3`, `predictionsOn = 3`,
`volume = 0`, ruled out against FLAG 2024 / PDG 2024 (`m_μ / m_e = m_s / m_d ≤ 22 < 206`). -/
theorem su5_minimal_mass_unification_falsified :
    paramsOn su5MinimalMassMap D_Yuk3 = 3 ∧ predictionsOn su5MinimalMassMap D_Yuk3 = 3 ∧
    volume (su5MinimalMassMap '' D_Yuk3) = 0 ∧
    (∀ x ∈ D_Yuk3, ¬ InObservedLightMassRatioWindow (su5MinimalMassMap x)) := by
  have hDiff : Differentiable ℝ su5MinimalMassMap := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [su5MinimalMassMap] <;> first
      | exact differentiable_coord (0 : Fin 3) | exact differentiable_coord (1 : Fin 3)
      | exact differentiable_coord (2 : Fin 3)
  have hCore := paramDim_eq_three_of_first3 hDiff fun x => funext fun i => by fin_cases i <;> rfl
  refine ⟨hCore.1, hCore.2.1, hCore.2.2, fun x _ ⟨_, ⟨_, hqhi⟩, ⟨hlolo, _⟩⟩ => ?_⟩
  simp only [su5MinimalMassMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hqhi hlolo; linarith

/-- **Tree-Level Georgi–Jarlskog `45_H` Mass Texture (Tested & In Tension at Tree Level):**
`paramsOn = 3`, `predictionsOn = 3`, `volume = 0`, `m_μ / m_e = 9 (m_s / m_d)`. Against FLAG 2024 /
PDG 2024 (`m_s / m_d ∈ [17, 22]`, `m_μ / m_e ∈ [206, 207]`), tree level forces `m_μ / m_e ≤ 198 < 206`
(matching `206.77` needs `m_s / m_d ≈ 22.97 > 22`, hence threshold corrections). Non-vacuous at `![1, 20, 1000]`. -/
theorem su5_georgi_jarlskog_tree_level_tension :
    paramsOn su5GeorgiJarlskogMassMap D_Yuk3 = 3 ∧ predictionsOn su5GeorgiJarlskogMassMap D_Yuk3 = 3 ∧
    volume (su5GeorgiJarlskogMassMap '' D_Yuk3) = 0 ∧
    (∀ x ∈ D_Yuk3, su5GeorgiJarlskogMassMap x 4 / su5GeorgiJarlskogMassMap x 3 =
        9 * (su5GeorgiJarlskogMassMap x 1 / su5GeorgiJarlskogMassMap x 0)) ∧
    (∀ x ∈ D_Yuk3, ¬ InObservedLightMassRatioWindow (su5GeorgiJarlskogMassMap x)) ∧
    (∃ x ∈ D_Yuk3, (∀ i : Fin 6, 0 < su5GeorgiJarlskogMassMap x i) ∧
        su5GeorgiJarlskogMassMap x 1 / su5GeorgiJarlskogMassMap x 0 = 20 ∧
        su5GeorgiJarlskogMassMap x 4 / su5GeorgiJarlskogMassMap x 3 = 180) := by
  have hDiff : Differentiable ℝ su5GeorgiJarlskogMassMap := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [su5GeorgiJarlskogMassMap] <;> first
      | exact differentiable_coord (0 : Fin 3) | exact differentiable_coord (1 : Fin 3)
      | exact differentiable_coord (2 : Fin 3)
      | exact differentiable_div_const_real (differentiable_coord (0 : Fin 3)) 3
      | exact (differentiable_coord (1 : Fin 3)).const_mul (3 : ℝ)
  have hCore := paramDim_eq_three_of_first3 hDiff fun x => funext fun i => by fin_cases i <;> rfl
  have hRatio : ∀ x ∈ D_Yuk3, su5GeorgiJarlskogMassMap x 4 / su5GeorgiJarlskogMassMap x 3 =
      9 * (su5GeorgiJarlskogMassMap x 1 / su5GeorgiJarlskogMassMap x 0) := fun x ⟨hx0, _, _⟩ => by
    simp only [su5GeorgiJarlskogMassMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hx0.ne']; ring
  refine ⟨hCore.1, hCore.2.1, hCore.2.2, hRatio,
    fun x hx ⟨_, ⟨_, hqhi⟩, ⟨hlolo, _⟩⟩ => by have := hRatio x hx; linarith,
    ⟨![1, 20, 1000], by simp [D_Yuk3], fun i => by fin_cases i <;> simp [su5GeorgiJarlskogMassMap], ?_⟩⟩
  simp only [su5GeorgiJarlskogMassMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by norm_num, by norm_num⟩

/-! ## 4. Koide Charged-Lepton Relation (`Obs 3` = `(√m_e, √m_μ, √m_τ)`) -/

/-- Trigonometric parametrization `(r, θ) ↦ r (1 + √2 cos(θ + 2πk/3))` of the Koide cone. -/
def koideMap (x : Fin 2 → ℝ) : Obs 3 :=
  ![x 0 * (1 + Real.sqrt 2 * Real.cos (x 1)),
    x 0 * (1 + Real.sqrt 2 * Real.cos (x 1 + 2 * Real.pi / 3)),
    x 0 * (1 + Real.sqrt 2 * Real.cos (x 1 + 4 * Real.pi / 3))]

/-- Open positive Koide domain where `r > 0` and all three square-root masses are positive. -/
def D_Koide : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < koideMap x 0 ∧ 0 < koideMap x 1 ∧ 0 < koideMap x 2}

private lemma trig_two_four_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 ∧
    Real.cos (4 * Real.pi / 3) = -1 / 2 ∧ Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) :=
  ⟨by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring,
   by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three],
   by rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring,
   by rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]⟩

/-- Exact Koide relation `3 (x² + y² + z²) = 2 (x + y + z)²` and quotient `= 2/3` on `D_Koide`. -/
theorem koideMap_relation (x : Fin 2 → ℝ) :
    3 * (koideMap x 0 ^ 2 + koideMap x 1 ^ 2 + koideMap x 2 ^ 2) =
      2 * (koideMap x 0 + koideMap x 1 + koideMap x 2) ^ 2 ∧
    (x ∈ D_Koide → (koideMap x 0 ^ 2 + koideMap x 1 ^ 2 + koideMap x 2 ^ 2) /
        (koideMap x 0 + koideMap x 1 + koideMap x 2) ^ 2 = 2 / 3) := by
  have ⟨hc23, hs23, hc43, hs43⟩ := trig_two_four_pi_div_three
  have hc1 : Real.cos (x 1 + 2 * Real.pi / 3) = -(Real.cos (x 1) / 2) - Real.sin (x 1) * (Real.sqrt 3 / 2) := by
    rw [Real.cos_add, hc23, hs23]; ring
  have hc2 : Real.cos (x 1 + 4 * Real.pi / 3) = -(Real.cos (x 1) / 2) + Real.sin (x 1) * (Real.sqrt 3 / 2) := by
    rw [Real.cos_add, hc43, hs43]; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  have hcsum : Real.cos (x 1) + Real.cos (x 1 + 2 * Real.pi / 3) + Real.cos (x 1 + 4 * Real.pi / 3) = 0 := by
    rw [hc1, hc2]; ring
  have hcsq : Real.cos (x 1) ^ 2 + Real.cos (x 1 + 2 * Real.pi / 3) ^ 2 +
      Real.cos (x 1 + 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
    rw [hc1, hc2]; linear_combination (3 / 2 : ℝ) * hsc + (1 / 2 : ℝ) * Real.sin (x 1) ^ 2 * h3
  have hsum : koideMap x 0 + koideMap x 1 + koideMap x 2 = 3 * x 0 := by
    simp only [koideMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination x 0 * Real.sqrt 2 * hcsum
  have hsq : koideMap x 0 ^ 2 + koideMap x 1 ^ 2 + koideMap x 2 ^ 2 = 6 * x 0 ^ 2 := by
    simp only [koideMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * x 0 ^ 2 * Real.sqrt 2 * hcsum + x 0 ^ 2 * Real.sqrt 2 ^ 2 * hcsq + (3 / 2 : ℝ) * x 0 ^ 2 * h2
  refine ⟨by rw [hsum, hsq]; ring, fun hx => ?_⟩
  rw [hsum, hsq]; have hr : x 0 ≠ 0 := hx.1.ne'; field_simp [hr]; ring

/-- Explicit positive Koide witness matching PDG `(m_e, m_μ, m_τ)` via `(45649, 10320, 46801)`. -/
def koideWitness : Fin 2 → ℝ := ![17715 / 1000, 2 * Real.pi / 3 + Real.arcsin (10320 / 46801)]

theorem koideWitness_in_domain_and_pdg :
    koideWitness ∈ D_Koide ∧ InPDGLeptonMassBox (koideMap koideWitness) := by
  have ⟨hc23, hs23, hc43, hs43⟩ := trig_two_four_pi_div_three
  have hs0 : Real.sin (Real.arcsin (10320 / 46801)) = 10320 / 46801 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hc0 : Real.cos (Real.arcsin (10320 / 46801)) = 45649 / 46801 := by
    rw [Real.cos_arcsin, show (1 : ℝ) - (10320 / 46801) ^ 2 = (45649 / 46801) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy0 : koideMap koideWitness 0 =
      (17715 / 1000 : ℝ) * (1 + Real.sqrt 2 * (-(45649 / 93602) - 5160 / 46801 * Real.sqrt 3)) := by
    simp only [koideMap, koideWitness, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, hc23, hs23, hs0, hc0]; ring
  have hy1 : koideMap koideWitness 1 =
      (17715 / 1000 : ℝ) * (1 + Real.sqrt 2 * (-(45649 / 93602) + 5160 / 46801 * Real.sqrt 3)) := by
    simp only [koideMap, koideWitness, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * Real.pi / 3 + Real.arcsin (10320 / 46801) + 2 * Real.pi / 3 =
        4 * Real.pi / 3 + Real.arcsin (10320 / 46801) by ring, Real.cos_add, hc43, hs43, hs0, hc0]; ring
  have hy2 : koideMap koideWitness 2 = (17715 / 1000 : ℝ) * (1 + Real.sqrt 2 * (45649 / 46801)) := by
    simp only [koideMap, koideWitness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show 2 * Real.pi / 3 + Real.arcsin (10320 / 46801) + 4 * Real.pi / 3 =
        Real.arcsin (10320 / 46801) + 2 * Real.pi by ring, Real.cos_add_two_pi, hc0]
  have hs2lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2hi : Real.sqrt 2 < 14143 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3hi : Real.sqrt 3 < 17321 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h0lo : (708 / 1000 : ℝ) < koideMap koideWitness 0 := by rw [hy0]; nlinarith
  have h0hi : koideMap koideWitness 0 < 720 / 1000 := by rw [hy0]; nlinarith
  have h1lo : (1025 / 100 : ℝ) < koideMap koideWitness 1 := by rw [hy1]; nlinarith
  have h1hi : koideMap koideWitness 1 < 1029 / 100 := by rw [hy1]; nlinarith
  have h2lo : (42145 / 1000 : ℝ) < koideMap koideWitness 2 := by rw [hy2]; nlinarith
  have h2hi : koideMap koideWitness 2 < 42165 / 1000 := by rw [hy2]; nlinarith
  refine ⟨⟨by simp [koideWitness], by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **Koide Charged-Lepton Theorem:** on `D_Koide`, `paramsOn = 2`, `predictionsOn = 1`
(tested at `10⁻⁵` precision on PDG lepton masses), `volume = 0`, with positive PDG witness. -/
theorem koide_exact_params_and_volume :
    paramsOn koideMap D_Koide = 2 ∧ predictionsOn koideMap D_Koide = 1 ∧
    volume (koideMap '' D_Koide) = 0 ∧ (∃ x ∈ D_Koide, InPDGLeptonMassBox (koideMap x)) := by
  have ⟨hc23, hs23, hc43, hs43⟩ := trig_two_four_pi_div_three
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff (n := 1)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff (n := 1)
  have hCD : ContDiff ℝ 1 koideMap := by
    rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [koideMap]
    · exact hp0.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hp1)))
    · exact hp0.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (hp1.add contDiff_const))))
    · exact hp0.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (hp1.add contDiff_const))))
  have hOpen : IsOpen D_Koide := isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const ((continuous_apply 0).comp hCD.continuous)) <|
    isOpen_and (isOpen_lt continuous_const ((continuous_apply 1).comp hCD.continuous))
      (isOpen_lt continuous_const ((continuous_apply 2).comp hCD.continuous))
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hs2lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx₀D : x₀ ∈ D_Koide := by
    change 0 < x₀ 0 ∧ 0 < koideMap x₀ 0 ∧ 0 < koideMap x₀ 1 ∧ 0 < koideMap x₀ 2
    simp only [koideMap, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_zero, zero_add, hc23, hc43]
    exact ⟨by norm_num, by linarith, by linarith, by linarith⟩
  let J : Matrix (Fin 3) (Fin 2) ℝ :=
    !![1 + Real.sqrt 2, 0; 1 - Real.sqrt 2 / 2, -(Real.sqrt 2 * Real.sqrt 3 / 2);
       1 - Real.sqrt 2 / 2, Real.sqrt 2 * Real.sqrt 3 / 2]
  have hFDeriv : HasFDerivAt koideMap (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x₀ := by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hcomp : ∀ (c : ℝ),
        HasFDerivAt (fun x : Fin 2 → ℝ => x 0 * (1 + Real.sqrt 2 * Real.cos (x 1 + c)))
          ((1 + Real.sqrt 2 * Real.cos (x₀ 1 + c)) • p0 + (-(x₀ 0 * Real.sqrt 2 * Real.sin (x₀ 1 + c))) • p1) x₀ :=
      fun c => by
        have hmul := (p0.hasFDerivAt (x := x₀)).mul
          (((Real.hasDerivAt_cos (x₀ 1 + c)).comp_hasFDerivAt x₀ ((p1.hasFDerivAt (x := x₀)).add_const c)).const_mul
            (Real.sqrt 2) |>.const_add 1)
        refine Eq.mp (congrArg (fun L => HasFDerivAt
          (fun x : Fin 2 → ℝ => x 0 * (1 + Real.sqrt 2 * Real.cos (x 1 + c))) L x₀) ?_) hmul
        ext v; simp [p0, p1]; ring
    have hLeq : ContinuousLinearMap.pi (fun i : Fin 3 =>
        (1 + Real.sqrt 2 * Real.cos (x₀ 1 + ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] i)) • p0 +
        (-(x₀ 0 * Real.sqrt 2 * Real.sin (x₀ 1 + ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] i))) • p1) =
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) := by
      ext v i; fin_cases i
      · simp [p0, p1, J, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_zero, Real.sin_zero]
      · simp [p0, p1, J, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc23, hs23]; ring
      · simp [p0, p1, J, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc43, hs43]; ring
    rw [← hLeq]; refine hasFDerivAt_pi.mpr fun i : Fin 3 => ?_; fin_cases i
    · simpa [koideMap] using hcomp 0
    · simpa [koideMap] using hcomp (2 * Real.pi / 3)
    · simpa [koideMap] using hcomp (4 * Real.pi / 3)
  have hStrict : HasStrictFDerivAt koideMap (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x₀ := by
    have hs := hCD.contDiffAt.hasStrictFDerivAt (x := x₀) one_ne_zero; rwa [hFDeriv.fderiv] at hs
  have hinj : Function.Injective (Matrix.mulVecLin J) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hv0 : v 0 = 0 := by nlinarith
    have hv1 : v 1 = 0 := by
      rw [hv0] at h1
      exact (mul_eq_zero.mp (by linarith : (Real.sqrt 2 * Real.sqrt 3 / 2) * v 1 = 0)).resolve_left (by positivity)
    funext i; fin_cases i <;> assumption
  have hRank : Matrix.rank J = 2 := by
    rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hPar : paramsOn koideMap D_Koide = 2 := le_antisymm
    (paramsOn_le_of_factorOn koideMap (hCD.differentiable one_ne_zero).differentiableOn id fun _ hx => hx)
    (by have h := matrix_rank_le_paramsOn hStrict (hOpen.mem_nhds hx₀D); omega)
  have hPred : predictionsOn koideMap D_Koide = 1 := by unfold predictionsOn; omega
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega), ⟨koideWitness, koideWitness_in_domain_and_pdg⟩⟩

/-! ## 5. Master Summary Theorem -/

/-- **Master Electroweak, Higgs, `SU(5)` Yukawa, and Koide Output-Side Summary:**
Bundles the exact `paramsOn`, `predictionsOn`, and Lebesgue-null outcome-set theorems across all
four sectors, keeping tested and future predictions separate alongside the positive-volume contrast. -/
theorem electroweak_and_flavor_predictions_master :
    (paramsOn ewObsMap D_EW = 3 ∧ predictionsOn ewObsMap D_EW = 1 ∧ volume (ewObsMap '' D_EW) = 0) ∧
    (paramsOn ewTripletObsMap D_EWTriplet = 4 ∧ predictionsOn ewTripletObsMap D_EWTriplet = 0 ∧
      volume (ewTripletObsMap '' D_EWTriplet) ≠ 0) ∧
    (paramsOn higgsYukawaObsMap D_Yukawa = 2 ∧ predictionsOn higgsYukawaObsMap D_Yukawa = 1 ∧
      volume (higgsYukawaObsMap '' D_Yukawa) = 0) ∧
    (paramsOn higgsSelfObsMap D_HiggsSelf = 2 ∧ predictionsOn higgsSelfObsMap D_HiggsSelf = 1 ∧
      volume (higgsSelfObsMap '' D_HiggsSelf) = 0) ∧
    (paramsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined = 3 ∧
      predictionsOn (higgsMeasuredProj ∘ higgsCombinedObsMap) D_HiggsCombined = 1 ∧
      paramsOn higgsCombinedObsMap D_HiggsCombined = 3 ∧
      predictionsOn higgsCombinedObsMap D_HiggsCombined = 2 ∧
      volume (higgsCombinedObsMap '' D_HiggsCombined) = 0) ∧
    (paramsOn su5MinimalMassMap D_Yuk3 = 3 ∧ predictionsOn su5MinimalMassMap D_Yuk3 = 3 ∧
      volume (su5MinimalMassMap '' D_Yuk3) = 0 ∧
      (∀ x ∈ D_Yuk3, ¬ InObservedLightMassRatioWindow (su5MinimalMassMap x))) ∧
    (paramsOn su5GeorgiJarlskogMassMap D_Yuk3 = 3 ∧ predictionsOn su5GeorgiJarlskogMassMap D_Yuk3 = 3 ∧
      volume (su5GeorgiJarlskogMassMap '' D_Yuk3) = 0 ∧
      (∀ x ∈ D_Yuk3, ¬ InObservedLightMassRatioWindow (su5GeorgiJarlskogMassMap x))) ∧
    (paramsOn koideMap D_Koide = 2 ∧ predictionsOn koideMap D_Koide = 1 ∧ volume (koideMap '' D_Koide) = 0) :=
  ⟨⟨ew_custodial_exact_params_and_volume.1, ew_custodial_exact_params_and_volume.2.1, ew_custodial_exact_params_and_volume.2.2.1⟩,
    ew_triplet_custodial_breaking_contrast,
    ⟨higgs_yukawa_tested_prediction.1, higgs_yukawa_tested_prediction.2.1, higgs_yukawa_tested_prediction.2.2.1⟩,
    ⟨higgs_trilinear_future_prediction.1, higgs_trilinear_future_prediction.2.1, higgs_trilinear_future_prediction.2.2.1⟩,
    ⟨higgs_combined_tested_vs_future_split.1.1, higgs_combined_tested_vs_future_split.1.2,
      higgs_combined_tested_vs_future_split.2.1.1, higgs_combined_tested_vs_future_split.2.1.2.1,
      higgs_combined_tested_vs_future_split.2.1.2.2⟩,
    su5_minimal_mass_unification_falsified,
    ⟨su5_georgi_jarlskog_tree_level_tension.1, su5_georgi_jarlskog_tree_level_tension.2.1,
      su5_georgi_jarlskog_tree_level_tension.2.2.1, su5_georgi_jarlskog_tree_level_tension.2.2.2.2.1⟩,
    ⟨koide_exact_params_and_volume.1, koide_exact_params_and_volume.2.1, koide_exact_params_and_volume.2.2.1⟩⟩

end
end EverythingIsALie.Foundations.Parameters