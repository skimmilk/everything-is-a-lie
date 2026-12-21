/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Output-Side Parameter Counts for 2HDM, Minimal Dark Matter, Higgs-Portal DM, and Dark Photons

Applies `paramsOn`, `testedParamsOn`, `testedPredictionsOn`, `futurePredictionsOn`, regular-zero
implicit-function bounds, and Lebesgue-null outcome sets (`Parameter.lean`, `ParameterBridge.lean`)
to four extensions of the Standard Model:

1. **Two-Higgs-Doublet Models (`Obs (3 + 0)` = `(κ_V, κ_u, κ_d)` measured at the LHC):**
   Type I (`κ_u = κ_d`) and Type II (`κ_u κ_d + 1 = κ_V (κ_u + κ_d)`) each have `paramsOn = 2`,
   `testedPredictionsOn = 1`, `volume = 0`, and intersect exclusively on `{![1, 1, 1], ![-1, -1, -1]}`
   (SM alignment `κ_u = κ_d = 1` at `κ_V = 1`), contrasted with unconstrained `(κ_V, κ_u, κ_d)`
   (`paramsOn = 3`, `testedPredictionsOn = 0`, `volume ≠ 0`).
2. **Minimal Electroweak Multiplet Dark Matter (`Obs (1 + 2)` = `(Ω_DM h² | m_χ, Δm_{±0})`):**
   One mass dial `m_χ > 0` gives `paramsOn = 1`, `testedParamsOn = 1`, `testedPredictionsOn = 0`,
   `futurePredictionsOn = 2`, and `volume = 0`.
3. **Minimal Higgs-Portal Singlet Scalar Dark Matter (`Obs (1 + 2)` = `(Ω_DM h² | m_S, σ_SI)`):**
   Two dials `(m_S, λ_HS)` in the heavy scalar regime (`m_S > m_h`) obey `(Ω_DM h²) σ_SI = c_Ω c_SI`,
   giving `paramsOn = 2`, `testedParamsOn = 1`, `testedPredictionsOn = 0`, `futurePredictionsOn = 1`,
   and `volume = 0`.
4. **Minimal Kinetic-Mixing Dark Photon (`Obs (0 + 3)` = `(m_{A'}, Γ_{A' → ee}, σ_prod)`) vs. `Z'`:**
   Two dials `(m_{A'}, ε)` obey `c_σ Γ = c_Γ σ m_{A'}³` (`paramsOn = 2`, `futurePredictionsOn = 1`,
   `volume = 0`), whereas an unconstrained `Z'` with independent `(m_{Z'}, g_e, g_q)` sweeps out an
   open octant (`paramsOn = 3`, `predictionsOn = 0`, `volume ≠ 0`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
namespace EverythingIsALie.Foundations.Parameters
noncomputable section

private abbrev proj3 (i : Fin 3) : Obs 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} := hP.inter hQ
private lemma isOpen_pos1 : IsOpen ({z : Obs 1 | 0 < z 0}) := isOpen_lt continuous_const (continuous_apply 0)
private lemma isOpen_pos2 : IsOpen ({z : Obs 2 | 0 < z 0 ∧ 0 < z 1}) :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) (isOpen_lt continuous_const (continuous_apply 1))
private lemma isOpen_pos3 : IsOpen ({z : Obs 3 | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2}) :=
  isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) (isOpen_lt continuous_const (continuous_apply 2))
private lemma differentiable_coordProj {n r : ℕ} (idx : Fin r → Fin n) :
    Differentiable ℝ (fun y : Obs n => fun i : Fin r => y (idx i)) :=
  differentiable_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (idx i)).differentiable
private lemma fderiv_range_eq_top_single {n : ℕ} {F : Obs n → (Fin 1 → ℝ)}
    {L0 : Obs n →L[ℝ] ℝ} {y : Obs n} (hF0 : HasFDerivAt (fun z => F z 0) L0 y)
    (j : Fin n) (hj : L0 (Pi.single j 1) ≠ 0) : (fderiv ℝ F y).range = ⊤ :=
  fderiv_range_eq_top_of_partial_det_ne_zero (L := ContinuousLinearMap.pi fun _ : Fin 1 => L0)
    (hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hF0) (fun _ => j) (by simpa [Matrix.det_fin_one] using hj)
private lemma testedProj_add_zero (m : ℕ) : testedProj m 0 = id := by funext y i; rfl
private lemma tested_counts_add_zero {α : Type*} {m r : ℕ} {f : α → Obs (m + 0)} {D : Set α}
    (hf : paramsOn f D = r) :
    testedParamsOn m 0 f D = r ∧ testedPredictionsOn m 0 f D = m - r ∧ futurePredictionsOn m 0 f D = 0 := by
  have ht : testedParamsOn m 0 f D = r := by simpa [testedParamsOn, testedProj_add_zero] using hf
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hf ht
  exact ⟨ht, htp, by simpa using hfp⟩
private lemma tested_counts_zero_add {α : Type*} {k r : ℕ} {f : α → Obs (0 + k)} {D : Set α}
    (hf : paramsOn f D = r) :
    testedParamsOn 0 k f D = 0 ∧ testedPredictionsOn 0 k f D = 0 ∧ futurePredictionsOn 0 k f D = k - r := by
  have ht : testedParamsOn 0 k f D = 0 := Nat.eq_zero_of_le_zero (paramDim_le _)
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hf ht
  exact ⟨ht, by simpa using htp, by simpa using hfp⟩

/-! ## 1. Two-Higgs-Doublet Models (`2HDM` Type I vs Type II vs Unconstrained 3-Coupling) -/

/-- Domain `sin β ≠ 0` for Type I 2HDM tree-level Higgs couplings `(α, β)`. -/
def D_2HDM1 : Set (Fin 2 → ℝ) := {x | Real.sin (x 1) ≠ 0}
/-- Domain `sin β ≠ 0 ∧ cos β ≠ 0` for Type II 2HDM tree-level Higgs couplings `(α, β)`. -/
def D_2HDM2 : Set (Fin 2 → ℝ) := {x | Real.sin (x 1) ≠ 0 ∧ Real.cos (x 1) ≠ 0}
/-- Type I 2HDM LHC Higgs coupling modifiers `(κ_V, κ_u, κ_d)` from `(α, β)`. -/
def twoHDMType1Map (x : Fin 2 → ℝ) : Obs (3 + 0) :=
  ![Real.sin (x 1 - x 0), Real.cos (x 0) / Real.sin (x 1), Real.cos (x 0) / Real.sin (x 1)]
/-- Type II 2HDM LHC Higgs coupling modifiers `(κ_V, κ_u, κ_d)` from `(α, β)`. -/
def twoHDMType2Map (x : Fin 2 → ℝ) : Obs (3 + 0) :=
  ![Real.sin (x 1 - x 0), Real.cos (x 0) / Real.sin (x 1), -Real.sin (x 0) / Real.cos (x 1)]
/-- Universal tree-level constraint `κ_u - κ_d = 0` for Type I 2HDM. -/
def twoHDMType1Constraint (y : Obs 3) : Fin 1 → ℝ := ![y 1 - y 2]
/-- Universal tree-level constraint `κ_u κ_d + 1 - κ_V (κ_u + κ_d) = 0` for Type II 2HDM. -/
def twoHDMType2Constraint (y : Obs 3) : Fin 1 → ℝ := ![y 1 * y 2 + 1 - y 0 * (y 1 + y 2)]

/-- Type I 2HDM predicts `κ_u = κ_d` identically on `D_2HDM1`. -/
theorem twoHDMType1_relation (x : Fin 2 → ℝ) :
    twoHDMType1Map x 1 = twoHDMType1Map x 2 ∧ twoHDMType1Constraint (twoHDMType1Map x) = 0 :=
  ⟨rfl, funext fun i => by fin_cases i; simp [twoHDMType1Constraint, twoHDMType1Map]⟩

/-- Type II 2HDM obeys `κ_u κ_d + 1 = κ_V (κ_u + κ_d)` for all `(α, β) ∈ D_2HDM2`. -/
theorem twoHDMType2_universal_relation {x : Fin 2 → ℝ} (hx : x ∈ D_2HDM2) :
    twoHDMType2Map x 1 * twoHDMType2Map x 2 + 1 =
      twoHDMType2Map x 0 * (twoHDMType2Map x 1 + twoHDMType2Map x 2) ∧
    twoHDMType2Constraint (twoHDMType2Map x) = 0 := by
  rcases hx with ⟨hsb, hcb⟩
  have hrel : twoHDMType2Map x 1 * twoHDMType2Map x 2 + 1 =
      twoHDMType2Map x 0 * (twoHDMType2Map x 1 + twoHDMType2Map x 2) := by
    simp only [twoHDMType2Map, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.sin_sub]
    field_simp [hsb, hcb]
    have hα := Real.sin_sq_add_cos_sq (x 0); have hβ := Real.sin_sq_add_cos_sq (x 1)
    linear_combination -Real.sin (x 1) * Real.cos (x 1) * hα + Real.sin (x 0) * Real.cos (x 0) * hβ
  exact ⟨hrel, funext fun i => by fin_cases i; exact sub_eq_zero.mpr hrel⟩

/-- **Type I 2HDM Output-Side Theorem:** `paramsOn = 2`, `testedPredictionsOn = 1`,
`futurePredictionsOn = 0`, and `volume = 0`. -/
theorem twoHDMType1_exact_params_and_volume :
    paramsOn twoHDMType1Map D_2HDM1 = 2 ∧ testedPredictionsOn 3 0 twoHDMType1Map D_2HDM1 = 1 ∧
    futurePredictionsOn 3 0 twoHDMType1Map D_2HDM1 = 0 ∧ volume (twoHDMType1Map '' D_2HDM1) = 0 := by
  have hCD : ContDiff ℝ 1 twoHDMType1Constraint :=
    contDiff_pi.mpr fun i => by fin_cases i; exact (proj3 1).contDiff.sub (proj3 2).contDiff
  have hreg : ∀ y ∈ twoHDMType1Map '' D_2HDM1, (fderiv ℝ twoHDMType1Constraint y).range = ⊤ :=
    fun y _ => fderiv_range_eq_top_single
      (((proj3 1).hasFDerivAt (x := y)).sub ((proj3 2).hasFDerivAt (x := y))) 1 (by simp [proj3])
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 1] i)
  let U : Set (Obs 2) := {z | 0 < z 0 ∧ z 0 < 1 ∧ z 0 < z 1}
  have hOpenU : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt (continuous_apply 0) continuous_const)
      (isOpen_lt (continuous_apply 0) (continuous_apply 1))
  have hsub : U ⊆ π '' (twoHDMType1Map '' D_2HDM1) := fun z ⟨hv0, hv1, hvu⟩ => by
    set c := Real.sqrt (1 - z 0 ^ 2); have hcpos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    set w := (z 1 - z 0) / c; have hwpos : 0 < w := div_pos (sub_pos.mpr hvu) hcpos
    set r := Real.sqrt (1 + w ^ 2); have hr1 : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    have hrpos : 0 < r := by linarith
    have hrsq : r ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
    set s := 1 / r; have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := (div_lt_one hrpos).mpr hr1
    set β := Real.arcsin s; set t := Real.arcsin (z 0)
    have hsb : Real.sin β = s := Real.sin_arcsin (by linarith) (by linarith)
    have hcb : Real.cos β = w / r := by
      rw [Real.cos_arcsin, show 1 - s ^ 2 = (w / r) ^ 2 by
        simp only [s]; field_simp [hrpos.ne']; linarith [hrsq], Real.sqrt_sq (by positivity)]
    have hst : Real.sin t = z 0 := Real.sin_arcsin (by linarith) (by linarith)
    refine ⟨twoHDMType1Map ![β - t, β],
      ⟨![β - t, β], by change Real.sin β ≠ 0; rw [hsb]; exact hs0.ne', rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · change Real.sin (β - (β - t)) = z 0; rw [show β - (β - t) = t by ring, hst]
    · change Real.cos (β - t) / Real.sin β = z 1
      rw [Real.cos_sub, hsb, hcb, hst, Real.cos_arcsin (z 0)]
      have hw : w * c = z 1 - z 0 := div_mul_cancel₀ _ hcpos.ne'
      simp only [s]; field_simp [hrpos.ne']; linarith [hw]
  have ⟨hPar, _, hVol⟩ := paramDim_and_volume_of_regular_zeros_and_proj_nhds
    (twoHDMType1Map '' D_2HDM1) (k := 1) (by decide) (by decide) hCD
    (by rintro _ ⟨x, _, rfl⟩; exact (twoHDMType1_relation x).2) hreg π (differentiable_coordProj _)
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num : (![1 / 2, 1] : Obs 2) ∈ U)) hsub)
  have ⟨_, htp, hfp⟩ := tested_counts_add_zero hPar
  exact ⟨hPar, htp, hfp, hVol⟩

/-- Every zero of `twoHDMType2Constraint` is regular: `∇F = 0` forces `y = 0`, contradicting
`F(0) = 1 ≠ 0`. -/
theorem twoHDMType2Constraint_regular_on_zeros {y : Obs 3} (hy : twoHDMType2Constraint y = 0) :
    (fderiv ℝ twoHDMType2Constraint y).range = ⊤ := by
  let L0 : Obs 3 →L[ℝ] ℝ := (-(y 1 + y 2)) • proj3 0 + (y 2 - y 0) • proj3 1 + (y 1 - y 0) • proj3 2
  have hF0 : HasFDerivAt (fun z : Obs 3 => twoHDMType2Constraint z 0) L0 y := by
    have h := (((proj3 1).hasFDerivAt (x := y)).mul ((proj3 2).hasFDerivAt (x := y)) |>.add_const 1).sub
      (((proj3 0).hasFDerivAt (x := y)).mul (((proj3 1).hasFDerivAt (x := y)).add ((proj3 2).hasFDerivAt (x := y))))
    refine Eq.mp (congrArg (fun M => HasFDerivAt (fun z : Obs 3 => twoHDMType2Constraint z 0) M y) ?_) h
    ext v; simp [L0, proj3]; ring
  have hy0 : y 1 * y 2 + 1 - y 0 * (y 1 + y 2) = 0 := congrFun hy 0
  by_cases h0 : -(y 1 + y 2) ≠ 0
  · exact fderiv_range_eq_top_single hF0 0 (by simpa [L0, proj3] using h0)
  · by_cases h1 : y 2 - y 0 ≠ 0
    · exact fderiv_range_eq_top_single hF0 1 (by simpa [L0, proj3] using h1)
    · by_cases h2 : y 1 - y 0 ≠ 0
      · exact fderiv_range_eq_top_single hF0 2 (by simpa [L0, proj3] using h2)
      · push Not at h0 h1 h2; exfalso; nlinarith

/-- **Type II 2HDM Output-Side Theorem:** via the regular zero locus of
`κ_u κ_d + 1 - κ_V (κ_u + κ_d) = 0`, `paramsOn = 2`, `testedPredictionsOn = 1`,
`futurePredictionsOn = 0`, and `volume = 0`. -/
theorem twoHDMType2_exact_params_and_volume :
    paramsOn twoHDMType2Map D_2HDM2 = 2 ∧ testedPredictionsOn 3 0 twoHDMType2Map D_2HDM2 = 1 ∧
    futurePredictionsOn 3 0 twoHDMType2Map D_2HDM2 = 0 ∧ volume (twoHDMType2Map '' D_2HDM2) = 0 := by
  have hCD : ContDiff ℝ 1 twoHDMType2Constraint := contDiff_pi.mpr fun i => by
    fin_cases i
    exact (((proj3 1).contDiff.mul (proj3 2).contDiff).add contDiff_const).sub
      ((proj3 0).contDiff.mul ((proj3 1).contDiff.add (proj3 2).contDiff))
  have hS0 : ∀ y ∈ twoHDMType2Map '' D_2HDM2, twoHDMType2Constraint y = 0 := by
    rintro _ ⟨x, hx, rfl⟩; exact (twoHDMType2_universal_relation hx).2
  let π : Obs 3 → Obs 2 := fun y i => y (![(1 : Fin 3), 2] i)
  let U : Set (Obs 2) := {z | 1 < z 0 ∧ -1 < z 1 ∧ z 1 < 0}
  have hOpenU : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1))
      (isOpen_lt (continuous_apply 1) continuous_const)
  have hsub : U ⊆ π '' (twoHDMType2Map '' D_2HDM2) := fun z ⟨hu1, hdm1, hd0⟩ => by
    have hden : 0 < z 0 ^ 2 - z 1 ^ 2 := by nlinarith
    have hnumB : 0 < 1 - z 1 ^ 2 := by nlinarith
    have hnumC : 0 < z 0 ^ 2 - 1 := by nlinarith
    set sb := Real.sqrt ((1 - z 1 ^ 2) / (z 0 ^ 2 - z 1 ^ 2))
    set cb := Real.sqrt ((z 0 ^ 2 - 1) / (z 0 ^ 2 - z 1 ^ 2))
    have hsbpos : 0 < sb := Real.sqrt_pos.mpr (div_pos hnumB hden)
    have hcbpos : 0 < cb := Real.sqrt_pos.mpr (div_pos hnumC hden)
    have hsbsq : sb ^ 2 = (1 - z 1 ^ 2) / (z 0 ^ 2 - z 1 ^ 2) := Real.sq_sqrt (by positivity)
    have hcbsq : cb ^ 2 = (z 0 ^ 2 - 1) / (z 0 ^ 2 - z 1 ^ 2) := Real.sq_sqrt (by positivity)
    have hsb_lt1 : sb < 1 := (Real.sqrt_lt' (by norm_num)).mpr ((div_lt_iff₀ hden).mpr (by nlinarith))
    set β := Real.arcsin sb; have hsinB : Real.sin β = sb := Real.sin_arcsin (by linarith) (by linarith)
    have hcosB : Real.cos β = cb := by
      rw [Real.cos_arcsin, show 1 - sb ^ 2 = (z 0 ^ 2 - 1) / (z 0 ^ 2 - z 1 ^ 2) by
        rw [hsbsq]; field_simp [hden.ne']; ring]
    set sa := -z 1 * cb; have hsapos : 0 < sa := mul_pos (by linarith) hcbpos
    have h1sa : 1 - sa ^ 2 = (z 0 * sb) ^ 2 := by
      rw [show sa ^ 2 = z 1 ^ 2 * cb ^ 2 by simp only [sa]; ring, hcbsq, mul_pow, hsbsq]
      field_simp [hden.ne']; ring
    have hpos_sa : 0 < (z 0 * sb) ^ 2 := by positivity
    have hsa_lt1 : sa < 1 := by nlinarith
    set α := Real.arcsin sa; have hsinA : Real.sin α = sa := Real.sin_arcsin (by linarith) (by linarith)
    have hcosA : Real.cos α = z 0 * sb := by rw [Real.cos_arcsin, h1sa, Real.sqrt_sq (by positivity)]
    refine ⟨twoHDMType2Map ![α, β],
      ⟨![α, β], ⟨by change Real.sin β ≠ 0; rw [hsinB]; exact hsbpos.ne',
                 by change Real.cos β ≠ 0; rw [hcosB]; exact hcbpos.ne'⟩, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · change Real.cos α / Real.sin β = z 0; rw [hcosA, hsinB]; field_simp [hsbpos.ne']
    · change -Real.sin α / Real.cos β = z 1; rw [hsinA, hcosB]; simp only [sa]; field_simp [hcbpos.ne']
  have ⟨hPar, _, hVol⟩ := paramDim_and_volume_of_regular_zeros_and_proj_nhds
    (twoHDMType2Map '' D_2HDM2) (k := 1) (by decide) (by decide) hCD hS0
    (fun y hy => twoHDMType2Constraint_regular_on_zeros (hS0 y hy)) π (differentiable_coordProj _)
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num : (![2, -1 / 2] : Obs 2) ∈ U)) hsub)
  have ⟨_, htp, hfp⟩ := tested_counts_add_zero hPar
  exact ⟨hPar, htp, hfp, hVol⟩

/-- **Type I ∩ Type II Intersection Theorem:** Type I and Type II 2HDM coincide exclusively on
`{![1, 1, 1], ![-1, -1, -1]}` (`κ_u = κ_d = ±1`); restricting to `κ_V = 1` selects the unique
Standard Model alignment limit `(1, 1, 1)`. -/
theorem twoHDM_type1_inter_type2_eq :
    (twoHDMType1Map '' D_2HDM1) ∩ (twoHDMType2Map '' D_2HDM2) = {![1, 1, 1], ![-1, -1, -1]} ∧
    (∀ y ∈ (twoHDMType1Map '' D_2HDM1) ∩ (twoHDMType2Map '' D_2HDM2),
      y 0 = 1 → y = ![1, 1, 1]) := by
  have hEq : (twoHDMType1Map '' D_2HDM1) ∩ (twoHDMType2Map '' D_2HDM2) =
      {![1, 1, 1], ![-1, -1, -1]} := by
    ext y; constructor
    · rintro ⟨⟨x1, _, rfl⟩, ⟨x2, hx2, hy2⟩⟩
      have h12 : twoHDMType1Map x1 1 = twoHDMType1Map x1 2 := rfl
      have hrel := (twoHDMType2_universal_relation hx2).1; rw [hy2] at hrel
      have hsin : (twoHDMType1Map x1 0) ^ 2 ≤ 1 := by
        simpa [twoHDMType1Map] using Real.sin_sq_le_one (x1 1 - x1 0)
      have hsum0 : (twoHDMType1Map x1 1 - twoHDMType1Map x1 0) ^ 2 +
          (1 - (twoHDMType1Map x1 0) ^ 2) = 0 := by rw [← h12] at hrel; linarith
      have hv1 : twoHDMType1Map x1 1 = twoHDMType1Map x1 0 := by nlinarith
      rcases sq_eq_one_iff.mp (by nlinarith : (twoHDMType1Map x1 0) ^ 2 = 1) with hpos | hneg
      · left; funext i; fin_cases i <;> simp [hpos, hv1, ← h12]
      · right; funext i; fin_cases i <;> simp [hneg, hv1, ← h12]
    · have hs4 := Real.sin_pi_div_four; have hc4 := Real.cos_pi_div_four
      have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
      rintro (rfl | rfl)
      · let x : Fin 2 → ℝ := ![-(Real.pi / 4), Real.pi / 4]
        have hx1 : x ∈ D_2HDM1 := by change Real.sin (Real.pi / 4) ≠ 0; rw [hs4]; exact hne
        have hx2 : x ∈ D_2HDM2 := ⟨hx1, by change Real.cos (Real.pi / 4) ≠ 0; rw [hc4]; exact hne⟩
        refine ⟨⟨x, hx1, funext fun i => ?_⟩, ⟨x, hx2, funext fun i => ?_⟩⟩ <;>
          fin_cases i <;> simp [twoHDMType1Map, twoHDMType2Map, x,
            show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, hs4, hc4]
      · let x : Fin 2 → ℝ := ![Real.pi / 4, -(Real.pi / 4)]
        have hx1 : x ∈ D_2HDM1 := by
          change Real.sin (-(Real.pi / 4)) ≠ 0; rw [Real.sin_neg, hs4]; exact neg_ne_zero.mpr hne
        have hx2 : x ∈ D_2HDM2 :=
          ⟨hx1, by change Real.cos (-(Real.pi / 4)) ≠ 0; rw [Real.cos_neg, hc4]; exact hne⟩
        refine ⟨⟨x, hx1, funext fun i => ?_⟩, ⟨x, hx2, funext fun i => ?_⟩⟩ <;>
          fin_cases i <;> simp [twoHDMType1Map, twoHDMType2Map, x,
            show -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) by ring, Real.sin_pi_div_two, hs4, hc4]
  refine ⟨hEq, fun y hy h0 => ?_⟩
  rw [hEq] at hy
  rcases hy with rfl | rfl
  · rfl
  · norm_num at h0

/-- Unconstrained 3-coupling family `(κ_V, κ_u, κ_d) ∈ Obs (3 + 0)`. -/
def threeCouplingMap (x : Fin 3 → ℝ) : Obs (3 + 0) := x

/-- **Unconstrained 3-Coupling Contrast:** arbitrary `(κ_V, κ_u, κ_d)` has `paramsOn = 3`,
`testedPredictionsOn = 0`, and nonzero Lebesgue volume. -/
theorem threeCoupling_unconstrained_contrast :
    paramsOn threeCouplingMap univ = 3 ∧ testedPredictionsOn 3 0 threeCouplingMap univ = 0 ∧
    volume (threeCouplingMap '' univ) ≠ 0 := by
  have himg : threeCouplingMap '' univ = (univ : Set (Obs 3)) := Set.image_id univ
  have hPar : paramsOn threeCouplingMap univ = 3 := by rw [paramsOn, himg, paramDim_univ]
  have ⟨_, htp, _⟩ := tested_counts_add_zero hPar
  exact ⟨hPar, htp, by
    rw [himg]; exact (Measure.measure_pos_of_mem_nhds volume (univ_mem : univ ∈ 𝓝 (0 : Obs 3))).ne'⟩

/-! ## 2. Minimal Electroweak Multiplet Dark Matter (`Obs (1 + 2)` = `(Ω_DM h² | m_χ, Δm_{±0})`) -/

/-- Physical mass domain `m_χ > 0` for minimal electroweak multiplet dark matter. -/
def D_MinDM : Set (Fin 1 → ℝ) := {x | 0 < x 0}
/-- Observable map `(m_χ) ↦ (Ω_DM h² = c_rel m_χ² | m_χ, Δm_{±0} = Δm_rad)` on `Obs (1 + 2)`. -/
def minDMObsMap (c_rel Δm_rad : ℝ) (x : Fin 1 → ℝ) : Obs (1 + 2) := ![c_rel * x 0 ^ 2, x 0, Δm_rad]

/-- Exact thermal-mass and radiative-splitting predictions of minimal electroweak DM. -/
theorem minDMObsMap_relations (c_rel Δm_rad : ℝ) (x : Fin 1 → ℝ) :
    minDMObsMap c_rel Δm_rad x 0 = c_rel * (minDMObsMap c_rel Δm_rad x 1) ^ 2 ∧
    minDMObsMap c_rel Δm_rad x 2 = Δm_rad := ⟨rfl, rfl⟩

/-- **Minimal Electroweak Multiplet DM Output-Side Theorem:** for `c_rel > 0` and radiative
splitting `Δm_rad`, `paramsOn = 1`, `testedParamsOn = 1` (`Ω_DM h²` fixes `m_χ`),
`testedPredictionsOn = 0`, `futurePredictionsOn = 2`, and `volume = 0`. -/
theorem minDM_exact_params_and_volume {c_rel : ℝ} (hc : 0 < c_rel) (Δm_rad : ℝ) :
    paramsOn (minDMObsMap c_rel Δm_rad) D_MinDM = 1 ∧
    testedParamsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 1 ∧
    testedPredictionsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 0 ∧
    futurePredictionsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 2 ∧
    volume (minDMObsMap c_rel Δm_rad '' D_MinDM) = 0 := by
  have hDiff : Differentiable ℝ (minDMObsMap c_rel Δm_rad) := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [minDMObsMap]
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).differentiable.pow 2).const_mul c_rel
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).differentiable
    · exact differentiable_const Δm_rad
  have hup : paramsOn (minDMObsMap c_rel Δm_rad) D_MinDM ≤ 1 :=
    paramsOn_le_of_factorOn _ hDiff.differentiableOn id (fun _ hx => hx)
  have hsub : {z : Obs 1 | 0 < z 0} ⊆ (testedProj 1 2 ∘ minDMObsMap c_rel Δm_rad) '' D_MinDM :=
    fun z hz => by
      have hz0 : 0 < z 0 := hz
      refine ⟨![Real.sqrt (z 0 / c_rel)], Real.sqrt_pos.mpr (div_pos hz0 hc), funext fun i => ?_⟩
      fin_cases i; change c_rel * Real.sqrt (z 0 / c_rel) ^ 2 = z 0
      rw [Real.sq_sqrt (div_nonneg hz0.le hc.le)]; field_simp [hc.ne']
  have ht : testedParamsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 1 := paramDim_eq_of_mem_nhds
    (Filter.mem_of_superset (isOpen_pos1.mem_nhds (by simp : (![1] : Obs 1) ∈ _)) hsub)
  have hle := testedParamsOn_le_paramsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM
  have hPar : paramsOn (minDMObsMap c_rel Δm_rad) D_MinDM = 1 := by omega
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hPar ht
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- Explicit wino-triplet witness (`m_χ = 2900 GeV`, `Ω_DM h² = 0.120`, `Δm_rad = 0.166 GeV`). -/
theorem minDM_wino_witness :
    (![2900] : Fin 1 → ℝ) ∈ D_MinDM ∧
      minDMObsMap ((12 / 100) / 2900 ^ 2) (166 / 1000) ![2900] = ![12 / 100, 2900, 166 / 1000] :=
  ⟨by simp [D_MinDM], funext fun i => by fin_cases i <;> norm_num [minDMObsMap]⟩

/-! ## 3. Minimal Higgs-Portal Singlet Scalar Dark Matter (`Obs (1 + 2)` = `(Ω_DM h² | m_S, σ_SI)`) -/

/-- Heavy-scalar Higgs-portal domain `m_S > m_h` and `λ_HS > 0` (`m_h = 0` recovers `(0, ∞)²`). -/
def D_HiggsPortal (m_h : ℝ) : Set (Fin 2 → ℝ) := {x | m_h < x 0 ∧ 0 < x 1}
/-- Heavy-regime Higgs-portal observable map `(m_S, λ_HS) ↦ (Ω_DM h² | m_S, σ_SI)`. -/
def higgsPortalObsMap (c_Ω c_SI : ℝ) (x : Fin 2 → ℝ) : Obs (1 + 2) :=
  ![c_Ω * x 0 ^ 2 / x 1 ^ 2, x 0, c_SI * x 1 ^ 2 / x 0 ^ 2]
/-- Dial-free product constraint `(Ω_DM h²) σ_SI - c_Ω c_SI = 0`. -/
def higgsPortalConstraint (c_Ω c_SI : ℝ) (y : Obs 3) : Fin 1 → ℝ := ![y 0 * y 2 - c_Ω * c_SI]

/-- **Exact Dial-Free Higgs-Portal Product Prediction:** `(Ω_DM h²) σ_SI = c_Ω c_SI`, independent
of both `m_S` and `λ_HS`; fixing `Ω_DM h² = Ω₀ ≠ 0` uniquely locks `σ_SI = c_Ω c_SI / Ω₀`. -/
theorem higgsPortal_product_prediction {c_Ω c_SI m_h : ℝ} (hm : 0 ≤ m_h)
    {x : Fin 2 → ℝ} (hx : x ∈ D_HiggsPortal m_h) :
    higgsPortalObsMap c_Ω c_SI x 0 * higgsPortalObsMap c_Ω c_SI x 2 = c_Ω * c_SI ∧
    higgsPortalConstraint c_Ω c_SI (higgsPortalObsMap c_Ω c_SI x) = 0 ∧
    (∀ Ω₀ : ℝ, Ω₀ ≠ 0 → higgsPortalObsMap c_Ω c_SI x 0 = Ω₀ →
      higgsPortalObsMap c_Ω c_SI x 2 = c_Ω * c_SI / Ω₀) := by
  have hm0 : x 0 ≠ 0 := by linarith [hx.1]
  have hl0 : x 1 ≠ 0 := hx.2.ne'
  have hprod : higgsPortalObsMap c_Ω c_SI x 0 * higgsPortalObsMap c_Ω c_SI x 2 = c_Ω * c_SI := by
    simp only [higgsPortalObsMap, Matrix.cons_val_zero, Matrix.cons_val]; field_simp [hm0, hl0]
  refine ⟨hprod, funext fun i => by fin_cases i; exact sub_eq_zero.mpr hprod, fun Ω₀ hΩ hEq => ?_⟩
  rw [hEq] at hprod; exact (eq_div_iff_mul_eq hΩ).mpr (by linarith)

/-- **Minimal Higgs-Portal Singlet Scalar DM Output-Side Theorem:** for `c_Ω > 0, m_h ≥ 0` and any
`c_SI`, `paramsOn = 2`, `testedParamsOn = 1`, `testedPredictionsOn = 0`, `futurePredictionsOn = 1`,
and `volume = 0`. -/
theorem higgsPortal_exact_params_and_volume {c_Ω m_h : ℝ} (c_SI : ℝ) (hcΩ : 0 < c_Ω) (hm : 0 ≤ m_h) :
    paramsOn (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 2 ∧
    testedParamsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 1 ∧
    testedPredictionsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 0 ∧
    futurePredictionsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 1 ∧
    volume (higgsPortalObsMap c_Ω c_SI '' D_HiggsPortal m_h) = 0 := by
  have hCD : ContDiff ℝ 1 (higgsPortalConstraint c_Ω c_SI) := contDiff_pi.mpr fun i => by
    fin_cases i; exact ((proj3 0).contDiff.mul (proj3 2).contDiff).sub contDiff_const
  have hreg : ∀ y ∈ higgsPortalObsMap c_Ω c_SI '' D_HiggsPortal m_h,
      (fderiv ℝ (higgsPortalConstraint c_Ω c_SI) y).range = ⊤ := by
    rintro _ ⟨x, hx, rfl⟩
    let y := higgsPortalObsMap c_Ω c_SI x
    have hm0 : 0 < x 0 := by linarith [hx.1]
    have hl0 : 0 < x 1 := hx.2
    have hy0 : y 0 ≠ 0 := by change c_Ω * x 0 ^ 2 / x 1 ^ 2 ≠ 0; positivity
    let L0 : Obs 3 →L[ℝ] ℝ := y 2 • proj3 0 + y 0 • proj3 2
    have hF0 : HasFDerivAt (fun z : Obs 3 => higgsPortalConstraint c_Ω c_SI z 0) L0 y := by
      have h := (((proj3 0).hasFDerivAt (x := y)).mul ((proj3 2).hasFDerivAt (x := y))).sub_const (c_Ω * c_SI)
      refine Eq.mp (congrArg (fun M => HasFDerivAt (fun z : Obs 3 => higgsPortalConstraint c_Ω c_SI z 0) M y) ?_) h
      ext v; simp [L0, proj3]; ring
    exact fderiv_range_eq_top_single hF0 2 (by simpa [L0, proj3] using hy0)
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 1] i)
  let U : Set (Obs 2) := {z | 0 < z 0 ∧ m_h < z 1}
  have hOpenU : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 0))
    (isOpen_lt continuous_const (continuous_apply 1))
  have hsub2 : U ⊆ π '' (higgsPortalObsMap c_Ω c_SI '' D_HiggsPortal m_h) := fun z ⟨hΩ, hmS⟩ => by
    have hmS0 : 0 < z 1 := by linarith
    refine ⟨higgsPortalObsMap c_Ω c_SI ![z 1, Real.sqrt (c_Ω * z 1 ^ 2 / z 0)],
      ⟨![z 1, Real.sqrt (c_Ω * z 1 ^ 2 / z 0)], ⟨hmS, Real.sqrt_pos.mpr (by positivity)⟩, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · change c_Ω * z 1 ^ 2 / Real.sqrt (c_Ω * z 1 ^ 2 / z 0) ^ 2 = z 0
      rw [Real.sq_sqrt (by positivity)]; field_simp [hcΩ.ne', hmS0.ne', hΩ.ne']
    · rfl
  have ⟨hPar, _, hVol⟩ := paramDim_and_volume_of_regular_zeros_and_proj_nhds
    (higgsPortalObsMap c_Ω c_SI '' D_HiggsPortal m_h) (k := 1) (by decide) (by decide) hCD
    (by rintro _ ⟨x, hx, rfl⟩; exact (higgsPortal_product_prediction hm hx).2.1) hreg π (differentiable_coordProj _)
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U] : (![1, m_h + 1] : Obs 2) ∈ U)) hsub2)
  have hsub1 : {z : Obs 1 | 0 < z 0} ⊆ (testedProj 1 2 ∘ higgsPortalObsMap c_Ω c_SI) '' D_HiggsPortal m_h :=
    fun z hz => by
      have hz0 : 0 < z 0 := hz; have hm1 : 0 < m_h + 1 := by linarith
      refine ⟨![m_h + 1, Real.sqrt (c_Ω * (m_h + 1) ^ 2 / z 0)],
        ⟨by simp, Real.sqrt_pos.mpr (by positivity)⟩, funext fun i => ?_⟩
      fin_cases i; change c_Ω * (m_h + 1) ^ 2 / Real.sqrt (c_Ω * (m_h + 1) ^ 2 / z 0) ^ 2 = z 0
      rw [Real.sq_sqrt (by positivity)]; field_simp [hcΩ.ne', hm1.ne', hz0.ne']
  have ht : testedParamsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 1 :=
    paramDim_eq_of_mem_nhds (Filter.mem_of_superset (isOpen_pos1.mem_nhds (by simp : (![1] : Obs 1) ∈ _)) hsub1)
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hPar ht
  exact ⟨hPar, ht, htp, hfp, hVol⟩

/-! ## 4. Minimal Kinetic-Mixing Dark Photon (`Obs (0 + 3)`) vs. Unconstrained `Z'` Contrast -/

/-- Physical domain `m_{A'} > 0, ε > 0` for the minimal kinetic-mixing dark photon. -/
def D_DarkPhoton : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
/-- Dark-photon observables `(m_{A'}, Γ_{A' → ee} = c_Γ ε² m_{A'}, σ_prod = c_σ ε² / m_{A'}²)`. -/
def darkPhotonObsMap (c_Γ c_σ : ℝ) (x : Fin 2 → ℝ) : Obs (0 + 3) :=
  ![x 0, c_Γ * x 1 ^ 2 * x 0, c_σ * x 1 ^ 2 / x 0 ^ 2]
/-- Dial-free dark-photon constraint `c_σ Γ - c_Γ σ m_{A'}³ = 0`. -/
def darkPhotonConstraint (c_Γ c_σ : ℝ) (y : Obs 3) : Fin 1 → ℝ := ![c_σ * y 1 - c_Γ * y 2 * y 0 ^ 3]

/-- Exact dial-free dark-photon relation `c_σ Γ = c_Γ σ m_{A'}³` and ratio `Γ / (σ m_{A'}³) = c_Γ / c_σ`. -/
theorem darkPhoton_dial_free_relation {c_Γ c_σ : ℝ} (hcσ : 0 < c_σ)
    {x : Fin 2 → ℝ} (hx : x ∈ D_DarkPhoton) :
    c_σ * darkPhotonObsMap c_Γ c_σ x 1 = c_Γ * darkPhotonObsMap c_Γ c_σ x 2 * darkPhotonObsMap c_Γ c_σ x 0 ^ 3 ∧
    darkPhotonObsMap c_Γ c_σ x 1 / (darkPhotonObsMap c_Γ c_σ x 2 * darkPhotonObsMap c_Γ c_σ x 0 ^ 3) = c_Γ / c_σ ∧
    darkPhotonConstraint c_Γ c_σ (darkPhotonObsMap c_Γ c_σ x) = 0 := by
  have hm0 : x 0 ≠ 0 := hx.1.ne'; have he0 : x 1 ≠ 0 := hx.2.ne'
  have hrel : c_σ * darkPhotonObsMap c_Γ c_σ x 1 =
      c_Γ * darkPhotonObsMap c_Γ c_σ x 2 * darkPhotonObsMap c_Γ c_σ x 0 ^ 3 := by
    simp only [darkPhotonObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hm0]
  have hrat : darkPhotonObsMap c_Γ c_σ x 1 /
      (darkPhotonObsMap c_Γ c_σ x 2 * darkPhotonObsMap c_Γ c_σ x 0 ^ 3) = c_Γ / c_σ := by
    simp only [darkPhotonObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hm0, he0, hcσ.ne']
  exact ⟨hrel, hrat, funext fun i => by fin_cases i; exact sub_eq_zero.mpr hrel⟩

/-- **Minimal Kinetic-Mixing Dark Photon Output-Side Theorem:** for `c_Γ > 0, c_σ > 0`,
`paramsOn = 2`, `testedPredictionsOn = 0`, `futurePredictionsOn = 1`, and `volume = 0`. -/
theorem darkPhoton_exact_params_and_volume {c_Γ c_σ : ℝ} (hcΓ : 0 < c_Γ) (hcσ : 0 < c_σ) :
    paramsOn (darkPhotonObsMap c_Γ c_σ) D_DarkPhoton = 2 ∧
    testedPredictionsOn 0 3 (darkPhotonObsMap c_Γ c_σ) D_DarkPhoton = 0 ∧
    futurePredictionsOn 0 3 (darkPhotonObsMap c_Γ c_σ) D_DarkPhoton = 1 ∧
    volume (darkPhotonObsMap c_Γ c_σ '' D_DarkPhoton) = 0 := by
  have hCD : ContDiff ℝ 1 (darkPhotonConstraint c_Γ c_σ) := contDiff_pi.mpr fun i => by
    fin_cases i; exact (contDiff_const.mul (proj3 1).contDiff).sub
      ((contDiff_const.mul (proj3 2).contDiff).mul ((proj3 0).contDiff.pow 3))
  have hreg : ∀ y ∈ darkPhotonObsMap c_Γ c_σ '' D_DarkPhoton,
      (fderiv ℝ (darkPhotonConstraint c_Γ c_σ) y).range = ⊤ := fun y _ => by
    let L0 : Obs 3 →L[ℝ] ℝ := (-(3 * c_Γ * y 2 * y 0 ^ 2)) • proj3 0 + c_σ • proj3 1 + (-(c_Γ * y 0 ^ 3)) • proj3 2
    have hF0 : HasFDerivAt (fun z : Obs 3 => darkPhotonConstraint c_Γ c_σ z 0) L0 y := by
      have h := (((proj3 1).hasFDerivAt (x := y)).const_mul c_σ).sub
        ((((proj3 2).hasFDerivAt (x := y)).const_mul c_Γ).mul (((proj3 0).hasFDerivAt (x := y)).pow 3))
      refine Eq.mp (congrArg (fun M => HasFDerivAt (fun z : Obs 3 => darkPhotonConstraint c_Γ c_σ z 0) M y) ?_) h
      ext v; simp [L0, proj3]; ring
    exact fderiv_range_eq_top_single hF0 1 (by simpa [L0, proj3] using hcσ.ne')
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 1] i)
  have hsub : {z : Obs 2 | 0 < z 0 ∧ 0 < z 1} ⊆ π '' (darkPhotonObsMap c_Γ c_σ '' D_DarkPhoton) :=
    fun z ⟨hm, hg⟩ => by
      refine ⟨darkPhotonObsMap c_Γ c_σ ![z 0, Real.sqrt (z 1 / (c_Γ * z 0))],
        ⟨![z 0, Real.sqrt (z 1 / (c_Γ * z 0))], ⟨hm, Real.sqrt_pos.mpr (by positivity)⟩, rfl⟩, funext fun i => ?_⟩
      fin_cases i; · rfl
      · change c_Γ * Real.sqrt (z 1 / (c_Γ * z 0)) ^ 2 * z 0 = z 1
        rw [Real.sq_sqrt (by positivity)]; field_simp [hcΓ.ne', hm.ne']
  have ⟨hPar, _, hVol⟩ := paramDim_and_volume_of_regular_zeros_and_proj_nhds
    (darkPhotonObsMap c_Γ c_σ '' D_DarkPhoton) (k := 1) (by decide) (by decide) hCD
    (by rintro _ ⟨x, hx, rfl⟩; exact (darkPhoton_dial_free_relation hcσ hx).2.2) hreg π (differentiable_coordProj _)
    (Filter.mem_of_superset (isOpen_pos2.mem_nhds (by simp : (![1, 1] : Obs 2) ∈ _)) hsub)
  have ⟨_, htp, hfp⟩ := tested_counts_zero_add hPar
  exact ⟨hPar, htp, hfp, hVol⟩

/-- Physical domain `m_{Z'} > 0, g_e > 0, g_q > 0` for an unconstrained `Z'` gauge boson. -/
def D_ZPrime : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}
/-- Unconstrained `Z'` observables `(m_{Z'}, c_Γ g_e² m_{Z'}, c_σ g_q² / m_{Z'}²)` on `Obs (0 + 3)`. -/
def zPrimeObsMap (c_Γ c_σ : ℝ) (x : Fin 3 → ℝ) : Obs (0 + 3) :=
  ![x 0, c_Γ * x 1 ^ 2 * x 0, c_σ * x 2 ^ 2 / x 0 ^ 2]

/-- **Unconstrained `Z'` Contrast:** decoupling `g_e` from `g_q` sweeps out the positive octant
in `Obs (0 + 3)`, giving `paramsOn = 3`, `predictionsOn = 0`, `futurePredictionsOn = 0`, and
nonzero Lebesgue volume. -/
theorem zPrime_unconstrained_contrast {c_Γ c_σ : ℝ} (hcΓ : 0 < c_Γ) (hcσ : 0 < c_σ) :
    paramsOn (zPrimeObsMap c_Γ c_σ) D_ZPrime = 3 ∧ predictionsOn (zPrimeObsMap c_Γ c_σ) D_ZPrime = 0 ∧
    futurePredictionsOn 0 3 (zPrimeObsMap c_Γ c_σ) D_ZPrime = 0 ∧
    volume (zPrimeObsMap c_Γ c_σ '' D_ZPrime) ≠ 0 := by
  have hsub : {y : Obs 3 | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2} ⊆ zPrimeObsMap c_Γ c_σ '' D_ZPrime :=
    fun y ⟨hm, hg, hs⟩ => by
      refine ⟨![y 0, Real.sqrt (y 1 / (c_Γ * y 0)), Real.sqrt (y 2 * y 0 ^ 2 / c_σ)],
        ⟨hm, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity)⟩, funext fun i => ?_⟩
      fin_cases i
      · rfl
      · change c_Γ * Real.sqrt (y 1 / (c_Γ * y 0)) ^ 2 * y 0 = y 1
        rw [Real.sq_sqrt (by positivity)]; field_simp [hcΓ.ne', hm.ne']
      · change c_σ * Real.sqrt (y 2 * y 0 ^ 2 / c_σ) ^ 2 / y 0 ^ 2 = y 2
        rw [Real.sq_sqrt (by positivity)]; field_simp [hcσ.ne', hm.ne']
  have hmem : zPrimeObsMap c_Γ c_σ '' D_ZPrime ∈ 𝓝 (![1, 1, 1] : Obs 3) :=
    Filter.mem_of_superset (isOpen_pos3.mem_nhds (by simp : (![1, 1, 1] : Obs 3) ∈ _)) hsub
  have hPar : paramsOn (zPrimeObsMap c_Γ c_σ) D_ZPrime = 3 := paramDim_eq_of_mem_nhds hmem
  have ⟨_, _, hfp⟩ := tested_counts_zero_add hPar
  exact ⟨hPar, by unfold predictionsOn; omega, hfp, (Measure.measure_pos_of_mem_nhds volume hmem).ne'⟩

/-! ## 5. Master Summary Theorem -/

/-- **Master Dark-Matter, Higgs-Portal, 2HDM, and Dark-Photon Output-Side Summary:**
Bundles exact output-side `paramsOn`, `testedParamsOn`, `testedPredictionsOn`, `futurePredictionsOn`,
and Lebesgue-null vs. positive-volume contrasts across all four sectors. -/
theorem dark_matter_and_higgs_portal_predictions_master
    {c_rel c_Ω m_h c_Γ c_σ : ℝ} (Δm_rad c_SI : ℝ)
    (hrel : 0 < c_rel) (hcΩ : 0 < c_Ω) (hm : 0 ≤ m_h) (hcΓ : 0 < c_Γ) (hcσ : 0 < c_σ) :
    (paramsOn twoHDMType1Map D_2HDM1 = 2 ∧ testedPredictionsOn 3 0 twoHDMType1Map D_2HDM1 = 1 ∧
      volume (twoHDMType1Map '' D_2HDM1) = 0) ∧
    (paramsOn twoHDMType2Map D_2HDM2 = 2 ∧ testedPredictionsOn 3 0 twoHDMType2Map D_2HDM2 = 1 ∧
      volume (twoHDMType2Map '' D_2HDM2) = 0 ∧
      (twoHDMType1Map '' D_2HDM1) ∩ (twoHDMType2Map '' D_2HDM2) = {![1, 1, 1], ![-1, -1, -1]}) ∧
    (paramsOn threeCouplingMap univ = 3 ∧ testedPredictionsOn 3 0 threeCouplingMap univ = 0 ∧
      volume (threeCouplingMap '' univ) ≠ 0) ∧
    (paramsOn (minDMObsMap c_rel Δm_rad) D_MinDM = 1 ∧ testedParamsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 1 ∧
      testedPredictionsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 0 ∧
      futurePredictionsOn 1 2 (minDMObsMap c_rel Δm_rad) D_MinDM = 2 ∧
      volume (minDMObsMap c_rel Δm_rad '' D_MinDM) = 0) ∧
    (paramsOn (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 2 ∧
      testedParamsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 1 ∧
      testedPredictionsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 0 ∧
      futurePredictionsOn 1 2 (higgsPortalObsMap c_Ω c_SI) (D_HiggsPortal m_h) = 1 ∧
      volume (higgsPortalObsMap c_Ω c_SI '' D_HiggsPortal m_h) = 0) ∧
    (paramsOn (darkPhotonObsMap c_Γ c_σ) D_DarkPhoton = 2 ∧
      futurePredictionsOn 0 3 (darkPhotonObsMap c_Γ c_σ) D_DarkPhoton = 1 ∧
      volume (darkPhotonObsMap c_Γ c_σ '' D_DarkPhoton) = 0) ∧
    (paramsOn (zPrimeObsMap c_Γ c_σ) D_ZPrime = 3 ∧ predictionsOn (zPrimeObsMap c_Γ c_σ) D_ZPrime = 0 ∧
      volume (zPrimeObsMap c_Γ c_σ '' D_ZPrime) ≠ 0) :=
  ⟨⟨twoHDMType1_exact_params_and_volume.1, twoHDMType1_exact_params_and_volume.2.1,
      twoHDMType1_exact_params_and_volume.2.2.2⟩,
    ⟨twoHDMType2_exact_params_and_volume.1, twoHDMType2_exact_params_and_volume.2.1,
      twoHDMType2_exact_params_and_volume.2.2.2, twoHDM_type1_inter_type2_eq.1⟩,
    threeCoupling_unconstrained_contrast, minDM_exact_params_and_volume hrel Δm_rad,
    higgsPortal_exact_params_and_volume c_SI hcΩ hm,
    ⟨(darkPhoton_exact_params_and_volume hcΓ hcσ).1, (darkPhoton_exact_params_and_volume hcΓ hcσ).2.2.1,
      (darkPhoton_exact_params_and_volume hcΓ hcσ).2.2.2⟩,
    ⟨(zPrime_unconstrained_contrast hcΓ hcσ).1, (zPrime_unconstrained_contrast hcΓ hcσ).2.1,
      (zPrime_unconstrained_contrast hcΓ hcσ).2.2.2⟩⟩

end
end EverythingIsALie.Foundations.Parameters