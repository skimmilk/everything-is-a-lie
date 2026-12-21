/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Data.PDG2024
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Output-Side Parameter and Prediction Ledger for the Standard Model

Output-side parameter counts (`paramsOn`), tested-vs.-future prediction splits (`testedParamsOn`,
`testedPredictionsOn`, `futurePredictionsOn`), and Lebesgue-null outcome theorems across the SM:
1. Minimal SM bosonic sector `Obs (7 + 1)`: `5` params, `2` tested + `1` future = `3` predictions.
2. SM charged-fermion Yukawa sector `Obs (2 * n + 1)` (`n + 1` params, `n` predictions) and
   `N_f = 9` (`Obs (14 + 5)`): `10` params, `4` tested (`t, b, τ, μ`) + `5` future (`c, s, d, u, e`).
3. CKM first-row unitarity `Obs (4 + 0)` from 4 inputs `(s₁₂, s₂₃, s₁₃, δ)`: `3` params, `1` tested.
4. Combined 14-parameter bosonic + Yukawa ledger `Obs (20 + 6)` via explicit `14 × 14` Jacobian
   rank (`6 = 2 + 4` tested, `6 = 1 + 5` future), plus 18-input CKM product `Obs (24 + 6)` via
   `paramDim_prod_le` (`17` params, `7` tested, `6` future, `13` total).
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Parameters
noncomputable section

/-- Open positive orthant in `ℝᵖ`. -/
def D_Pos (p : ℕ) : Set (Fin p → ℝ) := {x | ∀ i : Fin p, 0 < x i}
private lemma isOpen_D_Pos (p : ℕ) : IsOpen (D_Pos p) := by
  rw [show D_Pos p = ⋂ i : Fin p, {x : Fin p → ℝ | 0 < x i} by ext x; simp [D_Pos]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop} (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) :
    IsOpen {x | P x ∧ Q x} := hP.inter hQ
private lemma differentiable_coord {p : ℕ} (j : Fin p) : Differentiable ℝ (fun x : Fin p → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).differentiable
private lemma differentiable_coordProj {n r : ℕ} (idx : Fin r → Fin n) : Differentiable ℝ (fun y : Obs n => fun i : Fin r => y (idx i)) :=
  differentiable_pi.mpr fun i => differentiable_coord (idx i)
private lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x :=
  (hf.mul (hg.inv hg0)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [div_eq_mul_inv])
private lemma differentiableAt_div_const_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) : DifferentiableAt ℝ (fun y => f y / c) x := by simpa [div_eq_mul_inv] using hf.mul_const c⁻¹
private lemma clm_eq_mulVecLin {m p : ℕ} (L : (Fin p → ℝ) →L[ℝ] Obs m) :
    L = LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of fun i j => L (Pi.single j 1) i)) := by
  ext v i; have hv : v = ∑ j : Fin p, v j • Pi.single j (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Matrix.mulVec, dotProduct, mul_comm]
private lemma hasStrictFDerivAt_congr_fun_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {L₁ L₂ : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f₁ L₁ x₀) (hfeq : ∀ x, f₁ x = f₂ x) (hLeq : ∀ v, L₁ v = L₂ v) : HasStrictFDerivAt f₂ L₂ x₀ := by
  rwa [show f₁ = f₂ from funext hfeq, show L₁ = L₂ from ContinuousLinearMap.ext hLeq] at hf
private lemma exact_tested_future_of_bounds {α : Type*} {m k r : ℕ} {f : α → Obs (m + k)} {D : Set α}
    (hr : r < m) (hup : paramsOn f D ≤ r) (hlow : r ≤ testedParamsOn m k f D) :
    paramsOn f D = r ∧ testedParamsOn m k f D = r ∧ testedPredictionsOn m k f D = m - r ∧
      futurePredictionsOn m k f D = k ∧ predictionsOn f D = (m - r) + k ∧
      volume ((testedProj m k ∘ f) '' D) = 0 ∧ volume (f '' D) = 0 := by
  have hle := testedParamsOn_le_paramsOn m k f D
  have hf : paramsOn f D = r := by omega
  have ht : testedParamsOn m k f D = r := by omega
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hf ht
  have hfp' : futurePredictionsOn m k f D = k := by omega
  have htot : predictionsOn f D = (m - r) + k := by rw [predictionsOn_eq_tested_add_future m k f D, htp, hfp']
  exact ⟨hf, ht, htp, hfp', htot, volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-! ## 1. Minimal Standard Model Bosonic Sector (`Obs (7 + 1)`) -/

/-- Open positive orthant `(g_s, g, g', v, λ) ∈ ℝ₊⁵` for the minimal SM gauge–Higgs sector. -/
abbrev D_SM_Bosonic : Set (Fin 5 → ℝ) := D_Pos 5
/-- Minimal SM bosonic map: 7 tested `(α_s, e², sin²θ_W, M_Z², M_W², v², m_H²)` and 1 future `λ_hhh`. -/
def smBosonicMap (x : Fin 5 → ℝ) : Obs (7 + 1) :=
  ![x 0 ^ 2 / (4 * Real.pi), x 1 ^ 2 * x 2 ^ 2 / (x 1 ^ 2 + x 2 ^ 2), x 2 ^ 2 / (x 1 ^ 2 + x 2 ^ 2),
    (x 1 ^ 2 + x 2 ^ 2) * x 3 ^ 2 / 4, x 1 ^ 2 * x 3 ^ 2 / 4, x 3 ^ 2, 2 * x 4 * x 3 ^ 2, x 4]
/-- Exact tree-level bosonic relations on `D_SM_Bosonic`: custodial `M_W²`, Fermi `v²`, trilinear `λ_hhh`. -/
theorem smBosonicMap_relations {x : Fin 5 → ℝ} (hx : x ∈ D_SM_Bosonic) :
    smBosonicMap x 4 = smBosonicMap x 3 * (1 - smBosonicMap x 2) ∧
      smBosonicMap x 5 = 4 * smBosonicMap x 3 * smBosonicMap x 2 * (1 - smBosonicMap x 2) / smBosonicMap x 1 ∧
      smBosonicMap x 7 = smBosonicMap x 6 / (2 * smBosonicMap x 5) := by
  have hg := hx 1; have hgp := hx 2; have hv := hx 3; have hsum : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  exact ⟨by simp only [smBosonicMap, Matrix.cons_val]; field_simp [hsum]; ring,
    by simp only [smBosonicMap, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hg.ne', hgp.ne', hsum]; ring,
    by simp only [smBosonicMap, Matrix.cons_val]; field_simp [hv.ne']⟩
/-- Explicit PDG-compatible bosonic witness `(g_s, g, g', v/GeV, λ)`. -/
def smBosonicWitness : Fin 5 → ℝ := ![122 / 100, 653 / 1000, 350 / 1000, 2462 / 10, 129 / 1000]
theorem smBosonicWitness_in_domain_and_pdg :
    smBosonicWitness ∈ D_SM_Bosonic ∧ InPDGBosonicBox (smBosonicMap smBosonicWitness) := by
  have hpi1 : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi2 : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨fun i => by fin_cases i <;> simp [smBosonicWitness], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (117 / 1000 : ℝ) < (122 / 100 : ℝ) ^ 2 / (4 * Real.pi); rw [lt_div_iff₀ h4pi]; nlinarith
  · change (122 / 100 : ℝ) ^ 2 / (4 * Real.pi) < 120 / 1000; rw [div_lt_iff₀ h4pi]; nlinarith
  all_goals simp only [smBosonicMap, smBosonicWitness, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma smBosonicMap_differentiableAt {x : Fin 5 → ℝ} (hx : x ∈ D_SM_Bosonic) :
    DifferentiableAt ℝ smBosonicMap x := by
  have hp := fun j : Fin 5 => (differentiable_coord j).differentiableAt (x := x)
  have hsum : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by have := hx 1; positivity
  refine differentiableAt_pi.mpr fun i => by
    fin_cases i <;> dsimp [smBosonicMap]
    · exact differentiableAt_div_const_real ((hp 0).pow 2) (4 * Real.pi)
    · exact differentiableAt_div_real (((hp 1).pow 2).mul ((hp 2).pow 2)) (((hp 1).pow 2).add ((hp 2).pow 2)) hsum
    · exact differentiableAt_div_real ((hp 2).pow 2) (((hp 1).pow 2).add ((hp 2).pow 2)) hsum
    · exact differentiableAt_div_const_real ((((hp 1).pow 2).add ((hp 2).pow 2)).mul ((hp 3).pow 2)) 4
    · exact differentiableAt_div_const_real (((hp 1).pow 2).mul ((hp 3).pow 2)) 4
    · exact (hp 3).pow 2
    · exact ((hp 4).const_mul 2).mul ((hp 3).pow 2)
    · exact hp 4

private def smBosonicProj5 (y : Obs 7) : Obs 5 := fun i => y (![(0 : Fin 7), 1, 2, 3, 6] i)
private def smBosonicDeriv5 : (Fin 5 → ℝ) →L[ℝ] Obs 5 :=
  let p : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  ContinuousLinearMap.pi ![(1 / (2 * Real.pi)) • p 0, (1 / 2 : ℝ) • p 1 + (1 / 2 : ℝ) • p 2,
    -(1 / 2 : ℝ) • p 1 + (1 / 2 : ℝ) • p 2, (1 / 2 : ℝ) • p 1 + (1 / 2 : ℝ) • p 2 + p 3, (4 : ℝ) • p 3 + (2 : ℝ) • p 4]

private lemma smBosonicDeriv5_inj : Function.Injective smBosonicDeriv5 := by
  intro u v huv; set w := u - v
  have heq : ∀ i : Fin 5, smBosonicDeriv5 w i = 0 := fun i => by rw [map_sub, huv, sub_self]; rfl
  have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4
  simp [smBosonicDeriv5] at h0 h1 h2 h3 h4
  have ⟨hw1, hw2, hw3, hw4⟩ : w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 := ⟨by linarith, by linarith, by linarith, by linarith⟩
  funext i; apply sub_eq_zero.mp; change w i = 0; fin_cases i <;> assumption

private lemma smBosonicProj5_hasStrictFDerivAt_ones :
    HasStrictFDerivAt (smBosonicProj5 ∘ testedProj 7 1 ∘ smBosonicMap) smBosonicDeriv5 (fun _ : Fin 5 => (1 : ℝ)) := by
  let x₀ : Fin 5 → ℝ := fun _ => 1; let p : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  have hp : ∀ j : Fin 5, HasStrictFDerivAt (fun x : Fin 5 → ℝ => x j) (p j) x₀ := fun j => (p j).hasStrictFDerivAt
  have hsq : ∀ j : Fin 5, HasStrictFDerivAt (fun x : Fin 5 → ℝ => x j ^ 2) ((2 : ℝ) • p j) x₀ := fun j => by simpa [x₀, p] using (hp j).pow 2
  have hinv := (hasStrictDerivAt_inv (by simp [x₀] : (x₀ 1 ^ 2 + x₀ 2 ^ 2 : ℝ) ≠ 0)).comp_hasStrictFDerivAt x₀ ((hsq 1).add (hsq 2))
  refine hasStrictFDerivAt_pi.mpr fun i => ?_; fin_cases i <;> dsimp only
  · exact hasStrictFDerivAt_congr_fun_clm ((hsq 0).mul_const (4 * Real.pi)⁻¹) (fun x => by simp [smBosonicProj5, testedProj, smBosonicMap, div_eq_mul_inv]) (fun v => by simp [p]; ring)
  · exact hasStrictFDerivAt_congr_fun_clm (((hsq 1).mul (hsq 2)).mul hinv) (fun x => by simp [smBosonicProj5, testedProj, smBosonicMap, div_eq_mul_inv]) (fun v => by simp [p, x₀]; ring)
  · exact hasStrictFDerivAt_congr_fun_clm ((hsq 2).mul hinv) (fun x => by simp [smBosonicProj5, testedProj, smBosonicMap, div_eq_mul_inv]) (fun v => by simp [p, x₀]; ring)
  · exact hasStrictFDerivAt_congr_fun_clm ((((hsq 1).add (hsq 2)).mul (hsq 3)).mul_const (4 : ℝ)⁻¹) (fun x => by simp [smBosonicProj5, testedProj, smBosonicMap, div_eq_mul_inv]) (fun v => by simp [p, x₀]; ring)
  · exact hasStrictFDerivAt_congr_fun_clm (((hp 4).const_mul (2 : ℝ)).mul (hsq 3)) (fun x => by simp [smBosonicProj5, testedProj, smBosonicMap]) (fun v => by simp [p, x₀]; ring)

/-- **Minimal SM Bosonic Theorem (`Obs (7 + 1)`):** `paramsOn = 5`, `testedParamsOn = 5`,
`testedPredictionsOn = 2`, `futurePredictionsOn = 1`, `predictionsOn = 3`, `volume = 0`, PDG witness. -/
theorem smBosonic_exact_counts :
    paramsOn smBosonicMap D_SM_Bosonic = 5 ∧ testedParamsOn 7 1 smBosonicMap D_SM_Bosonic = 5 ∧
      testedPredictionsOn 7 1 smBosonicMap D_SM_Bosonic = 2 ∧ futurePredictionsOn 7 1 smBosonicMap D_SM_Bosonic = 1 ∧
      predictionsOn smBosonicMap D_SM_Bosonic = 3 ∧ volume ((testedProj 7 1 ∘ smBosonicMap) '' D_SM_Bosonic) = 0 ∧
      volume (smBosonicMap '' D_SM_Bosonic) = 0 ∧ (∃ x ∈ D_SM_Bosonic, InPDGBosonicBox (smBosonicMap x)) := by
  have hup := paramsOn_le_of_factorOn smBosonicMap (fun x hx => (smBosonicMap_differentiableAt hx).differentiableWithinAt) id fun _ hx => hx
  have hrank := finrank_range_le_paramDim smBosonicProj5_hasStrictFDerivAt_ones ((isOpen_D_Pos 5).mem_nhds fun _ => zero_lt_one)
  rw [LinearMap.finrank_range_of_inj smBosonicDeriv5_inj, Module.finrank_fin_fun] at hrank
  have hlow : 5 ≤ testedParamsOn 7 1 smBosonicMap D_SM_Bosonic :=
    hrank.trans (by unfold testedParamsOn paramsOn; rw [image_comp]; exact paramDim_image_le _ (differentiable_coordProj _))
  have hC := exact_tested_future_of_bounds (m := 7) (k := 1) (r := 5) (by decide) hup hlow
  exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2, ⟨smBosonicWitness, smBosonicWitness_in_domain_and_pdg⟩⟩

/-! ## 2. Standard Model Fermion Mass–Yukawa Sector (`Obs (2 * n + 1)` and `N_f = 9`) -/

/-- General `n`-fermion Higgs–Yukawa map `(v, y₁, …, yₙ) ↦ (v², m₁², …, mₙ², y₁², …, yₙ²)`. -/
def smYukawaMap (n : ℕ) (x : Fin (n + 1) → ℝ) : Obs (2 * n + 1) := fun j =>
  if h0 : j.1 = 0 then x 0 ^ 2 else if h1 : j.1 < n + 1 then x ⟨j.1, h1⟩ ^ 2 * x 0 ^ 2 / 2 else x ⟨j.1 - n, by omega⟩ ^ 2
/-- Exact Yukawa proportionality `mᵢ² = yᵢ² v² / 2` for every fermion `i : Fin n`. -/
theorem smYukawaMap_relations (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    smYukawaMap n x ⟨i.1 + 1, by omega⟩ = smYukawaMap n x ⟨n + 1 + i.1, by omega⟩ * smYukawaMap n x 0 / 2 := by
  have ⟨h1, h3⟩ : i.1 + 1 < n + 1 ∧ ¬ (n + 1 + i.1 < n + 1) := by omega
  simp [smYukawaMap, h1, h3, show (⟨n + 1 + i.1 - n, by omega⟩ : Fin (n + 1)) = ⟨i.1 + 1, h1⟩ from Fin.ext (by dsimp; omega)]
private lemma smYukawaMap_differentiable (n : ℕ) : Differentiable ℝ (smYukawaMap n) :=
  differentiable_pi.mpr fun j => by
    dsimp [smYukawaMap]; split_ifs with h0 h1
    · exact (differentiable_coord (0 : Fin (n + 1))).pow 2
    · exact fun x => differentiableAt_div_const_real
        ((((differentiable_coord ⟨j.1, h1⟩).pow 2).mul ((differentiable_coord (0 : Fin (n + 1))).pow 2)) x) 2
    · exact (differentiable_coord ⟨j.1 - n, by omega⟩).pow 2

private lemma smYukawaMap_first_surj (n : ℕ) :
    D_Pos (n + 1) ⊆ (fun y : Obs (2 * n + 1) => fun i : Fin (n + 1) => y ⟨i.1, by omega⟩) '' (smYukawaMap n '' D_Pos (n + 1)) := fun z hz => by
  let x : Fin (n + 1) → ℝ := fun i => if i = 0 then Real.sqrt (z 0) else Real.sqrt (2 * z i / z 0)
  have hx0 : x 0 = Real.sqrt (z 0) := by simp [x]
  have hz0 := hz 0
  have hxD : x ∈ D_Pos (n + 1) := fun i => by dsimp [x]; split_ifs; exact Real.sqrt_pos.mpr hz0; exact Real.sqrt_pos.mpr (div_pos (by linarith [hz i]) hz0)
  refine ⟨smYukawaMap n x, ⟨x, hxD, rfl⟩, funext fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi; simp [smYukawaMap, hx0, Real.sq_sqrt hz0.le]
  · have hxi : x i = Real.sqrt (2 * z i / z 0) := by simp [x, hi]
    have hzi := hz i; have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    change (if h0 : i.1 = 0 then x 0 ^ 2 else if h1 : i.1 < n + 1 then x ⟨i.1, h1⟩ ^ 2 * x 0 ^ 2 / 2 else x ⟨i.1 - n, by omega⟩ ^ 2) = z i
    rw [dif_neg hne, dif_pos i.isLt]; change x i ^ 2 * x 0 ^ 2 / 2 = z i
    rw [hxi, hx0, Real.sq_sqrt (by positivity), Real.sq_sqrt hz0.le]; field_simp [hz0.ne']

/-- **General `n`-Fermion Yukawa Sector Theorem:** `paramsOn = n + 1`, `predictionsOn = n`, `volume = 0` (`n ≥ 1`). -/
theorem smYukawaSector_exact_counts (n : ℕ) :
    paramsOn (smYukawaMap n) (D_Pos (n + 1)) = n + 1 ∧ predictionsOn (smYukawaMap n) (D_Pos (n + 1)) = n ∧
      (1 ≤ n → volume (smYukawaMap n '' D_Pos (n + 1)) = 0) := by
  have hPar : paramsOn (smYukawaMap n) (D_Pos (n + 1)) = n + 1 :=
    le_antisymm (paramsOn_le_of_factorOn _ (smYukawaMap_differentiable n).differentiableOn id fun _ hx => hx)
      (calc n + 1 = paramDim _ := (paramDim_eq_of_mem_nhds (Filter.mem_of_superset ((isOpen_D_Pos (n + 1)).mem_nhds fun _ => zero_lt_one) (smYukawaMap_first_surj n))).symm
        _ ≤ paramsOn (smYukawaMap n) (D_Pos (n + 1)) := paramDim_image_le _ (differentiable_coordProj _))
  exact ⟨hPar, by unfold predictionsOn; omega, fun hn => volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- Explicit PDG-compatible 9-fermion witness `(v, y_t, y_b, y_τ, y_μ, y_c, y_s, y_d, y_u, y_e)`. -/
def smYukawaWitness9 : Fin 10 → ℝ :=
  ![2462 / 10, 99 / 100, 24 / 1000, 102 / 10000, 607 / 1000000, 73 / 10000, 535 / 1000000,
    27 / 1000000, 125 / 10000000, 294 / 100000000]

theorem smYukawaWitness9_in_domain_and_pdg :
    smYukawaWitness9 ∈ D_Pos 10 ∧
      InPDGChargedFermionMassBox (fun i : Fin 9 => smYukawaMap 9 smYukawaWitness9 ⟨i.1 + 1, by omega⟩) := by
  refine ⟨fun i => by fin_cases i <;> simp [smYukawaWitness9], ?_⟩
  simp only [InPDGChargedFermionMassBox, smYukawaMap, smYukawaWitness9, Matrix.cons_val_zero]; norm_num

/-- **SM 9 Charged-Fermion Theorem (`Obs (14 + 5)`):** `paramsOn = 10`, `testedParamsOn = 10`,
`testedPredictionsOn = 4` (`t, b, τ, μ`), `futurePredictionsOn = 5` (`c, s, d, u, e`), `predictionsOn = 9`, `volume = 0`. -/
theorem smYukawaChargedFermions_exact_counts :
    paramsOn (smYukawaMap 9) (D_Pos 10) = 10 ∧ testedParamsOn 14 5 (smYukawaMap 9) (D_Pos 10) = 10 ∧
      testedPredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) = 4 ∧ futurePredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) = 5 ∧
      predictionsOn (smYukawaMap 9) (D_Pos 10) = 9 ∧ volume ((testedProj 14 5 ∘ smYukawaMap 9) '' D_Pos 10) = 0 ∧
      volume (smYukawaMap 9 '' D_Pos 10) = 0 ∧
      (∃ x ∈ D_Pos 10, InPDGChargedFermionMassBox (fun i : Fin 9 => smYukawaMap 9 x ⟨i.1 + 1, by omega⟩)) := by
  have hsub : D_Pos 10 ⊆ (fun y : Obs 14 => fun i : Fin 10 => y ⟨i.1, by omega⟩) ''
      ((testedProj 14 5 ∘ smYukawaMap 9) '' D_Pos 10) := fun z hz => by
    obtain ⟨_, ⟨x, hx, rfl⟩, hEq⟩ := smYukawaMap_first_surj 9 hz; exact ⟨testedProj 14 5 (smYukawaMap 9 x), ⟨x, hx, rfl⟩, hEq⟩
  have hlow : 10 ≤ testedParamsOn 14 5 (smYukawaMap 9) (D_Pos 10) :=
    calc 10 = paramDim _ := (paramDim_eq_of_mem_nhds (Filter.mem_of_superset ((isOpen_D_Pos 10).mem_nhds fun _ => zero_lt_one) hsub)).symm
      _ ≤ testedParamsOn 14 5 (smYukawaMap 9) (D_Pos 10) := paramDim_image_le _ (differentiable_coordProj _)
  have hC := exact_tested_future_of_bounds (m := 14) (k := 5) (r := 10) (by decide)
    (paramsOn_le_of_factorOn _ (smYukawaMap_differentiable 9).differentiableOn id fun _ hx => hx) hlow
  exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2, ⟨smYukawaWitness9, smYukawaWitness9_in_domain_and_pdg⟩⟩

/-! ## 3. CKM First-Row Unitarity & CP-Phase Redundancy (`Obs (4 + 0)`) -/

/-- Physical CKM parameter domain `(s₁₂, s₂₃, s₁₃, δ) ∈ (0, 1)³ × (0, π)`. -/
def D_CKM : Set (Fin 4 → ℝ) :=
  {x | (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ∧ (0 < x 2 ∧ x 2 < 1) ∧ (0 < x 3 ∧ x 3 < Real.pi)}
/-- CKM moduli `(|V_ud|², |V_us|², |V_ub|², |V_cb|²)` from `(s₁₂, s₂₃, s₁₃, δ)` (`δ` drops out). -/
def ckmFirstRowMap (x : Fin 4 → ℝ) : Obs (4 + 0) :=
  ![(1 - x 0 ^ 2) * (1 - x 2 ^ 2), x 0 ^ 2 * (1 - x 2 ^ 2), x 2 ^ 2, x 1 ^ 2 * (1 - x 2 ^ 2)]
/-- Exact CKM first-row unitarity relation `|V_ud|² + |V_us|² + |V_ub|² = 1`. -/
theorem ckmFirstRowMap_unitarity (x : Fin 4 → ℝ) : ckmFirstRowMap x 0 + ckmFirstRowMap x 1 + ckmFirstRowMap x 2 = 1 := by
  simp only [ckmFirstRowMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Explicit PDG-compatible CKM witness `(s₁₂, s₂₃, s₁₃, δ)`. -/
def ckmWitness : Fin 4 → ℝ := ![225 / 1000, 418 / 10000, 37 / 10000, 114 / 100]

theorem ckmWitness_in_domain_and_pdg : ckmWitness ∈ D_CKM ∧ InPDGCKMBox (ckmFirstRowMap ckmWitness) := by
  have hpi := Real.pi_gt_three
  refine ⟨⟨by simp [ckmWitness]; norm_num, by simp [ckmWitness]; norm_num,
    by simp [ckmWitness]; norm_num, by simp [ckmWitness]; linarith⟩, ?_⟩
  simp only [InPDGCKMBox, ckmFirstRowMap, ckmWitness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma ckm_proj3_mem_nhds :
    (fun y : Obs 4 => fun i : Fin 3 => y (![(1 : Fin 4), 2, 3] i)) '' (ckmFirstRowMap '' D_CKM) ∈
      𝓝 (![5 / 100, 1 / 10000, 2 / 1000] : Obs 3) := by
  let U : Set (Obs 3) := {z | 0 < z 1 ∧ z 1 < 1 ∧ 0 < z 0 ∧ z 0 < 1 - z 1 ∧ 0 < z 2 ∧ z 2 < 1 - z 1}
  have hOpen : IsOpen U := isOpen_and (isOpen_lt continuous_const (continuous_apply 1)) <|
    isOpen_and (isOpen_lt (continuous_apply 1) continuous_const) <| isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt (continuous_apply 0) (continuous_const.sub (continuous_apply 1))) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 2)) (isOpen_lt (continuous_apply 2) (continuous_const.sub (continuous_apply 1)))
  refine Filter.mem_of_superset (hOpen.mem_nhds (by simp [U]; norm_num)) fun z ⟨hz1, hz1lt, hz0, hz0lt, hz2, hz2lt⟩ => ?_
  have h1z1 : 0 < 1 - z 1 := sub_pos.mpr hz1lt; have hpi := Real.pi_gt_three
  have hsq1 : ∀ {a : ℝ}, 0 ≤ a → a < 1 → Real.sqrt a < 1 := fun ha0 ha1 => by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ha0 ha1
  let x : Fin 4 → ℝ := ![Real.sqrt (z 0 / (1 - z 1)), Real.sqrt (z 2 / (1 - z 1)), Real.sqrt (z 1), 1]
  have hxD : x ∈ D_CKM := ⟨⟨Real.sqrt_pos.mpr (div_pos hz0 h1z1), hsq1 (by positivity) ((div_lt_one h1z1).mpr hz0lt)⟩,
    ⟨Real.sqrt_pos.mpr (div_pos hz2 h1z1), hsq1 (by positivity) ((div_lt_one h1z1).mpr hz2lt)⟩,
    ⟨Real.sqrt_pos.mpr hz1, hsq1 hz1.le hz1lt⟩, ⟨zero_lt_one, by change (1 : ℝ) < Real.pi; linarith⟩⟩
  refine ⟨ckmFirstRowMap x, ⟨x, hxD, rfl⟩, funext fun i => ?_⟩
  fin_cases i
  · change Real.sqrt (z 0 / (1 - z 1)) ^ 2 * (1 - Real.sqrt (z 1) ^ 2) = z 0; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hz1.le]; field_simp [h1z1.ne']
  · change Real.sqrt (z 1) ^ 2 = z 1; exact Real.sq_sqrt hz1.le
  · change Real.sqrt (z 2 / (1 - z 1)) ^ 2 * (1 - Real.sqrt (z 1) ^ 2) = z 2; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hz1.le]; field_simp [h1z1.ne']

/-- **CKM First-Row Unitarity Theorem (`Obs (4 + 0)`):** `paramsOn = 3` (from 4 inputs),
`testedPredictionsOn = 1`, `futurePredictionsOn = 0`, `volume = 0`, with PDG witness. -/
theorem ckmFirstRow_exact_counts :
    paramsOn ckmFirstRowMap D_CKM = 3 ∧ testedParamsOn 4 0 ckmFirstRowMap D_CKM = 3 ∧
      testedPredictionsOn 4 0 ckmFirstRowMap D_CKM = 1 ∧ futurePredictionsOn 4 0 ckmFirstRowMap D_CKM = 0 ∧
      predictionsOn ckmFirstRowMap D_CKM = 1 ∧ volume (ckmFirstRowMap '' D_CKM) = 0 ∧
      (∃ x ∈ D_CKM, InPDGCKMBox (ckmFirstRowMap x)) := by
  let g : (Fin 3 → ℝ) → Obs (4 + 0) := fun u =>
    ![(1 - u 0 ^ 2) * (1 - u 2 ^ 2), u 0 ^ 2 * (1 - u 2 ^ 2), u 2 ^ 2, u 1 ^ 2 * (1 - u 2 ^ 2)]
  have hg : Differentiable ℝ g := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [g]
    · exact ((differentiable_const 1).sub ((differentiable_coord (0 : Fin 3)).pow 2)).mul ((differentiable_const 1).sub ((differentiable_coord (2 : Fin 3)).pow 2))
    · exact ((differentiable_coord (0 : Fin 3)).pow 2).mul ((differentiable_const 1).sub ((differentiable_coord (2 : Fin 3)).pow 2))
    · exact (differentiable_coord (2 : Fin 3)).pow 2
    · exact ((differentiable_coord (1 : Fin 3)).pow 2).mul ((differentiable_const 1).sub ((differentiable_coord (2 : Fin 3)).pow 2))
  have hup : paramsOn ckmFirstRowMap D_CKM ≤ 3 := by
    rw [show ckmFirstRowMap = g ∘ fun x : Fin 4 → ℝ => ![x 0, x 1, x 2] from funext fun x => funext fun i => by fin_cases i <;> rfl]
    exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  have hlow : 3 ≤ testedParamsOn 4 0 ckmFirstRowMap D_CKM := by
    unfold testedParamsOn paramsOn; rw [show testedProj 4 0 = id from funext fun _ => funext fun _ => rfl, Function.id_comp]
    calc 3 = paramDim _ := (paramDim_eq_of_mem_nhds ckm_proj3_mem_nhds).symm
      _ ≤ paramDim (ckmFirstRowMap '' D_CKM) := paramDim_image_le _ (differentiable_coordProj _)
  have hC := exact_tested_future_of_bounds (m := 4) (k := 0) (r := 3) (by decide) hup hlow
  exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.2, ⟨ckmWitness, ckmWitness_in_domain_and_pdg⟩⟩

/-! ## 4. Combined Bosonic + Charged-Fermion SM Ledger (`Obs (20 + 6)`) and CKM Product (`Obs (24 + 6)`) -/

/-- Combined 14-parameter SM bosonic + charged-fermion map into `Obs (20 + 6)`. -/
def smCombinedMap (x : Fin 14 → ℝ) : Obs (20 + 6) := fun j =>
  if h7 : j.1 < 7 then smBosonicMap (fun i : Fin 5 => x ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  else if h16 : j.1 < 16 then x ⟨j.1 - 2, by omega⟩ ^ 2 * x 3 ^ 2 / 2
  else if h20 : j.1 < 20 then x ⟨j.1 - 11, by omega⟩ ^ 2 else if j.1 = 20 then x 4 else x ⟨j.1 - 12, by omega⟩ ^ 2
/-- Projection of the 20 tested observables onto `(α_s, e², sin²θ_W, M_Z², m_H², m₁², …, m₉²)`. -/
def smCombinedProj14 (y : Obs 20) : Obs 14 := fun i =>
  if h4 : i.1 < 4 then y ⟨i.1, by omega⟩ else if i.1 = 4 then y 6 else y ⟨i.1 + 2, by omega⟩
private def proj5CLM : (Fin 14 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin 5 => ContinuousLinearMap.proj ⟨k.1, by omega⟩
private def smCombinedDeriv14 : (Fin 14 → ℝ) →L[ℝ] Obs 14 :=
  ContinuousLinearMap.pi fun i =>
    if h5 : i.1 < 5 then ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨i.1, h5⟩).comp smBosonicDeriv5).comp proj5CLM
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 => ℝ) 3 + ContinuousLinearMap.proj i
/-- Explicit `14 × 14` Jacobian matrix of `smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap` at `1`. -/
def smCombinedJac14 : Matrix (Fin 14) (Fin 14) ℝ := Matrix.of fun i j => smCombinedDeriv14 (Pi.single j 1) i

private lemma smCombinedMap_differentiableOn : DifferentiableOn ℝ smCombinedMap (D_Pos 14) := fun x hx => by
  have hp := fun k : Fin 14 => (differentiable_coord k).differentiableAt (x := x)
  have hB : DifferentiableAt ℝ (smBosonicMap ∘ fun y : Fin 14 → ℝ => fun i : Fin 5 => y ⟨i.1, by omega⟩) x :=
    (smBosonicMap_differentiableAt (fun i => hx ⟨i.1, by omega⟩)).comp x proj5CLM.differentiableAt
  refine (differentiableAt_pi.mpr fun j => ?_).differentiableWithinAt
  dsimp [smCombinedMap]; split_ifs with h7 h16 h20 h20eq
  · exact (differentiableAt_pi.mp hB) ⟨j.1, by omega⟩
  · exact differentiableAt_div_const_real (((hp ⟨j.1 - 2, by omega⟩).pow 2).mul ((hp 3).pow 2)) 2
  · exact (hp ⟨j.1 - 11, by omega⟩).pow 2
  · exact hp 4
  · exact (hp ⟨j.1 - 12, by omega⟩).pow 2
private lemma smCombinedProj14_hasStrictFDerivAt_ones :
    HasStrictFDerivAt (smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap) smCombinedDeriv14 (fun _ : Fin 14 => (1 : ℝ)) := by
  let x₀ : Fin 14 → ℝ := fun _ => 1
  have hsq : ∀ j : Fin 14, HasStrictFDerivAt (fun x : Fin 14 → ℝ => x j ^ 2) ((2 : ℝ) • ContinuousLinearMap.proj j) x₀ :=
    fun j => by simpa [x₀] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 => ℝ) j).hasStrictFDerivAt (x := x₀)).pow 2
  refine hasStrictFDerivAt_pi.mpr fun i => ?_; by_cases h5 : i.1 < 5
  · have hcomp := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) ⟨i.1, h5⟩).hasStrictFDerivAt.comp
        (proj5CLM x₀) smBosonicProj5_hasStrictFDerivAt_ones).comp x₀ (proj5CLM.hasStrictFDerivAt (x := x₀)))
    refine hasStrictFDerivAt_congr_fun_clm hcomp (fun x => (fun k : Fin 5 => by
      fin_cases k <;> simp [smCombinedProj14, smBosonicProj5, testedProj, smCombinedMap, proj5CLM] :
        ∀ k : Fin 5, (smBosonicProj5 ∘ testedProj 7 1 ∘ smBosonicMap) (proj5CLM x) k =
          (smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap) x ⟨k.1, by omega⟩) ⟨i.1, h5⟩) (fun v => by simp [h5])
  · refine hasStrictFDerivAt_congr_fun_clm (((hsq i).mul (hsq 3)).mul_const (2 : ℝ)⁻¹) (fun x => by
      have ⟨hlt1, hne4, hlt2, hlt3⟩ : ¬ i.1 < 4 ∧ ¬ i.1 = 4 ∧ ¬ i.1 + 2 < 7 ∧ i.1 + 2 < 16 := by omega
      simp [smCombinedProj14, testedProj, smCombinedMap, hlt1, hne4, hlt2, hlt3, div_eq_mul_inv]) (fun v => by simp [h5, x₀])
private lemma smCombinedDeriv14_inj : Function.Injective smCombinedDeriv14 := by
  intro u v huv; set w := u - v
  have heq : ∀ i : Fin 14, smCombinedDeriv14 w i = 0 := fun i => by rw [map_sub, huv, sub_self]; rfl
  have hw5 : proj5CLM w = 0 := smBosonicDeriv5_inj <| funext fun k => by simpa [smCombinedDeriv14, k.isLt] using heq ⟨k.1, by omega⟩
  have hw3 : w 3 = 0 := by simpa [proj5CLM] using congrFun hw5 3
  funext i; apply sub_eq_zero.mp; change w i = 0
  by_cases h5 : i.1 < 5
  · simpa [proj5CLM] using congrFun hw5 ⟨i.1, h5⟩
  · have hi := heq i; simp [smCombinedDeriv14, h5] at hi; linarith
private lemma smCombinedJac14_rank : Matrix.rank smCombinedJac14 = 14 := by
  have heq := (clm_eq_mulVecLin smCombinedDeriv14).symm
  rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (fun u v h => smCombinedDeriv14_inj (by rw [← heq]; exact h)),
    Module.finrank_fin_fun]

/-- Explicit PDG-compatible 14-parameter witness joining `smBosonicWitness` and `smYukawaWitness9`. -/
def smCombinedWitness : Fin 14 → ℝ := fun i =>
  if h : i.1 < 5 then smBosonicWitness ⟨i.1, h⟩ else smYukawaWitness9 ⟨i.1 - 4, by omega⟩
theorem smCombinedWitness_in_domain_and_pdg :
    smCombinedWitness ∈ D_Pos 14 ∧
      InPDGBosonicBox (fun j : Fin 8 => if h : j.1 < 7 then smCombinedMap smCombinedWitness ⟨j.1, by omega⟩ else smCombinedMap smCombinedWitness 20) ∧
      InPDGChargedFermionMassBox (fun i : Fin 9 => smCombinedMap smCombinedWitness ⟨i.1 + 7, by omega⟩) := by
  have ⟨hbD, hbBox⟩ := smBosonicWitness_in_domain_and_pdg; have ⟨hyD, hyBox⟩ := smYukawaWitness9_in_domain_and_pdg
  refine ⟨fun i => by dsimp [smCombinedWitness]; split_ifs with h; exact hbD ⟨i.1, h⟩; exact hyD ⟨i.1 - 4, by omega⟩, ?_, ?_⟩
  · have hEq : (fun j : Fin 8 => if h : j.1 < 7 then smCombinedMap smCombinedWitness ⟨j.1, by omega⟩ else smCombinedMap smCombinedWitness 20) =
        smBosonicMap smBosonicWitness := funext fun j => by
      by_cases h : j.1 < 7
      · simp [smCombinedMap, h, show (fun i : Fin 5 => smCombinedWitness ⟨i.1, by omega⟩) = smBosonicWitness from funext fun i => by simp [smCombinedWitness, i.isLt]]
      · have hj : j = 7 := Fin.ext (by omega); subst hj; simp [smCombinedMap, smCombinedWitness, smBosonicMap]
    rwa [hEq]
  · have hEq : (fun i : Fin 9 => smCombinedMap smCombinedWitness ⟨i.1 + 7, by omega⟩) =
        (fun i : Fin 9 => smYukawaMap 9 smYukawaWitness9 ⟨i.1 + 1, by omega⟩) := funext fun i => by
      have ⟨h7, h16, h10, h0, hge⟩ : ¬ i.1 + 7 < 7 ∧ i.1 + 7 < 16 ∧ i.1 + 1 < 10 ∧ ¬ i.1 + 1 = 0 ∧ ¬ i.1 + 7 - 2 < 5 := by omega
      have hv : smCombinedWitness 3 = smYukawaWitness9 0 := by simp [smCombinedWitness, smBosonicWitness, smYukawaWitness9]
      have hy : smCombinedWitness ⟨i.1 + 7 - 2, by omega⟩ = smYukawaWitness9 ⟨i.1 + 1, h10⟩ := by simp only [smCombinedWitness, hge, ↓reduceDIte]; rfl
      simp only [smCombinedMap, smYukawaMap, h7, h16, h0, h10, ↓reduceDIte, hv, hy]
    rwa [hEq]

/-- **Combined Bosonic + Charged-Fermion SM Theorem (`Obs (20 + 6)`):** via `matrix_rank_le_paramsOn`,
`paramsOn = 14`, `testedPredictionsOn = 6`, `futurePredictionsOn = 6`, `predictionsOn = 12`, `volume = 0`. -/
theorem smCombined_exact_counts :
    paramsOn smCombinedMap (D_Pos 14) = 14 ∧ testedParamsOn 20 6 smCombinedMap (D_Pos 14) = 14 ∧
      testedPredictionsOn 20 6 smCombinedMap (D_Pos 14) = 6 ∧ futurePredictionsOn 20 6 smCombinedMap (D_Pos 14) = 6 ∧
      predictionsOn smCombinedMap (D_Pos 14) = 12 ∧ volume ((testedProj 20 6 ∘ smCombinedMap) '' D_Pos 14) = 0 ∧
      volume (smCombinedMap '' D_Pos 14) = 0 := by
  have hup := paramsOn_le_of_factorOn smCombinedMap smCombinedMap_differentiableOn id fun _ hx => hx
  have hsd := smCombinedProj14_hasStrictFDerivAt_ones; rw [clm_eq_mulVecLin smCombinedDeriv14] at hsd
  have hrank := matrix_rank_le_paramsOn hsd ((isOpen_D_Pos 14).mem_nhds fun _ => zero_lt_one)
  rw [show Matrix.of (fun i j => smCombinedDeriv14 (Pi.single j 1) i) = smCombinedJac14 from rfl, smCombinedJac14_rank] at hrank
  have hlow : 14 ≤ testedParamsOn 20 6 smCombinedMap (D_Pos 14) :=
    hrank.trans (by unfold paramsOn testedParamsOn; rw [image_comp]
                    exact paramDim_image_le _ (differentiable_pi.mpr fun i => by dsimp [smCombinedProj14]; split_ifs <;> exact differentiable_coord _))
  exact exact_tested_future_of_bounds (m := 20) (k := 6) (r := 14) (by decide) hup hlow

/-- 18-input SM Bosonic + Charged-Fermion + CKM First-Row observable map into `Obs (24 + 6)`. -/
def smWithCkmMap (x : (Fin 14 → ℝ) × (Fin 4 → ℝ)) : Obs (24 + 6) := fun j =>
  if h20 : j.1 < 20 then smCombinedMap x.1 ⟨j.1, by omega⟩
  else if h24 : j.1 < 24 then ckmFirstRowMap x.2 ⟨j.1 - 20, by omega⟩ else smCombinedMap x.1 ⟨j.1 - 4, by omega⟩

/-- **18-Input SM Product Theorem (`Obs (24 + 6)`):** via `paramDim_prod_le`,
`paramsOn = 17`, `testedPredictionsOn = 7`, `futurePredictionsOn = 6`, `predictionsOn = 13`, `volume = 0`. -/
theorem smWithCkm_exact_counts :
    paramsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 17 ∧ testedParamsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 17 ∧
      testedPredictionsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 7 ∧ futurePredictionsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 6 ∧
      predictionsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 13 ∧ volume ((testedProj 24 6 ∘ smWithCkmMap) '' (D_Pos 14 ×ˢ D_CKM)) = 0 ∧
      volume (smWithCkmMap '' (D_Pos 14 ×ˢ D_CKM)) = 0 := by
  let perm : Obs (26 + 4) → Obs (24 + 6) := fun y j =>
    if h20 : j.1 < 20 then y ⟨j.1, by omega⟩ else if h24 : j.1 < 24 then y ⟨j.1 + 6, by omega⟩ else y ⟨j.1 - 4, by omega⟩
  let Sprod : Set (Obs (26 + 4)) := {y | (fun i : Fin 26 => y (Fin.castAdd 4 i), fun j : Fin 4 => y (Fin.natAdd 26 j)) ∈
    (smCombinedMap '' D_Pos 14) ×ˢ (ckmFirstRowMap '' D_CKM)}
  have hsub : smWithCkmMap '' (D_Pos 14 ×ˢ D_CKM) ⊆ perm '' Sprod := by
    rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
    let y : Obs (26 + 4) := fun k => if h : k.1 < 26 then smCombinedMap x1 ⟨k.1, h⟩ else ckmFirstRowMap x2 ⟨k.1 - 26, by omega⟩
    refine ⟨y, ⟨⟨x1, hx1, funext fun i => by simp [y, i.isLt]⟩, ⟨x2, hx2, funext fun j => by
      simp only [y, Fin.natAdd, show ¬ (26 + j.1 < 26) by omega, ↓reduceDIte, show 26 + j.1 - 26 = j.1 by omega]⟩⟩, funext fun j => ?_⟩
    dsimp [perm, smWithCkmMap]; split_ifs with h20 h24
    · simp [y, show j.1 < 26 by omega]
    · simp only [y, show ¬ (j.1 + 6 < 26) by omega, ↓reduceDIte, show j.1 + 6 - 26 = j.1 - 20 by omega]
    · simp [y, show j.1 - 4 < 26 by omega]
  have hup : paramsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) ≤ 17 :=
    calc paramsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) ≤ paramDim (perm '' Sprod) := paramDim_mono hsub
      _ ≤ paramDim Sprod := paramDim_image_le Sprod (differentiable_pi.mpr fun j => by dsimp [perm]; split_ifs <;> exact differentiable_coord _)
      _ ≤ paramsOn smCombinedMap (D_Pos 14) + paramsOn ckmFirstRowMap D_CKM := paramDim_prod_le _ _
      _ = 17 := by rw [smCombined_exact_counts.1, ckmFirstRow_exact_counts.1]
  have hnhds14 := (smCombinedProj14_hasStrictFDerivAt_ones.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp smCombinedDeriv14_inj))) ▸
    image_mem_map ((isOpen_D_Pos 14).mem_nhds fun _ => zero_lt_one)
  let π17 : Obs 24 → Obs 17 := fun y i =>
    if h14 : i.1 < 14 then smCombinedProj14 (fun k : Fin 20 => y ⟨k.1, by omega⟩) ⟨i.1, h14⟩ else y ⟨i.1 + 7, by omega⟩
  let split17 : Obs 17 → Obs 14 × Obs 3 := fun z => (fun i => z ⟨i.1, by omega⟩, fun j => z ⟨j.1 + 14, by omega⟩)
  let P17 : Set (Obs 14 × Obs 3) := ((smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap) '' D_Pos 14) ×ˢ
    ((fun y : Obs 4 => fun i : Fin 3 => y (![(1 : Fin 4), 2, 3] i)) '' (ckmFirstRowMap '' D_CKM))
  let z0 : Obs 17 := fun i => if h14 : i.1 < 14 then (smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap) (fun _ => 1) ⟨i.1, h14⟩
    else (![5 / 100, 1 / 10000, 2 / 1000] : Obs 3) ⟨i.1 - 14, by omega⟩
  have hprodNhds : split17 ⁻¹' P17 ∈ 𝓝 z0 := by
    refine ((continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)).continuousAt.preimage_mem_nhds ?_
    have hz0 : (fun i : Fin 14 => z0 ⟨i.1, by omega⟩, fun j : Fin 3 => z0 ⟨j.1 + 14, by omega⟩) =
        ((smCombinedProj14 ∘ testedProj 20 6 ∘ smCombinedMap) (fun _ => 1), ![5 / 100, 1 / 10000, 2 / 1000]) := by
      ext i; simp [z0, i.isLt]; simp [z0, show ¬ i.1 + 14 < 14 by omega]
    rw [hz0, nhds_prod_eq]; exact prod_mem_prod hnhds14 ckm_proj3_mem_nhds
  have hsub17 : split17 ⁻¹' P17 ⊆ π17 '' ((testedProj 24 6 ∘ smWithCkmMap) '' (D_Pos 14 ×ˢ D_CKM)) := by
    rintro z ⟨⟨x1, hx1, h1⟩, ⟨_, ⟨x2, hx2, rfl⟩, h2⟩⟩
    refine ⟨testedProj 24 6 (smWithCkmMap (x1, x2)), ⟨(x1, x2), ⟨hx1, hx2⟩, rfl⟩, funext fun i => ?_⟩
    by_cases h14 : i.1 < 14
    · have ⟨h20a, h20b⟩ : i.1 < 20 ∧ i.1 + 2 < 20 := by omega
      simpa [π17, smCombinedProj14, testedProj, smWithCkmMap, split17, h14, h20a, h20b] using congrFun h1 ⟨i.1, h14⟩
    · have hi : i.1 = 14 ∨ i.1 = 15 ∨ i.1 = 16 := by omega
      rcases hi with h | h | h
      · have he : i = 14 := Fin.ext h; subst he; simpa [π17, testedProj, smWithCkmMap, split17] using congrFun h2 0
      · have he : i = 15 := Fin.ext h; subst he; simpa [π17, testedProj, smWithCkmMap, split17] using congrFun h2 1
      · have he : i = 16 := Fin.ext h; subst he; simpa [π17, testedProj, smWithCkmMap, split17] using congrFun h2 2
  have hlow : 17 ≤ testedParamsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) :=
    calc 17 = paramDim (π17 '' ((testedProj 24 6 ∘ smWithCkmMap) '' (D_Pos 14 ×ˢ D_CKM))) :=
          (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hprodNhds hsub17)).symm
      _ ≤ testedParamsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) :=
          paramDim_image_le _ (differentiable_pi.mpr fun i => by dsimp [π17, smCombinedProj14]; split_ifs <;> exact differentiable_coord _)
  exact exact_tested_future_of_bounds (m := 24) (k := 6) (r := 17) (by decide) hup hlow

/-- **Master Standard Model Bosonic + Charged-Fermion + CKM Output-Side Ledger:**
Bundles exact output-side counts and Lebesgue-null outcome sets across all sectors (`6 = 2 + 4`, `6 = 1 + 5`, `12 = 6 + 6`). -/
theorem sm_bosonic_and_yukawa_ledger_master :
    (paramsOn smBosonicMap D_SM_Bosonic = 5 ∧ testedPredictionsOn 7 1 smBosonicMap D_SM_Bosonic = 2 ∧
      futurePredictionsOn 7 1 smBosonicMap D_SM_Bosonic = 1 ∧ predictionsOn smBosonicMap D_SM_Bosonic = 3) ∧
    (paramsOn (smYukawaMap 9) (D_Pos 10) = 10 ∧ testedPredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) = 4 ∧
      futurePredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) = 5 ∧ predictionsOn (smYukawaMap 9) (D_Pos 10) = 9) ∧
    (paramsOn ckmFirstRowMap D_CKM = 3 ∧ testedPredictionsOn 4 0 ckmFirstRowMap D_CKM = 1 ∧
      futurePredictionsOn 4 0 ckmFirstRowMap D_CKM = 0 ∧ predictionsOn ckmFirstRowMap D_CKM = 1) ∧
    (paramsOn smCombinedMap (D_Pos 14) = 14 ∧
      testedPredictionsOn 20 6 smCombinedMap (D_Pos 14) = testedPredictionsOn 7 1 smBosonicMap D_SM_Bosonic + testedPredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) ∧
      futurePredictionsOn 20 6 smCombinedMap (D_Pos 14) = futurePredictionsOn 7 1 smBosonicMap D_SM_Bosonic + futurePredictionsOn 14 5 (smYukawaMap 9) (D_Pos 10) ∧
      predictionsOn smCombinedMap (D_Pos 14) = 12 ∧ volume (smCombinedMap '' D_Pos 14) = 0) ∧
    (paramsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 17 ∧ testedPredictionsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 7 ∧
      futurePredictionsOn 24 6 smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 6 ∧ predictionsOn smWithCkmMap (D_Pos 14 ×ˢ D_CKM) = 13 ∧
      volume (smWithCkmMap '' (D_Pos 14 ×ˢ D_CKM)) = 0) :=
  ⟨⟨smBosonic_exact_counts.1, smBosonic_exact_counts.2.2.1, smBosonic_exact_counts.2.2.2.1, smBosonic_exact_counts.2.2.2.2.1⟩,
    ⟨smYukawaChargedFermions_exact_counts.1, smYukawaChargedFermions_exact_counts.2.2.1, smYukawaChargedFermions_exact_counts.2.2.2.1, smYukawaChargedFermions_exact_counts.2.2.2.2.1⟩,
    ⟨ckmFirstRow_exact_counts.1, ckmFirstRow_exact_counts.2.2.1, ckmFirstRow_exact_counts.2.2.2.1, ckmFirstRow_exact_counts.2.2.2.2.1⟩,
    ⟨smCombined_exact_counts.1, by rw [smCombined_exact_counts.2.2.1, smBosonic_exact_counts.2.2.1, smYukawaChargedFermions_exact_counts.2.2.1],
      by rw [smCombined_exact_counts.2.2.2.1, smBosonic_exact_counts.2.2.2.1, smYukawaChargedFermions_exact_counts.2.2.2.1],
      smCombined_exact_counts.2.2.2.2.1, smCombined_exact_counts.2.2.2.2.2.2⟩,
    ⟨smWithCkm_exact_counts.1, smWithCkm_exact_counts.2.2.1, smWithCkm_exact_counts.2.2.2.1, smWithCkm_exact_counts.2.2.2.2.1, smWithCkm_exact_counts.2.2.2.2.2.2⟩⟩

end
end EverythingIsALie.Foundations.Parameters