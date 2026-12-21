/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Data.ExperimentalBenchmarks
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Cosmology and QCD Axion Output-Side Predictions (Tested vs. Future)

Applies the typed tested-vs-future prediction split (`testedParamsOn`, `testedPredictionsOn`,
`futurePredictionsOn`, `predictionsOn_eq_tested_add_future`) on `Obs (m + k)` to:

1. **Starobinsky `R²` Inflation on `Obs (2 + 1)` (`(A_s, n_s)` tested, `r` future):**
   free `(M, N_e)` (`0` tested + `1` future = `1`, `r = 3 (1 - n_s)²`) and fixed `N_e = 55`
   (`1` tested + `1` future = `2`), with Planck 2018 / BICEP witnesses and explicit `P-ACT-LB`
   (`arXiv:2503.14452`, `n_s = 0.9743 ± 0.0034`, `2σ` window `[0.9675, 0.9811]`) `2–3σ` tension
   for `N_e ∈ [50, 60]`.
2. **Chaotic `φ⁴` Inflation on `Obs (2 + 1)` and `Obs (3 + 0)` (ruled out):**
   free `(λ, N_e)` (`r = (16 / 3)(1 - n_s)`: `0` tested + `1` future on `Obs (2 + 1)`,
   `1` tested + `0` future on `Obs (3 + 0)`, every `n_s ≤ 0.975` forces `r ≥ 2 / 15 > 0.036`)
   and fixed `N_e = 55` (`2` tested + `0` future on `Obs (3 + 0)`).
3. **QCD Axion on `Obs (1 + 2)` (`θ̄` tested, `(m_a, g_{aγγ})` future):**
   1-parameter fixed-`E/N` KSVZ/DFSZ (`1` tested + `1` future = `2`, witness `f_a = 10¹¹ GeV`),
   2-parameter `(f_a, E/N)` generalized band (`1` tested + `0` future = `1`), and 3-parameter
   unconstrained ALP (`0` tested + `0` future = `0`, nonzero volume).
4. **Unconstrained 3-Parameter Slow-Roll Inflation on `Obs (2 + 1)`:**
   `paramsOn = 3`, `0` tested + `0` future = `0`, nonzero volume.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 0. Helper Lemmas -/

private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} := hP.inter hQ
private lemma testedParamsOn_zero {α : Type*} {m : ℕ} (f : α → Obs (m + 0)) (D : Set α) :
    testedParamsOn m 0 f D = paramsOn f D := by
  have h : testedProj m 0 = id := by funext x i; simp [testedProj]
  simp [testedParamsOn, h]
private lemma splitCounts {α : Type*} {m k r rt : ℕ} {f : α → Obs (m + k)} {D : Set α}
    (hf : paramsOn f D = r) (ht : testedParamsOn m k f D = rt) :
    testedPredictionsOn m k f D = m - rt ∧ futurePredictionsOn m k f D = k - (r - rt) ∧
    predictionsOn f D = (m - rt) + (k - (r - rt)) := by
  have ⟨h1, h2⟩ := futurePredictionsOn_eq_of_exact hf ht
  exact ⟨h1, h2, by rw [predictionsOn_eq_tested_add_future m k f D, h1, h2]⟩
private lemma diffProj {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    DifferentiableAt ℝ (fun y : Fin p → ℝ => y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).differentiableAt
private lemma diffMul {p : ℕ} {f g : (Fin p → ℝ) → ℝ} {x : Fin p → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := hf.mul hg
private lemma diffDiv {p : ℕ} {f g : (Fin p → ℝ) → ℝ} {x : Fin p → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x :=
  (hf.mul (hg.inv hgx)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [div_eq_mul_inv])
private lemma diffSq {p : ℕ} {f : (Fin p → ℝ) → ℝ} {x : Fin p → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y) ^ 2) x :=
  (hf.mul hf).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [sq])
private lemma diffCube {p : ℕ} {f : (Fin p → ℝ) → ℝ} {x : Fin p → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y) ^ 3) x :=
  (diffMul (diffSq hf) hf).congr_of_eventuallyEq (Eventually.of_forall fun _ => by ring)
private lemma projCoord1_differentiable {n : ℕ} (j : Fin n) :
    Differentiable ℝ (fun y : Obs n => (fun _ : Fin 1 => y j) : Obs n → Obs 1) := by
  let L : Obs n →L[ℝ] Obs 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j
  rw [show (fun y : Obs n => (fun _ : Fin 1 => y j)) = L by funext y i; rfl]; exact L.differentiable
private lemma testedParamsOn_1_2_eq_zero {α : Type*} {f : α → Obs (1 + 2)} {D : Set α}
    (h0 : ∀ p ∈ D, f p 0 = 0) : testedParamsOn 1 2 f D = 0 := by
  refine Nat.eq_zero_of_le_zero ((paramDim_mono ?_).trans_eq (paramDim_singleton 0))
  rintro _ ⟨p, hp, rfl⟩; rw [mem_singleton_iff]; funext i; fin_cases i; exact h0 p hp
private lemma nhds_pos_obs1 : ({w : Obs 1 | 0 < w 0} : Set (Obs 1)) ∈ 𝓝 (![1] : Obs 1) :=
  (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
private lemma nhds_pos_unit_obs2 :
    ({w : Obs 2 | 0 < w 0 ∧ 0 < w 1 ∧ w 1 < 1} : Set (Obs 2)) ∈ 𝓝 (![1, 1 / 2] : Obs 2) :=
  (isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
    isOpen_and (isOpen_lt continuous_const (continuous_apply 1))
      (isOpen_lt (continuous_apply 1) continuous_const)).mem_nhds (by simp; norm_num)
private lemma id3_eq_vec3 (p : Obs 3) : (![p 0, p 1, p 2] : Obs 3) = p := by
  funext i; fin_cases i <;> rfl

/-! ## 1. Starobinsky `R²` Inflation on `Obs (2 + 1)` -/

/-- Open domain for 2-parameter `(M, N_e)` Starobinsky `R²` inflation: `M > 0, N_e > 2`. -/
def D_Star : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 2 < p 1}

/-- Two-parameter Starobinsky `R²` map `(M, N_e) ↦ (c M² N_e², 1 - 2 / N_e, 12 / N_e²)`. -/
def starobinskyMap (c : ℝ) (p : Fin 2 → ℝ) : Obs (2 + 1) :=
  ![c * (p 0) ^ 2 * (p 1) ^ 2, 1 - 2 / p 1, 12 / (p 1) ^ 2]

/-- Parameter-free Starobinsky plateau curve `r = 3 (1 - n_s)²`. -/
theorem starobinskyMap_plateau_relation (c : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ D_Star) :
    starobinskyMap c p 2 = 3 * (1 - starobinskyMap c p 1) ^ 2 := by
  have h1 : p 1 ≠ 0 := by linarith [hp.2]
  simp only [starobinskyMap, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1]; ring

/-- **Starobinsky `R²` Inflation (Free `(M, N_e)` on `Obs (2 + 1)`):**
`paramsOn = 2`, `testedParamsOn = 2`, `testedPredictionsOn = 0`, `futurePredictionsOn = 1`,
`predictionsOn = 1`, `volume = 0`, and Planck 2018 / BICEP witness at `N_e = 55`. The plateau
relation `r = 3 (1 - n_s)²` (`futurePredictionsOn 2 1 = 1`) is unaffected by `P-ACT-LB`, while the
`N_e ∈ [50, 60]` realization sits in `2–3σ` tension with `P-ACT-LB` (`arXiv:2503.14452`). -/
theorem starobinsky_twoParam_tested_future (c : ℝ) (hc : 0 < c) :
    paramsOn (starobinskyMap c) D_Star = 2 ∧ testedParamsOn 2 1 (starobinskyMap c) D_Star = 2 ∧
    testedPredictionsOn 2 1 (starobinskyMap c) D_Star = 0 ∧
    futurePredictionsOn 2 1 (starobinskyMap c) D_Star = 1 ∧
    predictionsOn (starobinskyMap c) D_Star = 1 ∧ volume (starobinskyMap c '' D_Star) = 0 ∧
    (∃ p ∈ D_Star, p 1 = 55 ∧ starobinskyMap c p 1 = 53 / 55 ∧
      starobinskyMap c p 2 = 12 / 3025 ∧ InPlanck2018Box (starobinskyMap c p)) := by
  have hDiff : DifferentiableOn ℝ (starobinskyMap c) D_Star := fun p hp => by
    have h0 := diffProj (0 : Fin 2) p; have h1 := diffProj (1 : Fin 2) p
    have hp1 : p 1 ≠ 0 := by linarith [hp.2]
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact diffMul ((diffSq h0).const_mul c) (diffSq h1)
    · exact (differentiableAt_const (1 : ℝ)).sub (diffDiv (differentiableAt_const (2 : ℝ)) h1 hp1)
    · exact diffDiv (differentiableAt_const (12 : ℝ)) (diffSq h1) (pow_ne_zero 2 hp1)
  have hSub : {w : Obs 2 | 0 < w 0 ∧ 0 < w 1 ∧ w 1 < 1} ⊆
      (testedProj 2 1 ∘ starobinskyMap c) '' D_Star := by
    intro w ⟨hw0, hw1lo, hw1hi⟩
    set Ne : ℝ := 2 / (1 - w 1); have h1w : 0 < 1 - w 1 := by linarith
    have hNe2 : 2 < Ne := by dsimp [Ne]; rw [lt_div_iff₀ h1w]; linarith
    have hNe0 : 0 < Ne := by linarith
    set M : ℝ := Real.sqrt (w 0 / c) / Ne
    refine ⟨![M, Ne], ⟨div_pos (Real.sqrt_pos.mpr (div_pos hw0 hc)) hNe0, hNe2⟩, ?_⟩
    funext i; fin_cases i
    · change c * M ^ 2 * Ne ^ 2 = w 0
      have hsq : Real.sqrt (w 0 / c) ^ 2 = w 0 / c := Real.sq_sqrt (div_pos hw0 hc).le
      dsimp [M]; rw [div_pow, hsq]; field_simp [hc.ne', hNe0.ne']
    · change 1 - 2 / Ne = w 1; dsimp [Ne]; field_simp [h1w.ne']; ring
  have hTest : testedParamsOn 2 1 (starobinskyMap c) D_Star = 2 :=
    paramDim_eq_of_mem_nhds (Filter.mem_of_superset nhds_pos_unit_obs2 hSub)
  have hPar : paramsOn (starobinskyMap c) D_Star = 2 := by
    have hUp : paramsOn (starobinskyMap c) D_Star ≤ 2 :=
      paramsOn_le_of_factorOn (starobinskyMap c) hDiff id (fun _ hx => hx)
    have hLe := testedParamsOn_le_paramsOn 2 1 (starobinskyMap c) D_Star; omega
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  refine ⟨hPar, hTest, hTP, hFP, hTot, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    ![1, 55], ⟨by norm_num, by norm_num⟩, rfl, by simp [starobinskyMap]; norm_num,
    by simp [starobinskyMap]; norm_num, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [starobinskyMap] <;> first | positivity | norm_num

/-- Open domain for fixed-`N_e` Starobinsky inflation: `M > 0`. -/
def D_StarFixed : Set (Fin 1 → ℝ) := {p | 0 < p 0}

/-- Fixed-`N_e = 55` 1-parameter Starobinsky `R²` map on `Obs (2 + 1)`. -/
def starobinskyFixedMap (c : ℝ) (p : Fin 1 → ℝ) : Obs (2 + 1) :=
  ![c * (p 0) ^ 2 * (55 : ℝ) ^ 2, 1 - 2 / (55 : ℝ), 12 / (55 : ℝ) ^ 2]

/-- **Starobinsky `R²` Inflation (Fixed `N_e = 55` on `Obs (2 + 1)`):**
`paramsOn = 1`, `testedPredictionsOn = 1` (`n_s = 53 / 55`), `futurePredictionsOn = 1`
(`r = 12 / 3025`), `predictionsOn = 2`, Lebesgue-null on `Obs 2` and `Obs 3`, Planck witness. -/
theorem starobinsky_fixedNe_tested_future (c : ℝ) (hc : 0 < c) :
    paramsOn (starobinskyFixedMap c) D_StarFixed = 1 ∧
    testedParamsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1 ∧
    testedPredictionsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1 ∧
    futurePredictionsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1 ∧
    predictionsOn (starobinskyFixedMap c) D_StarFixed = 2 ∧
    volume ((testedProj 2 1 ∘ starobinskyFixedMap c) '' D_StarFixed) = 0 ∧
    volume (starobinskyFixedMap c '' D_StarFixed) = 0 ∧
    (∃ p ∈ D_StarFixed, starobinskyFixedMap c p 1 = 53 / 55 ∧
      starobinskyFixedMap c p 2 = 12 / 3025 ∧ InPlanck2018Box (starobinskyFixedMap c p)) := by
  have hDiff : DifferentiableOn ℝ (starobinskyFixedMap c) D_StarFixed := fun p _ =>
    DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by
      fin_cases i
      · exact ((diffSq (diffProj (0 : Fin 1) p)).const_mul c).mul_const ((55 : ℝ) ^ 2)
      · exact differentiableAt_const _
      · exact differentiableAt_const _)
  have hUp : paramsOn (starobinskyFixedMap c) D_StarFixed ≤ 1 :=
    paramsOn_le_of_factorOn (starobinskyFixedMap c) hDiff id (fun _ hx => hx)
  let π₁ : Obs 2 → Obs 1 := testedProj 1 1
  have hSub : {w : Obs 1 | 0 < w 0} ⊆
      π₁ '' ((testedProj 2 1 ∘ starobinskyFixedMap c) '' D_StarFixed) := by
    intro w hw0; have hw0' : 0 < w 0 := hw0; set M : ℝ := Real.sqrt (w 0 / c) / 55
    refine ⟨testedProj 2 1 (starobinskyFixedMap c ![M]),
      ⟨![M], div_pos (Real.sqrt_pos.mpr (div_pos hw0' hc)) (by norm_num), rfl⟩, ?_⟩
    funext i; fin_cases i; change c * M ^ 2 * (55 : ℝ) ^ 2 = w 0
    have hsq : Real.sqrt (w 0 / c) ^ 2 = w 0 / c := Real.sq_sqrt (div_pos hw0' hc).le
    dsimp [M]; rw [div_pow, hsq]; field_simp [hc.ne']
  have hLow : 1 ≤ testedParamsOn 2 1 (starobinskyFixedMap c) D_StarFixed :=
    calc 1 = paramDim (π₁ '' ((testedProj 2 1 ∘ starobinskyFixedMap c) '' D_StarFixed)) :=
          (paramDim_eq_of_mem_nhds (Filter.mem_of_superset nhds_pos_obs1 hSub)).symm
      _ ≤ testedParamsOn 2 1 (starobinskyFixedMap c) D_StarFixed :=
          paramDim_image_le _ (testedProj_differentiable 1 1)
  have hLe := testedParamsOn_le_paramsOn 2 1 (starobinskyFixedMap c) D_StarFixed
  have hPar : paramsOn (starobinskyFixedMap c) D_StarFixed = 1 := by omega
  have hTest : testedParamsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1 := by omega
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  refine ⟨hPar, hTest, hTP, hFP, hTot,
    volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega),
    ![1], by norm_num [D_StarFixed], by simp [starobinskyFixedMap]; norm_num,
    by simp [starobinskyFixedMap]; norm_num, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [starobinskyFixedMap] <;> first | positivity | norm_num

/-- **Starobinsky `R²` Standard-Reheating Tension with `P-ACT-LB` (`arXiv:2503.14452`):**
`r = 3 (1 - n_s)²` (`futurePredictionsOn 2 1 = 1`) is unaffected, while every `2 < N_e ≤ 60`
(`N_e ∈ [50, 60]`) gives `n_s ≤ 29 / 30 < 0.9675`, exiting `InACTDR6SpectralBox` (`N_e = 55`:
`53 / 55 < 0.9641`, `> 3σ` below `0.9743`; `N_e = 60`: `29 / 30 < 0.9675`, `> 2σ` below `0.9743`). -/
theorem starobinsky_act_dr6_standard_reheating_tension (c M N_e : ℝ) (hlo : 2 < N_e) (hhi : N_e ≤ 60) :
    starobinskyMap c ![M, N_e] 1 ≤ 29 / 30 ∧ starobinskyMap c ![M, N_e] 1 < 9675 / 10000 ∧
    ¬ InACTDR6SpectralBox (starobinskyMap c ![M, N_e]) ∧
    (starobinskyMap c ![M, 55] 1 = 53 / 55 ∧ starobinskyMap c ![M, 55] 1 < 9743 / 10000 - 3 * (34 / 10000)) ∧
    (starobinskyMap c ![M, 60] 1 = 29 / 30 ∧ starobinskyMap c ![M, 60] 1 < 9743 / 10000 - 2 * (34 / 10000)) := by
  have hdiv : (1 / 30 : ℝ) ≤ 2 / N_e := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hns : starobinskyMap c ![M, N_e] 1 ≤ 29 / 30 := by simp [starobinskyMap]; linarith
  exact ⟨hns, by linarith, fun hbox => by linarith [hbox.1],
    ⟨by simp [starobinskyMap]; norm_num, by simp [starobinskyMap]; norm_num⟩,
    ⟨by simp [starobinskyMap]; norm_num, by simp [starobinskyMap]; norm_num⟩⟩

/-- **Large-`N_e` Requirement for Starobinsky `R²` under `P-ACT-LB` (`arXiv:2503.14452`):**
`r = 3 (1 - n_s)²` (`futurePredictionsOn 2 1 = 1`) is unaffected, while `InACTDR6SpectralBox`
(`0.9675 ≤ 1 - 2 / N_e`) forces `800 / 13 ≤ N_e` (`≈ 61.54`), and central `0.9743 ≤ 1 - 2 / N_e`
forces `20000 / 257 ≤ N_e` (`≈ 77.82`, straining standard reheating); `N_e = 78` witnesses nonemptiness. -/
theorem starobinsky_act_dr6_requires_large_Ne (c M : ℝ) :
    (∀ N_e : ℝ, 0 < N_e → InACTDR6SpectralBox (starobinskyMap c ![M, N_e]) → (800 / 13 : ℝ) ≤ N_e) ∧
    (∀ N_e : ℝ, 0 < N_e → (9743 / 10000 : ℝ) ≤ starobinskyMap c ![M, N_e] 1 → (20000 / 257 : ℝ) ≤ N_e) ∧
    (InACTDR6SpectralBox (starobinskyMap c ![M, 78]) ∧ (9743 / 10000 : ℝ) ≤ starobinskyMap c ![M, 78] 1) := by
  refine ⟨fun N_e hpos hbox => ?_, fun N_e hpos hcen => ?_,
    ⟨⟨by simp [starobinskyMap]; norm_num, by simp [starobinskyMap]; norm_num⟩, by simp [starobinskyMap]; norm_num⟩⟩
  · have h1 : (9675 / 10000 : ℝ) ≤ 1 - 2 / N_e := by simpa [starobinskyMap] using hbox.1
    have h2 : 2 / N_e ≤ 325 / 10000 := by linarith
    rw [div_le_iff₀ hpos] at h2; linarith
  · have h1 : (9743 / 10000 : ℝ) ≤ 1 - 2 / N_e := by simpa [starobinskyMap] using hcen
    have h2 : 2 / N_e ≤ 257 / 10000 := by linarith
    rw [div_le_iff₀ hpos] at h2; linarith

/-! ## 2. Chaotic `φ⁴` Inflation on `Obs (2 + 1)` and `Obs (3 + 0)` (Ruled Out) -/

/-- Open domain for 2-parameter `(λ, N_e)` quartic `φ⁴` inflation: `λ > 0, N_e > 3`. -/
def D_Quartic : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 3 < p 1}

/-- Two-parameter chaotic `φ⁴` map `(λ, N_e) ↦ (c λ N_e³, 1 - 3 / N_e, 16 / N_e)`. -/
def quarticMap (c : ℝ) (p : Fin 2 → ℝ) : Obs (2 + 1) :=
  ![c * p 0 * (p 1) ^ 3, 1 - 3 / p 1, 16 / p 1]

/-- Exact linear tensor-to-tilt relation `r = (16 / 3)(1 - n_s)` for chaotic `φ⁴` inflation. -/
theorem quarticMap_linear_relation (c : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ D_Quartic) :
    quarticMap c p 2 = (16 / 3 : ℝ) * (1 - quarticMap c p 1) := by
  have h1 : p 1 ≠ 0 := by linarith [hp.2]
  simp only [quarticMap, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1]; ring

/-- **Chaotic `φ⁴` Inflation (Free `(λ, N_e)` on `Obs (2 + 1)` and `Obs (3 + 0)`):**
`0` tested + `1` future on `Obs (2 + 1)`; `1` tested + `0` future on `Obs (3 + 0)`;
`volume = 0`; every `(λ, N_e)` with `n_s ≤ 0.975` forces `r ≥ 2 / 15 > 0.036`. -/
theorem quartic_twoParam_tested_future_and_falsified (c : ℝ) (hc : 0 < c) :
    paramsOn (quarticMap c) D_Quartic = 2 ∧ testedParamsOn 2 1 (quarticMap c) D_Quartic = 2 ∧
    testedPredictionsOn 2 1 (quarticMap c) D_Quartic = 0 ∧
    futurePredictionsOn 2 1 (quarticMap c) D_Quartic = 1 ∧
    predictionsOn (quarticMap c) D_Quartic = 1 ∧ testedParamsOn 3 0 (quarticMap c) D_Quartic = 2 ∧
    testedPredictionsOn 3 0 (quarticMap c) D_Quartic = 1 ∧
    futurePredictionsOn 3 0 (quarticMap c) D_Quartic = 0 ∧ volume (quarticMap c '' D_Quartic) = 0 ∧
    (∀ p ∈ D_Quartic, quarticMap c p 1 ≤ 975 / 1000 →
      (2 / 15 : ℝ) ≤ quarticMap c p 2 ∧ (36 / 1000 : ℝ) < quarticMap c p 2) ∧
    (∀ p ∈ D_Quartic, ¬ InPlanck2018Box (quarticMap c p)) := by
  have hDiff : DifferentiableOn ℝ (quarticMap c) D_Quartic := fun p hp => by
    have h0 := diffProj (0 : Fin 2) p; have h1 := diffProj (1 : Fin 2) p
    have hp1 : p 1 ≠ 0 := by linarith [hp.2]
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact diffMul (h0.const_mul c) (diffCube h1)
    · exact (differentiableAt_const (1 : ℝ)).sub (diffDiv (differentiableAt_const (3 : ℝ)) h1 hp1)
    · exact diffDiv (differentiableAt_const (16 : ℝ)) h1 hp1
  have hSub : {w : Obs 2 | 0 < w 0 ∧ 0 < w 1 ∧ w 1 < 1} ⊆
      (testedProj 2 1 ∘ quarticMap c) '' D_Quartic := by
    intro w ⟨hw0, hw1lo, hw1hi⟩
    set Ne : ℝ := 3 / (1 - w 1); have h1w : 0 < 1 - w 1 := by linarith
    have hNe3 : 3 < Ne := by dsimp [Ne]; rw [lt_div_iff₀ h1w]; linarith
    have hNe0 : 0 < Ne := by linarith
    set lam : ℝ := w 0 / (c * Ne ^ 3)
    refine ⟨![lam, Ne], ⟨div_pos hw0 (by positivity), hNe3⟩, ?_⟩
    funext i; fin_cases i
    · change c * lam * Ne ^ 3 = w 0; dsimp [lam]; field_simp [hc.ne', hNe0.ne']
    · change 1 - 3 / Ne = w 1; dsimp [Ne]; field_simp [h1w.ne']; ring
  have hTest21 : testedParamsOn 2 1 (quarticMap c) D_Quartic = 2 :=
    paramDim_eq_of_mem_nhds (Filter.mem_of_superset nhds_pos_unit_obs2 hSub)
  have hPar : paramsOn (quarticMap c) D_Quartic = 2 := by
    have hUp : paramsOn (quarticMap c) D_Quartic ≤ 2 :=
      paramsOn_le_of_factorOn (quarticMap c) hDiff id (fun _ hx => hx)
    have hLe := testedParamsOn_le_paramsOn 2 1 (quarticMap c) D_Quartic; omega
  have ⟨hTP21, hFP21, hTot⟩ := splitCounts hPar hTest21
  have hTest30 : testedParamsOn 3 0 (quarticMap c) D_Quartic = 2 := by rw [testedParamsOn_zero, hPar]
  have ⟨hTP30, hFP30, _⟩ := splitCounts (m := 3) (k := 0) hPar hTest30
  have hBound : ∀ p ∈ D_Quartic, quarticMap c p 1 ≤ 975 / 1000 →
      (2 / 15 : ℝ) ≤ quarticMap c p 2 ∧ (36 / 1000 : ℝ) < quarticMap c p 2 := fun p hp hns => by
    have hrel := quarticMap_linear_relation c hp; exact ⟨by linarith, by linarith⟩
  exact ⟨hPar, hTest21, hTP21, hFP21, hTot, hTest30, hTP30, hFP30,
    volume_image_eq_zero_of_predictionsOn_pos (by omega), hBound,
    fun p hp hbox => by linarith [(hBound p hp hbox.2.2.1).2, hbox.2.2.2]⟩

/-- Open domain for fixed-`N_e` quartic `φ⁴` inflation: `λ > 0`. -/
def D_QuarticFixed : Set (Fin 1 → ℝ) := {p | 0 < p 0}

/-- Fixed-`N_e = 55` 1-parameter chaotic `φ⁴` map on `Obs (3 + 0)`. -/
def quarticFixedMap (c : ℝ) (p : Fin 1 → ℝ) : Obs (3 + 0) :=
  ![c * p 0 * (55 : ℝ) ^ 3, 1 - 3 / (55 : ℝ), 16 / (55 : ℝ)]

/-- **Chaotic `φ⁴` Inflation (Fixed `N_e = 55` on `Obs (3 + 0)`):**
`paramsOn = 1`, `testedPredictionsOn 3 0 = 2`, `futurePredictionsOn 3 0 = 0`, `volume = 0`,
ruled out on both `n_s = 52 / 55 < 0.955` and `r = 16 / 55 > 0.036`. -/
theorem quartic_fixedNe_tested_and_falsified (c : ℝ) (hc : 0 < c) :
    paramsOn (quarticFixedMap c) D_QuarticFixed = 1 ∧
    testedParamsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 1 ∧
    testedPredictionsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 2 ∧
    futurePredictionsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 0 ∧
    predictionsOn (quarticFixedMap c) D_QuarticFixed = 2 ∧
    volume (quarticFixedMap c '' D_QuarticFixed) = 0 ∧
    (∀ p ∈ D_QuarticFixed, quarticFixedMap c p 1 = 52 / 55 ∧
      quarticFixedMap c p 1 < 955 / 1000 ∧ quarticFixedMap c p 2 = 16 / 55 ∧
      (36 / 1000 : ℝ) < quarticFixedMap c p 2 ∧ ¬ InPlanck2018Box (quarticFixedMap c p)) := by
  have hDiff : DifferentiableOn ℝ (quarticFixedMap c) D_QuarticFixed := fun p _ =>
    DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by
      fin_cases i
      · exact ((diffProj (0 : Fin 1) p).const_mul c).mul_const ((55 : ℝ) ^ 3)
      · exact differentiableAt_const _
      · exact differentiableAt_const _)
  let π₀ : Obs (3 + 0) → Obs 1 := fun y _ => y 0
  have hSub : {w : Obs 1 | 0 < w 0} ⊆ π₀ '' (quarticFixedMap c '' D_QuarticFixed) := by
    intro w hw0; have hw0' : 0 < w 0 := hw0; set lam : ℝ := w 0 / (c * (55 : ℝ) ^ 3)
    refine ⟨quarticFixedMap c ![lam], ⟨![lam], div_pos hw0' (by positivity), rfl⟩, ?_⟩
    funext i; fin_cases i; change c * lam * (55 : ℝ) ^ 3 = w 0; dsimp [lam]; field_simp [hc.ne']
  have hPar : paramsOn (quarticFixedMap c) D_QuarticFixed = 1 := le_antisymm
    (paramsOn_le_of_factorOn (quarticFixedMap c) hDiff id (fun _ hx => hx))
    (calc 1 = paramDim (π₀ '' (quarticFixedMap c '' D_QuarticFixed)) :=
          (paramDim_eq_of_mem_nhds (Filter.mem_of_superset nhds_pos_obs1 hSub)).symm
      _ ≤ paramsOn (quarticFixedMap c) D_QuarticFixed :=
          paramDim_image_le _ (projCoord1_differentiable (0 : Fin (3 + 0))))
  have hTest : testedParamsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 1 := by
    rw [testedParamsOn_zero, hPar]
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  refine ⟨hPar, hTest, hTP, hFP, hTot, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    fun p _ => ?_⟩
  have hns : quarticFixedMap c p 1 = 52 / 55 := by simp [quarticFixedMap]; norm_num
  have hr : quarticFixedMap c p 2 = 16 / 55 := by simp [quarticFixedMap]
  exact ⟨hns, by rw [hns]; norm_num, hr, by rw [hr]; norm_num, fun hbox => by linarith [hbox.2.2.2]⟩

/-! ## 3. QCD Axion (KSVZ / DFSZ) vs. Generalized Band & Unconstrained ALP on `Obs (1 + 2)` -/

/-- Neutron EDM Strong-CP bound `|θ̄| < 10⁻¹⁰` on `Obs (1 + 2) = (θ̄; m_a, g_{aγγ})`. -/
def InNEDMBox (y : Obs (1 + 2)) : Prop := |y 0| < 1 / (10 ^ 10 : ℝ)

/-- Open domain for 1-parameter (`f_a > 0`) Peccei–Quinn QCD axion models. -/
def D_Axion : Set (Fin 1 → ℝ) := {p | 0 < p 0}

/-- One-parameter fixed-`E/N` Peccei–Quinn QCD axion map `f_a ↦ (0, Λ_QCD² / f_a, c_γ / f_a)`. -/
def pqAxionMap (Λ_sq c_γ : ℝ) (p : Fin 1 → ℝ) : Obs (1 + 2) := ![0, Λ_sq / p 0, c_γ / p 0]

/-- **1-Parameter QCD Axion (KSVZ / DFSZ on `Obs (1 + 2)`):**
`paramsOn = 1`, `testedParamsOn = 0`, `testedPredictionsOn = 1` (`θ̄ = 0` inside nEDM),
`futurePredictionsOn = 1` (`g_{aγγ} = (c_γ / Λ_QCD²) m_a`), `predictionsOn = 2`,
Lebesgue-null on `Obs 1` and `Obs 3`, with explicit witness at `f_a = 10¹¹ GeV`. -/
theorem pqAxion_oneParam_tested_future (Λ_sq c_γ : ℝ) (hΛ : 0 < Λ_sq) :
    paramsOn (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
    testedParamsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 0 ∧
    testedPredictionsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
    futurePredictionsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
    predictionsOn (pqAxionMap Λ_sq c_γ) D_Axion = 2 ∧
    volume ((testedProj 1 2 ∘ pqAxionMap Λ_sq c_γ) '' D_Axion) = 0 ∧
    volume (pqAxionMap Λ_sq c_γ '' D_Axion) = 0 ∧
    (∀ p ∈ D_Axion, pqAxionMap Λ_sq c_γ p 0 = 0 ∧ InNEDMBox (pqAxionMap Λ_sq c_γ p) ∧
      pqAxionMap Λ_sq c_γ p 2 = (c_γ / Λ_sq) * pqAxionMap Λ_sq c_γ p 1) ∧
    (![(10 : ℝ) ^ 11] ∈ D_Axion ∧ InNEDMBox (pqAxionMap Λ_sq c_γ ![(10 : ℝ) ^ 11]) ∧
      0 < pqAxionMap Λ_sq c_γ ![(10 : ℝ) ^ 11] 1 ∧
      pqAxionMap Λ_sq c_γ ![(10 : ℝ) ^ 11] 2 =
        (c_γ / Λ_sq) * pqAxionMap Λ_sq c_γ ![(10 : ℝ) ^ 11] 1) := by
  have hDiff : DifferentiableOn ℝ (pqAxionMap Λ_sq c_γ) D_Axion := fun p hp =>
    DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by
      fin_cases i
      · exact differentiableAt_const 0
      · exact diffDiv (differentiableAt_const Λ_sq) (diffProj (0 : Fin 1) p) hp.ne'
      · exact diffDiv (differentiableAt_const c_γ) (diffProj (0 : Fin 1) p) hp.ne')
  let π_ma : Obs (1 + 2) → Obs 1 := fun y _ => y 1
  have hSub : {w : Obs 1 | 0 < w 0} ⊆ π_ma '' (pqAxionMap Λ_sq c_γ '' D_Axion) := by
    intro w hw0; have hw0' : 0 < w 0 := hw0; set fa : ℝ := Λ_sq / w 0
    refine ⟨pqAxionMap Λ_sq c_γ ![fa], ⟨![fa], div_pos hΛ hw0', rfl⟩, ?_⟩
    funext i; fin_cases i; change Λ_sq / fa = w 0; dsimp [fa]; field_simp [hΛ.ne', hw0'.ne']
  have hPar : paramsOn (pqAxionMap Λ_sq c_γ) D_Axion = 1 := le_antisymm
    (paramsOn_le_of_factorOn (pqAxionMap Λ_sq c_γ) hDiff id (fun _ hx => hx))
    (calc 1 = paramDim (π_ma '' (pqAxionMap Λ_sq c_γ '' D_Axion)) :=
          (paramDim_eq_of_mem_nhds (Filter.mem_of_superset nhds_pos_obs1 hSub)).symm
      _ ≤ paramsOn (pqAxionMap Λ_sq c_γ) D_Axion :=
          paramDim_image_le _ (projCoord1_differentiable (1 : Fin (1 + 2))))
  have hTest : testedParamsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 0 :=
    testedParamsOn_1_2_eq_zero fun _ _ => rfl
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  have hRel : ∀ p ∈ D_Axion, pqAxionMap Λ_sq c_γ p 0 = 0 ∧ InNEDMBox (pqAxionMap Λ_sq c_γ p) ∧
      pqAxionMap Λ_sq c_γ p 2 = (c_γ / Λ_sq) * pqAxionMap Λ_sq c_γ p 1 := fun p hp => by
    have hp0 : p 0 ≠ 0 := hp.ne'
    refine ⟨rfl, by simp [InNEDMBox, pqAxionMap], ?_⟩
    simp only [pqAxionMap, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hΛ.ne', hp0]
  have hWitMem : ![(10 : ℝ) ^ 11] ∈ D_Axion := by simp [D_Axion]
  have hWitRel := hRel _ hWitMem
  exact ⟨hPar, hTest, hTP, hFP, hTot,
    volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega), hRel,
    ⟨hWitMem, hWitRel.2.1, by simp [pqAxionMap]; positivity, hWitRel.2.2⟩⟩

/-- Open domain for 2-parameter `(f_a, E/N)` generalized QCD axion models: `f_a > 0`. -/
def D_AxionBand : Set (Fin 2 → ℝ) := {p | 0 < p 0}

/-- Two-parameter `(f_a, E/N)` generalized QCD axion band map on `Obs (1 + 2)`. -/
def pqAxionBandMap (Λ_sq c_em : ℝ) (p : Fin 2 → ℝ) : Obs (1 + 2) :=
  ![0, Λ_sq / p 0, c_em * (p 1 - 192 / 100) / p 0]

/-- **2-Parameter Generalized QCD Axion Band `(f_a, E/N)` on `Obs (1 + 2)`:**
`paramsOn = 2`, `testedParamsOn = 0`, `testedPredictionsOn = 1` (`θ̄ = 0`),
`futurePredictionsOn = 0`, `predictionsOn = 1`, Lebesgue-null on `Obs 1` and `Obs 3`. -/
theorem pqAxionBand_twoParam_tested_future (Λ_sq c_em : ℝ) (hΛ : 0 < Λ_sq) (hcem : c_em ≠ 0) :
    paramsOn (pqAxionBandMap Λ_sq c_em) D_AxionBand = 2 ∧
    testedParamsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 0 ∧
    testedPredictionsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 1 ∧
    futurePredictionsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 0 ∧
    predictionsOn (pqAxionBandMap Λ_sq c_em) D_AxionBand = 1 ∧
    volume ((testedProj 1 2 ∘ pqAxionBandMap Λ_sq c_em) '' D_AxionBand) = 0 ∧
    volume (pqAxionBandMap Λ_sq c_em '' D_AxionBand) = 0 ∧
    (∀ p ∈ D_AxionBand, pqAxionBandMap Λ_sq c_em p 0 = 0 ∧
      InNEDMBox (pqAxionBandMap Λ_sq c_em p)) := by
  have hDiff : DifferentiableOn ℝ (pqAxionBandMap Λ_sq c_em) D_AxionBand := fun p hp =>
    DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by
      fin_cases i
      · exact differentiableAt_const 0
      · exact diffDiv (differentiableAt_const Λ_sq) (diffProj (0 : Fin 2) p) hp.ne'
      · exact diffDiv (((diffProj (1 : Fin 2) p).sub (differentiableAt_const _)).const_mul c_em)
          (diffProj (0 : Fin 2) p) hp.ne')
  have hSub : {w : Obs 2 | 0 < w 0} ⊆
      futureProj 1 2 '' (pqAxionBandMap Λ_sq c_em '' D_AxionBand) := by
    intro w hw0; have hw0' : 0 < w 0 := hw0
    set fa : ℝ := Λ_sq / w 0; have hfa0 : 0 < fa := div_pos hΛ hw0'
    set en : ℝ := w 1 * fa / c_em + 192 / 100
    refine ⟨pqAxionBandMap Λ_sq c_em ![fa, en], ⟨![fa, en], hfa0, rfl⟩, ?_⟩
    funext i; fin_cases i
    · change Λ_sq / fa = w 0; dsimp [fa]; field_simp [hΛ.ne', hw0'.ne']
    · change c_em * (en - 192 / 100) / fa = w 1; dsimp [en]; field_simp [hcem, hfa0.ne']; ring
  have hNhds : futureProj 1 2 '' (pqAxionBandMap Λ_sq c_em '' D_AxionBand) ∈ 𝓝 (![1, 0] : Obs 2) :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)) hSub
  have hPar : paramsOn (pqAxionBandMap Λ_sq c_em) D_AxionBand = 2 := le_antisymm
    (paramsOn_le_of_factorOn (pqAxionBandMap Λ_sq c_em) hDiff id (fun _ hx => hx))
    (calc 2 = paramDim (futureProj 1 2 '' (pqAxionBandMap Λ_sq c_em '' D_AxionBand)) :=
          (paramDim_eq_of_mem_nhds hNhds).symm
      _ ≤ paramsOn (pqAxionBandMap Λ_sq c_em) D_AxionBand :=
          paramDim_image_le _ (futureProj_differentiable 1 2))
  have hTest : testedParamsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 0 :=
    testedParamsOn_1_2_eq_zero fun _ _ => rfl
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  exact ⟨hPar, hTest, hTP, hFP, hTot,
    volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega),
    fun _ _ => ⟨rfl, by simp [InNEDMBox, pqAxionBandMap]⟩⟩

/-- Open domain for an unconstrained 3-parameter ALP `(θ̄, m_a, g_{aγγ})` on `Obs (1 + 2)`. -/
def D_ALP : Set (Obs (1 + 2)) := {y | -(3 : ℝ) < y 0 ∧ y 0 < 3 ∧ 0 < y 1}

/-- Unconstrained ALP observable map `(θ̄, m_a, g_{aγγ}) ↦ (θ̄, m_a, g_{aγγ})` on `Obs (1 + 2)`. -/
def alpUnconstrainedMap (p : Obs (1 + 2)) : Obs (1 + 2) := ![p 0, p 1, p 2]

/-- **Unconstrained `θ̄` ALP Contrast on `Obs (1 + 2)`:**
`paramsOn = 3`, `testedParamsOn = 1`, `testedPredictionsOn = 0`, `futurePredictionsOn = 0`,
`predictionsOn = 0`, nonzero Lebesgue volume on both `Obs 1` and `Obs 3`. -/
theorem alp_unconstrained_tested_future :
    paramsOn alpUnconstrainedMap D_ALP = 3 ∧ testedParamsOn 1 2 alpUnconstrainedMap D_ALP = 1 ∧
    testedPredictionsOn 1 2 alpUnconstrainedMap D_ALP = 0 ∧
    futurePredictionsOn 1 2 alpUnconstrainedMap D_ALP = 0 ∧
    predictionsOn alpUnconstrainedMap D_ALP = 0 ∧
    volume ((testedProj 1 2 ∘ alpUnconstrainedMap) '' D_ALP) ≠ 0 ∧
    volume (alpUnconstrainedMap '' D_ALP) ≠ 0 := by
  have hImg : alpUnconstrainedMap '' D_ALP = D_ALP := by
    rw [show alpUnconstrainedMap = id from funext id3_eq_vec3, image_id]
  have hNhds : alpUnconstrainedMap '' D_ALP ∈ 𝓝 (![0, 1, 0] : Obs (1 + 2)) := by
    rw [hImg]; exact (isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
      isOpen_and (isOpen_lt (continuous_apply 0) continuous_const)
        (isOpen_lt continuous_const (continuous_apply 1))).mem_nhds (by simp)
  let T : Set (Obs 1) := {w | -(3 : ℝ) < w 0 ∧ w 0 < 3}
  have hNhdsT : (testedProj 1 2 ∘ alpUnconstrainedMap) '' D_ALP ∈ 𝓝 (![0] : Obs 1) :=
    Filter.mem_of_superset ((isOpen_and (isOpen_lt continuous_const (continuous_apply 0))
      (isOpen_lt (continuous_apply 0) continuous_const) : IsOpen T).mem_nhds (by simp))
      fun w ⟨hlo, hhi⟩ => ⟨![w 0, 1, 0], ⟨by simpa using hlo, by simpa using hhi, by simp⟩,
        by funext i; fin_cases i; rfl⟩
  have hPar : paramsOn alpUnconstrainedMap D_ALP = 3 := paramDim_eq_of_mem_nhds hNhds
  have hTest : testedParamsOn 1 2 alpUnconstrainedMap D_ALP = 1 := paramDim_eq_of_mem_nhds hNhdsT
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  exact ⟨hPar, hTest, hTP, hFP, hTot, (Measure.measure_pos_of_mem_nhds volume hNhdsT).ne',
    (Measure.measure_pos_of_mem_nhds volume hNhds).ne'⟩

/-! ## 4. Unconstrained 3-Parameter Slow-Roll Inflation Contrast on `Obs (2 + 1)` -/

/-- Open physical CMB box inside Planck 2018 + BICEP/Keck for unconstrained slow-roll inflation. -/
def D_FreeSlowRoll : Set (Obs (2 + 1)) :=
  {y | 0 < y 0 ∧ (955 / 1000 : ℝ) < y 1 ∧ y 1 < 975 / 1000 ∧ 0 < y 2 ∧ y 2 < 36 / 1000}

/-- Unconstrained 3-parameter slow-roll observable map `(A_s, n_s, r) ↦ (A_s, n_s, r)`. -/
def freeSlowRollMap (p : Obs (2 + 1)) : Obs (2 + 1) := ![p 0, p 1, p 2]

/-- **Unconstrained 3-Parameter Slow-Roll Contrast on `Obs (2 + 1)`:**
`paramsOn = 3`, `testedParamsOn = 2`, `testedPredictionsOn = 0`, `futurePredictionsOn = 0`,
`predictionsOn = 0`, nonzero Lebesgue volume on both `Obs 2` and `Obs 3`. -/
theorem freeSlowRoll_unconstrained_contrast :
    paramsOn freeSlowRollMap D_FreeSlowRoll = 3 ∧
    testedParamsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 2 ∧
    testedPredictionsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 0 ∧
    futurePredictionsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 0 ∧
    predictionsOn freeSlowRollMap D_FreeSlowRoll = 0 ∧
    volume ((testedProj 2 1 ∘ freeSlowRollMap) '' D_FreeSlowRoll) ≠ 0 ∧
    volume (freeSlowRollMap '' D_FreeSlowRoll) ≠ 0 := by
  have hImg : freeSlowRollMap '' D_FreeSlowRoll = D_FreeSlowRoll := by
    rw [show freeSlowRollMap = id from funext id3_eq_vec3, image_id]
  have hp : ∀ i : Fin 3, Continuous (fun y : Obs (2 + 1) => y i) := continuous_apply
  have hNhds : freeSlowRollMap '' D_FreeSlowRoll ∈ 𝓝 (![1, 53 / 55, 12 / 3025] : Obs (2 + 1)) := by
    rw [hImg]; exact (isOpen_and (isOpen_lt continuous_const (hp 0)) <|
      isOpen_and (isOpen_lt continuous_const (hp 1)) <| isOpen_and (isOpen_lt (hp 1) continuous_const) <|
      isOpen_and (isOpen_lt continuous_const (hp 2)) (isOpen_lt (hp 2) continuous_const)).mem_nhds
        (by simp; norm_num)
  let T : Set (Obs 2) := {w | 0 < w 0 ∧ (955 / 1000 : ℝ) < w 1 ∧ w 1 < 975 / 1000}
  have hNhdsT : (testedProj 2 1 ∘ freeSlowRollMap) '' D_FreeSlowRoll ∈ 𝓝 (![1, 53 / 55] : Obs 2) :=
    Filter.mem_of_superset ((isOpen_and (isOpen_lt continuous_const (continuous_apply 0)) <|
      isOpen_and (isOpen_lt continuous_const (continuous_apply 1))
        (isOpen_lt (continuous_apply 1) continuous_const) : IsOpen T).mem_nhds (by simp; norm_num))
      fun w ⟨hw0, hw1lo, hw1hi⟩ => ⟨![w 0, w 1, 12 / 3025],
        ⟨by simpa using hw0, by simpa using hw1lo, by simpa using hw1hi, by simp, by simp; norm_num⟩,
        by funext i; fin_cases i <;> rfl⟩
  have hPar : paramsOn freeSlowRollMap D_FreeSlowRoll = 3 := paramDim_eq_of_mem_nhds hNhds
  have hTest : testedParamsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 2 := paramDim_eq_of_mem_nhds hNhdsT
  have ⟨hTP, hFP, hTot⟩ := splitCounts hPar hTest
  exact ⟨hPar, hTest, hTP, hFP, hTot, (Measure.measure_pos_of_mem_nhds volume hNhdsT).ne',
    (Measure.measure_pos_of_mem_nhds volume hNhds).ne'⟩

/-! ## 5. Master Summary Theorem -/

/-- **Master Cosmology and QCD Axion Tested-vs-Future Prediction Summary:**
Bundles the exact typed `testedPredictionsOn` + `futurePredictionsOn` decomposition across
Starobinsky `R²` inflation, chaotic `φ⁴` inflation, the QCD axion, and unconstrained slow-roll. -/
theorem cosmology_and_axion_predictions_master (c Λ_sq c_γ c_em : ℝ)
    (hc : 0 < c) (hΛ : 0 < Λ_sq) (hcem : c_em ≠ 0) :
    (paramsOn (starobinskyMap c) D_Star = 2 ∧ testedPredictionsOn 2 1 (starobinskyMap c) D_Star = 0 ∧
      futurePredictionsOn 2 1 (starobinskyMap c) D_Star = 1 ∧ volume (starobinskyMap c '' D_Star) = 0 ∧
      paramsOn (starobinskyFixedMap c) D_StarFixed = 1 ∧
      testedPredictionsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1 ∧
      futurePredictionsOn 2 1 (starobinskyFixedMap c) D_StarFixed = 1) ∧
    (paramsOn (quarticMap c) D_Quartic = 2 ∧ testedPredictionsOn 2 1 (quarticMap c) D_Quartic = 0 ∧
      futurePredictionsOn 2 1 (quarticMap c) D_Quartic = 1 ∧
      testedPredictionsOn 3 0 (quarticMap c) D_Quartic = 1 ∧
      futurePredictionsOn 3 0 (quarticMap c) D_Quartic = 0 ∧
      (∀ p ∈ D_Quartic, ¬ InPlanck2018Box (quarticMap c p)) ∧
      paramsOn (quarticFixedMap c) D_QuarticFixed = 1 ∧
      testedPredictionsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 2 ∧
      futurePredictionsOn 3 0 (quarticFixedMap c) D_QuarticFixed = 0) ∧
    (paramsOn (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
      testedPredictionsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
      futurePredictionsOn 1 2 (pqAxionMap Λ_sq c_γ) D_Axion = 1 ∧
      volume (pqAxionMap Λ_sq c_γ '' D_Axion) = 0 ∧
      paramsOn (pqAxionBandMap Λ_sq c_em) D_AxionBand = 2 ∧
      testedPredictionsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 1 ∧
      futurePredictionsOn 1 2 (pqAxionBandMap Λ_sq c_em) D_AxionBand = 0 ∧
      paramsOn alpUnconstrainedMap D_ALP = 3 ∧ testedPredictionsOn 1 2 alpUnconstrainedMap D_ALP = 0 ∧
      futurePredictionsOn 1 2 alpUnconstrainedMap D_ALP = 0 ∧ volume (alpUnconstrainedMap '' D_ALP) ≠ 0) ∧
    (paramsOn freeSlowRollMap D_FreeSlowRoll = 3 ∧
      testedPredictionsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 0 ∧
      futurePredictionsOn 2 1 freeSlowRollMap D_FreeSlowRoll = 0 ∧
      volume (freeSlowRollMap '' D_FreeSlowRoll) ≠ 0) := by
  have hS2 := starobinsky_twoParam_tested_future c hc; have hS1 := starobinsky_fixedNe_tested_future c hc
  have hQ2 := quartic_twoParam_tested_future_and_falsified c hc; have hQ1 := quartic_fixedNe_tested_and_falsified c hc
  have hA1 := pqAxion_oneParam_tested_future Λ_sq c_γ hΛ; have hA2 := pqAxionBand_twoParam_tested_future Λ_sq c_em hΛ hcem
  have hA3 := alp_unconstrained_tested_future; have hSR := freeSlowRoll_unconstrained_contrast
  exact ⟨⟨hS2.1, hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2.2.1, hS1.1, hS1.2.2.1, hS1.2.2.2.1⟩,
    ⟨hQ2.1, hQ2.2.2.1, hQ2.2.2.2.1, hQ2.2.2.2.2.2.2.1, hQ2.2.2.2.2.2.2.2.1,
      hQ2.2.2.2.2.2.2.2.2.2.2, hQ1.1, hQ1.2.2.1, hQ1.2.2.2.1⟩,
    ⟨hA1.1, hA1.2.2.1, hA1.2.2.2.1, hA1.2.2.2.2.2.2.1, hA2.1, hA2.2.2.1, hA2.2.2.2.1,
      hA3.1, hA3.2.2.1, hA3.2.2.2.1, hA3.2.2.2.2.2.2⟩,
    ⟨hSR.1, hSR.2.2.1, hSR.2.2.2.1, hSR.2.2.2.2.2.2⟩⟩

end
end EverythingIsALie.Foundations.Parameters