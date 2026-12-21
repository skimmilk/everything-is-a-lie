/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Data.PDG2024

/-!
# Exact Forward Observable Map and Sound-and-Complete Rational Box-Fit Solver

Provides the analytical and decidable-algebraic core for automated 4D gauge-unification search:

1. **Fixed-Threshold Tested + Future Observable Map (`gutObsWithScale`):**
   Under an explicit fixed BSM threshold assumption (`M_BSM = M_Z`), maps `(α_G⁻¹, t) ∈ ℝ²` to
   `(α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z), t) ∈ Obs (3 + 1)`, pairing the three tested inverse
   couplings at `M_Z` with the unification scale `t = (2π)⁻¹ ln(M_G / M_Z)` (governing dim-6
   gauge-boson-exchange proton decay `M_X`, not dim-5 colored-Higgsino exchange). Proves exact
   `paramsOn = 2`, `testedParamsOn = 2`, `testedPredictionsOn = 1`, `futurePredictionsOn = 1`,
   `predictionsOn = 2`, and measure-zero outcome sets on both tested and full spaces.
2. **Exact Rational Linear-Inequality Interval Solver (`solveLinSystem`):**
   Tightens a closed rational interval `[t_min, t_max]` by a finite list of rational inequalities
   `c ≤ s * t`, with an exact iff characterization over `ℝ`.
3. **Sound-and-Complete Box-Fit Solver with Explicit 1-Loop Theory-Error Budget:**
   `GaugeObsBox.widen` incorporates an explicit 1-loop RG truncation tolerance `theoryErr`
   (e.g. `oneLoopTheoryErr = (1/2, 1/2, 1/2)`). `fitsGaugeBoxWithScale` and `fitsGaugeBoxWithErr`
   perform exact Fourier–Motzkin elimination of `α_G⁻¹` over `ℚ`, with proved soundness (real
   witness + certified future prediction intervals `[t_lo, t_hi]` and `[aG_lo, aG_hi]`) and
   completeness (exact falsification when returning `none`).
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Foundations.Parameters

/-! ### 1. Fixed-Threshold Forward Map & Tested + Future Prediction Counts -/

/-- Real-valued beta-coefficient vector `(b₁, b₂, b₃) : Fin 3 → ℝ` from a rational triple. -/
def bVec (b : ℚ × ℚ × ℚ) : Fin 3 → ℝ := ![(b.1 : ℝ), (b.2.1 : ℝ), (b.2.2 : ℝ)]

/-- Tested 3-observable 1-loop fixed-threshold (`M_BSM = M_Z`) gauge-unification forward map. -/
def gutObsMap (b : ℚ × ℚ × ℚ) : (Fin 2 → ℝ) → Obs 3 := gut (bVec b)

/-- Extended `3 + 1` fixed-threshold (`M_BSM = M_Z`) forward observable map
`(α_G⁻¹, t) ↦ (α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z), t)`. -/
def gutObsWithScale (b : ℚ × ℚ × ℚ) : (Fin 2 → ℝ) → Obs (3 + 1) :=
  fun x => ![x 0 + (b.1 : ℝ) * x 1, x 0 + (b.2.1 : ℝ) * x 1, x 0 + (b.2.2 : ℝ) * x 1, x 1]

/-- Closed physical parameter window `α_G⁻¹ ≥ aG_min` and `t_min ≤ t ≤ t_max`
(`t_min` is the dim-6 gauge-boson-exchange proton-decay floor; `t_max` is sub-Planckian). -/
def physicalWindow (aG_min t_min t_max : ℚ) : Set (Fin 2 → ℝ) :=
  {x | (aG_min : ℝ) ≤ x 0 ∧ (t_min : ℝ) ≤ x 1 ∧ x 1 ≤ (t_max : ℝ)}

/-- Any nontrivial physical window (`t_min < t_max`) contains a neighborhood of an interior point. -/
theorem physicalWindow_exists_nhds {aG_min t_min t_max : ℚ} (ht : t_min < t_max) :
    ∃ x₀ : Fin 2 → ℝ, physicalWindow aG_min t_min t_max ∈ 𝓝 x₀ := by
  have htR : (t_min : ℝ) < (t_max : ℝ) := by exact_mod_cast ht
  let x₀ : Fin 2 → ℝ := ![(aG_min : ℝ) + 1, ((t_min : ℝ) + (t_max : ℝ)) / 2]
  let ε : ℝ := min 1 (((t_max : ℝ) - (t_min : ℝ)) / 2)
  have hε : 0 < ε := lt_min zero_lt_one (by linarith)
  refine ⟨x₀, Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hε) fun x hx => ?_⟩
  have h0 := abs_lt.mp (by
    simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ 0).trans_lt (Metric.mem_ball.mp hx))
  have h1 := abs_lt.mp (by
    simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ 1).trans_lt (Metric.mem_ball.mp hx))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ ((t_max : ℝ) - (t_min : ℝ)) / 2 := min_le_right _ _
  dsimp [x₀] at h0 h1
  exact ⟨by linarith, by linarith, by linarith⟩

theorem gutObsWithScale_testedProj (b : ℚ × ℚ × ℚ) :
    testedProj 3 1 ∘ gutObsWithScale b = gutObsMap b := by
  funext x i; fin_cases i <;> rfl

/-- Continuous linear map underlying `gutObsWithScale b`. -/
noncomputable def gutObsWithScaleCLM (b : ℚ × ℚ × ℚ) : (Fin 2 → ℝ) →L[ℝ] Obs (3 + 1) :=
  ContinuousLinearMap.pi fun i => match i with
    | ⟨0, _⟩ => ContinuousLinearMap.proj 0 + (b.1 : ℝ) • ContinuousLinearMap.proj 1
    | ⟨1, _⟩ => ContinuousLinearMap.proj 0 + (b.2.1 : ℝ) • ContinuousLinearMap.proj 1
    | ⟨2, _⟩ => ContinuousLinearMap.proj 0 + (b.2.2 : ℝ) • ContinuousLinearMap.proj 1
    | ⟨3, _⟩ => ContinuousLinearMap.proj 1

theorem gutObsWithScale_differentiable (b : ℚ × ℚ × ℚ) : Differentiable ℝ (gutObsWithScale b) := by
  have heq : gutObsWithScale b = gutObsWithScaleCLM b := by
    funext x i; fin_cases i <;> simp [gutObsWithScale, gutObsWithScaleCLM]
  rw [heq]; exact (gutObsWithScaleCLM b).differentiable

/-- Continuous linear map underlying `gutObsMap b`. -/
noncomputable def gutObsMapCLM (b : ℚ × ℚ × ℚ) : (Fin 2 → ℝ) →L[ℝ] Obs 3 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj 0 + bVec b i • ContinuousLinearMap.proj 1

theorem gutObsMap_eq_clm (b : ℚ × ℚ × ℚ) : gutObsMap b = gutObsMapCLM b := by
  funext x i; simp [gutObsMap, gut, gutObsMapCLM]

private lemma eq_of_lin_diff {p q : ℚ} {a b c d : ℝ} (hpq : p ≠ q)
    (h1 : a + (p : ℝ) * b = c + (p : ℝ) * d) (h2 : a + (q : ℝ) * b = c + (q : ℝ) * d) :
    b = d := by
  have hR : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((p : ℝ) - (q : ℝ)) * (b - d) = 0 by
    linarith)).resolve_left hR)

/-- Any non-degenerate beta triple `(b₁, b₂, b₃)` makes `gutObsMapCLM b` injective, hence rank 2. -/
theorem gutObsMapCLM_injective {b : ℚ × ℚ × ℚ}
    (hnondeg : b.1 ≠ b.2.1 ∨ b.2.1 ≠ b.2.2 ∨ b.1 ≠ b.2.2) :
    Function.Injective (gutObsMapCLM b) := by
  intro x y hxy
  have h0 : x 0 + (b.1 : ℝ) * x 1 = y 0 + (b.1 : ℝ) * y 1 := by
    simpa [gutObsMapCLM, bVec] using congrFun hxy 0
  have h1 : x 0 + (b.2.1 : ℝ) * x 1 = y 0 + (b.2.1 : ℝ) * y 1 := by
    simpa [gutObsMapCLM, bVec] using congrFun hxy 1
  have h2 : x 0 + (b.2.2 : ℝ) * x 1 = y 0 + (b.2.2 : ℝ) * y 1 := by
    simpa [gutObsMapCLM, bVec] using congrFun hxy 2
  have hx1 : x 1 = y 1 := by
    rcases hnondeg with h | h | h
    · exact eq_of_lin_diff h h0 h1
    · exact eq_of_lin_diff h h1 h2
    · exact eq_of_lin_diff h h0 h2
  have hx0 : x 0 = y 0 := by rw [hx1] at h0; linarith
  funext i; fin_cases i <;> assumption

/-- **Exact Tested + Future Prediction Decomposition (Fixed Threshold `M_BSM = M_Z`):**
On any domain `D` containing a neighborhood of a point, every non-degenerate 1-loop gauge theory
has `paramsOn = 2`, `testedParamsOn = 2`, `testedPredictionsOn = 1`, `futurePredictionsOn = 1`,
`predictionsOn = 2`, and Lebesgue measure zero on both the tested and full observable spaces. -/
theorem gutObsWithScale_params_and_predictions {b : ℚ × ℚ × ℚ} {D : Set (Fin 2 → ℝ)}
    (hnondeg : b.1 ≠ b.2.1 ∨ b.2.1 ≠ b.2.2 ∨ b.1 ≠ b.2.2) (hnhds : ∃ x₀, D ∈ 𝓝 x₀) :
    paramsOn (gutObsWithScale b) D = 2 ∧ testedParamsOn 3 1 (gutObsWithScale b) D = 2 ∧
      testedPredictionsOn 3 1 (gutObsWithScale b) D = 1 ∧
      futurePredictionsOn 3 1 (gutObsWithScale b) D = 1 ∧
      predictionsOn (gutObsWithScale b) D = 2 ∧
      volume ((testedProj 3 1 ∘ gutObsWithScale b) '' D) = 0 ∧
      volume (gutObsWithScale b '' D) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hnhds
  have hup : paramsOn (gutObsWithScale b) D ≤ 2 :=
    paramsOn_le_of_factorOn (gutObsWithScale b) (gutObsWithScale_differentiable b).differentiableOn
      id (mapsTo_univ _ _)
  have hlow : 2 ≤ testedParamsOn 3 1 (gutObsWithScale b) D := by
    unfold testedParamsOn paramsOn
    rw [gutObsWithScale_testedProj, gutObsMap_eq_clm]
    have hrank := finrank_range_le_paramDim (gutObsMapCLM b).hasStrictFDerivAt hx₀
    have hfin : Module.finrank ℝ (LinearMap.range ((gutObsMapCLM b : (Fin 2 → ℝ) →L[ℝ] Obs 3) :
        (Fin 2 → ℝ) →ₗ[ℝ] Obs 3)) = 2 := by
      rw [LinearMap.finrank_range_of_inj (gutObsMapCLM_injective hnondeg)]; simp
    omega
  have hle := testedParamsOn_le_paramsOn 3 1 (gutObsWithScale b) D
  have hp : paramsOn (gutObsWithScale b) D = 2 := by omega
  have htp_dim : testedParamsOn 3 1 (gutObsWithScale b) D = 2 := by omega
  obtain ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hp htp_dim
  have htot : predictionsOn (gutObsWithScale b) D = 2 := by
    rw [predictionsOn_eq_tested_add_future 3 1 (gutObsWithScale b) D, htp, hfp]
  exact ⟨hp, htp_dim, htp, hfp, htot,
    volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- Corollary for any nonempty open domain `D ⊆ ℝ²`. -/
theorem gutObsWithScale_params_and_predictions_open {b : ℚ × ℚ × ℚ} {D : Set (Fin 2 → ℝ)}
    (hnondeg : b.1 ≠ b.2.1 ∨ b.2.1 ≠ b.2.2 ∨ b.1 ≠ b.2.2) (hopen : IsOpen D) (hne : D.Nonempty) :
    paramsOn (gutObsWithScale b) D = 2 ∧ testedParamsOn 3 1 (gutObsWithScale b) D = 2 ∧
      testedPredictionsOn 3 1 (gutObsWithScale b) D = 1 ∧
      futurePredictionsOn 3 1 (gutObsWithScale b) D = 1 ∧
      predictionsOn (gutObsWithScale b) D = 2 ∧
      volume ((testedProj 3 1 ∘ gutObsWithScale b) '' D) = 0 ∧
      volume (gutObsWithScale b '' D) = 0 :=
  let ⟨x₀, hx₀⟩ := hne
  gutObsWithScale_params_and_predictions hnondeg ⟨x₀, hopen.mem_nhds hx₀⟩

/-! ### 2. Exact Rational Linear-Inequality Interval Solver -/

/-- Kernel-reducible rational maximum and minimum. -/
def qMax (a b : ℚ) : ℚ := if a ≤ b then b else a
def qMin (a b : ℚ) : ℚ := if a ≤ b then a else b

theorem qMax_eq_max (a b : ℚ) : qMax a b = max a b := by
  unfold qMax; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem qMin_eq_min (a b : ℚ) : qMin a b = min a b := by
  unfold qMin; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Membership of a real number `t` in an optional closed rational interval `some (lo, hi)`. -/
def InOptInterval (iv : Option (ℚ × ℚ)) (t : ℝ) : Prop :=
  ∃ lo hi : ℚ, iv = some (lo, hi) ∧ (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)

@[simp] private lemma inOptInterval_some (a b : ℚ) (t : ℝ) :
    InOptInterval (some (a, b)) t ↔ (a : ℝ) ≤ t ∧ t ≤ (b : ℝ) := by simp [InOptInterval]

@[simp] private lemma inOptInterval_none (t : ℝ) :
    InOptInterval none t ↔ False := by simp [InOptInterval]

/-- Intersect an optional rational interval `[lo, hi]` with the linear half-line `c ≤ s * t`. -/
def tightenLinIneq (c s : ℚ) (iv : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  match iv with
  | none => none
  | some (lo, hi) =>
    if 0 < s then let lo' := qMax lo (c / s); if lo' ≤ hi then some (lo', hi) else none
    else if s < 0 then let hi' := qMin hi (c / s); if lo ≤ hi' then some (lo, hi') else none
    else if c ≤ 0 then some (lo, hi) else none

theorem tightenLinIneq_le (c s : ℚ) (iv : Option (ℚ × ℚ))
    (hinv : ∀ a b, iv = some (a, b) → a ≤ b) {lo hi : ℚ}
    (h : tightenLinIneq c s iv = some (lo, hi)) : lo ≤ hi := by
  cases iv with
  | none => simp [tightenLinIneq] at h
  | some p =>
    rcases p with ⟨a, b⟩; simp only [tightenLinIneq] at h
    split_ifs at h with hs1 h1 hs2 h2 hc
    · cases h; exact h1
    · cases h; exact h2
    · cases h; exact hinv lo hi rfl

theorem inOptInterval_tightenLinIneq (c s : ℚ) (iv : Option (ℚ × ℚ)) (t : ℝ) :
    InOptInterval (tightenLinIneq c s iv) t ↔ InOptInterval iv t ∧ (c : ℝ) ≤ (s : ℝ) * t := by
  cases iv with
  | none => simp [tightenLinIneq]
  | some p =>
    rcases p with ⟨a, b⟩; simp only [tightenLinIneq]
    by_cases hs1 : 0 < s
    · have hs1R : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      have hdiv : (c : ℝ) ≤ (s : ℝ) * t ↔ ((c / s : ℚ) : ℝ) ≤ t := by
        rw [Rat.cast_div, div_le_iff₀ hs1R, mul_comm]
      by_cases hle : qMax a (c / s) ≤ b
      · simp only [hs1, ↓reduceIte, hle]
        simp only [inOptInterval_some, qMax_eq_max, Rat.cast_max, max_le_iff, hdiv]; tauto
      · simp only [hs1, ↓reduceIte, hle, inOptInterval_none, inOptInterval_some, hdiv,
          false_iff, not_and]
        rintro ⟨ha, hb⟩ hcs
        have hR : ((qMax a (c / s) : ℚ) : ℝ) ≤ (b : ℝ) := by
          rw [qMax_eq_max, Rat.cast_max]; exact max_le (ha.trans hb) (hcs.trans hb)
        exact hle (by exact_mod_cast hR)
    · by_cases hs2 : s < 0
      · have hs2R : (s : ℝ) < (0 : ℝ) := by exact_mod_cast hs2
        have hdiv : (c : ℝ) ≤ (s : ℝ) * t ↔ t ≤ ((c / s : ℚ) : ℝ) := by
          rw [Rat.cast_div, le_div_iff_of_neg hs2R, mul_comm]
        by_cases hle : a ≤ qMin b (c / s)
        · simp only [hs1, hs2, ↓reduceIte, hle]
          simp only [inOptInterval_some, qMin_eq_min, Rat.cast_min, le_min_iff, hdiv]; tauto
        · simp only [hs1, hs2, ↓reduceIte, hle, inOptInterval_none, inOptInterval_some, hdiv,
            false_iff, not_and]
          rintro ⟨ha, hb⟩ hcs
          have hR : (a : ℝ) ≤ ((qMin b (c / s) : ℚ) : ℝ) := by
            rw [qMin_eq_min, Rat.cast_min]; exact le_min (ha.trans hb) (ha.trans hcs)
          exact hle (by exact_mod_cast hR)
      · have hs0 : s = 0 := le_antisymm (not_lt.mp hs1) (not_lt.mp hs2)
        have hcR : (c : ℝ) ≤ (s : ℝ) * t ↔ c ≤ 0 := by rw [hs0]; simp
        by_cases hc : c ≤ 0 <;> simp [hs1, hs2, hc, hcR]

/-- Solve a finite system of rational linear inequalities `c ≤ s * t` on `[t_min, t_max]`. -/
def solveLinSystem (t_min t_max : ℚ) (cs : List (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  cs.foldl (fun iv p => tightenLinIneq p.1 p.2 iv)
    (if t_min ≤ t_max then some (t_min, t_max) else none)

private theorem foldl_tightenLinIneq_le (cs : List (ℚ × ℚ)) (iv : Option (ℚ × ℚ))
    (hinv : ∀ a b, iv = some (a, b) → a ≤ b) {lo hi : ℚ}
    (h : cs.foldl (fun acc p => tightenLinIneq p.1 p.2 acc) iv = some (lo, hi)) : lo ≤ hi := by
  induction cs generalizing iv with
  | nil => exact hinv lo hi h
  | cons p ps ih => exact ih _ (fun a b hab => tightenLinIneq_le p.1 p.2 iv hinv hab) h

private theorem inOptInterval_foldl_tightenLinIneq (cs : List (ℚ × ℚ))
    (iv : Option (ℚ × ℚ)) (t : ℝ) :
    InOptInterval (cs.foldl (fun acc p => tightenLinIneq p.1 p.2 acc) iv) t ↔
      InOptInterval iv t ∧ ∀ p ∈ cs, (p.1 : ℝ) ≤ (p.2 : ℝ) * t := by
  induction cs generalizing iv with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, inOptInterval_tightenLinIneq, List.mem_cons, forall_eq_or_imp]
    tauto

theorem solveLinSystem_le (t_min t_max : ℚ) (cs : List (ℚ × ℚ)) {lo hi : ℚ}
    (h : solveLinSystem t_min t_max cs = some (lo, hi)) : lo ≤ hi := by
  refine foldl_tightenLinIneq_le cs _ (fun a b hab => ?_) h
  split_ifs at hab with htm; cases hab; exact htm

theorem inOptInterval_solveLinSystem (t_min t_max : ℚ) (cs : List (ℚ × ℚ)) (t : ℝ) :
    InOptInterval (solveLinSystem t_min t_max cs) t ↔
      ((t_min : ℝ) ≤ t ∧ t ≤ (t_max : ℝ)) ∧ ∀ p ∈ cs, (p.1 : ℝ) ≤ (p.2 : ℝ) * t := by
  unfold solveLinSystem; rw [inOptInterval_foldl_tightenLinIneq]
  refine and_congr_left fun _ => ?_
  by_cases htm : t_min ≤ t_max
  · simp [htm]
  · simp only [htm, ↓reduceIte, inOptInterval_none, false_iff, not_and]
    intro h1 h2; exact htm (by exact_mod_cast (h1.trans h2))

/-! ### 3. Rational Measurement Box, Explicit Theory Error & Box-Fit Solver -/

/-- Purely structural rational 3-coupling uncertainty box `[lo_i, hi_i]` for `(α₁⁻¹, α₂⁻¹, α₃⁻¹)`. -/
structure GaugeObsBox where
  lo1 : ℚ
  hi1 : ℚ
  lo2 : ℚ
  hi2 : ℚ
  lo3 : ℚ
  hi3 : ℚ
  deriving DecidableEq, Repr

/-- Widen a measurement box by an explicit 1-loop RG truncation theory-error budget
`err = (e₁, e₂, e₃)` (`α_i⁻¹` tolerance `[lo_i - e_i, hi_i + e_i]`). -/
def GaugeObsBox.widen (box : GaugeObsBox) (err : ℚ × ℚ × ℚ) : GaugeObsBox :=
  ⟨box.lo1 - err.1, box.hi1 + err.1, box.lo2 - err.2.1, box.hi2 + err.2.1,
   box.lo3 - err.2.2, box.hi3 + err.2.2⟩

/-- Explicit 1-loop RG truncation theory-error budget (`±0.5` in each `α_i⁻¹`, covering 2-loop
running and electroweak/GUT threshold matching). -/
def oneLoopTheoryErr : ℚ × ℚ × ℚ := (1 / 2, 1 / 2, 1 / 2)

/-- Zero theory-error budget (pure PDG measurement box without added RG truncation margin). -/
def zeroTheoryErr : ℚ × ℚ × ℚ := (0, 0, 0)

/-- Real membership predicate for a `GaugeObsBox`. -/
def GaugeObsBox.MemReal (box : GaugeObsBox) (y : Obs 3) : Prop :=
  ((box.lo1 : ℝ) ≤ y 0 ∧ y 0 ≤ (box.hi1 : ℝ)) ∧
  ((box.lo2 : ℝ) ≤ y 1 ∧ y 1 ≤ (box.hi2 : ℝ)) ∧
  ((box.lo3 : ℝ) ≤ y 2 ∧ y 2 ≤ (box.hi3 : ℝ))

/-- A gauge-coupling box is separated from the diagonal `α₁⁻¹ = α₂⁻¹ = α₃⁻¹` when its three
coordinate intervals share no common point. -/
def GaugeObsBox.IsSeparated (box : GaugeObsBox) : Prop :=
  ¬ (qMax box.lo1 (qMax box.lo2 box.lo3) ≤ qMin box.hi1 (qMin box.hi2 box.hi3))

/-- PDG 2024 `M_Z` inverse gauge-coupling uncertainty box:
`α₁^{GUT -1} ∈ [58.97, 59.07]`, `α₂⁻¹ ∈ [29.55, 29.63]`, `α₃⁻¹ ∈ [8.35, 8.60]`. -/
def pdg2024GaugeBox : GaugeObsBox :=
  ⟨5897 / 100, 5907 / 100, 2955 / 100, 2963 / 100, 835 / 100, 860 / 100⟩

theorem pdg2024GaugeBox_memReal_iff (y : Obs 3) :
    pdg2024GaugeBox.MemReal y ↔ InPDG2024GaugeBoxReal y := by
  unfold GaugeObsBox.MemReal pdg2024GaugeBox InPDG2024GaugeBoxReal; norm_num

theorem pdg2024GaugeBox_isSeparated : pdg2024GaugeBox.IsSeparated := by
  unfold GaugeObsBox.IsSeparated pdg2024GaugeBox; decide +kernel

theorem pdg2024GaugeBox_widen_oneLoop_isSeparated :
    (pdg2024GaugeBox.widen oneLoopTheoryErr).IsSeparated := by
  unfold GaugeObsBox.IsSeparated GaugeObsBox.widen pdg2024GaugeBox oneLoopTheoryErr; decide +kernel

/-- Real feasibility of `(α_G⁻¹, t)` inside the physical window `(aG_min, t_min, t_max)` and
measurement box `box`. -/
def FitsAt (b : ℚ × ℚ × ℚ) (box : GaugeObsBox) (aG_min t_min t_max : ℚ) (aG t : ℝ) : Prop :=
  (aG_min : ℝ) ≤ aG ∧ (t_min : ℝ) ≤ t ∧ t ≤ (t_max : ℝ) ∧ box.MemReal (gutObsMap b ![aG, t])

/-- Any beta triple that fits a separated box is automatically non-degenerate. -/
theorem fitsAt_beta_nondeg_of_separated {b : ℚ × ℚ × ℚ} {box : GaugeObsBox}
    {aG_min t_min t_max : ℚ} {aG t : ℝ} (hsep : box.IsSeparated)
    (hfit : FitsAt b box aG_min t_min t_max aG t) :
    b.1 ≠ b.2.1 ∨ b.2.1 ≠ b.2.2 ∨ b.1 ≠ b.2.2 := by
  by_contra h; push Not at h; rcases h with ⟨h12, h23, _⟩
  rcases hfit with ⟨_, _, _, ⟨⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩⟩⟩
  simp only [gutObsMap, gut, bVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h12, h23] at hl1 hh1 hl2 hh2 hl3 hh3
  have hleR : ((qMax box.lo1 (qMax box.lo2 box.lo3) : ℚ) : ℝ) ≤
      ((qMin box.hi1 (qMin box.hi2 box.hi3) : ℚ) : ℝ) := by
    simp only [qMax_eq_max, qMin_eq_min, Rat.cast_max, Rat.cast_min]
    exact (max_le hl1 (max_le hl2 hl3)).trans (le_min hh1 (le_min hh2 hh3))
  exact hsep (by exact_mod_cast hleR)

/-- The 12 exact Fourier–Motzkin linear inequalities `c ≤ s * t` eliminating `α_G⁻¹`. -/
def gaugeBoxConstraints (b : ℚ × ℚ × ℚ) (box : GaugeObsBox) (aG_min : ℚ) : List (ℚ × ℚ) :=
  let b1 := b.1; let b2 := b.2.1; let b3 := b.2.2
  [ (aG_min - box.hi1, -b1), (aG_min - box.hi2, -b2), (aG_min - box.hi3, -b3),
    (box.lo1 - box.hi1, 0),  (box.lo2 - box.hi2, 0),  (box.lo3 - box.hi3, 0),
    (box.lo1 - box.hi2, b1 - b2), (box.lo2 - box.hi1, b2 - b1),
    (box.lo1 - box.hi3, b1 - b3), (box.lo3 - box.hi1, b3 - b1),
    (box.lo2 - box.hi3, b2 - b3), (box.lo3 - box.hi2, b3 - b2) ]

/-- Endpoint lower and upper bounds on `α_G⁻¹` over `t ∈ [t_lo, t_hi]`. -/
def aGLoOf (b : ℚ × ℚ × ℚ) (box : GaugeObsBox) (aG_min t_lo t_hi : ℚ) : ℚ :=
  qMax aG_min (qMax (qMin (box.lo1 - b.1 * t_lo) (box.lo1 - b.1 * t_hi))
    (qMax (qMin (box.lo2 - b.2.1 * t_lo) (box.lo2 - b.2.1 * t_hi))
          (qMin (box.lo3 - b.2.2 * t_lo) (box.lo3 - b.2.2 * t_hi))))

def aGHiOf (b : ℚ × ℚ × ℚ) (box : GaugeObsBox) (t_lo t_hi : ℚ) : ℚ :=
  qMin (qMax (box.hi1 - b.1 * t_lo) (box.hi1 - b.1 * t_hi))
    (qMin (qMax (box.hi2 - b.2.1 * t_lo) (box.hi2 - b.2.1 * t_hi))
          (qMax (box.hi3 - b.2.2 * t_lo) (box.hi3 - b.2.2 * t_hi)))

/-- Exact rational box-fit decision procedure returning `some (t_lo, t_hi, aG_lo, aG_hi)` iff
a real unifying solution `(α_G⁻¹, t)` exists in `(aG_min, t_min, t_max)`. -/
def fitsGaugeBoxWithScale (b : ℚ × ℚ × ℚ) (box : GaugeObsBox)
    (aG_min t_min t_max : ℚ) : Option (ℚ × ℚ × ℚ × ℚ) :=
  match solveLinSystem t_min t_max (gaugeBoxConstraints b box aG_min) with
  | none => none
  | some (t_lo, t_hi) =>
    some (t_lo, t_hi, aGLoOf b box aG_min t_lo t_hi, aGHiOf b box t_lo t_hi)

/-- Box-fit decision procedure incorporating an explicit 1-loop RG theory-error budget `theoryErr`. -/
def fitsGaugeBoxWithErr (b : ℚ × ℚ × ℚ) (box : GaugeObsBox) (theoryErr : ℚ × ℚ × ℚ)
    (aG_min t_min t_max : ℚ) : Option (ℚ × ℚ × ℚ × ℚ) :=
  fitsGaugeBoxWithScale b (box.widen theoryErr) aG_min t_min t_max

private lemma affine_between_endpoints {c s t_lo t_hi t : ℝ} (hlo : t_lo ≤ t) (hhi : t ≤ t_hi) :
    min (c - s * t_lo) (c - s * t_hi) ≤ c - s * t ∧
      c - s * t ≤ max (c - s * t_lo) (c - s * t_hi) := by
  by_cases hs : 0 ≤ s
  · have h1 := mul_le_mul_of_nonneg_left hlo hs; have h2 := mul_le_mul_of_nonneg_left hhi hs
    exact ⟨(min_le_right _ _).trans (by linarith), (by linarith : c - s * t ≤ c - s * t_lo).trans (le_max_left _ _)⟩
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have h1 := mul_le_mul_of_nonpos_left hlo hs'; have h2 := mul_le_mul_of_nonpos_left hhi hs'
    exact ⟨(min_le_left _ _).trans (by linarith), (by linarith : c - s * t ≤ c - s * t_hi).trans (le_max_right _ _)⟩

private lemma fitsAt_implies_constraints {b : ℚ × ℚ × ℚ} {box : GaugeObsBox}
    {aG_min t_min t_max : ℚ} {aG t : ℝ} (hfit : FitsAt b box aG_min t_min t_max aG t) :
    ((t_min : ℝ) ≤ t ∧ t ≤ (t_max : ℝ)) ∧
      ∀ p ∈ gaugeBoxConstraints b box aG_min, (p.1 : ℝ) ≤ (p.2 : ℝ) * t := by
  rcases hfit with ⟨haG, ht1, ht2, ⟨⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩⟩⟩
  simp only [gutObsMap, gut, bVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hl1 hh1 hl2 hh2 hl3 hh3
  refine ⟨⟨ht1, ht2⟩, fun p hp => ?_⟩
  simp only [gaugeBoxConstraints, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith)

private lemma constraints_implies_exists_aG {b : ℚ × ℚ × ℚ} {box : GaugeObsBox}
    {aG_min t_min t_max : ℚ} {t : ℝ} (ht : (t_min : ℝ) ≤ t ∧ t ≤ (t_max : ℝ))
    (hcs : ∀ p ∈ gaugeBoxConstraints b box aG_min, (p.1 : ℝ) ≤ (p.2 : ℝ) * t) :
    ∃ aG : ℝ, FitsAt b box aG_min t_min t_max aG t := by
  have hmem := hcs
  simp only [gaugeBoxConstraints, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hmem
  rcases hmem with ⟨h01, h02, h03, h11, h22, h33, h12, h21, h13, h31, h23, h32⟩
  push_cast at h01 h02 h03 h11 h22 h33 h12 h21 h13 h31 h23 h32
  let aG : ℝ := max (aG_min : ℝ) (max ((box.lo1 : ℝ) - (b.1 : ℝ) * t)
     (max ((box.lo2 : ℝ) - (b.2.1 : ℝ) * t) ((box.lo3 : ℝ) - (b.2.2 : ℝ) * t)))
  refine ⟨aG, le_max_left _ _, ht.1, ht.2, ?_⟩
  have hlo1 : (box.lo1 : ℝ) - (b.1 : ℝ) * t ≤ aG := (le_max_left _ _).trans (le_max_right _ _)
  have hlo2 : (box.lo2 : ℝ) - (b.2.1 : ℝ) * t ≤ aG :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hlo3 : (box.lo3 : ℝ) - (b.2.2 : ℝ) * t ≤ aG :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hhi1 : aG ≤ (box.hi1 : ℝ) - (b.1 : ℝ) * t :=
    max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hhi2 : aG ≤ (box.hi2 : ℝ) - (b.2.1 : ℝ) * t :=
    max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hhi3 : aG ≤ (box.hi3 : ℝ) - (b.2.2 : ℝ) * t :=
    max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  simp only [GaugeObsBox.MemReal, gutObsMap, gut, bVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Soundness + Certified Future Prediction Intervals:**
`fitsGaugeBoxWithScale = some (t_lo, t_hi, aG_lo, aG_hi)` implies non-degeneracy, existence of a
real solution `(α_G⁻¹, t)`, and that EVERY real solution lies inside `[t_lo, t_hi] × [aG_lo, aG_hi]`. -/
theorem fitsGaugeBoxWithScale_sound {b : ℚ × ℚ × ℚ} {box : GaugeObsBox}
    {aG_min t_min t_max t_lo t_hi aG_lo aG_hi : ℚ}
    (h : fitsGaugeBoxWithScale b box aG_min t_min t_max = some (t_lo, t_hi, aG_lo, aG_hi)) :
    (t_lo ≤ t_hi ∧ aG_lo ≤ aG_hi) ∧
      (∃ aG t : ℝ, FitsAt b box aG_min t_min t_max aG t) ∧
      (∀ aG t : ℝ, FitsAt b box aG_min t_min t_max aG t →
        (t_lo : ℝ) ≤ t ∧ t ≤ (t_hi : ℝ) ∧ (aG_lo : ℝ) ≤ aG ∧ aG ≤ (aG_hi : ℝ)) := by
  unfold fitsGaugeBoxWithScale at h
  cases hsol : solveLinSystem t_min t_max (gaugeBoxConstraints b box aG_min) with
  | none => simp [hsol] at h
  | some iv =>
    rcases iv with ⟨tl, th⟩
    simp only [hsol, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨htl, hth, hal, hah⟩; subst htl; subst hth; subst hal; subst hah
    have htle : tl ≤ th := solveLinSystem_le _ _ _ hsol
    have hbox_all : ∀ aG t : ℝ, FitsAt b box aG_min t_min t_max aG t →
        (tl : ℝ) ≤ t ∧ t ≤ (th : ℝ) ∧
        (aGLoOf b box aG_min tl th : ℝ) ≤ aG ∧ aG ≤ (aGHiOf b box tl th : ℝ) := by
      intro aG t hfit
      have hin := (inOptInterval_solveLinSystem t_min t_max _ t).mpr (fitsAt_implies_constraints hfit)
      rw [hsol, inOptInterval_some] at hin; rcases hin with ⟨htlo, hthi⟩
      rcases hfit with ⟨haGmin, _, _, ⟨⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩⟩⟩
      simp only [gutObsMap, gut, bVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hl1 hh1 hl2 hh2 hl3 hh3
      have ha1 := (affine_between_endpoints (c := (box.lo1 : ℝ)) (s := (b.1 : ℝ)) htlo hthi).1
      have ha2 := (affine_between_endpoints (c := (box.lo2 : ℝ)) (s := (b.2.1 : ℝ)) htlo hthi).1
      have ha3 := (affine_between_endpoints (c := (box.lo3 : ℝ)) (s := (b.2.2 : ℝ)) htlo hthi).1
      have hb1 := (affine_between_endpoints (c := (box.hi1 : ℝ)) (s := (b.1 : ℝ)) htlo hthi).2
      have hb2 := (affine_between_endpoints (c := (box.hi2 : ℝ)) (s := (b.2.1 : ℝ)) htlo hthi).2
      have hb3 := (affine_between_endpoints (c := (box.hi3 : ℝ)) (s := (b.2.2 : ℝ)) htlo hthi).2
      refine ⟨htlo, hthi, ?_, ?_⟩
      · simp only [aGLoOf, qMax_eq_max, qMin_eq_min, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul]
        exact max_le haGmin (max_le (ha1.trans (by linarith))
          (max_le (ha2.trans (by linarith)) (ha3.trans (by linarith))))
      · simp only [aGHiOf, qMax_eq_max, qMin_eq_min, Rat.cast_min, Rat.cast_max, Rat.cast_sub, Rat.cast_mul]
        exact le_min ((by linarith : aG ≤ (box.hi1 : ℝ) - (b.1 : ℝ) * t).trans hb1)
          (le_min ((by linarith : aG ≤ (box.hi2 : ℝ) - (b.2.1 : ℝ) * t).trans hb2)
                  ((by linarith : aG ≤ (box.hi3 : ℝ) - (b.2.2 : ℝ) * t).trans hb3))
    have hex : ∃ aG t : ℝ, FitsAt b box aG_min t_min t_max aG t := by
      have hin0 : InOptInterval (solveLinSystem t_min t_max (gaugeBoxConstraints b box aG_min))
          (tl : ℝ) := ⟨tl, th, hsol, le_rfl, by exact_mod_cast htle⟩
      have ⟨ht0, hcs0⟩ := (inOptInterval_solveLinSystem t_min t_max _ (tl : ℝ)).mp hin0
      obtain ⟨aG0, haG0⟩ := constraints_implies_exists_aG ht0 hcs0
      exact ⟨aG0, (tl : ℝ), haG0⟩
    obtain ⟨aG0, t0, hfit0⟩ := hex
    have h0 := hbox_all aG0 t0 hfit0
    exact ⟨⟨htle, by exact_mod_cast (h0.2.2.1.trans h0.2.2.2)⟩, ⟨aG0, t0, hfit0⟩, hbox_all⟩

/-- **Completeness (Rigorous Falsification):**
`fitsGaugeBoxWithScale = none` implies NO real pair `(α_G⁻¹, t)` in `(aG_min, t_min, t_max)` fits `box`. -/
theorem fitsGaugeBoxWithScale_complete {b : ℚ × ℚ × ℚ} {box : GaugeObsBox}
    {aG_min t_min t_max : ℚ}
    (h : fitsGaugeBoxWithScale b box aG_min t_min t_max = none) :
    ∀ aG t : ℝ, ¬ FitsAt b box aG_min t_min t_max aG t := by
  unfold fitsGaugeBoxWithScale at h
  cases hsol : solveLinSystem t_min t_max (gaugeBoxConstraints b box aG_min) with
  | some iv => simp [hsol] at h
  | none =>
    intro aG t hfit
    have hin := (inOptInterval_solveLinSystem t_min t_max _ t).mpr (fitsAt_implies_constraints hfit)
    rw [hsol] at hin; exact (inOptInterval_none t).mp hin

/-- Combined exact iff characterization of `fitsGaugeBoxWithScale`. -/
theorem fitsGaugeBoxWithScale_isSome_iff (b : ℚ × ℚ × ℚ) (box : GaugeObsBox)
    (aG_min t_min t_max : ℚ) :
    (fitsGaugeBoxWithScale b box aG_min t_min t_max).isSome = true ↔
      ∃ aG t : ℝ, FitsAt b box aG_min t_min t_max aG t := by
  cases h : fitsGaugeBoxWithScale b box aG_min t_min t_max with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact fitsGaugeBoxWithScale_complete h
  | some res =>
    rcases res with ⟨t_lo, t_hi, aG_lo, aG_hi⟩
    simp only [Option.isSome_some, true_iff]
    exact (fitsGaugeBoxWithScale_sound h).2.1

end EverythingIsALie.Foundations.AutomatedTheorySearch
