/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.DataCompatibleA1Witness
import EverythingIsALie.Data.NeutrinoOscillation

/-!
# Complete `C(6, 3) = 20` Three-Zero Majorana Texture No-Go Theorem

Classifies all `C(6, 3) = 20` three-zero symmetric `3 × 3` complex Majorana neutrino mass textures
(Frampton–Glashow–Marfatia 2002; Xing 2004) into 4 exhaustive strata (`10 + 3 + 1 + 6 = 20`) and
proves every texture is incompatible with `MatchesNuFIT60IC24DESI`, `MatchesNuFIT60IC19DESI`,
`MatchesPDG2024NuFIT53DESI`, and their weakened `0 ≤ m₁` envelope `MatchesThreeZeroTestBox`:
1. **Enumeration & `U(1)_L³` Faithfulness:** `10` decoupling, `3` mid-diag paths, `1` zero-diag,
   `6` end-vertex paths; all `7` full-rank candidates have `det = ±2 ≠ 0`, giving `3 ≤ 4` params.
2. **Stratum 1 (`10`):** Decoupling forces `|U_{i 3}|² ∈ {0, 1}` vs. `(0, 0.596]`.
3. **Stratum 2 (`3`):** `M.det = 0` and null vector with `v_w = 0` force `U_{w 1} = 0` even at `m₁ = 0`.
4. **Stratum 3 (`1`):** Unitary rephasing (`det = -2`) gives `2 Tr(M_real⁴) = (Tr M_real²)²` ⇒ `m₃ = m₁ + m₂`.
5. **Stratum 4 (`6`):** Unitary rephasing (`det = 2`) + simultaneous diagonalization gives
   `(μ₀+μ₁)(μ₁+μ₂)(μ₂+μ₀) = -x y² < 0` ⇒ `(μ₀,μ₁,μ₂) = (+m₁,-m₂,+m₃)` ⇒ `m₃(1 - |U_{σ(0) 3}|²) ≤ m₂`.
6. **Sharpness:** Contrasts `20/20` three-zero falsification against viable two-zero `massA1`.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix EverythingIsALie.Data
/-! ### 1. Exact Enumeration of All `C(6, 3) = 20` Three-Zero Textures -/
abbrev ThreeZeroTriple := { t : SymEntry × SymEntry × SymEntry // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }
inductive ThreeZeroStratum where | decoupling | midDiagPath | zeroDiag | endVertexPath
  deriving DecidableEq, Repr
def ThreeZeroTriple.contains (t : ThreeZeroTriple) (e : SymEntry) : Bool :=
  decide (e = t.1.1 ∨ e = t.1.2.1 ∨ e = t.1.2.2)
def threeZeroStratum (t : ThreeZeroTriple) : ThreeZeroStratum :=
  if (t.contains 1 && t.contains 2) || (t.contains 1 && t.contains 4) || (t.contains 2 && t.contains 4) then .decoupling
  else if t.contains 0 && t.contains 3 && t.contains 5 then .zeroDiag
  else if (t.contains 0 && t.contains 1 && t.contains 3) || (t.contains 0 && t.contains 2 && t.contains 5) ||
      (t.contains 3 && t.contains 4 && t.contains 5) then .midDiagPath
  else .endVertexPath

/-- **Exact `C(6, 3) = 20` Completeness & `10 + 3 + 1 + 6 = 20` Partition Theorem.** -/
theorem threeZeroClass_card_eq_twenty :
    Fintype.card ThreeZeroTriple = 20 ∧ Nat.choose 6 3 = 20 ∧
    Fintype.card { t : ThreeZeroTriple // threeZeroStratum t = .decoupling } = 10 ∧
    Fintype.card { t : ThreeZeroTriple // threeZeroStratum t = .midDiagPath } = 3 ∧
    Fintype.card { t : ThreeZeroTriple // threeZeroStratum t = .zeroDiag } = 1 ∧
    Fintype.card { t : ThreeZeroTriple // threeZeroStratum t = .endVertexPath } = 6 := by decide
def SatisfiesThreeZero (t : ThreeZeroTriple) (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M.transpose = M ∧ symEntryVal M t.1.1 = 0 ∧ symEntryVal M t.1.2.1 = 0 ∧ symEntryVal M t.1.2.2 = 0
private lemma symEntryVal_eq_zero_of_contains {t : ThreeZeroTriple} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hSat : SatisfiesThreeZero t M) {e : SymEntry} (he : t.contains e = true) : symEntryVal M e = 0 := by
  simp only [ThreeZeroTriple.contains, decide_eq_true_eq] at he
  rcases he with rfl | rfl | rfl <;> [exact hSat.2.1; exact hSat.2.2.1; exact hSat.2.2.2]
/-- Derived real parameter count for faithful three-zero Majorana textures: `6 - 3 = 3 ≤ 4`. -/
def threeZeroDerivedParams : ℕ := dimComplexMat 1 3 - 3
def threeZeroSurvivingPhaseMatrix (e₀ e₁ e₂ : SymEntry) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun r k => symEntryPhaseWeight (![e₀, e₁, e₂] r) k
/-- **Faithful `U(1)_L³` Rephasing (`det = ±2 ≠ 0`) & `3`-Parameter Count (`≤ 4`).** -/
theorem threeZero_nondecoupling_phase_faithful :
    threeZeroDerivedParams = 3 ∧ threeZeroDerivedParams ≤ 4 ∧
    (threeZeroSurvivingPhaseMatrix 1 2 4).det = -2 ∧ (threeZeroSurvivingPhaseMatrix 0 1 4).det = 2 ∧
    (threeZeroSurvivingPhaseMatrix 0 2 4).det = -2 ∧ (threeZeroSurvivingPhaseMatrix 1 2 3).det = -2 ∧
    (threeZeroSurvivingPhaseMatrix 2 3 4).det = 2 ∧ (threeZeroSurvivingPhaseMatrix 1 2 5).det = -2 ∧
    (threeZeroSurvivingPhaseMatrix 1 4 5).det = 2 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [Matrix.det_fin_three]; simp [threeZeroSurvivingPhaseMatrix, symEntryPhaseWeight, symEntryCoords]; norm_num

/-! ### 2. Unified Experimental Envelope Helpers -/
private lemma unitary_row_normSq_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hR : U * U.conjTranspose = 1) (i : Fin 3) :
    Complex.normSq (U i 0) + Complex.normSq (U i 1) + Complex.normSq (U i 2) = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hR i) i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_three, Complex.add_re,
    Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
  simp only [Complex.normSq_apply]; linarith
private lemma unitary_col_normSq_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hL : U.conjTranspose * U = 1) (j : Fin 3) :
    Complex.normSq (U 0 j) + Complex.normSq (U 1 j) + Complex.normSq (U 2 j) = 1 := by
  simpa [Matrix.conjTranspose_apply, Complex.normSq_conj] using unitary_row_normSq_sum (U := U.conjTranspose) (by simpa using hL) j
private lemma testBox_col2_bounds {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) (i : Fin 3) :
    0 < Complex.normSq (U i 2) ∧ Complex.normSq (U i 2) ≤ 596 / 1000 := by
  rcases h with ⟨_, ⟨hUL, _⟩, _, _, _, _, _, ⟨hs23Lo, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩, _⟩
  have hc13 : 0 < 1 - Complex.normSq (U 0 2) := by linarith
  have h12Lo := (le_div_iff₀ hc13).mp hs23Lo; have h12Hi := (div_le_iff₀ hc13).mp hs23Hi
  have hCol := unitary_col_normSq_sum hUL 2
  match i with | 0 => exact ⟨by linarith, by linarith⟩ | 1 => exact ⟨by nlinarith, by nlinarith⟩ | 2 => exact ⟨by nlinarith, by nlinarith⟩
private lemma testBox_col0_ne_zero {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) (w : Fin 3) : U w 0 ≠ 0 := by
  rcases h with ⟨_, ⟨hUL, hUR⟩, _, _, _, _, ⟨hs12Lo, hs12Hi⟩, ⟨hs23Lo, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩, _⟩
  have hc13 : 0 < 1 - Complex.normSq (U 0 2) := by linarith
  have h01Lo := (le_div_iff₀ hc13).mp hs12Lo; have h01Hi := (div_le_iff₀ hc13).mp hs12Hi
  have h12Lo := (le_div_iff₀ hc13).mp hs23Lo; have h12Hi := (div_le_iff₀ hc13).mp hs23Hi
  have hRow0 := unitary_row_normSq_sum hUR 0; have hCol2 := unitary_col_normSq_sum hUL 2
  have hOrthRow : ∀ j : Fin 3, j ≠ 0 → U j 0 = 0 →
      Complex.normSq (U 0 1) * Complex.normSq (U j 1) = Complex.normSq (U 0 2) * Complex.normSq (U j 2) := fun j hj hj0 => by
    have hO := congrFun (congrFun hUR 0) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_three,
      hj.symm, ↓reduceIte, hj0, star_zero, mul_zero, zero_add] at hO
    simpa [map_neg, map_mul, Complex.normSq_conj] using congrArg Complex.normSq (eq_neg_of_add_eq_zero_left hO)
  intro hw0
  match w with
  | 0 => have h0 : Complex.normSq (U 0 0) = 0 := by simp [hw0]
         nlinarith
  | 1 => have := unitary_row_normSq_sum hUR 1; have := hOrthRow 1 (by decide) hw0; have h1 : Complex.normSq (U 1 0) = 0 := by simp [hw0]
         nlinarith
  | 2 => have := unitary_row_normSq_sum hUR 2; have := hOrthRow 2 (by decide) hw0; have h2 : Complex.normSq (U 2 0) = 0 := by simp [hw0]
         nlinarith
private lemma testBox_triangle_false {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesThreeZeroTestBox M U m1sq m2sq m3sq)
    (hTri : Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ)) : False := by
  rcases h with ⟨_, _, _, ⟨h1, h12, h23⟩, _, h31Lo, _, _, _, hSum⟩
  have h1r : (0 : ℝ) ≤ (m1sq : ℝ) := by exact_mod_cast h1
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have h31r : (2428 / 1000000 : ℝ) ≤ (m3sq : ℝ) - (m1sq : ℝ) := by have := (Rat.cast_le (K := ℝ)).mpr h31Lo; push_cast at this; exact this
  have hsq : (m3sq : ℝ) < (36 / 1000 : ℝ) ^ 2 := by rw [← Real.sq_sqrt h3r]; exact pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) (by norm_num)
  nlinarith
private lemma testBox_ratio_false {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesThreeZeroTestBox M U m1sq m2sq m3sq)
    (hRat : (404 / 1000 : ℝ) * Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m2sq : ℝ)) : False := by
  rcases h with ⟨_, _, _, ⟨h1, h12, h23⟩, h21Hi, h31Lo, _, _, _, hSum⟩
  have h1r : (0 : ℝ) ≤ (m1sq : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h21r : (m2sq : ℝ) - (m1sq : ℝ) ≤ 805 / 10000000 := by have := (Rat.cast_le (K := ℝ)).mpr h21Hi; push_cast at this; exact this
  have h31r : (2428 / 1000000 : ℝ) ≤ (m3sq : ℝ) - (m1sq : ℝ) := by have := (Rat.cast_le (K := ℝ)).mpr h31Lo; push_cast at this; exact this
  have hm3 : (492 / 10000 : ℝ) < Real.sqrt (m3sq : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hm2 : (198 / 10000 : ℝ) < Real.sqrt (m2sq : ℝ) := by linarith
  have hm2sq : (198 / 10000 : ℝ) ^ 2 < (m2sq : ℝ) := by rw [← Real.sq_sqrt h2r]; nlinarith
  have hm1 : (176 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  linarith

/-! ### 3. Stratum 1 (`10` Patterns — Generation Decoupling) -/

private lemma decoupling_cases : ∀ t : ThreeZeroTriple, threeZeroStratum t = .decoupling →
    (t.contains 1 && t.contains 2) = true ∨ (t.contains 1 && t.contains 4) = true ∨ (t.contains 2 && t.contains 4) = true := by decide
/-- **Stratum 1 (`10` patterns):** Every decoupling three-zero texture satisfies `DecouplesGeneration M`. -/
theorem stratum1_decouples_generation (t : ThreeZeroTriple) (ht : threeZeroStratum t = .decoupling)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hSat : SatisfiesThreeZero t M) : DecouplesGeneration M := by
  have hSym : ∀ a b : Fin 3, M b a = M a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hSat.1 a) b
  rcases decoupling_cases t ht with h | h | h <;> rw [Bool.and_eq_true] at h
  · have h01 := symEntryVal_eq_zero_of_contains hSat h.1; have h02 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h01 h02
    exact ⟨0, fun j hj => by fin_cases j <;> simp_all [hSym 0 1, hSym 0 2]⟩
  · have h01 := symEntryVal_eq_zero_of_contains hSat h.1; have h12 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h01 h12
    exact ⟨1, fun j hj => by fin_cases j <;> simp_all [hSym 0 1, hSym 1 2]⟩
  · have h02 := symEntryVal_eq_zero_of_contains hSat h.1; have h12 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h02 h12
    exact ⟨2, fun j hj => by fin_cases j <;> simp_all [hSym 0 2, hSym 1 2]⟩

/-- Any matrix satisfying `DecouplesGeneration M` contradicts `MatchesThreeZeroTestBox`. -/
theorem decouplesGeneration_not_matchesTestBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hDec : DecouplesGeneration M) (hBox : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) : False := by
  rcases hDec with ⟨i, hi⟩; have hCol2 := testBox_col2_bounds hBox i
  rcases hBox with ⟨_, ⟨_, hUR⟩, hDiag, ⟨_, h12, h23⟩, _, _, _, _, _, _⟩
  let H := M * M.conjTranspose
  have hH0 : ∀ j : Fin 3, j ≠ i → H i j = 0 := fun j hji => by
    have hT : ∀ k : Fin 3, M i k * star (M j k) = 0 := fun k => by
      by_cases hki : k = i
      · subst hki; simp [(hi j hji).2]
      · simp [(hi k hki).1]
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hT 0, hT 1, hT 2, add_zero]
  have hHU : H * U = U * Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] := by
    rw [show H * U = U * (U.conjTranspose * H * U) by simp [← Matrix.mul_assoc, hUR], hDiag]
  have hEig : ∀ k : Fin 3, H i i * U i k = U i k * ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] k := fun k => by
    have hL : (H * U) i k = H i i * U i k := by simp only [Matrix.mul_apply]; exact Finset.sum_eq_single i (fun j _ hji => by simp [hH0 j hji]) (fun h => absurd (Finset.mem_univ i) h)
    simpa [hL, Matrix.mul_diagonal] using congrFun (congrFun hHU i) k
  have hUi2Ne : U i 2 ≠ 0 := fun hz => by simp [hz] at hCol2
  have hHiEq : H i i = (m3sq : ℂ) := mul_right_cancel₀ hUi2Ne (by simpa [mul_comm] using hEig 2)
  have hKill : ∀ k : Fin 3, (m3sq : ℂ) ≠ ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] k → U i k = 0 := fun k hne => by
    have hk := hEig k; rw [hHiEq] at hk; exact (mul_eq_zero.mp (by linear_combination hk)).resolve_left (sub_ne_zero.mpr hne)
  have hUi0 : U i 0 = 0 := hKill 0 (Rat.cast_injective.ne (ne_of_gt (lt_trans h12 h23)))
  have hUi1 : U i 1 = 0 := hKill 1 (Rat.cast_injective.ne (ne_of_gt h23))
  have hRow := unitary_row_normSq_sum hUR i; simp [hUi0, hUi1] at hRow; linarith

/-! ### 4. Stratum 2 (`3` Patterns — Middle-Diagonal Path: `det M = 0` & Zero PMNS Entry) -/

/-- **Stratum 2 (`3` patterns):** Every middle-diagonal path texture satisfies `M.det = 0`, AND
either decouples a generation or admits a nonzero null vector `v` of `M * Mᴴ` with `v w = 0`. -/
theorem stratum2_det_zero_and_zero_pmns_entry (t : ThreeZeroTriple) (ht : threeZeroStratum t = .midDiagPath)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hSat : SatisfiesThreeZero t M) :
    M.det = 0 ∧ (DecouplesGeneration M ∨ ∃ (w : Fin 3) (v : Fin 3 → ℂ), v ≠ 0 ∧ v w = 0 ∧ (M * M.conjTranspose) *ᵥ v = 0) := by
  have hSym : ∀ a b : Fin 3, M b a = M a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hSat.1 a) b
  have hCond : (t.contains 0 && t.contains 1 && t.contains 3) = true ∨
      (t.contains 0 && t.contains 2 && t.contains 5) = true ∨ (t.contains 3 && t.contains 4 && t.contains 5) = true := by
    unfold threeZeroStratum at ht; split_ifs at ht with h1 h2 h3; simpa [Bool.or_eq_true, or_assoc] using h3
  have hNull : ∀ v : Fin 3 → ℂ, M.conjTranspose *ᵥ v = 0 → (M * M.conjTranspose) *ᵥ v = 0 :=
    fun v hv => by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hCond with h | h | h <;> simp only [Bool.and_eq_true] at h
  · have h00 := symEntryVal_eq_zero_of_contains hSat h.1.1; have h01 := symEntryVal_eq_zero_of_contains hSat h.1.2
    have h11 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h00 h01 h11
    refine ⟨by rw [Matrix.det_fin_three]; simp [h00, h01, h11, hSym 0 1], ?_⟩
    by_cases h02 : M 0 2 = 0
    · exact Or.inl ⟨0, fun j hj => by fin_cases j <;> simp_all [hSym 0 1, hSym 0 2]⟩
    · exact Or.inr ⟨2, ![star (M 1 2), -star (M 0 2), 0], fun hv => h02 (star_eq_zero.mp (neg_eq_zero.mp (congrFun hv 1))), rfl,
        hNull _ (by ext k; fin_cases k <;> (simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three, h00, h01, h11, hSym 0 1, hSym 0 2, hSym 1 2]; try ring))⟩
  · have h00 := symEntryVal_eq_zero_of_contains hSat h.1.1; have h02 := symEntryVal_eq_zero_of_contains hSat h.1.2
    have h22 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h00 h02 h22
    refine ⟨by rw [Matrix.det_fin_three]; simp [h00, h02, h22, hSym 0 2], ?_⟩
    by_cases h01 : M 0 1 = 0
    · exact Or.inl ⟨0, fun j hj => by fin_cases j <;> simp_all [hSym 0 1, hSym 0 2]⟩
    · exact Or.inr ⟨1, ![star (M 1 2), 0, -star (M 0 1)], fun hv => h01 (star_eq_zero.mp (neg_eq_zero.mp (congrFun hv 2))), rfl,
        hNull _ (by ext k; fin_cases k <;> (simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three, h00, h02, h22, hSym 0 1, hSym 0 2, hSym 1 2]; try ring))⟩
  · have h11 := symEntryVal_eq_zero_of_contains hSat h.1.1; have h12 := symEntryVal_eq_zero_of_contains hSat h.1.2
    have h22 := symEntryVal_eq_zero_of_contains hSat h.2; simp only [symEntryVal, symEntryCoords] at h11 h12 h22
    refine ⟨by rw [Matrix.det_fin_three]; simp [h11, h12, h22, hSym 1 2], ?_⟩
    by_cases h01 : M 0 1 = 0
    · exact Or.inl ⟨1, fun j hj => by fin_cases j <;> simp_all [hSym 0 1, hSym 1 2]⟩
    · exact Or.inr ⟨0, ![0, star (M 0 2), -star (M 0 1)], fun hv => h01 (star_eq_zero.mp (neg_eq_zero.mp (congrFun hv 2))), rfl,
        hNull _ (by ext k; fin_cases k <;> (simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three, h11, h12, h22, hSym 0 1, hSym 0 2, hSym 1 2]; try ring))⟩

/-- **Stratum 2 Falsification (even at `m₁ = 0`):** Forces `U_{w 1} = 0`, contradicting NuFIT 6.0. -/
theorem stratum2_not_matchesTestBox (t : ThreeZeroTriple) (ht : threeZeroStratum t = .midDiagPath)
    {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSat : SatisfiesThreeZero t M) (hBox : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) : False := by
  rcases (stratum2_det_zero_and_zero_pmns_entry t ht M hSat).2 with hDec | ⟨w, v, hvNe, hvw, hNull⟩
  · exact decouplesGeneration_not_matchesTestBox hDec hBox
  · have hUw0 := testBox_col0_ne_zero hBox w; rcases hBox with ⟨_, ⟨_, hUR⟩, hDiag, ⟨h1, h12, h23⟩, _, _, _, _, _, _⟩
    let x := U.conjTranspose *ᵥ v
    have hUx : U *ᵥ x = v := by simp [x, Matrix.mulVec_mulVec, hUR]
    have hxNe : x ≠ 0 := fun hx => hvNe (by rw [← hUx, hx, Matrix.mulVec_zero])
    have hDx : Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] *ᵥ x = 0 := by
      rw [← hDiag, ← Matrix.mulVec_mulVec, hUx, ← Matrix.mulVec_mulVec, hNull, Matrix.mulVec_zero]
    have hm2 : (m2sq : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_of_le_of_lt h1 h12)
    have hm3 : (m3sq : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_of_le_of_lt h1 (lt_trans h12 h23))
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hDx 1)).resolve_left hm2
    have hx2 : x 2 = 0 := (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hDx 2)).resolve_left hm3
    have hx0 : x 0 ≠ 0 := fun h0 => hxNe (by ext k; fin_cases k <;> simp [h0, hx1, hx2])
    exact (mul_eq_zero.mp (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx1, hx2, hvw] using congrFun hUx w)).elim hUw0 hx0

/-! ### 5. Unitary Phase Rephasing & Stratum 3 (`1` Pattern — Zero-Diagonal / Traceless) -/

private noncomputable def phaseDiag (φ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => Complex.exp ((φ i : ℂ) * Complex.I)
private lemma exp_I_mul_conj (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_conj]; simp [← Complex.exp_add]
private lemma phaseDiag_unitary (φ : Fin 3 → ℝ) :
    (phaseDiag φ).conjTranspose * phaseDiag φ = 1 ∧ phaseDiag φ * (phaseDiag φ).conjTranspose = 1 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> (simp [phaseDiag, Matrix.mul_apply, Fin.sum_univ_three]; try rw [mul_comm]; try exact exp_I_mul_conj _),
    by ext i j; fin_cases i <;> fin_cases j <;> simp [phaseDiag, Matrix.mul_apply, Fin.sum_univ_three, exp_I_mul_conj]⟩
private lemma phaseDiag_rephase_entry (φ : Fin 3 → ℝ) (i j : Fin 3) (z : ℂ) (hφ : φ i + φ j = -z.arg) :
    Complex.exp ((φ i : ℂ) * Complex.I) * z * Complex.exp ((φ j : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
  conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
  have hsum : (φ i : ℂ) * Complex.I + (z.arg : ℂ) * Complex.I + (φ j : ℂ) * Complex.I = 0 := by
    have hφc : (φ i : ℂ) + (φ j : ℂ) = -(z.arg : ℂ) := by exact_mod_cast hφ
    linear_combination Complex.I * hφc
  calc _ = (‖z‖ : ℂ) * (Complex.exp ((φ i : ℂ) * Complex.I) * Complex.exp ((z.arg : ℂ) * Complex.I) * Complex.exp ((φ j : ℂ) * Complex.I)) := by ring
    _ = (‖z‖ : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I + (z.arg : ℂ) * Complex.I + (φ j : ℂ) * Complex.I) := by rw [← Complex.exp_add, ← Complex.exp_add]
    _ = (‖z‖ : ℂ) := by rw [hsum, Complex.exp_zero, mul_one]
private lemma phaseDiag_rephase_hermitian {D M U : Matrix (Fin 3) (Fin 3) ℂ}
    {Mreal : Matrix (Fin 3) (Fin 3) ℝ} {m1sq m2sq m3sq : ℚ}
    (hDL : D.conjTranspose * D = 1) (hDR : D * D.conjTranspose = 1)
    (hUL : U.conjTranspose * U = 1) (hUR : U * U.conjTranspose = 1)
    (hMRsym : Mreal.transpose = Mreal) (hDMD : D * M * D = Mreal.map Complex.ofReal)
    (hDiag : U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)]) :
    let V := D * U; let MR := Mreal.map Complex.ofReal
    V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
    V.conjTranspose * (MR * MR) * V = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] := by
  intro V MR
  have hMRH : MR.conjTranspose = MR := by ext i j; simp [MR, Matrix.conjTranspose_apply, show Mreal j i = Mreal i j by simpa [Matrix.transpose_apply] using congrFun (congrFun hMRsym i) j]
  have hMR2 : MR * MR = D * (M * M.conjTranspose) * D.conjTranspose := by
    calc MR * MR = MR * MR.conjTranspose := by rw [hMRH]
      _ = (D * M * D) * (D * M * D).conjTranspose := by rw [hDMD]
      _ = D * M * (D * D.conjTranspose) * M.conjTranspose * D.conjTranspose := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D * (M * M.conjTranspose) * D.conjTranspose := by rw [hDR]; simp [Matrix.mul_assoc]
  refine ⟨by rw [show V.conjTranspose * V = U.conjTranspose * (D.conjTranspose * D) * U by simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc], hDL, Matrix.mul_one, hUL],
    by rw [show V * V.conjTranspose = D * (U * U.conjTranspose) * D.conjTranspose by simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc], hUR, Matrix.mul_one, hDR], ?_⟩
  rw [hMR2, show V.conjTranspose * (D * (M * M.conjTranspose) * D.conjTranspose) * V = U.conjTranspose * (D.conjTranspose * D) * (M * M.conjTranspose) * (D.conjTranspose * D) * U by simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc], hDL]
  simpa [Matrix.mul_assoc] using hDiag

/-- **Exact Unitary Rephasing of Zero-Diagonal Complex Symmetric Matrices (Stratum 3).** -/
theorem zero_diag_rephasable_to_real_symmetric (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hSym : M.transpose = M) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h22 : M 2 2 = 0) :
    ∃ D : Matrix (Fin 3) (Fin 3) ℂ, D.conjTranspose * D = 1 ∧ D * D.conjTranspose = 1 ∧
      D * M * D = (!![(0 : ℝ), ‖M 0 1‖, ‖M 0 2‖; ‖M 0 1‖, 0, ‖M 1 2‖; ‖M 0 2‖, ‖M 1 2‖, 0]).map Complex.ofReal := by
  let φ : Fin 3 → ℝ := ![(-(M 0 1).arg - (M 0 2).arg + (M 1 2).arg) / 2, (-(M 0 1).arg + (M 0 2).arg - (M 1 2).arg) / 2, ((M 0 1).arg - (M 0 2).arg - (M 1 2).arg) / 2]
  have hE : ∀ i j : Fin 3, M j i = M i j := fun i j => by simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j
  refine ⟨phaseDiag φ, (phaseDiag_unitary φ).1, (phaseDiag_unitary φ).2, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseDiag, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, hE 0 1, hE 0 2, hE 1 2]
  all_goals exact phaseDiag_rephase_entry φ _ _ _ (by simp [φ]; ring)

/-- **Stratum 3 Exact Triangle Identity (`m₃ = m₁ + m₂`):**
Proved for ANY complex symmetric zero-diagonal `M` via real rephasing and `2 Tr(M_real⁴) = (Tr M_real²)²`. -/
theorem stratum3_traceless_triangle_inequality {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSym : M.transpose = M) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h22 : M 2 2 = 0)
    (hUL : U.conjTranspose * U = 1) (hUR : U * U.conjTranspose = 1)
    (hDiag : U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)])
    (h1 : 0 ≤ m1sq) (h12 : m1sq < m2sq) (h23 : m2sq < m3sq) :
    Real.sqrt (m3sq : ℝ) = Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) := by
  obtain ⟨D, hDL, hDR, hDMD⟩ := zero_diag_rephasable_to_real_symmetric M hSym h00 h11 h22
  let x := ‖M 0 1‖; let y := ‖M 0 2‖; let z := ‖M 1 2‖; let Mreal : Matrix (Fin 3) (Fin 3) ℝ := !![0, x, y; x, 0, z; y, z, 0]
  obtain ⟨_, hVR, hVDiag⟩ := phaseDiag_rephase_hermitian hDL hDR hUL hUR (by ext i j; fin_cases i <;> fin_cases j <;> simp) hDMD hDiag
  let V := D * U; let H := Mreal.map Complex.ofReal * Mreal.map Complex.ofReal; let Dsq := Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)]
  have hHexp : H = !![(x : ℂ) ^ 2 + (y : ℂ) ^ 2, (y : ℂ) * z, (x : ℂ) * z;
      (y : ℂ) * z, (x : ℂ) ^ 2 + (z : ℂ) ^ 2, (x : ℂ) * y; (x : ℂ) * z, (x : ℂ) * y, (y : ℂ) ^ 2 + (z : ℂ) ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Mreal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hTr1 : Matrix.trace H = (m1sq : ℂ) + (m2sq : ℂ) + (m3sq : ℂ) := by
    have h := congrArg Matrix.trace hVDiag; rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hVR, Matrix.one_mul] at h
    simpa [Dsq, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h
  have hTr2 : Matrix.trace (H * H) = (m1sq : ℂ) ^ 2 + (m2sq : ℂ) ^ 2 + (m3sq : ℂ) ^ 2 := by
    have hV2 : V.conjTranspose * (H * H) * V = Dsq * Dsq := by
      calc _ = (V.conjTranspose * H * V) * (V.conjTranspose * H * V) := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V V.conjTranspose, hVR, Matrix.one_mul]
        _ = Dsq * Dsq := by rw [hVDiag]
    have h := congrArg Matrix.trace hV2; rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hVR, Matrix.one_mul] at h
    simpa [Dsq, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three, sq] using h
  have hPoly : 2 * Matrix.trace (H * H) = (Matrix.trace H) ^ 2 := by rw [hHexp]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [hTr1, hTr2] at hPoly
  have hPolyR : 2 * ((m1sq : ℝ) ^ 2 + (m2sq : ℝ) ^ 2 + (m3sq : ℝ) ^ 2) = ((m1sq : ℝ) + (m2sq : ℝ) + (m3sq : ℝ)) ^ 2 := by exact_mod_cast hPoly
  set m₁ := Real.sqrt (m1sq : ℝ); set m₂ := Real.sqrt (m2sq : ℝ); set m₃ := Real.sqrt (m3sq : ℝ)
  have h1r : (0 : ℝ) ≤ (m1sq : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have hm12 := Real.sqrt_lt_sqrt h1r (show (m1sq : ℝ) < (m2sq : ℝ) by exact_mod_cast h12)
  have hm23 := Real.sqrt_lt_sqrt h2r (show (m2sq : ℝ) < (m3sq : ℝ) by exact_mod_cast h23)
  have hHeron : (m₁ + m₂ + m₃) * (m₁ + m₂ - m₃) * (m₁ - m₂ + m₃) * (-m₁ + m₂ + m₃) = 0 := by nlinarith [hPolyR, Real.sq_sqrt h1r, Real.sq_sqrt h2r, Real.sq_sqrt h3r]
  have hm1nn := Real.sqrt_nonneg (m1sq : ℝ)
  rcases mul_eq_zero.mp hHeron with hAB | hC0 <;> [rcases mul_eq_zero.mp hAB with hAA | hB0 <;> [linarith [(mul_eq_zero.mp hAA).resolve_left (by linarith)]; linarith]; linarith]
/-! ### 6. Stratum 4 (`6` Patterns — End-Vertex Path) & Complete `20/20` No-Go Theorem -/
private lemma add_pos_of_sq_lt {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hsq : a ^ 2 < b ^ 2) : 0 < a + b := by nlinarith
private lemma add_neg_of_sq_lt {a b : ℝ} (ha : 0 < a) (hb : b < 0) (hsq : a ^ 2 < b ^ 2) : a + b < 0 := by nlinarith
/-- **Exact Unitary Rephasing of Canonical End-Vertex Path Matrices (Stratum 4).** -/
theorem endVertex_rephasable_to_real_symmetric (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hSym : M.transpose = M) (h02 : M 0 2 = 0) (h11 : M 1 1 = 0) (h22 : M 2 2 = 0) :
    ∃ φ : Fin 3 → ℝ, let D := phaseDiag φ
      D.conjTranspose * D = 1 ∧ D * D.conjTranspose = 1 ∧
      D * M * D = (!![‖M 0 0‖, ‖M 0 1‖, (0 : ℝ); ‖M 0 1‖, 0, ‖M 1 2‖; 0, ‖M 1 2‖, 0]).map Complex.ofReal := by
  let φ : Fin 3 → ℝ := ![-(M 0 0).arg / 2, -(M 0 1).arg + (M 0 0).arg / 2, -(M 1 2).arg + (M 0 1).arg - (M 0 0).arg / 2]
  have hE : ∀ i j : Fin 3, M j i = M i j := fun i j => by simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j
  refine ⟨φ, (phaseDiag_unitary φ).1, (phaseDiag_unitary φ).2, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseDiag, Matrix.mul_apply, Fin.sum_univ_three, h02, h11, h22, hE 0 1, hE 0 2, hE 1 2]
  all_goals exact phaseDiag_rephase_entry φ _ _ _ (by simp [φ]; try ring)

/-- **Stratum 4 Core Algebraic Inequality (`m₃ (1 - |V 0 2|²) ≤ m₂`):**
Simultaneous diagonalization of `M_real = [[x, y, 0], [y, 0, z], [0, z, 0]]` (`x, y, z > 0`) by `V`
gives `(μ₀ + μ₁)(μ₁ + μ₂)(μ₂ + μ₀) = -x y² < 0`, forcing `(μ₀, μ₁, μ₂) = (+m₁, -m₂, +m₃)`. -/
theorem canonical_endVertex_eigenvalue_ratio_bound {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {V : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hVL : V.conjTranspose * V = 1) (hVR : V * V.conjTranspose = 1)
    (hVDiag : V.conjTranspose *
      ((!![x, y, 0; y, 0, z; 0, z, 0] : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
       (!![x, y, 0; y, 0, z; 0, z, 0] : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) * V =
      Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)])
    (h12 : m1sq < m2sq) (h23 : m2sq < m3sq) :
    Real.sqrt (m3sq : ℝ) * (1 - Complex.normSq (V 0 2)) ≤ Real.sqrt (m2sq : ℝ) := by
  let Mreal : Matrix (Fin 3) (Fin 3) ℝ := !![x, y, 0; y, 0, z; 0, z, 0]
  let MR := Mreal.map Complex.ofReal; let Dsq := Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)]; let A := V.conjTranspose * MR * V
  have hMRH : MR.conjTranspose = MR := by ext i j; fin_cases i <;> fin_cases j <;> simp [MR, Mreal]
  have hAH : A.conjTranspose = A := by simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc, hMRH]
  have hAA : A * A = Dsq := by calc A * A = V.conjTranspose * MR * (V * V.conjTranspose) * MR * V := by simp [A, Matrix.mul_assoc]
                                _ = Dsq := by rw [hVR]; simpa [Matrix.mul_assoc] using hVDiag
  have hComm : A * Dsq = Dsq * A := by rw [← hAA]; exact (Matrix.mul_assoc A A A).symm
  have hAoff : ∀ i j : Fin 3, i ≠ j → A i j = 0 := fun i j hij => by
    have hE := congrFun (congrFun hComm i) j; simp only [Dsq, Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
    have hNe : ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] i ≠ ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] j := by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => exact Rat.cast_injective.ne (ne_of_lt h12) | 0, 2 => exact Rat.cast_injective.ne (ne_of_lt (lt_trans h12 h23))
      | 1, 0 => exact Rat.cast_injective.ne (ne_of_gt h12) | 1, 2 => exact Rat.cast_injective.ne (ne_of_lt h23)
      | 2, 0 => exact Rat.cast_injective.ne (ne_of_gt (lt_trans h12 h23)) | 2, 1 => exact Rat.cast_injective.ne (ne_of_gt h23)
    exact (mul_eq_zero.mp (by linear_combination -hE)).resolve_left (sub_ne_zero.mpr hNe)
  let μ : Fin 3 → ℝ := fun k => (A k k).re
  have hAeq : A = Matrix.diagonal fun k => (μ k : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; apply Complex.ext <;> simp [μ]
      have := congrArg Complex.im (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAH i) i); simp at this; linarith
    · simp [hAoff i j hij, hij]
  have hMR_VAV : MR = V * A * V.conjTranspose := by calc MR = (V * V.conjTranspose) * MR * (V * V.conjTranspose) := by rw [hVR]; simp
                                                     _ = V * A * V.conjTranspose := by simp [A, Matrix.mul_assoc]
  have hSq : μ 0 ^ 2 = (m1sq : ℝ) ∧ μ 1 ^ 2 = (m2sq : ℝ) ∧ μ 2 ^ 2 = (m3sq : ℝ) := by
    have hK : ∀ k : Fin 3, ((μ k : ℂ) ^ 2) = ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] k := fun k => by
      have := congrFun (congrFun hAA k) k; rw [hAeq, Matrix.diagonal_mul_diagonal] at this; simpa [Dsq, sq] using this
    exact ⟨by exact_mod_cast (show ((μ 0 : ℂ) ^ 2) = (m1sq : ℂ) from hK 0),
      by exact_mod_cast (show ((μ 1 : ℂ) ^ 2) = (m2sq : ℂ) from hK 1),
      by exact_mod_cast (show ((μ 2 : ℂ) ^ 2) = (m3sq : ℂ) from hK 2)⟩
  have hTr1 : μ 0 + μ 1 + μ 2 = x := by
    have h : Matrix.trace MR = Matrix.trace A := by
      rw [hMR_VAV, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hVL, Matrix.one_mul]
    rw [hAeq] at h
    exact_mod_cast (show (x : ℂ) = (μ 0 : ℂ) + (μ 1 : ℂ) + (μ 2 : ℂ) by simpa [MR, Mreal, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h).symm
  have hTr2 : μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 = x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 := by
    have h := congrArg Matrix.trace hVDiag; rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hVR, Matrix.one_mul] at h
    have h0 : Matrix.trace (MR * MR) = (x : ℂ) ^ 2 + 2 * (y : ℂ) ^ 2 + 2 * (z : ℂ) ^ 2 := by simp [MR, Mreal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hRR : x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = (m1sq : ℝ) + (m2sq : ℝ) + (m3sq : ℝ) := by
      exact_mod_cast (show (x : ℂ) ^ 2 + 2 * (y : ℂ) ^ 2 + 2 * (z : ℂ) ^ 2 = (m1sq : ℂ) + (m2sq : ℂ) + (m3sq : ℂ) by rw [← h0]; simpa [MR, Mreal, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h)
    linarith [hSq.1, hSq.2.1, hSq.2.2]
  have hDet : μ 0 * μ 1 * μ 2 = -x * z ^ 2 := by
    have hVV : V.det * V.conjTranspose.det = 1 := by rw [← Matrix.det_mul, hVR, Matrix.det_one]
    have h := congrArg Matrix.det hMR_VAV; rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hVV, one_mul, hAeq, Matrix.det_diagonal] at h
    rw [show MR.det = -(x : ℂ) * (z : ℂ) ^ 2 by rw [Matrix.det_fin_three]; simp [MR, Mreal]; ring] at h
    exact_mod_cast (show -(x : ℂ) * (z : ℂ) ^ 2 = (μ 0 : ℂ) * (μ 1 : ℂ) * (μ 2 : ℂ) by simpa [Fin.prod_univ_three, mul_assoc] using h).symm
  have hProd : (μ 0 + μ 1) * (μ 1 + μ 2) * (μ 2 + μ 0) = -x * y ^ 2 := by nlinarith [hTr1, hTr2, hDet, show μ 0 * μ 1 + μ 1 * μ 2 + μ 2 * μ 0 = -(y ^ 2 + z ^ 2) by nlinarith [hTr1, hTr2]]
  have hSq12 : μ 0 ^ 2 < μ 1 ^ 2 := by rw [hSq.1, hSq.2.1]; exact_mod_cast h12
  have hSq23 : μ 1 ^ 2 < μ 2 ^ 2 := by rw [hSq.2.1, hSq.2.2]; exact_mod_cast h23
  have hDneg : μ 0 * μ 1 * μ 2 < 0 := by nlinarith [hDet, sq_pos_of_pos hz]
  have hPneg : (μ 0 + μ 1) * (μ 1 + μ 2) * (μ 2 + μ 0) < 0 := by nlinarith [hProd, sq_pos_of_pos hy]
  have hSigns : 0 < μ 0 ∧ μ 1 < 0 ∧ 0 < μ 2 := by
    have hPos : ∀ {a b c : ℝ}, 0 < a * b * c → ¬ (a * b * c < 0) := fun hp => not_lt_of_ge (le_of_lt hp)
    rcases lt_or_gt_of_ne (show μ 0 ≠ 0 from fun h0 => by simp [h0] at hDneg) with h0l | h0g <;>
    rcases lt_or_gt_of_ne (show μ 1 ≠ 0 from fun h0 => by simp [h0] at hDneg) with h1l | h1g <;>
    rcases lt_or_gt_of_ne (show μ 2 ≠ 0 from fun h0 => by simp [h0] at hDneg) with h2l | h2g
    · linarith
    · exact absurd hDneg (hPos (mul_pos (mul_pos_of_neg_of_neg h0l h1l) h2g))
    · exact absurd hDneg (hPos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h0l h1g) h2l))
    · exact absurd hPneg (hPos (mul_pos (mul_pos (add_pos_of_sq_lt h0l h1g hSq12) (add_pos h1g h2g)) (by rw [add_comm]; exact add_pos_of_sq_lt h0l h2g (lt_trans hSq12 hSq23))))
    · exact absurd hDneg (hPos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0g h1l) h2l))
    · exact ⟨h0g, h1l, h2g⟩
    · exact absurd hPneg (hPos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (add_pos h0g h1g) (add_neg_of_sq_lt h1g h2l hSq23)) (by rw [add_comm]; exact add_neg_of_sq_lt h0g h2l (lt_trans hSq12 hSq23))))
    · exact absurd hDneg (hPos (mul_pos (mul_pos h0g h1g) h2g))
  have hμ0 : μ 0 = Real.sqrt (m1sq : ℝ) := by rw [← hSq.1, Real.sqrt_sq (le_of_lt hSigns.1)]
  have hμ1 : μ 1 = -Real.sqrt (m2sq : ℝ) := by rw [← show (-μ 1) ^ 2 = (m2sq : ℝ) by linarith [hSq.2.1], Real.sqrt_sq (by linarith [hSigns.2.1])]; ring
  have hμ2 : μ 2 = Real.sqrt (m3sq : ℝ) := by rw [← hSq.2.2, Real.sqrt_sq (le_of_lt hSigns.2.2)]
  have h00 : x = μ 0 * Complex.normSq (V 0 0) + μ 1 * Complex.normSq (V 0 1) + μ 2 * Complex.normSq (V 0 2) := by
    have hE := congrArg Complex.re (congrFun (congrFun hMR_VAV 0) 0); rw [hAeq, Matrix.mul_apply] at hE
    simp only [MR, Mreal, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_three, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero] at hE
    simp only [Complex.normSq_apply]; linear_combination hE
  have hRow0 := unitary_row_normSq_sum hVR 0
  have hComb : μ 0 * (1 - Complex.normSq (V 0 0)) + μ 1 * (1 - Complex.normSq (V 0 1)) + μ 2 * (1 - Complex.normSq (V 0 2)) = 0 := by linarith [hTr1, h00]
  rw [hμ0, hμ1, hμ2] at hComb
  nlinarith [Complex.normSq_nonneg (V 0 0), Complex.normSq_nonneg (V 0 1), Complex.normSq_nonneg (V 0 2), Real.sqrt_nonneg (m1sq : ℝ), Real.sqrt_nonneg (m2sq : ℝ)]

private lemma permute_testBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (σ : Equiv.Perm (Fin 3)) (hBox : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) :
    let M' := M.submatrix σ σ; let U' := U.submatrix σ id
    M'.transpose = M' ∧ U'.conjTranspose * U' = 1 ∧ U' * U'.conjTranspose = 1 ∧
    U'.conjTranspose * (M' * M'.conjTranspose) * U' = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] ∧
    (∀ i : Fin 3, 0 < Complex.normSq (U' i 2) ∧ Complex.normSq (U' i 2) ≤ 596 / 1000) := by
  intro M' U'; have hCol := fun i => testBox_col2_bounds hBox (σ i)
  rcases hBox with ⟨hSym, ⟨hUL, hUR⟩, hDiag, _, _, _, _, _, _, _⟩
  refine ⟨by dsimp only [M']; rw [Matrix.transpose_submatrix, hSym],
    by dsimp only [U']; rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv U.conjTranspose U id σ id, hUL]; simp, ?_, ?_, hCol⟩
  · dsimp only [U']; rw [Matrix.conjTranspose_submatrix]
    change U.submatrix σ (Equiv.refl _) * U.conjTranspose.submatrix (Equiv.refl _) σ = 1
    rw [Matrix.submatrix_mul_equiv U U.conjTranspose σ (Equiv.refl _) σ, hUR]; ext i j; simp [Matrix.one_apply, σ.injective.eq_iff]
  · dsimp only [M', U']; rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv M M.conjTranspose σ σ σ, Matrix.submatrix_mul_equiv U.conjTranspose (M * M.conjTranspose) id σ σ,
      Matrix.submatrix_mul_equiv (U.conjTranspose * (M * M.conjTranspose)) U id σ id, hDiag]; simp
private lemma canonical_endVertex_not_matchesTestBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (σ : Equiv.Perm (Fin 3)) (h02 : M (σ 0) (σ 2) = 0) (h11 : M (σ 1) (σ 1) = 0) (h22 : M (σ 2) (σ 2) = 0)
    (hBox : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) : False := by
  obtain ⟨hSym', hUL', hUR', hDiag', hCol'⟩ := permute_testBox σ hBox
  let M' := M.submatrix σ σ; let U' := U.submatrix σ id
  have h1 := hBox.2.2.2.1.1; have h12 := hBox.2.2.2.1.2.1; have h23 := hBox.2.2.2.1.2.2
  have hSymM : ∀ a b : Fin 3, M b a = M a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hBox.1 a) b
  have hDecOf : ∀ k₀ : Fin 3, (∀ k : Fin 3, k ≠ k₀ → M' k₀ k = 0) → False := fun k₀ hk₀ =>
    decouplesGeneration_not_matchesTestBox ⟨σ k₀, fun j hj => by
      have hMs : M (σ k₀) j = 0 := by simpa [M', σ.apply_symm_apply j] using hk₀ (σ.symm j) (fun h => hj (by rw [← σ.apply_symm_apply j, h]))
      exact ⟨hMs, by rw [hSymM]; exact hMs⟩⟩ hBox
  by_cases ha : M' 0 0 = 0
  · exact testBox_triangle_false hBox (le_of_eq (stratum3_traceless_triangle_inequality hSym' ha h11 h22 hUL' hUR' hDiag' h1 h12 h23))
  · by_cases hb : M' 0 1 = 0
    · exact hDecOf 0 (fun k hk => match k with | 0 => absurd rfl hk | 1 => hb | 2 => h02)
    · by_cases hc : M' 1 2 = 0
      · exact hDecOf 2 (fun k hk => match k with | 0 => by simpa [M'] using (hSymM (σ 0) (σ 2)).trans h02 | 1 => by simpa [M'] using (hSymM (σ 1) (σ 2)).trans hc | 2 => absurd rfl hk)
      · obtain ⟨φ, hDL, hDR, hDMD⟩ := endVertex_rephasable_to_real_symmetric M' hSym' h02 h11 h22
        let Mreal : Matrix (Fin 3) (Fin 3) ℝ := !![‖M' 0 0‖, ‖M' 0 1‖, 0; ‖M' 0 1‖, 0, ‖M' 1 2‖; 0, ‖M' 1 2‖, 0]
        obtain ⟨hVL, hVR, hVDiag⟩ := phaseDiag_rephase_hermitian hDL hDR hUL' hUR' (by ext i j; fin_cases i <;> fin_cases j <;> simp) hDMD hDiag'
        have hRat := canonical_endVertex_eigenvalue_ratio_bound (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hc) hVL hVR hVDiag h12 h23
        have hV02 : Complex.normSq ((phaseDiag φ * U') 0 2) = Complex.normSq (U' 0 2) := by
          have h1e : Complex.normSq (Complex.exp ((φ 0 : ℂ) * Complex.I)) = 1 := by
            have := congrArg Complex.re (exp_I_mul_conj (φ 0)); simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at this; simp only [Complex.normSq_apply]; linarith
          simp [phaseDiag, Matrix.mul_apply, Fin.sum_univ_three, map_mul, h1e]
        rw [hV02] at hRat; exact testBox_ratio_false hBox (by nlinarith [(hCol' 0).2, Real.sqrt_nonneg (m3sq : ℝ)])
private lemma endVertex_cases : ∀ t : ThreeZeroTriple, threeZeroStratum t = .endVertexPath →
    t.1 = (2, 3, 5) ∨ t.1 = (1, 3, 5) ∨ t.1 = (0, 4, 5) ∨ t.1 = (0, 1, 5) ∨ t.1 = (0, 3, 4) ∨ t.1 = (0, 2, 3) := by decide

/-- **Stratum 4 (`6` patterns) Falsification** across all `6` flavor permutations. -/
theorem stratum4_not_matchesTestBox (t : ThreeZeroTriple) (ht : threeZeroStratum t = .endVertexPath)
    {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSat : SatisfiesThreeZero t M) (hBox : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) : False := by
  have hSym : ∀ a b : Fin 3, M b a = M a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hSat.1 a) b
  rcases endVertex_cases t ht with h | h | h | h | h | h <;>
    (rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩; simp only at h; rcases h with ⟨rfl, rfl, rfl⟩;
     rcases hSat with ⟨_, hz1, hz2, hz3⟩; simp only [symEntryVal, symEntryCoords] at hz1 hz2 hz3)
  · exact canonical_endVertex_not_matchesTestBox (Equiv.refl _) hz1 hz2 hz3 hBox
  · exact canonical_endVertex_not_matchesTestBox (Equiv.swap 1 2) (by simpa [Equiv.swap_apply_of_ne_of_ne] using hz1) hz3 hz2 hBox
  · exact canonical_endVertex_not_matchesTestBox (Equiv.swap 0 1) (by simpa [Equiv.swap_apply_of_ne_of_ne] using hz2) hz1 (by simpa [Equiv.swap_apply_of_ne_of_ne] using hz3) hBox
  · exact canonical_endVertex_not_matchesTestBox (Equiv.swap 0 1 * Equiv.swap 1 2) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hSym 0 1] using hz2) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] using hz3) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] using hz1) hBox
  · exact canonical_endVertex_not_matchesTestBox (Equiv.swap 1 2 * Equiv.swap 0 1) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hSym 1 2] using hz3) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] using hz1) (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] using hz2) hBox
  · exact canonical_endVertex_not_matchesTestBox (Equiv.swap 0 2) (by simpa [hSym 0 2] using hz2) (by simpa [Equiv.swap_apply_of_ne_of_ne] using hz3) hz1 hBox

/-- **Complete `C(6, 3) = 20` Three-Zero Majorana Texture No-Go Theorem:**
Every one of the `20` three-zero symmetric `3 × 3` complex Majorana textures is falsified against
`MatchesThreeZeroTestBox` (`0 ≤ m₁`) and all three cited datasets (`NuFIT 6.0 IC24`, `IC19`, `5.3`). -/
theorem all_twenty_three_zero_majorana_textures_falsified (t : ThreeZeroTriple)
    (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) (hSat : SatisfiesThreeZero t M) :
    ¬ MatchesThreeZeroTestBox M U m1sq m2sq m3sq ∧ ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq ∧
    ¬ MatchesNuFIT60IC19DESI M U m1sq m2sq m3sq ∧ ¬ MatchesPDG2024NuFIT53DESI M U m1sq m2sq m3sq := by
  have hNotBox : ¬ MatchesThreeZeroTestBox M U m1sq m2sq m3sq := fun hBox => by
    match hS : threeZeroStratum t with
    | .decoupling => exact decouplesGeneration_not_matchesTestBox (stratum1_decouples_generation t hS M hSat) hBox
    | .midDiagPath => exact stratum2_not_matchesTestBox t hS hSat hBox
    | .zeroDiag =>
      have h035 : t.contains 0 = true ∧ t.contains 3 = true ∧ t.contains 5 = true := by
        unfold threeZeroStratum at hS; split_ifs at hS with h1 h2; simpa [Bool.and_eq_true, and_assoc] using h2
      exact testBox_triangle_false hBox (le_of_eq (stratum3_traceless_triangle_inequality hSat.1
        (symEntryVal_eq_zero_of_contains hSat h035.1) (symEntryVal_eq_zero_of_contains hSat h035.2.1)
        (symEntryVal_eq_zero_of_contains hSat h035.2.2) hBox.2.1.1 hBox.2.1.2 hBox.2.2.1
        hBox.2.2.2.1.1 hBox.2.2.2.1.2.1 hBox.2.2.2.1.2.2))
    | .endVertexPath => exact stratum4_not_matchesTestBox t hS hSat hBox
  exact ⟨hNotBox, fun h => hNotBox (matchesNuFIT60IC24DESI_imp_testBox h),
    fun h => hNotBox (matchesNuFIT60IC19DESI_imp_testBox h), fun h => hNotBox (matchesPDG2024NuFIT53DESI_imp_testBox h)⟩

/-- **Sharpness & Non-Vacuity Contrast (`2` zeros viable vs. all `20` three-zero textures falsified).** -/
theorem threeZero_nogo_sharp_against_twoZero_A1 :
    SatisfiesTwoZero .A1 massA1 ∧ MatchesThreeZeroTestBox massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 ∧
    (∀ t : ThreeZeroTriple, ¬ SatisfiesThreeZero t massA1) := by
  have hA1 := data_compatible_A1_positive_predictivity_witness.1.2.2.2.2.2.2.2.2.1
  dsimp [ConstrainedNeutrinoMechanism.massMatrix] at hA1; rw [twoZeroA1DataWitness_toMatrix_eq] at hA1
  have hBox := matchesNuFIT60IC24DESI_imp_testBox hA1
  exact ⟨massA1_symm_and_twoZeroA1.2.2.2, hBox,
    fun t hSat => (all_twenty_three_zero_majorana_textures_falsified t massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 hSat).1 hBox⟩

end EverythingIsALie.Gauge.Predictivity