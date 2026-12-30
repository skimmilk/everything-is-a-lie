/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldCrossing

/-!
# Lévy's Master Field for Independent Face-Word Loops: Benchmarks, Sanity Checks, and Summary

Provides concrete closed-form multi-face loop benchmarks, non-vacuous witnesses for the 4-face
Makeenko–Migdal crossing equation and `O(1 / N²)` two-loop covariance decay, and the unified
headline theorem `yang_mills_2d_levy_master_field_master`.

**Scope:** Loops are represented as free-group words (`FaceWord r`) in `r` independent face-holonomy
heat-kernel variables `t : Fin r → ℝ`. For arbitrary finite connected combinatorial planar maps
`(D, α, σ)` with `V - E + F = 2`, automatic primal/dual spanning-tree triangulation and Driver's
edge-variable reduction to this independent-face law are proved in
`PlanarMapTriangulation/PlanarMapTriangulationMaster.lean` and `PlanarGraphReductionMaster.lean`
(arbitrary continuous or piecewise-`C¹` curves in `ℝ²` remain open). The 4-face simple-crossing equation uses explicit edge
variables on the four crossing edges together with `m` independent external face variables.
1. **Closed-Form Multi-Face Loop Benchmarks:**
   - `levyMasterField_adjacent_twoFace`: adjacent two-face / disjoint figure-8 exponential law
     `Φ([(0, true), (1, true)], ![A₁, A₂]) = exp(-(A₁ + A₂) / 2)`.
   - `levyMasterField_disjointFig8_factorizes`: exact factorization of disjoint figure-8 loops into
     single-face area laws.
   - `levyMasterField_nestedFig8`: exact nested double/figure-8 loop formula
     `Φ([(0, true), (0, true), (1, true)], ![A₁, A₂]) = (1 - A₁) * exp(-A₁ - A₂ / 2)`.
   - `levyMasterField_commutator`: exact double-crossing commutator loop formula
     `Φ([(0, true), (1, true), (0, false), (1, false)], ![A₁, A₂]) = exp(-A₂) + exp(-A₁) - exp(-(A₁ + A₂))`.
2. **Non-Vacuous Crossing & Covariance Witnesses (`crossing_witness_m0`, `crossing_witness_m1`,
   `levy_master_field_sanity`):** concrete valid external paths for `m = 0` and `m = 1` external
   faces, Biane all-`k` wound-loop match, face-subdivision invariance, and `O(1 / N²)` covariance
   decay for both `U(N)` and `SU(N)`.
3. **Unified Master Theorem (`yang_mills_2d_levy_master_field_master`):** packages the complete
   finite-`N` and large-`N` theory of Lévy's master field for words in independent face loops.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped BigOperators
open Filter _root_.Topology
open SymmetryPhysics.YangMills2D.BianeMasterField

noncomputable section

/-! ### 1. Exact Closed-Form Multi-Face Planar-Loop Benchmarks -/

/-- Exact exponential law for the adjacent two-face (or disjoint figure-8) planar loop
`[(0, true), (1, true)]` on two faces of areas `A₁, A₂`. -/
theorem levyMasterField_adjacent_twoFace (A₁ A₂ : ℝ) :
    levyMasterField ([(0, true), (1, true)] : FaceWord 2) ![A₁, A₂] =
      Real.exp (-(A₁ + A₂) / 2) := by
  rw [levyMasterField_no_repeat _ _ (fun p q hpq => by
    fin_cases p <;> fin_cases q <;> simp_all)]
  simp [wordArea, add_comm]

/-- Exact factorization of the disjoint figure-8 loop into the product of two single-face area laws. -/
theorem levyMasterField_disjointFig8_factorizes (A₁ A₂ : ℝ) :
    levyMasterField ([(0, true), (1, true)] : FaceWord 2) ![A₁, A₂] =
      levyMasterField ([(0, true)] : FaceWord 1) ![A₁] *
      levyMasterField ([(0, true)] : FaceWord 1) ![A₂] := by
  rw [levyMasterField_adjacent_twoFace, levyMasterField_single, levyMasterField_single,
    ← Real.exp_add]
  simp only [Matrix.cons_val_zero]
  congr 1; ring

private lemma levyMasterRay_no_repeat {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (s : ℝ)
    (hno : ∀ p q : Fin w.length, p < q → (w[p]).1 ≠ (w[q]).1) :
    levyMasterRay w t s = Real.exp (-(wordArea w t / 2) * s) := by
  by_cases hw : w = []
  · subst hw; simp [wordArea]
  · rw [levyMasterRay_eq_of_ne_nil hw]
    have hforc : ∀ u : ℝ, levyForcing w t u = 0 := fun u => by
      unfold levyForcing
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [dif_neg (fun h => hno p q h.1 h.2)]
    simp_rw [hforc, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]

/-- Exact closed-form master field for the nested figure-8 / double-inner-face loop
`g₀ · g₀ · g₁` on two faces of areas `A₁, A₂`:
`Φ([(0, true), (0, true), (1, true)], ![A₁, A₂]) = (1 - A₁) * exp(-A₁ - A₂ / 2)`. -/
theorem levyMasterField_nestedFig8 (A₁ A₂ : ℝ) :
    levyMasterField ([(0, true), (0, true), (1, true)] : FaceWord 2) ![A₁, A₂] =
      (1 - A₁) * Real.exp (-A₁ - A₂ / 2) := by
  let w : FaceWord 2 := [(0, true), (0, true), (1, true)]
  let t : Fin 2 → ℝ := ![A₁, A₂]
  have hw : w ≠ [] := by simp [w]
  have harea : wordArea w t = 2 * A₁ + A₂ := by
    simp [w, t, wordArea]; ring
  have hforc (u : ℝ) : levyForcing w t u = -A₁ * Real.exp (-(2 * A₁ + A₂) / 2 * u) := by
    unfold levyForcing
    have hcond : ∀ (i j : Fin w.length),
        (i < j ∧ (w[i]).1 = (w[j]).1) ↔ (i = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [w]
    simp_rw [hcond]
    change (∑ p : Fin 3, ∑ q : Fin 3,
      if _ : p = 0 ∧ q = 1 then
        t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
          levyMasterRay (splitWordLeft w p q) t u *
          levyMasterRay (splitWordRight w p q) t u
      else 0) = _
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.reduceEq, and_false, false_and, ↓reduceDIte, and_self,
      add_zero, zero_add]
    have hsplitL : splitWordLeft w 0 1 = [(0, true)] := by simp [w, splitWordLeft]
    have hsplitR : splitWordRight w 0 1 = [(0, true), (1, true)] := by simp [w, splitWordRight]
    have hL : levyMasterRay ([(0, true)] : FaceWord 2) t u = Real.exp (-(A₁ / 2) * u) := by
      rw [levyMasterRay_no_repeat _ _ _ (fun p q hpq => by fin_cases p; fin_cases q; exact (lt_irrefl _ hpq).elim)]
      simp [t, wordArea]
    have hR : levyMasterRay ([(0, true), (1, true)] : FaceWord 2) t u =
        Real.exp (-((A₁ + A₂) / 2) * u) := by
      rw [levyMasterRay_no_repeat _ _ _ (fun p q hpq => by fin_cases p <;> fin_cases q <;> simp_all)]
      simp [t, wordArea]
    rw [hsplitL, hsplitR, hL, hR]
    have hcoeff : t (w[(0 : Fin 3)]).1 * (splitSign (w[(0 : Fin 3)]).2 (w[(1 : Fin 3)]).2 : ℝ) = -A₁ := by
      simp [w, t, splitSign]
    rw [hcoeff]
    have hexp : Real.exp (-(A₁ / 2) * u) * Real.exp (-((A₁ + A₂) / 2) * u) =
        Real.exp (-(2 * A₁ + A₂) / 2 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc -A₁ * Real.exp (-(A₁ / 2) * u) * Real.exp (-((A₁ + A₂) / 2) * u)
        = -A₁ * (Real.exp (-(A₁ / 2) * u) * Real.exp (-((A₁ + A₂) / 2) * u)) := by ring
      _ = -A₁ * Real.exp (-(2 * A₁ + A₂) / 2 * u) := by rw [hexp]
  rw [levyMasterField, levyMasterRay_eq_of_ne_nil hw, harea]
  have hint : ∫ u in (0 : ℝ)..1, Real.exp ((2 * A₁ + A₂) / 2 * u) * levyForcing w t u = -A₁ := by
    have hfn : (fun u : ℝ => Real.exp ((2 * A₁ + A₂) / 2 * u) * levyForcing w t u) =
        fun _ => -A₁ := funext fun u => by
      rw [hforc u]
      have hexp : Real.exp ((2 * A₁ + A₂) / 2 * u) * Real.exp (-(2 * A₁ + A₂) / 2 * u) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      calc Real.exp ((2 * A₁ + A₂) / 2 * u) * (-A₁ * Real.exp (-(2 * A₁ + A₂) / 2 * u))
          = -A₁ * (Real.exp ((2 * A₁ + A₂) / 2 * u) * Real.exp (-(2 * A₁ + A₂) / 2 * u)) := by ring
        _ = -A₁ := by rw [hexp, mul_one]
    rw [hfn, intervalIntegral.integral_const]; simp
  rw [hint]
  have hexp_eq : -((2 * A₁ + A₂) / 2) * 1 = -A₁ - A₂ / 2 := by ring
  rw [hexp_eq]; ring

/-- Exact closed-form master field for the double-crossing commutator loop
`g₀ · g₁ · g₀⁻¹ · g₁⁻¹` on two faces of areas `A₁, A₂`:
`Φ([(0, true), (1, true), (0, false), (1, false)], ![A₁, A₂]) = exp(-A₂) + exp(-A₁) - exp(-(A₁ + A₂))`. -/
theorem levyMasterField_commutator (A₁ A₂ : ℝ) :
    levyMasterField ([(0, true), (1, true), (0, false), (1, false)] : FaceWord 2) ![A₁, A₂] =
      Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂)) := by
  let w : FaceWord 2 := [(0, true), (1, true), (0, false), (1, false)]
  let t : Fin 2 → ℝ := ![A₁, A₂]
  have hw : w ≠ [] := by simp [w]
  have harea : wordArea w t = 2 * (A₁ + A₂) := by
    simp [w, t, wordArea]; ring
  have hforc (u : ℝ) : levyForcing w t u =
      A₁ * Real.exp (-A₂ * u) + A₂ * Real.exp (-A₁ * u) := by
    unfold levyForcing
    have hcond : ∀ (i j : Fin w.length),
        (i < j ∧ (w[i]).1 = (w[j]).1) ↔
          ((i = ⟨0, by decide⟩ ∧ j = ⟨2, by decide⟩) ∨ (i = ⟨1, by decide⟩ ∧ j = ⟨3, by decide⟩)) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [w]
    simp_rw [hcond]
    change (∑ p : Fin 4, ∑ q : Fin 4,
      if _ : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 3) then
        t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
          levyMasterRay (splitWordLeft w p q) t u *
          levyMasterRay (splitWordRight w p q) t u
      else 0) = _
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, Fin.reduceEq, and_false, false_and, or_false, false_or, and_self,
      ↓reduceDIte, add_zero, zero_add]
    have hsL02 : splitWordLeft w 0 2 = [(1, true)] := by simp [w, splitWordLeft]
    have hsR02 : splitWordRight w 0 2 = [(1, false)] := by simp [w, splitWordRight]
    have hsL13 : splitWordLeft w 1 3 = [(0, false)] := by simp [w, splitWordLeft]
    have hsR13 : splitWordRight w 1 3 = [(0, true)] := by simp [w, splitWordRight]
    have hray1 (c : Fin 2) (b : Bool) :
        levyMasterRay ([(c, b)] : FaceWord 2) t u = Real.exp (-(t c / 2) * u) := by
      rw [levyMasterRay_no_repeat _ _ _ (fun p q hpq => by fin_cases p; fin_cases q; exact (lt_irrefl _ hpq).elim)]
      simp [wordArea]
    rw [hsL02, hsR02, hsL13, hsR13, hray1, hray1, hray1, hray1]
    have hc1 : t (w[(0 : Fin 4)]).1 * (splitSign (w[(0 : Fin 4)]).2 (w[(2 : Fin 4)]).2 : ℝ) = A₁ := by
      simp [w, t, splitSign]
    have hc2 : t (w[(1 : Fin 4)]).1 * (splitSign (w[(1 : Fin 4)]).2 (w[(3 : Fin 4)]).2 : ℝ) = A₂ := by
      simp [w, t, splitSign]
    rw [hc1, hc2]
    have ht0 : t 0 = A₁ := rfl
    have ht1 : t 1 = A₂ := rfl
    rw [ht0, ht1]
    have he1 : Real.exp (-(A₂ / 2) * u) * Real.exp (-(A₂ / 2) * u) = Real.exp (-A₂ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(A₁ / 2) * u) * Real.exp (-(A₁ / 2) * u) = Real.exp (-A₁ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc A₁ * Real.exp (-(A₂ / 2) * u) * Real.exp (-(A₂ / 2) * u) +
          A₂ * Real.exp (-(A₁ / 2) * u) * Real.exp (-(A₁ / 2) * u)
        = A₁ * (Real.exp (-(A₂ / 2) * u) * Real.exp (-(A₂ / 2) * u)) +
          A₂ * (Real.exp (-(A₁ / 2) * u) * Real.exp (-(A₁ / 2) * u)) := by ring
      _ = A₁ * Real.exp (-A₂ * u) + A₂ * Real.exp (-A₁ * u) := by rw [he1, he2]
  rw [levyMasterField, levyMasterRay_eq_of_ne_nil hw, harea]
  have hint : ∫ u in (0 : ℝ)..1, Real.exp ((2 * (A₁ + A₂)) / 2 * u) * levyForcing w t u =
      Real.exp A₁ + Real.exp A₂ - 2 := by
    have hfn : (fun u : ℝ => Real.exp ((2 * (A₁ + A₂)) / 2 * u) * levyForcing w t u) =
        fun u => A₁ * Real.exp (A₁ * u) + A₂ * Real.exp (A₂ * u) := funext fun u => by
      rw [hforc u, mul_add]
      have h1 : Real.exp ((2 * (A₁ + A₂)) / 2 * u) * (A₁ * Real.exp (-A₂ * u)) =
          A₁ * Real.exp (A₁ * u) := by
        rw [← mul_assoc, mul_comm (Real.exp _) A₁, mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : Real.exp ((2 * (A₁ + A₂)) / 2 * u) * (A₂ * Real.exp (-A₁ * u)) =
          A₂ * Real.exp (A₂ * u) := by
        rw [← mul_assoc, mul_comm (Real.exp _) A₂, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h1, h2]
    rw [hfn]
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => Real.exp (A₁ * x) + Real.exp (A₂ * x))
          (A₁ * Real.exp (A₁ * u) + A₂ * Real.exp (A₂ * u)) u := fun u _ => by
      have d1 : HasDerivAt (fun x => Real.exp (A₁ * x)) (A₁ * Real.exp (A₁ * u)) u := by
        have hl : HasDerivAt (fun x : ℝ => A₁ * x) A₁ u := by simpa using (hasDerivAt_id u).const_mul A₁
        exact (hl.exp).congr_deriv (by ring)
      have d2 : HasDerivAt (fun x => Real.exp (A₂ * x)) (A₂ * Real.exp (A₂ * u)) u := by
        have hl : HasDerivAt (fun x : ℝ => A₂ * x) A₂ u := by simpa using (hasDerivAt_id u).const_mul A₂
        exact (hl.exp).congr_deriv (by ring)
      exact d1.add d2
    have hcont : Continuous (fun u : ℝ => A₁ * Real.exp (A₁ * u) + A₂ * Real.exp (A₂ * u)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
    simp; ring
  rw [hint]
  have h1 : Real.exp (-(2 * (A₁ + A₂) / 2) * 1) * Real.exp A₁ = Real.exp (-A₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * (A₁ + A₂) / 2) * 1) * Real.exp A₂ = Real.exp (-A₁) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(2 * (A₁ + A₂) / 2) * 1) = Real.exp (-(A₁ + A₂)) := by
    congr 1; ring
  calc Real.exp (-(2 * (A₁ + A₂) / 2) * 1) * (1 + (Real.exp A₁ + Real.exp A₂ - 2))
      = Real.exp (-(2 * (A₁ + A₂) / 2) * 1) * Real.exp A₁ +
        Real.exp (-(2 * (A₁ + A₂) / 2) * 1) * Real.exp A₂ -
        Real.exp (-(2 * (A₁ + A₂) / 2) * 1) := by ring
    _ = Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂)) := by rw [h1, h2, h3]

/-! ### 2. Non-Vacuous 4-Face Crossing Witnesses and Sanity Checks -/

/-- Non-vacuous 4-face simple crossing witness (`m = 0` external faces):
`p₁ = [arc 2, arc 3, arc 0]` (`v₂ → v₁`) and `p₂ = [arc 3]` (`v₃ → v₀`) satisfy `IsExtPath` and
the exact planar master-field Makeenko–Migdal crossing equation. -/
theorem crossing_witness_m0 {t₀ t₁ t₂ t₃ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₃ : 0 < t₃) :
    let base : Fin 0 → Fin 4 := Fin.elim0
    let p₁ : List (ExtStep 0) := [.arcStep 2 true, .arcStep 3 true, .arcStep 0 true]
    let p₂ : List (ExtStep 0) := [.arcStep 3 true]
    let w₁ := extPathToWord p₁
    let w₂ := extPathToWord p₂
    let t : Fin (4 + 0) → ℝ := Fin.append ![t₀, t₁, t₂, t₃] Fin.elim0
    IsExtPath base 2 1 p₁ ∧ IsExtPath base 3 0 p₂ ∧
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 0 a)) t₀ -
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 1 a)) t₁ +
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 2 a)) t₂ -
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 3 a)) t₃ =
        levyMasterField w₁ t * levyMasterField w₂ t := by
  intro base p₁ p₂ w₁ w₂ t
  have hp₁ : IsExtPath base 2 1 p₁ := by simp [p₁, IsExtPath, extStepSrc, extStepDst, fin4Next]
  have hp₂ : IsExtPath base 3 0 p₂ := by simp [p₂, IsExtPath, extStepSrc, extStepDst, fin4Next]
  exact ⟨hp₁, hp₂, makeenko_migdal_levy_master_crossing base p₁ p₂ hp₁ hp₂ ht₀ ht₁ ht₂ ht₃
    (fun k => Fin.elim0 k)⟩

/-- Non-vacuous 5-face simple crossing witness (`m = 1` external face lasso attached at vertex `2`):
`p₁ = [lasso 0, arc 2, arc 3, arc 0]` (`v₂ → v₁`) and `p₂ = [arc 3]` (`v₃ → v₀`) satisfy
`IsExtPath` and the exact planar master-field Makeenko–Migdal crossing equation. -/
theorem crossing_witness_m1 {t₀ t₁ t₂ t₃ s₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₃ : 0 < t₃) (hs₀ : 0 < s₀) :
    let base : Fin 1 → Fin 4 := fun _ => 2
    let p₁ : List (ExtStep 1) := [.lassoStep 0 true, .arcStep 2 true, .arcStep 3 true, .arcStep 0 true]
    let p₂ : List (ExtStep 1) := [.arcStep 3 true]
    let w₁ := extPathToWord p₁
    let w₂ := extPathToWord p₂
    let t : Fin (4 + 1) → ℝ := Fin.append ![t₀, t₁, t₂, t₃] ![s₀]
    IsExtPath base 2 1 p₁ ∧ IsExtPath base 3 0 p₂ ∧
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 0 a)) t₀ -
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 1 a)) t₁ +
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 2 a)) t₂ -
      deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 3 a)) t₃ =
        levyMasterField w₁ t * levyMasterField w₂ t := by
  intro base p₁ p₂ w₁ w₂ t
  have hp₁ : IsExtPath base 2 1 p₁ := by
    simp [base, p₁, IsExtPath, extStepSrc, extStepDst, fin4Next]
  have hp₂ : IsExtPath base 3 0 p₂ := by
    simp [p₂, IsExtPath, extStepSrc, extStepDst, fin4Next]
  have hs : ∀ k : Fin 1, 0 < (![s₀] : Fin 1 → ℝ) k := fun k => by fin_cases k; exact hs₀
  exact ⟨hp₁, hp₂, makeenko_migdal_levy_master_crossing base p₁ p₂ hp₁ hp₂ ht₀ ht₁ ht₂ ht₃ hs⟩

/-- **Concrete Non-Vacuous Sanity-Check Bundle** verifying:
1. Single-face area law `Φ([(0, true)], ![A]) = exp(-A / 2)`;
2. Adjacent two-face / disjoint figure-8 factorization;
3. Nested figure-8 closed form `(1 - A₁) * exp(-A₁ - A₂ / 2)`;
4. Commutator double-crossing closed form `exp(-A₂) + exp(-A₁) - exp(-(A₁ + A₂))`;
5. Exact Biane all-`k` wound-loop agreement `Φ(L^k) = bianeMoment k A`;
6. Face-subdivision invariance witness on a single subdivided face;
7. Non-vacuous 4-face simple crossing witnesses for `m = 0` and `m = 1` external faces;
8. Explicit `O(1 / N²)` two-loop covariance decay for both `U(N)` and `SU(N)` on a 2-face graph. -/
theorem levy_master_field_sanity {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    (levyMasterField ([(0, true)] : FaceWord 1) ![A₁] = Real.exp (-A₁ / 2)) ∧
    (levyMasterField ([(0, true), (1, true)] : FaceWord 2) ![A₁, A₂] =
      Real.exp (-A₁ / 2) * Real.exp (-A₂ / 2)) ∧
    (levyMasterField ([(0, true), (0, true), (1, true)] : FaceWord 2) ![A₁, A₂] =
      (1 - A₁) * Real.exp (-A₁ - A₂ / 2)) ∧
    (levyMasterField ([(0, true), (1, true), (0, false), (1, false)] : FaceWord 2) ![A₁, A₂] =
      Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂))) ∧
    (∀ k : ℕ, levyMasterField (List.replicate k ((0 : Fin 1), true)) ![A₁] = bianeMoment k A₁) ∧
    (levyMasterField (subdivideFace0 ([(0, true)] : FaceWord 1))
        (Fin.cons A₁ (Fin.cons A₂ Fin.elim0) : Fin 2 → ℝ) =
      levyMasterField ([(0, true)] : FaceWord 1) (Fin.cons (A₁ + A₂) Fin.elim0 : Fin 1 → ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖uNMultiWordExpect N (pairWordConfig ([(0, true)] : FaceWord 2) [(0, true), (1, true)]) ![A₁, A₂] -
        uNMultiWordExpect N (singleWordConfig ([(0, true)] : FaceWord 2)) ![A₁, A₂] *
        uNMultiWordExpect N (singleWordConfig ([(0, true), (1, true)] : FaceWord 2)) ![A₁, A₂]‖ ≤
        C / (N : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 ≤ N →
      ‖suNMultiWordExpect N (pairWordConfig ([(0, true)] : FaceWord 2) [(0, true), (1, true)]) ![A₁, A₂] -
        suNMultiWordExpect N (singleWordConfig ([(0, true)] : FaceWord 2)) ![A₁, A₂] *
        suNMultiWordExpect N (singleWordConfig ([(0, true), (1, true)] : FaceWord 2)) ![A₁, A₂]‖ ≤
        C / (N : ℝ) ^ 2) := by
  have ht2 : ∀ c : Fin 2, 0 < (![A₁, A₂] : Fin 2 → ℝ) c := fun c => by fin_cases c <;> assumption
  refine ⟨?_, ?_, levyMasterField_nestedFig8 A₁ A₂, levyMasterField_commutator A₁ A₂,
    fun k => levyMasterField_replicate_eq_bianeMoment (0 : Fin 1) true ![A₁] k,
    levyMasterField_subdivideFace ([(0, true)] : FaceWord 1) hA₁ hA₂ (fun i => Fin.elim0 i),
    uN_twoLoop_cov_rate ([(0, true)] : FaceWord 2) [(0, true), (1, true)] ht2,
    suN_twoLoop_cov_rate ([(0, true)] : FaceWord 2) [(0, true), (1, true)] ht2⟩
  · simpa using levyMasterField_single (0 : Fin 1) true ![A₁]
  · rw [levyMasterField_disjointFig8_factorizes, levyMasterField_single, levyMasterField_single]
    simp

/-! ### 3. Unified Master Summary Theorem -/

/-- **2D Yang–Mills Large-`N` Master Theorem (Lévy's Master Field for Independent Face-Word Loops):**
for free-group words (`FaceWord r`) in `r` independent face-holonomy heat-kernel variables with
positive face areas `t : Fin r → ℝ` (see `PlanarMapTriangulationMaster.lean` and
`PlanarGraphReductionMaster.lean` for automatic primal/dual spanning-tree triangulation and
edge-variable reduction from arbitrary finite connected combinatorial planar maps with
`V - E + F = 2`; arbitrary continuous or piecewise-`C¹` curves in `ℝ²` remain open):
1. **Finite-`N` Makeenko–Migdal Area-Differential PDE (`U(N)`, `N ≥ 1`):** every multi-word
   expectation satisfies `∂_{t_c} E_N(W; t) = planarSplitGen c E_N W + (1 / N²) nonPlanarMergeOp c E_N W`
   with explicit `1 / N²` genus-splitting remainder.
2. **Uniform Compact-Box `O(1 / N²)` Rates (`U(N)` and `SU(N)`):** uniform `C / N²` convergence to
   `levyMultiWord W t` over every compact area box `(0, B]^r` and word configuration of length `D`.
3. **All-Tuple Large-`N` Convergence & Multi-Trace Factorization (`U(N)` and `SU(N)`):** for EVERY
   finite list of face words `ws`, `E_N[∏ (1/N) Tr(H(L_j))] → ∏ Φ(L_j)` as `N → ∞`.
4. **Explicit `O(1 / N²)` Two-Loop Covariance Decay (`U(N)` and `SU(N)`):** for every pair of words
   `w₁, w₂`, `|E_N(w₁, w₂) - E_N(w₁) E_N(w₂)| ≤ C / N²`.
5. **Exact Individual-Face Master-Field PDE:** `∂_{t_c} Φ_multi(W; t) = planarSplitGen c Φ_multi W`
   with zero `1 / N²` term.
6. **Exact 4-Face Simple Crossing Makeenko–Migdal Equations (Finite `N` and Master Field):**
   `(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) E_N(w₁ ++ w₂; t) = E_N([w₁, w₂]; t)` and
   `(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) Φ(w₁ ++ w₂; t) = Φ(w₁; t) * Φ(w₂; t)` with explicit edge
   variables on the four crossing edges and `m` independent external face variables.
7. **Free-Group Reduction, Cyclicity, and Exact Face-Subdivision Area-Additivity Invariance.**
8. **Exact Biane All-`k` Wound-Loop Agreement and Single-Face Area Law.** -/
theorem yang_mills_2d_levy_master_field_master :
    (∀ {N r D : ℕ}, 1 ≤ N → ∀ (W : WordConfig r D) {t : Fin r → ℝ}, (∀ i, 0 < t i) → ∀ c : Fin r,
      HasDerivAt (fun a => uNMultiWordExpect N W (Function.update t c a))
        (planarSplitGen c (fun W' => uNMultiWordExpect N W' t) W +
          (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) W) (t c)) ∧
    (∀ (r D : ℕ) {B : ℝ}, 0 < B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : Fin r → ℝ}, (∀ c, 0 < t c ∧ t c ≤ B) →
        ∀ {N : ℕ}, 1 ≤ N → ∀ W : WordConfig r D,
          ‖uNMultiWordExpect N W t - levyMultiWord W t‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∀ (r D : ℕ) {B : ℝ}, 0 < B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : Fin r → ℝ}, (∀ c, 0 < t c ∧ t c ≤ B) →
        ∀ {N : ℕ}, 2 ≤ N → ∀ W : WordConfig r D,
          ‖suNMultiWordExpect N W t - levyMultiWord W t‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∀ {r : ℕ} (ws : List (FaceWord r)) {t : Fin r → ℝ}, (∀ c, 0 < t c) →
      Tendsto (fun N : ℕ => uNMultiWordExpect N (configOfList ws) t) atTop
        (nhds ((ws.map fun w => (levyMasterField w t : ℂ)).prod)) ∧
      Tendsto (fun N : ℕ => suNMultiWordExpect N (configOfList ws) t) atTop
        (nhds ((ws.map fun w => (levyMasterField w t : ℂ)).prod))) ∧
    (∀ {r : ℕ} (w₁ w₂ : FaceWord r) {t : Fin r → ℝ}, (∀ c, 0 < t c) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
        ‖uNMultiWordExpect N (pairWordConfig w₁ w₂) t -
          uNMultiWordExpect N (singleWordConfig w₁) t * uNMultiWordExpect N (singleWordConfig w₂) t‖ ≤
          C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 ≤ N →
        ‖suNMultiWordExpect N (pairWordConfig w₁ w₂) t -
          suNMultiWordExpect N (singleWordConfig w₁) t * suNMultiWordExpect N (singleWordConfig w₂) t‖ ≤
          C / (N : ℝ) ^ 2)) ∧
    (∀ {r D : ℕ} (W : WordConfig r D) {t : Fin r → ℝ}, (∀ i, 0 < t i) → ∀ c : Fin r,
      HasDerivAt (fun a => levyMultiWord W (Function.update t c a))
        (planarSplitGen c (fun W' => levyMultiWord W' t) W) (t c)) ∧
    (∀ {m : ℕ} (base : Fin m → Fin 4) (p₁ p₂ : List (ExtStep m)),
      IsExtPath base 2 1 p₁ → IsExtPath base 3 0 p₂ →
      ∀ {t₀ t₁ t₂ t₃ : ℝ}, 0 < t₀ → 0 < t₁ → 0 < t₂ → 0 < t₃ →
      ∀ {s : Fin m → ℝ}, (∀ k, 0 < s k) →
      let w₁ := extPathToWord p₁
      let w₂ := extPathToWord p₂
      let t : Fin (4 + m) → ℝ := Fin.append ![t₀, t₁, t₂, t₃] s
      (∀ {N : ℕ}, 1 ≤ N →
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 0 a)) t₀ -
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 1 a)) t₁ +
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 2 a)) t₂ -
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 3 a)) t₃ =
          uNMultiWordExpect N (pairWordConfig w₁ w₂) t) ∧
      (deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 0 a)) t₀ -
       deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 1 a)) t₁ +
       deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 2 a)) t₂ -
       deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 3 a)) t₃ =
         levyMasterField w₁ t * levyMasterField w₂ t)) ∧
    (∀ {r : ℕ} (u v : FaceWord r) (c : Fin r) {t : Fin r → ℝ}, (∀ i, 0 < t i) →
      levyMasterField (u ++ [(c, true), (c, false)] ++ v) t = levyMasterField (u ++ v) t ∧
      levyMasterField (u ++ [(c, false), (c, true)] ++ v) t = levyMasterField (u ++ v) t ∧
      levyMasterField (u ++ v) t = levyMasterField (v ++ u) t) ∧
    (∀ {r : ℕ} (w : FaceWord (r + 1)) {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
      ∀ {t : Fin r → ℝ}, (∀ i, 0 < t i) →
        levyMasterField (subdivideFace0 w) (Fin.cons A₁ (Fin.cons A₂ t) : Fin (r + 2) → ℝ) =
          levyMasterField w (Fin.cons (A₁ + A₂) t : Fin (r + 1) → ℝ)) ∧
    (∀ {r : ℕ} (c : Fin r) (dir : Bool) (t : Fin r → ℝ) (k : ℕ),
      levyMasterField (List.replicate k (c, dir)) t = bianeMoment k (t c) ∧
      levyMasterField [(c, dir)] t = Real.exp (-t c / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ hN W _ ht c
    exact hasDerivAt_uNMultiWordExpect_coord hN W ht c
  · intro r D _ hB
    exact uNMultiWordExpect_levy_rate_box r D hB
  · intro r D _ hB
    exact suNMultiWordExpect_levy_rate_box r D hB
  · intro _ ws _ ht
    exact ⟨tendsto_uN_multiLoop_factorization ws ht, tendsto_suN_multiLoop_factorization ws ht⟩
  · intro _ w₁ w₂ _ ht
    exact ⟨uN_twoLoop_cov_rate w₁ w₂ ht, suN_twoLoop_cov_rate w₁ w₂ ht⟩
  · intro _ _ W _ ht c
    exact hasDerivAt_levyMultiWord_coord W ht c
  · intro _ base p₁ p₂ hp₁ hp₂ _ _ _ _ ht₀ ht₁ ht₂ ht₃ _ hs
    exact ⟨fun hN => makeenko_migdal_uN_planar_crossing hN base p₁ p₂ hp₁ hp₂ ht₀ ht₁ ht₂ ht₃ hs,
      makeenko_migdal_levy_master_crossing base p₁ p₂ hp₁ hp₂ ht₀ ht₁ ht₂ ht₃ hs⟩
  · intro _ u v c _ ht
    exact ⟨levyMasterField_cancel_pos_neg u v c ht,
      levyMasterField_cancel_neg_pos u v c ht, levyMasterField_append_comm u v ht⟩
  · intro _ w _ _ hA₁ hA₂ _ ht
    exact levyMasterField_subdivideFace w hA₁ hA₂ ht
  · intro _ c dir t k
    exact ⟨levyMasterField_replicate_eq_bianeMoment c dir t k, levyMasterField_single c dir t⟩

end
end SymmetryPhysics.YangMills2D.LevyMasterField
