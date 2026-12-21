/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.SeventhRefl

/-!
# Concrete 2,903,040-Element Weyl Group `W(E₇) ⊂ N_{CompactE7}(T⁷)`

Builds on `CompactE7SeventhRefl` to realize all `2,903,040` elements of `W(E₇)` concretely inside
the normalizer `N_{CompactE7}(T⁷)`:

1. Pushforward `e6ToE7_conj_e7TorusAngle` of all six `CompactE6` simple reflections and all
   `51,840` elements of `W(E₆)` into `CompactE7`, plus the exact Weyl action of `e7FlipJ`
   (`e7FlipJ_conj_e7TorusAngle`) and an explicit realization `e7NegOneWeylElem` of `-1 ∈ W(E₇)`.
2. Unified seven concrete simple reflections `e7SimpleRefl (i : Fin 7) : CompactE7`, full
   `2,903,040`-element realization (`compactE7_realizes_all_weyl`), faithfulness on `T⁷`
   (`e7Weyl_action_faithful_on_e7Torus`), and class-function invariance (`e7_classFn_weyl_invariant`).
3. Exact `(E₆ × U(1)) / ℤ₃` centralizer classification (`e6U1ToE7_ker_card`,
   `e7E6U1Centralizer_eq_range`, `e6U1ToE7_trace_branching`).
-/

namespace EverythingIsALie.CompactLie.E7Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
noncomputable section

/-! ### 1. Pushforward of `W(E₆)` via `e6ToE7` and Exact Weyl Action of `e7FlipJ` -/

theorem e6ToE7_conj_e7TorusAngle {g : CompactE6} {A : E6Weyl}
    (hg : ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct A φ))
    (ψ : Fin 7 → ℝ) :
    e6ToE7 g * e7TorusAngle ψ * (e6ToE7 g)⁻¹ = e7TorusAngle (e7WeylAngleAct (e7Stab A) ψ) := by
  rw [e7TorusAngle_eq_u1_e6, e7TorusAngle_eq_u1_e6, (e7Angle_stab A ψ).1, (e7Angle_stab A ψ).2, ← hg]
  rw [← mul_assoc, ← u1ToE7_comm_e6ToE7, mul_assoc, mul_assoc, ← map_inv, ← map_mul, ← map_mul, mul_assoc]

/-- The even sign flip `sFlip0123 ∈ EvenSignedPerm 5` negating `v₀, v₁, v₂, v₃` in `W(D₅) ⊂ W(E₆)`. -/
def e7FlipS4 : EvenSignedPerm 5 := ⟨(1, ![true, true, true, true, false]), by decide⟩

/-- Exact Weyl element realized on `T⁷` by the concrete symplectic flip `e7FlipJ ∈ CompactE7`. -/
def e7FlipJWeyl : E7Weyl := CompactE7.e7NegOne * e7Stab (e6Stab e7FlipS4)

private lemma e6ChargeConj_e6TorusV (v : Fin 6 → ℝ) :
    CompactE6Group.e6ChargeConj (e6TorusV v) = e6TorusV ![v 0, v 1, v 2, v 3, -v 4, -v 5] := by
  have hpc (t : ℝ) : (starRingEnd ℂ) (phaseC t) = phaseC (-t) := (phaseC_neg t).symm
  unfold e6TorusV; rw [e6Torus, e6Torus, map_mul]
  have hf4 : CompactE6Group.e6ChargeConj (f4ToE6 (f4Torus (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))) =
      f4ToE6 (f4Torus (f4SO8ToTorus ![v 0, v 1, v 2, v 3])) := Subtype.ext <| Subtype.ext <| by
    ext i j; change (starRingEnd ℂ) ((f4ToE6 (f4Torus (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))).1.1 i j) = _
    simp [f4ToE6]
  have hph : CompactE6Group.e6ChargeConj (e6PhaseTorus (v 5) (-(v 4 + v 5) / 2)) =
      e6PhaseTorus (-v 5) (-(-v 4 + -v 5) / 2) := Subtype.ext <| Subtype.ext <| by
    have hneg : -(-(v 4 + v 5) / 2) = -(-v 4 + -v 5) / 2 := by ring
    rw [← hneg]
    change (e6PhaseMat (v 5) (-(v 4 + v 5) / 2)).map (starRingEnd ℂ) = e6PhaseMat (-v 5) (-(-(v 4 + v 5) / 2))
    ext i j
    obtain ⟨s, rfl⟩ := albertEquiv.surjective i; obtain ⟨t, rfl⟩ := albertEquiv.surjective j
    simp only [Matrix.map_apply, e6PhaseMat, blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases s with k | (a | (a | a)) <;> rcases t with l | (b | (b | b)) <;> try (simp; done)
    · fin_cases k <;> fin_cases l <;>
        (simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]; try simp; try (rw [hpc]; try (congr 1; ring)))
    all_goals
      (by_cases h : a = b
       · subst h; simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hpc]; try (congr 1; ring)
       · simp [h])
  rw [hf4, hph]; rfl

private lemma e6ChargeConj_e6TorusAngle (φ : Fin 6 → ℝ) :
    CompactE6Group.e6ChargeConj (e6TorusAngle φ) = e6TorusAngle (-(e6WeylAngleAct (e6Stab e7FlipS4) φ)) := by
  rw [e6TorusAngle_eq_e6TorusV φ, e6ChargeConj_e6TorusV, e6TorusAngle_eq_e6TorusV]
  congr 1; rw [show e6AngleToV (-(e6WeylAngleAct (e6Stab e7FlipS4) φ)) = -(e6AngleToV (e6WeylAngleAct (e6Stab e7FlipS4) φ)) by
    ext i; fin_cases i <;> (simp [e6AngleToV]; ring), e6AngleToV_stab]
  ext i; refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Pi.neg_apply, Fin.lastCases_last]; simp
  · simp only [Pi.neg_apply, e7FlipS4, Fin.lastCases_castSucc,
      show ∀ m : Fin 5, (1 : Equiv.Perm (Fin 5)).symm m = m from fun _ => rfl]
    fin_cases k <;> simp

/-- **Exact Weyl Action of `e7FlipJ`:** the concrete inner flip `e7FlipJ ∈ CompactE7` realizes
`e7FlipJWeyl = -1 · e7Stab(sFlip0123) ∈ W(E₇)` on `e7TorusAngle`. -/
theorem e7FlipJ_conj_e7TorusAngle (ψ : Fin 7 → ℝ) :
    e7FlipJ * e7TorusAngle ψ * e7FlipJ⁻¹ = e7TorusAngle (e7WeylAngleAct e7FlipJWeyl ψ) := by
  rw [e7TorusAngle_eq_u1_e6, e7TorusAngle_eq_u1_e6,
    show e7FlipJ * (u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))) * e7FlipJ⁻¹ =
      (e7FlipJ * u1ToE7 (e7AngleToU1 ψ) * e7FlipJ⁻¹) * (e7FlipJ * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ)) * e7FlipJ⁻¹) by group,
    e7FlipJ_conj_u1, e7FlipJ_conj_e6, e6ChargeConj_e6TorusAngle]
  rw [e7FlipJWeyl, e7WeylAngleAct_mul, e7WeylAngleAct_negOne, e7AngleToU1_neg, e7AngleToE6_neg,
    (e7Angle_stab (e6Stab e7FlipS4) ψ).1, (e7Angle_stab (e6Stab e7FlipS4) ψ).2]

/-- Explicit `CompactE6` element realizing `e6Stab e7FlipS4` and explicit `CompactE7` realization of `-1 ∈ W(E₇)`. -/
def e6Flip0123Elem : CompactE6 :=
  let f01 := e6SimpleRefl 1 * e6SimpleRefl 2
  let c := e6SimpleRefl 3 * e6SimpleRefl 4 * e6SimpleRefl 2 * e6SimpleRefl 3
  f01 * (c * f01 * c⁻¹)

def e7NegOneWeylElem : CompactE7 := e7FlipJ * e6ToE7 e6Flip0123Elem

theorem e6Flip0123Elem_conj (φ : Fin 6 → ℝ) :
    e6Flip0123Elem * e6TorusAngle φ * e6Flip0123Elem⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Stab e7FlipS4) φ) := by
  have hconj {g₁ g₂ : CompactE6} {w₁ w₂ : E6Weyl}
      (hg₁ : ∀ ψ, g₁ * e6TorusAngle ψ * g₁⁻¹ = e6TorusAngle (e6WeylAngleAct w₁ ψ))
      (hg₂ : ∀ ψ, g₂ * e6TorusAngle ψ * g₂⁻¹ = e6TorusAngle (e6WeylAngleAct w₂ ψ)) :
      ∀ ψ, (g₁ * g₂) * e6TorusAngle ψ * (g₁ * g₂)⁻¹ = e6TorusAngle (e6WeylAngleAct (w₁ * w₂) ψ) := fun ψ => by
    calc (g₁ * g₂) * e6TorusAngle ψ * (g₁ * g₂)⁻¹ = g₁ * (g₂ * e6TorusAngle ψ * g₂⁻¹) * g₁⁻¹ := by group
      _ = e6TorusAngle (e6WeylAngleAct (w₁ * w₂) ψ) := by rw [hg₂ ψ, hg₁, e6WeylAngleAct_mul]
  have hinv {g : CompactE6} {w : E6Weyl} (hg : ∀ ψ, g * e6TorusAngle ψ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w ψ)) :
      ∀ ψ, g⁻¹ * e6TorusAngle ψ * (g⁻¹)⁻¹ = e6TorusAngle (e6WeylAngleAct w⁻¹ ψ) := fun ψ => by
    have h := hg (e6WeylAngleAct w⁻¹ ψ); rw [← e6WeylAngleAct_mul, mul_inv_cancel, e6WeylAngleAct_one] at h; rw [← h, inv_inv]; group
  have hf01 := hconj (e6SimpleRefl_conj 1) (e6SimpleRefl_conj 2)
  have hc := hconj (hconj (hconj (e6SimpleRefl_conj 3) (e6SimpleRefl_conj 4)) (e6SimpleRefl_conj 2)) (e6SimpleRefl_conj 3)
  have hall := hconj hf01 (hconj (hconj hc hf01) (hinv hc))
  have hc_inv : (e6Refl 3 * e6Refl 4 * e6Refl 2 * e6Refl 3)⁻¹ = e6Refl 3 * e6Refl 2 * e6Refl 4 * e6Refl 3 :=
    inv_eq_of_mul_eq_one_right (by decide)
  have hw : (e6Refl 1 * e6Refl 2) * ((e6Refl 3 * e6Refl 4 * e6Refl 2 * e6Refl 3) * (e6Refl 1 * e6Refl 2) *
      (e6Refl 3 * e6Refl 2 * e6Refl 4 * e6Refl 3)) = e6Stab e7FlipS4 := by decide
  have h := hall φ; rw [hc_inv, hw] at h; exact h

theorem e7NegOneWeylElem_conj (ψ : Fin 7 → ℝ) :
    e7NegOneWeylElem * e7TorusAngle ψ * e7NegOneWeylElem⁻¹ = e7TorusAngle (e7WeylAngleAct CompactE7.e7NegOne ψ) := by
  have hsq : e6Stab e7FlipS4 * e6Stab e7FlipS4 = 1 := by decide
  rw [e7NegOneWeylElem, show e7FlipJ * e6ToE7 e6Flip0123Elem * e7TorusAngle ψ * (e7FlipJ * e6ToE7 e6Flip0123Elem)⁻¹ =
      e7FlipJ * (e6ToE7 e6Flip0123Elem * e7TorusAngle ψ * (e6ToE7 e6Flip0123Elem)⁻¹) * e7FlipJ⁻¹ by group,
    e6ToE7_conj_e7TorusAngle e6Flip0123Elem_conj, e7FlipJ_conj_e7TorusAngle, ← e7WeylAngleAct_mul,
    e7FlipJWeyl, mul_assoc, ← e7Stab_mul, hsq, e7Stab_one, mul_one]

/-! ### 2. All Seven Simple Reflections & Full `2,903,040`-Element Realization -/

/-- **All seven concrete simple reflections `e7SimpleRefl (i : Fin 7) : CompactE7`** normalizing `e7TorusAngle`. -/
def e7SimpleRefl (i : Fin 7) : CompactE7 :=
  Fin.lastCases e7SeventhRefl (fun k => e6ToE7 (e6SimpleRefl k)) i

theorem e7SimpleRefl_conj (i : Fin 7) (ψ : Fin 7 → ℝ) :
    e7SimpleRefl i * e7TorusAngle ψ * (e7SimpleRefl i)⁻¹ = e7TorusAngle (e7WeylAngleAct (e7Refl i) ψ) := by
  refine Fin.lastCases (e7SeventhRefl_conj_e7TorusAngle ψ) (fun k => ?_) i
  simp only [e7SimpleRefl, Fin.lastCases_castSucc]; rw [← e7Stab_e6Refl k]
  exact e6ToE7_conj_e7TorusAngle (e6SimpleRefl_conj k) ψ

/-- Subgroup of `E7Weyl` realized by concrete conjugators `g : CompactE7` normalizing `e7TorusAngle`. -/
def e7RealizedWeyl : Subgroup E7Weyl where
  carrier := { w | ∃ g : CompactE7, ∀ ψ : Fin 7 → ℝ, g * e7TorusAngle ψ * g⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ) }
  one_mem' := ⟨1, fun ψ => by simp [e7WeylAngleAct_one]⟩
  mul_mem' {w₁ w₂} := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun ψ => by
    calc (g₁ * g₂) * e7TorusAngle ψ * (g₁ * g₂)⁻¹ = g₁ * (g₂ * e7TorusAngle ψ * g₂⁻¹) * g₁⁻¹ := by group
      _ = e7TorusAngle (e7WeylAngleAct (w₁ * w₂) ψ) := by rw [h₂ ψ, h₁, e7WeylAngleAct_mul]⟩
  inv_mem' {w} := fun ⟨g, h⟩ => ⟨g⁻¹, fun ψ => by
    have h1 := h (e7WeylAngleAct w⁻¹ ψ); rw [← e7WeylAngleAct_mul, mul_inv_cancel, e7WeylAngleAct_one] at h1; rw [← h1, inv_inv]; group⟩

private def e6Word7 : List (Fin 6) → E6Weyl
  | [] => 1
  | k :: ks => e6Refl k * e6Word7 ks

private def e6WordAct7 : List (Fin 6) → (Fin 6 → ℤ) → (Fin 6 → ℤ)
  | [], v => v
  | k :: ks, v => let u := e6WordAct7 ks v; u - u k • e6SimpleRoot k

private lemma e6Word7_smul (w : List (Fin 6)) (v : Fin 6 → ℤ) : e6Word7 w • v = e6WordAct7 w v := by
  induction w with
  | nil => simp [e6Word7, e6WordAct7]
  | cons k ks ih => rw [e6Word7, mul_smul, ih, e6Refl_mulVec]; rfl

private def e6BarWords7 : Fin 27 → List (Fin 6) :=
  ![[], [5], [4, 5], [3, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [2, 1, 3, 4, 5],
    [0, 2, 3, 4, 5], [0, 2, 1, 3, 4, 5], [3, 2, 1, 3, 4, 5], [3, 0, 2, 1, 3, 4, 5],
    [4, 3, 2, 1, 3, 4, 5], [2, 3, 0, 2, 1, 3, 4, 5], [4, 3, 0, 2, 1, 3, 4, 5],
    [5, 4, 3, 2, 1, 3, 4, 5], [4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 3, 0, 2, 1, 3, 4, 5],
    [3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5], [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5],
    [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]]

/-- **Every element `w ∈ W(E₇)` (all `2,903,040`) is realized by a concrete conjugator `g ∈ CompactE7`.** -/
theorem e7RealizedWeyl_eq_top : e7RealizedWeyl = ⊤ := by
  have hstab (A : E6Weyl) : e7Stab A ∈ e7RealizedWeyl := by
    obtain ⟨g, hg⟩ := compactE6_realizes_all_weyl A
    exact ⟨e6ToE7 g, e6ToE7_conj_e7TorusAngle hg⟩
  have hr6 : e7Refl 6 ∈ e7RealizedWeyl := ⟨e7SeventhRefl, e7SeventhRefl_conj_e7TorusAngle⟩
  have hneg : CompactE7.e7NegOne ∈ e7RealizedWeyl := ⟨e7NegOneWeylElem, e7NegOneWeylElem_conj⟩
  have hsurj : ∀ x ∈ e6Weights27List, ∃ i : Fin 27, e6WordAct7 (e6BarWords7 i) ![0, 0, 0, 0, 0, 1] = -x := by decide
  have hs6 : e7Refl 6 • e7Omega6 = ![0, 0, 0, 0, 0, 1, -1] := by rw [e7Refl_mulVec]; decide
  have hp6 : e7Proj6 ![0, 0, 0, 0, 0, 1, -1] = ![0, 0, 0, 0, 0, 1] := by decide
  have hq6 : e7ChargeQ ![0, 0, 0, 0, 0, 1, -1] = 1 := by decide
  rw [eq_top_iff]; intro M _
  have hmem := e7Weyl_mem_weights56 M (List.mem_toFinset.mpr (by decide) : e7Omega6 ∈ e7Weights56)
  rw [e7Weights56, List.mem_toFinset, e7Weights56List] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
  rcases hmem with ((heq | ⟨x, hx, heq⟩) | ⟨x, hx, heq⟩) | heq
  · obtain ⟨A, rfl⟩ := e7Weyl_eq_stab_of_fix_omega6 heq; exact hstab A
  · obtain ⟨i, hi⟩ := hsurj x hx
    let C : E7Weyl := e7Stab (e6Word7 (e6BarWords7 i)) * e7Refl 6
    have hC : C • e7Omega6 = M • e7Omega6 := by
      rw [← heq]; simp only [C, mul_smul, hs6, e7Stab_smul, e7StabAct, hp6, hq6, e6Word7_smul, hi]
    obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := C⁻¹ * M) (by rw [mul_smul, ← hC, inv_smul_smul])
    rw [show M = C * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab _) hr6) (hstab A)
  · obtain ⟨i, hi⟩ := hsurj x hx
    let C : E7Weyl := CompactE7.e7NegOne * e7Stab (e6Word7 (e6BarWords7 i)) * e7Refl 6
    have hC : C • e7Omega6 = M • e7Omega6 := by
      rw [← heq]; simp only [C, mul_smul, hs6, e7Stab_smul, e7StabAct, hp6, hq6, e6Word7_smul, hi, e7NegOne_smul]
      exact e7Proj6_chargeQ_injective
        (by ext k; simp [e7Proj6, e7FromE6Q])
        (by have hz : e6CenterCharge x = 1 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).2
            have hq1 : e7ChargeQ (e7FromE6Q (-x) 1) = 1 := e7ChargeQ_e7FromE6Q (by rw [map_neg, neg_neg, hz]; rfl)
            have hq2 : e7ChargeQ (e7FromE6Q x (-1)) = -1 := e7ChargeQ_e7FromE6Q (by rw [hz]; decide)
            rw [show e7ChargeQ (-e7FromE6Q (-x) 1) = -e7ChargeQ (e7FromE6Q (-x) 1) by simpa using e7ChargeQ_smul (-1) _, hq1, hq2])
    obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := C⁻¹ * M) (by rw [mul_smul, ← hC, inv_smul_smul])
    rw [show M = C * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (mul_mem hneg (hstab _)) hr6) (hstab A)
  · obtain ⟨A, hA⟩ := e7Weyl_eq_stab_of_fix_omega6 (N := CompactE7.e7NegOne⁻¹ * M)
      (by rw [mul_smul, heq, e7NegOne_inv, e7NegOne_smul, neg_neg])
    rw [show M = CompactE7.e7NegOne * e7Stab A by rw [← hA, mul_inv_cancel_left]]
    exact mul_mem hneg (hstab A)

theorem compactE7_realizes_all_weyl (w : E7Weyl) :
    ∃ g : CompactE7, ∀ ψ : Fin 7 → ℝ, g * e7TorusAngle ψ * g⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ) := by
  have h : w ∈ e7RealizedWeyl := by rw [e7RealizedWeyl_eq_top]; trivial
  exact h

/-! ### 3. Faithfulness of `W(E₇)` on `T⁷` and Class-Function Invariance -/

private lemma phaseC_linear_eq_one_imp_zero (L : (Fin 7 → ℝ) → ℝ)
    (hsmul : ∀ (t : ℝ) (ψ : Fin 7 → ℝ), L (t • ψ) = t * L ψ)
    (h1 : ∀ ψ : Fin 7 → ℝ, phaseC (L ψ) = 1) (ψ : Fin 7 → ℝ) : L ψ = 0 := by
  by_contra hne
  have hpi := h1 ((Real.pi / L ψ) • ψ)
  rw [hsmul, div_mul_cancel₀ _ hne] at hpi
  have hneg : phaseC Real.pi = -1 := by simp [phaseC, Complex.exp_pi_mul_I]
  rw [hneg] at hpi; norm_num at hpi

/-- **Faithfulness of `W(E₇)` on `T⁷`:** distinct elements of `E7Weyl` induce distinct automorphisms of `e7TorusAngle`. -/
theorem e7Weyl_action_faithful_on_e7Torus (w₁ w₂ : E7Weyl)
    (h : ∀ ψ : Fin 7 → ℝ, e7TorusAngle (e7WeylAngleAct w₁ ψ) = e7TorusAngle (e7WeylAngleAct w₂ ψ)) :
    w₁ = w₂ := by
  have h0 : ∀ ψ : Fin 7 → ℝ, e7TorusAngle (e7WeylAngleAct (w₁ * w₂⁻¹) ψ) = e7TorusAngle ψ := fun ψ => by
    have h' := h (e7WeylAngleAct w₂⁻¹ ψ)
    rw [← e7WeylAngleAct_mul, ← e7WeylAngleAct_mul, mul_inv_cancel, e7WeylAngleAct_one] at h'; exact h'
  set w := w₁ * w₂⁻¹
  have hp_lin (f : (Fin 7 → ℝ) → ℝ) (hf : ∀ t ψ, f (t • ψ) = t * f ψ)
      (heq : ∀ ψ, phaseC (f (e7WeylAngleAct w ψ)) = phaseC (f ψ)) (ψ : Fin 7 → ℝ) :
      f (e7WeylAngleAct w ψ) = f ψ := by
    have hdiff := phaseC_linear_eq_one_imp_zero (fun x => f (e7WeylAngleAct w x) - f x)
      (fun t x => by simp only [e7WeylAngleAct, Matrix.mulVec_smul]; rw [hf, hf]; ring)
      (fun x => by rw [sub_eq_add_neg, phaseC_add, heq x, phaseC_neg, phaseC_mul_star]) ψ
    linarith
  have hv_act (ψ : Fin 7 → ℝ) (v : Vec56C) :
      (e7TorusAngle (e7WeylAngleAct w ψ)).1.1 *ᵥ v = (e7TorusAngle ψ).1.1 *ᵥ v := by rw [h0 ψ]
  have hdiag (ψ : Fin 7 → ℝ) :
      let p := e7AngleToTorus ψ
      (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1 = phaseC (-3 * p.1) ∧
      (toAlbertC (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ ofFreud56 (0, albertEC 0, 0, 0))).2.1).1 0 = phaseC (p.1 + 2 * p.2.1) ∧
      (toAlbertC (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ ofFreud56 (0, albertEC 1, 0, 0))).2.1).1 1 = phaseC (p.1 + 2 * p.2.2.1) ∧
      ∀ k : Fin 4,
        (toAlbertC (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ
          ofFreud56 (0, albertOff1C (Pi.single ⟨2 * k.1, by omega⟩ 1 + (-Complex.I) • Pi.single ⟨2 * k.1 + 1, by omega⟩ 1), 0, 0))).2.1).2.1 ⟨2 * k.1, by omega⟩ =
          phaseC (p.1 - p.2.1 + f4Ang1 p.2.2.2 k) := by
    set p := e7AngleToTorus ψ
    refine ⟨by unfold e7TorusAngle; rw [toFreud56_e7Torus_mulVec]; simp [p],
      by unfold e7TorusAngle; rw [toFreud56_e7Torus_mulVec]; simp [albertEC, p],
      by unfold e7TorusAngle; rw [toFreud56_e7Torus_mulVec]; simp [albertEC, p], fun k => by
        unfold e7TorusAngle; rw [toFreud56_e7Torus_mulVec]
        simp only [toFreud56_ofFreud56, albertOff1C, toAlbertC_ofAlbertC, Pi.smul_apply, smul_eq_mul]
        have hrot : ((rot8Mat (f4Ang1 p.2.2.2)).map Complex.ofReal *ᵥ
            (Pi.single ⟨2 * k.1, by omega⟩ (1 : ℂ) + (-Complex.I) • Pi.single ⟨2 * k.1 + 1, by omega⟩ 1)) ⟨2 * k.1, by omega⟩ =
            phaseC (f4Ang1 p.2.2.2 k) := by
          fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
            Matrix.map_apply, rot8Mat, ofC4, toC4, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, phaseC, Complex.exp_mul_I]; simp)
        rw [hrot, ← phaseC_add]⟩
  have hs (ψ : Fin 7 → ℝ) : (e7AngleToTorus (e7WeylAngleAct w ψ)).1 = (e7AngleToTorus ψ).1 := by
    have h1 := hp_lin (fun x => -3 * (e7AngleToTorus x).1) (fun t x => by simp [e7AngleToTorus]; ring)
      (fun x => by rw [← (hdiag (e7WeylAngleAct w x)).1, ← (hdiag x).1, hv_act]) ψ; linarith
  have ha1 (ψ : Fin 7 → ℝ) : (e7AngleToTorus (e7WeylAngleAct w ψ)).2.1 = (e7AngleToTorus ψ).2.1 := by
    have h1 := hp_lin (fun x => (e7AngleToTorus x).1 + 2 * (e7AngleToTorus x).2.1) (fun t x => by simp [e7AngleToTorus, e6AngleToTorus]; ring)
      (fun x => by rw [← (hdiag (e7WeylAngleAct w x)).2.1, ← (hdiag x).2.1, hv_act]) ψ; linarith [hs ψ]
  have ha2 (ψ : Fin 7 → ℝ) : (e7AngleToTorus (e7WeylAngleAct w ψ)).2.2.1 = (e7AngleToTorus ψ).2.2.1 := by
    have h1 := hp_lin (fun x => (e7AngleToTorus x).1 + 2 * (e7AngleToTorus x).2.2.1) (fun t x => by simp [e7AngleToTorus, e6AngleToTorus]; ring)
      (fun x => by rw [← (hdiag (e7WeylAngleAct w x)).2.2.1, ← (hdiag x).2.2.1, hv_act]) ψ; linarith [hs ψ]
  have hth (k : Fin 4) (ψ : Fin 7 → ℝ) : f4Ang1 (e7AngleToTorus (e7WeylAngleAct w ψ)).2.2.2 k = f4Ang1 (e7AngleToTorus ψ).2.2.2 k := by
    have h1 := hp_lin (fun x => (e7AngleToTorus x).1 - (e7AngleToTorus x).2.1 + f4Ang1 (e7AngleToTorus x).2.2.2 k)
      (fun t x => by fin_cases k <;> (simp [e7AngleToTorus, e6AngleToTorus, f4Ang1]; ring))
      (fun x => by rw [← (hdiag (e7WeylAngleAct w x)).2.2.2 k, ← (hdiag x).2.2.2 k, hv_act]) ψ; linarith [hs ψ, ha1 ψ]
  have hpsi (ψ : Fin 7 → ℝ) : e7WeylAngleAct w ψ = ψ := by
    have hthv : (e7AngleToTorus (e7WeylAngleAct w ψ)).2.2.2 = (e7AngleToTorus ψ).2.2.2 := by
      have h0 := hth 0 ψ; have h1 := hth 1 ψ; have h2 := hth 2 ψ; have h3 := hth 3 ψ
      simp only [f4Ang1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      ext k; fin_cases k; · (change (e7AngleToTorus (e7WeylAngleAct w ψ)).2.2.2 0 = (e7AngleToTorus ψ).2.2.2 0; linarith)
      · exact h1
      · exact h2
      · exact h3
    simpa only [e7TorusToAngle_e7AngleToTorus] using congrArg (fun q : ℝ × ℝ × ℝ × (Fin 4 → ℝ) => e7TorusToAngle q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Prod.ext (hs ψ) (Prod.ext (ha1 ψ) (Prod.ext (ha2 ψ) hthv)))
  have hw1 : w = 1 := by
    have hinv : w⁻¹ = 1 := E7Weyl.ext <| by
      ext i j; have hc := congrFun (hpsi (Pi.single i 1)) j
      simp only [e7WeylAngleAct, Matrix.mulVec_single, Pi.single_apply] at hc
      have h1 := Int.cast_injective (α := ℝ) (by simpa [apply_ite (Int.cast : ℤ → ℝ)] using hc :
        ((w⁻¹.val i j : ℤ) : ℝ) = ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ))
      change w⁻¹.val i j = (1 : Matrix (Fin 7) (Fin 7) ℤ) i j
      rw [Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, eq_comm] at h1 ⊢ <;> exact h1
    simpa using congrArg Inv.inv hinv
  exact mul_inv_eq_one.mp hw1

/-- **Consequence:** every conjugation-invariant class function `f : CompactE7 → ℂ` is invariant
under all `2,903,040` elements of `W(E₇)` on `T⁷`. -/
theorem e7_classFn_weyl_invariant (f : CompactE7 → ℂ) (hf : ∀ g h : CompactE7, f (g * h * g⁻¹) = f h)
    (w : E7Weyl) (ψ : Fin 7 → ℝ) :
    f (e7TorusAngle (e7WeylAngleAct w ψ)) = f (e7TorusAngle ψ) := by
  obtain ⟨g, hg⟩ := compactE7_realizes_all_weyl w
  rw [← hg ψ, hf g (e7TorusAngle ψ)]

/-- **Concrete Check:** `e7Char56` is invariant under all `2,903,040` concrete Weyl elements in `CompactE7`. -/
theorem e7_char56_realized_weyl_invariant (w : E7Weyl) (ψ : Fin 7 → ℝ) :
    e7Char56 (e7WeylAngleAct w ψ) = e7Char56 ψ := by
  have htr : ∀ g h : CompactE7, (g * h * g⁻¹).1.1.trace = h.1.1.trace := fun g h => by
    change (g.1.1 * h.1.1 * (g.1⁻¹).1).trace = h.1.1.trace
    rw [unit56_inv_val g.1, Matrix.trace_mul_cycle, unit56_h_mul g.1, Matrix.one_mul]
  have h := e7_classFn_weyl_invariant (fun g : CompactE7 => g.1.1.trace) htr w ψ
  simpa only [e7TorusAngle, e7Torus_angle_trace_eq_e7Char56] using h

/-! ### 4. Exact `(E₆ × U(1)) / ℤ₃` Centralizer Inside `CompactE7` -/

/-- Exact `U(1) = unitary ℂ` embedding into `CompactE7` (`diag(z̄³, z I₂₇, z̄ I₂₇, z³)`). -/
def u1UnitaryMat (z : unitary ℂ) : Mat56C :=
  blockFreud56 (star z.1 ^ 3) (z.1 • (1 : Mat27C)) (star z.1 • (1 : Mat27C)) (z.1 ^ 3)

private lemma u1UnitaryMat_unit (z : unitary ℂ) : u1UnitaryMat z ∈ Matrix.unitaryGroup (Fin 56) ℂ := by
  have hz : z.1 * star z.1 = 1 := z.2.2; have hz' : star z.1 * z.1 = 1 := z.2.1
  have h3 : z.1 ^ 3 * star z.1 ^ 3 = 1 := by rw [show z.1 ^ 3 * star z.1 ^ 3 = (z.1 * star z.1) ^ 3 by ring, hz, one_pow]
  have hS (c : ℂ) (hc : c * star c = 1) : (c • (1 : Mat27C)) * (c • (1 : Mat27C))ᴴ = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, hc, one_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, u1UnitaryMat, blockFreud56_conjTranspose, blockFreud56_mul,
    star_pow, star_star, star_pow, mul_comm (star z.1 ^ 3), h3, hS z.1 hz, hS (star z.1) (by rw [star_star]; exact hz'), blockFreud56_one]

def u1UnitaryToE7 : unitary ℂ →* CompactE7 where
  toFun z :=
    have hz : z.1 * star z.1 = 1 := z.2.2
    have h3 : star z.1 ^ 3 * z.1 ^ 3 = 1 := by rw [show star z.1 ^ 3 * z.1 ^ 3 = (z.1 * star z.1) ^ 3 by ring, hz, one_pow]
    have hsq : star z.1 ^ 2 * z.1 ^ 2 = 1 := by rw [show star z.1 ^ 2 * z.1 ^ 2 = (z.1 * star z.1) ^ 2 by ring, hz, one_pow]
    have hact (x : Vec56C) : toFreud56 (u1UnitaryMat z *ᵥ x) =
        (star z.1 ^ 3 * (toFreud56 x).1, z.1 • (toFreud56 x).2.1, star z.1 • (toFreud56 x).2.2.1, z.1 ^ 3 * (toFreud56 x).2.2.2) := by
      simp [u1UnitaryMat, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec]
    ⟨⟨u1UnitaryMat z, u1UnitaryMat_unit z⟩,
     fun v w => by
       simp only [freudSymp, hact, smul_dotProduct, dotProduct_smul, smul_eq_mul]
       linear_combination (toFreud56 v).1 * (toFreud56 w).2.2.2 * h3 - (toFreud56 v).2.2.2 * (toFreud56 w).1 * h3 +
         dotProduct (toFreud56 v).2.1 (toFreud56 w).2.2.1 * hz - dotProduct (toFreud56 v).2.2.1 (toFreud56 w).2.1 * hz,
     fun v => by
       simp only [freudQuartic, hact, smul_dotProduct, dotProduct_smul, albertDetC_smul, albertSharpC_smul, smul_eq_mul]
       have hpair : star z.1 ^ 3 * (toFreud56 v).1 * (z.1 ^ 3 * (toFreud56 v).2.2.2) -
           star z.1 * (z.1 * dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1) =
           (toFreud56 v).1 * (toFreud56 v).2.2.2 - dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1 := by
         linear_combination (toFreud56 v).1 * (toFreud56 v).2.2.2 * h3 - dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1 * hz
       rw [hpair]
       linear_combination 4 * (toFreud56 v).1 * albertDetC (toFreud56 v).2.1 * h3 +
         4 * (toFreud56 v).2.2.2 * albertDetC (toFreud56 v).2.2.1 * h3 -
         4 * dotProduct (albertSharpC (toFreud56 v).2.1) (albertSharpC (toFreud56 v).2.2.1) * hsq⟩
  map_one' := Subtype.ext <| Subtype.ext <| by change u1UnitaryMat 1 = 1; simp [u1UnitaryMat, blockFreud56_one]
  map_mul' z₁ z₂ := Subtype.ext <| Subtype.ext <| by
    change u1UnitaryMat (z₁ * z₂) = u1UnitaryMat z₁ * u1UnitaryMat z₂
    simp only [u1UnitaryMat, blockFreud56_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul]
    congr 1
    · change (star (z₁.1 * z₂.1)) ^ 3 = _; rw [star_mul']; ring
    · change (z₁.1 * z₂.1) • (1 : Mat27C) = (z₂.1 * z₁.1) • 1; rw [mul_comm]
    · change star (z₁.1 * z₂.1) • (1 : Mat27C) = _; rw [star_mul', mul_comm]
    · change (z₁.1 * z₂.1) ^ 3 = _; ring

def u1PhaseUnitary (φ : ℝ) : unitary ℂ :=
  ⟨phaseC φ, ⟨by rw [mul_comm]; exact phaseC_mul_star φ, phaseC_mul_star φ⟩⟩

lemma u1UnitaryToE7_phase (φ : ℝ) : u1UnitaryToE7 (u1PhaseUnitary φ) = u1ToE7 φ :=
  Subtype.ext <| Subtype.ext <| by
    change u1UnitaryMat (u1PhaseUnitary φ) = u1E7Mat φ
    have h3 : phaseC φ ^ 3 = phaseC (3 * φ) := by rw [show (3 : ℝ) * φ = φ + (φ + φ) by ring, phaseC_add, phaseC_add]; ring
    have hm3 : phaseC (-φ) ^ 3 = phaseC (-3 * φ) := by rw [show (-3 : ℝ) * φ = -φ + (-φ + -φ) by ring, phaseC_add, phaseC_add]; ring
    simp only [u1UnitaryMat, u1E7Mat, u1PhaseUnitary, ← phaseC_neg, h3, hm3]

/-- Product homomorphism `e6U1ToE7 : CompactE6 × U(1) →* CompactE7` with image `(E₆ × U(1)) / ℤ₃`. -/
def e6U1ToE7 : CompactE6 × unitary ℂ →* CompactE7 where
  toFun p := e6ToE7 p.1 * u1UnitaryToE7 p.2
  map_one' := by simp
  map_mul' p q := by
    have hcomm (g : CompactE6) (z : unitary ℂ) : e6ToE7 g * u1UnitaryToE7 z = u1UnitaryToE7 z * e6ToE7 g :=
      Subtype.ext <| Subtype.ext <| by
        change blockFreud56 1 g.1.1 (CompactE6Group.e6ChargeConj g).1.1 1 * u1UnitaryMat z =
          u1UnitaryMat z * blockFreud56 1 g.1.1 (CompactE6Group.e6ChargeConj g).1.1 1
        simp [u1UnitaryMat, blockFreud56_mul]
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    rw [← mul_assoc (e6ToE7 q.1), hcomm, mul_assoc]

/-- **Exact Order-3 Kernel `|ker(E₆ × U(1) → E₇)| = 3`:** giving global form `(E₆ × U(1)) / ℤ₃`. -/
theorem e6U1ToE7_ker_card : Nat.card e6U1ToE7.ker = 3 := by
  let wU : unitary ℂ := u1PhaseUnitary (-(2 * Real.pi / 3))
  have hwU_val : wU.1 = omega3 ^ 2 := by change phaseC (-(2 * Real.pi / 3)) = _; rw [phaseC_neg]; exact omega3_star
  have hmem (k : Fin 3) : (e6CenterGen ^ k.1, wU ^ k.1) ∈ e6U1ToE7.ker := by
    rw [MonoidHom.mem_ker]; apply Subtype.ext; apply Subtype.ext
    change blockFreud56 1 (e6CenterGen ^ k.1).1.1 (CompactE6Group.e6ChargeConj (e6CenterGen ^ k.1)).1.1 1 * u1UnitaryMat (wU ^ k.1) = 1
    rw [u1UnitaryMat, blockFreud56_mul, one_mul, one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
      e6CenterGen_pow_val, map_pow, e6ChargeConj_centerGen, ← pow_mul, e6CenterGen_pow_val]
    have hwpow : ∀ n : ℕ, (wU ^ n).1 = omega3 ^ (2 * n) := fun n => by
      induction n with | zero => simp | succ m ih => rw [pow_succ, Submonoid.coe_mul, ih, hwU_val, ← pow_add]; rfl
    have hpow3 (m : ℕ) : omega3 ^ (3 * m) = 1 := by rw [pow_mul, omega3_pow_three, one_pow]
    rw [hwpow k.1, star_pow, omega3_star, ← pow_mul, smul_smul, smul_smul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    rw [show 2 * (2 * k.1 * 3) = 3 * (4 * k.1) by ring, show 2 * k.1 + k.1 = 3 * k.1 by ring,
      show 2 * (2 * k.1) + 2 * k.1 = 3 * (2 * k.1) by ring, show 2 * k.1 * 3 = 3 * (2 * k.1) by ring,
      hpow3, hpow3, hpow3, one_smul]
    exact blockFreud56_one
  let f : Fin 3 → e6U1ToE7.ker := fun k => ⟨(e6CenterGen ^ k.1, wU ^ k.1), hmem k⟩
  have h12 : e6CenterGen ^ 1 ≠ e6CenterGen ^ 2 := fun h => e6CenterGen_ne_one <| by
    have h1 := congrArg (· * e6CenterGen ^ 2) h; simp only [← pow_add] at h1
    rw [show 1 + 2 = 3 by rfl, e6CenterGen_pow_three, show 2 + 2 = 3 + 1 by rfl, pow_add, e6CenterGen_pow_three, one_mul, pow_one] at h1
    exact h1.symm
  have hbij : Function.Bijective f := ⟨fun a b hab => by
    have hg := congrArg (fun x : e6U1ToE7.ker => x.1.1) hab; dsimp only [f] at hg
    fin_cases a <;> fin_cases b <;> first
      | rfl | exact absurd hg h12 | exact absurd hg.symm h12
      | exact absurd hg (by simpa using e6CenterGen_ne_one) | exact absurd hg.symm (by simpa using e6CenterGen_ne_one)
      | exact absurd hg (by simpa using e6CenterGen_sq_ne_one) | exact absurd hg.symm (by simpa using e6CenterGen_sq_ne_one),
    fun ⟨⟨g, z⟩, hgz⟩ => by
      rw [MonoidHom.mem_ker] at hgz
      have hmat : blockFreud56 (star z.1 ^ 3) (z.1 • g.1.1) (star z.1 • (CompactE6Group.e6ChargeConj g).1.1) (z.1 ^ 3) = 1 := by
        have h1 := congrArg (fun x : CompactE7 => x.1.1) hgz
        change blockFreud56 1 g.1.1 (CompactE6Group.e6ChargeConj g).1.1 1 * u1UnitaryMat z = 1 at h1
        simpa [u1UnitaryMat, blockFreud56_mul] using h1
      have hz3 : z.1 ^ 3 = 1 := by
        simpa [toFreud56_blockFreud56_mulVec] using congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2) hmat
      have hg_mat : g.1.1 = star z.1 • (1 : Mat27C) := Matrix.ext_of_mulVec_single fun j => by
        have h := congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hmat
        simp only [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, Matrix.one_mulVec] at h
        have h2 := congrArg (star z.1 • ·) h
        rw [Matrix.smul_mulVec, smul_smul, z.2.1, one_smul] at h2
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]; exact h2
      rcases eq_one_or_omega3_or_sq hz3 with hz | hz | hz
      · refine ⟨0, Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_))⟩
        · change (1 : CompactE6).1.1 = g.1.1; rw [hg_mat, hz, star_one, one_smul]; rfl
        · exact hz.symm
      · refine ⟨2, Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_))⟩
        · change (e6CenterGen ^ 2).1.1 = g.1.1; rw [hg_mat, hz, omega3_star, e6CenterGen_pow_val]
        · change (wU ^ 2).1 = z.1; rw [pow_two, Submonoid.coe_mul, hwU_val, hz,
            show omega3 ^ 2 * omega3 ^ 2 = omega3 ^ 3 * omega3 by ring, omega3_pow_three, one_mul]
      · refine ⟨1, Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_))⟩
        · change (e6CenterGen ^ 1).1.1 = g.1.1
          rw [pow_one, hg_mat, hz, star_pow, omega3_star, show (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 by ring, omega3_pow_three, one_mul]; rfl
        · change (wU ^ 1).1 = z.1; rw [pow_one, hwU_val, hz]⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- Exact centralizer of `u1ToE7 (π / 4)` inside `CompactE7`. -/
def E7E6U1Centralizer : Subgroup CompactE7 where
  carrier := { h | h * u1ToE7 (Real.pi / 4) = u1ToE7 (Real.pi / 4) * h }
  one_mem' := by simp
  mul_mem' {a b} ha hb := show (a * b) * _ = _ * (a * b) by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := show a⁻¹ * _ = _ * a⁻¹ by have h := congrArg (fun x => a⁻¹ * x * a⁻¹) ha.symm; simpa [mul_assoc] using h

/-- **Exact `(E₆ × U(1)) / ℤ₃` Centralizer Classification:** `E7E6U1Centralizer = e6U1ToE7.range`. -/
theorem e7E6U1Centralizer_eq_range : E7E6U1Centralizer = e6U1ToE7.range := by
  refine le_antisymm (fun h hh => ?_) ?_
  · have hcomm (v : Vec56C) : h.1.1 *ᵥ ((u1ToE7 (Real.pi / 4)).1.1 *ᵥ v) = (u1ToE7 (Real.pi / 4)).1.1 *ᵥ (h.1.1 *ᵥ v) := by
      have hc := congrArg (fun f : CompactE7 => f.1.1 *ᵥ v) hh
      change (h.1.1 * (u1ToE7 (Real.pi / 4)).1.1) *ᵥ v = ((u1ToE7 (Real.pi / 4)).1.1 * h.1.1) *ᵥ v at hc
      rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
    let q1 := phaseC (Real.pi / 4); let qm1 := phaseC (-(Real.pi / 4))
    let q3 := phaseC (3 * (Real.pi / 4)); let qm3 := phaseC (-3 * (Real.pi / 4))
    have hq1 : q1.re = Real.sqrt 2 / 2 ∧ q1.im = Real.sqrt 2 / 2 :=
      ⟨by simp only [q1, phaseC, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four],
       by simp only [q1, phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]⟩
    have hqm1 : qm1.re = Real.sqrt 2 / 2 ∧ qm1.im = -(Real.sqrt 2 / 2) :=
      ⟨by simp only [qm1, phaseC, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four],
       by simp only [qm1, phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]⟩
    have hq3 : q3.re = -(Real.sqrt 2 / 2) ∧ q3.im = Real.sqrt 2 / 2 :=
      ⟨by simp only [q3, phaseC, Complex.exp_ofReal_mul_I_re]; rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four],
       by simp only [q3, phaseC, Complex.exp_ofReal_mul_I_im]; rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]⟩
    have hqm3 : qm3.re = -(Real.sqrt 2 / 2) ∧ qm3.im = -(Real.sqrt 2 / 2) := by
      have hs : qm3 = star q3 := by simp only [qm3, q3, ← phaseC_neg]; congr 1; ring
      rw [hs]; exact ⟨by simpa using hq3.1, by simpa using hq3.2⟩
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    have hkill {a b x : ℂ} (hne : a ≠ b) (heq : a * x = b * x) : x = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : (a - b) * x = 0)).resolve_left (sub_ne_zero.mpr hne)
    have hU4 (v : Vec56C) : toFreud56 ((u1ToE7 (Real.pi / 4)).1.1 *ᵥ v) =
        (qm3 * (toFreud56 v).1, q1 • (toFreud56 v).2.1, qm1 • (toFreud56 v).2.2.1, q3 * (toFreud56 v).2.2.2) := by
      change toFreud56 (u1E7Mat (Real.pi / 4) *ᵥ v) = _; simp [u1E7Mat, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec, q1, qm1, q3, qm3]
    set lA : ℂ := (toFreud56 (h.1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1
    set lB : ℂ := (toFreud56 (h.1.1 *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2
    let Z_X : Mat27C := Matrix.of fun i j => (toFreud56 (h.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 i
    let Z_Y : Mat27C := Matrix.of fun i j => (toFreud56 (h.1.1 *ᵥ ofFreud56 (0, 0, Pi.single j 1, 0))).2.2.1 i
    have hh_block : h.1.1 = blockFreud56 lA Z_X Z_Y lB := Matrix.ext_of_mulVec_single fun idx => by
      have heig (v : Vec56C) (q : ℂ) (hv : (u1ToE7 (Real.pi / 4)).1.1 *ᵥ v = q • v) :
          (q * (toFreud56 (h.1.1 *ᵥ v)).1 = qm3 * (toFreud56 (h.1.1 *ᵥ v)).1) ∧
          (∀ i, q * (toFreud56 (h.1.1 *ᵥ v)).2.1 i = q1 * (toFreud56 (h.1.1 *ᵥ v)).2.1 i) ∧
          (∀ i, q * (toFreud56 (h.1.1 *ᵥ v)).2.2.1 i = qm1 * (toFreud56 (h.1.1 *ᵥ v)).2.2.1 i) ∧
          (q * (toFreud56 (h.1.1 *ᵥ v)).2.2.2 = q3 * (toFreud56 (h.1.1 *ᵥ v)).2.2.2) := by
        have hc := congrArg toFreud56 (hcomm v); rw [hv, Matrix.mulVec_smul, toFreud56_smul, hU4] at hc
        exact ⟨congrArg Prod.fst hc, fun i => congrFun (congrArg (fun p : Freud56 => p.2.1) hc) i,
          fun i => congrFun (congrArg (fun p : Freud56 => p.2.2.1) hc) i, congrArg (fun p : Freud56 => p.2.2.2) hc⟩
      have hre {a b : ℂ} (h1 : a.re ≠ b.re) : a ≠ b := fun e => h1 (congrArg Complex.re e)
      have him {a b : ℂ} (h1 : a.im ≠ b.im) : a ≠ b := fun e => h1 (congrArg Complex.im e)
      obtain ⟨s, rfl⟩ := freudEquiv.surjective idx
      rcases s with u | j | j | u
      · cases u
        have hb : Pi.single (freudEquiv (Sum.inl ())) (1 : ℂ) = ofFreud56 (1, 0, 0, 0) := freud56_ext <| by
          rw [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56])
            (Prod.ext (funext fun _ => by simp [toFreud56]) (Prod.ext (funext fun _ => by simp [toFreud56]) (by simp [toFreud56])))
        rw [hb]; apply freud56_ext; simp only [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero, Matrix.mulVec_zero]
        have he := heig (ofFreud56 (1, 0, 0, 0)) qm3 (freud56_ext (by rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp))
        exact Prod.ext (by simp [lA]) (Prod.ext (funext fun i => hkill (hre (by linarith)) (he.2.1 i))
          (Prod.ext (funext fun i => hkill (hre (by linarith)) (he.2.2.1 i)) (hkill (him (by linarith)) he.2.2.2)))
      · have hb : Pi.single (freudEquiv (Sum.inr (Sum.inl j))) (1 : ℂ) = ofFreud56 (0, Pi.single j 1, 0, 0) := freud56_ext <| by
          rw [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56, Pi.single_apply])
            (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (by simp [toFreud56, Pi.single_apply])))
        rw [hb]; apply freud56_ext; simp only [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_zero, Matrix.mulVec_zero]
        have he := heig (ofFreud56 (0, Pi.single j 1, 0, 0)) q1 (freud56_ext (by rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp))
        exact Prod.ext (hkill (hre (by linarith)) he.1) (Prod.ext (funext fun i => by simp [Z_X, Matrix.mulVec_single])
          (Prod.ext (funext fun i => hkill (him (by linarith)) (he.2.2.1 i)) (hkill (hre (by linarith)) he.2.2.2)))
      · have hb : Pi.single (freudEquiv (Sum.inr (Sum.inr (Sum.inl j)))) (1 : ℂ) = ofFreud56 (0, 0, Pi.single j 1, 0) := freud56_ext <| by
          rw [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56, Pi.single_apply])
            (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (by simp [toFreud56, Pi.single_apply])))
        rw [hb]; apply freud56_ext; simp only [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_zero, Matrix.mulVec_zero]
        have he := heig (ofFreud56 (0, 0, Pi.single j 1, 0)) qm1 (freud56_ext (by rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp))
        exact Prod.ext (hkill (hre (by linarith)) he.1) (Prod.ext (funext fun i => hkill (him (by linarith)) (he.2.1 i))
          (Prod.ext (funext fun i => by simp [Z_Y, Matrix.mulVec_single]) (hkill (hre (by linarith)) he.2.2.2)))
      · cases u
        have hb : Pi.single (freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))) (1 : ℂ) = ofFreud56 (0, 0, 0, 1) := freud56_ext <| by
          rw [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56])
            (Prod.ext (funext fun _ => by simp [toFreud56]) (Prod.ext (funext fun _ => by simp [toFreud56]) (by simp [toFreud56])))
        rw [hb]; apply freud56_ext; simp only [toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero, Matrix.mulVec_zero]
        have he := heig (ofFreud56 (0, 0, 0, 1)) q3 (freud56_ext (by rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp))
        exact Prod.ext (hkill (him (by linarith)) he.1) (Prod.ext (funext fun i => hkill (hre (by linarith)) (he.2.1 i))
          (Prod.ext (funext fun i => hkill (hre (by linarith)) (he.2.2.1 i)) (by simp [lB])))
    have hunit_block : blockFreud56 (lA * star lA) (Z_X * Z_Xᴴ) (Z_Y * Z_Yᴴ) (lB * star lB) = 1 := by
      rw [← blockFreud56_mul, ← blockFreud56_conjTranspose, ← hh_block]; exact unit56_mul_h h.1
    have hlA_u : lA * star lA = 1 := by
      simpa [toFreud56_blockFreud56_mulVec] using congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (1, 0, 0, 0))).1) hunit_block
    have hZX_u : Z_X ∈ Matrix.unitaryGroup (Fin 27) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      exact Matrix.ext_of_mulVec_single fun j => by
        rw [Matrix.one_mulVec]; simpa [toFreud56_blockFreud56_mulVec] using
          congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hunit_block
    have hlB_eq : lB = star lA := by
      have hs := h.2.1 (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, 0, 0, 1)); rw [hh_block] at hs
      simp only [freudSymp, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero, Matrix.mulVec_zero, dotProduct_zero, sub_zero, add_zero] at hs
      linear_combination -lB * hlA_u + star lA * hs
    have hZY_eq : Z_Y = Z_X.map (starRingEnd ℂ) := by
      have hT : Z_Xᵀ * Z_Y = 1 := by
        ext i j; have hs := h.2.1 (ofFreud56 (0, Pi.single i 1, 0, 0)) (ofFreud56 (0, 0, Pi.single j 1, 0)); rw [hh_block] at hs
        simp only [freudSymp, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_zero, sub_zero, zero_add,
          Matrix.mulVec_zero, dotProduct_zero, dotProduct_single, Pi.single_apply, mul_one] at hs
        have hmul : (Z_Xᵀ * Z_Y) i j = dotProduct (Z_X *ᵥ Pi.single i 1) (Z_Y *ᵥ Pi.single j 1) := by simp [Matrix.mul_apply, Matrix.mulVec_single, dotProduct]
        rw [hmul, hs, Matrix.one_apply]; simp only [eq_comm]
      have hTU : Z_X.map (starRingEnd ℂ) * Z_Xᵀ = 1 := by
        have h1 : Z_X.map (starRingEnd ℂ) * Z_Xᵀ = (Z_X * Z_Xᴴ)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
        rw [h1, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hZX_u, Matrix.transpose_one]
      rw [← Matrix.one_mul Z_Y, ← hTU, Matrix.mul_assoc, hT, Matrix.mul_one]
    have hqX (X : Vec27C) : lA * albertDetC (Z_X *ᵥ X) = albertDetC X := by
      have h1 := h.2.2 (ofFreud56 (1, X, 0, 0)); rw [hh_block] at h1
      have hd0 : albertDetC 0 = 0 := by simpa using albertDetC_smul 0 0
      simp only [freudQuartic, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero,
        Matrix.mulVec_zero, dotProduct_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, hd0, albertSharpC_zero, add_zero] at h1
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h1)
    have hnorm_lA : ‖lA‖ = 1 := by
      have hns : Complex.normSq lA = 1 := by have hre := congrArg Complex.re hlA_u; rw [Complex.star_def, Complex.mul_conj] at hre; simpa using hre
      rw [Complex.norm_eq_sqrt_sq_add_sq, show lA.re ^ 2 + lA.im ^ 2 = 1 by simpa [Complex.normSq_apply, sq] using hns, Real.sqrt_one]
    let μ : ℂ := phaseC (Complex.arg lA / 3)
    have hμ3 : μ ^ 3 = lA := by
      have hph : phaseC (Complex.arg lA) = lA := by have h1 := Complex.norm_mul_exp_arg_mul_I lA; rw [hnorm_lA, Complex.ofReal_one, one_mul] at h1; exact h1
      rw [← hph, show μ ^ 3 = phaseC (Complex.arg lA / 3 + (Complex.arg lA / 3 + Complex.arg lA / 3)) by rw [phaseC_add, phaseC_add]; ring]; congr 1; ring
    have hμu : μ * star μ = 1 := phaseC_mul_star _
    let g : CompactE6 := ⟨⟨μ • Z_X, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hμu, one_smul]; exact Matrix.mem_unitaryGroup_iff.mp hZX_u⟩,
       fun X => by rw [Matrix.smul_mulVec, albertDetC_smul, hμ3, hqX]⟩
    let z : unitary ℂ := u1PhaseUnitary (-(Complex.arg lA / 3))
    have hz_val : z.1 = star μ := phaseC_neg _
    refine ⟨(g, z), Subtype.ext <| Subtype.ext ?_⟩
    change blockFreud56 1 g.1.1 (CompactE6Group.e6ChargeConj g).1.1 1 * u1UnitaryMat z = h.1.1
    rw [u1UnitaryMat, blockFreud56_mul, one_mul, one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
      hh_block, hz_val, star_star, hμ3, hlB_eq, ← hμ3, star_pow]
    congr 1
    · change star μ • (μ • Z_X) = Z_X; rw [smul_smul, mul_comm, hμu, one_smul]
    · change μ • (μ • Z_X).map (starRingEnd ℂ) = Z_Y
      rw [hZY_eq]; ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      change μ * (star μ * (starRingEnd ℂ) (Z_X i j)) = _; rw [← mul_assoc, hμu, one_mul]
  · rintro _ ⟨⟨g, z⟩, rfl⟩
    show (e6ToE7 g * u1UnitaryToE7 z) * u1ToE7 (Real.pi / 4) = u1ToE7 (Real.pi / 4) * (e6ToE7 g * u1UnitaryToE7 z)
    rw [← u1UnitaryToE7_phase (Real.pi / 4), mul_assoc, ← map_mul, mul_comm z, map_mul, ← mul_assoc, u1UnitaryToE7_phase, ← u1ToE7_comm_e6ToE7, mul_assoc]

/-- Exact `56 = 1_{-3} ⊕ 27_{+1} ⊕ 27̄_{-1} ⊕ 1_{+3}` trace branching of `(E₆ × U(1)) / ℤ₃`. -/
theorem e6U1ToE7_trace_branching (g : CompactE6) (z : unitary ℂ) :
    (e6U1ToE7 (g, z)).1.1.trace =
      star z.1 ^ 3 + z.1 * g.1.1.trace + star z.1 * star g.1.1.trace + z.1 ^ 3 := by
  change (blockFreud56 1 g.1.1 (CompactE6Group.e6ChargeConj g).1.1 1 * u1UnitaryMat z).trace = _
  rw [u1UnitaryMat, blockFreud56_mul, blockFreud56_trace, one_mul, one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, e6ChargeConj_trace]

end
end EverythingIsALie.CompactLie.E7Weyl
