/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.FreudenthalGroup
import EverythingIsALie.CompactLie.E6.WeylAndGUT

/-!
# Concrete 7th Simple Reflection `e7SeventhRefl ∈ CompactE7 ⊂ USp(56)` and `T⁷` Angle Action

Foundational layer for realizing `W(E₇)` concretely inside `N_{CompactE7}(T⁷)`:

1. Maximal torus parameterization `e7TorusAngle ψ = u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))`,
   left Weyl angle action `e7WeylAngleAct w ψ = (w⁻¹.valᵀ.map Int.cast) *ᵥ ψ`, and `e7Stab`
   compatibility (`e7Stab_mul`, `e7Stab_e6Refl`, `e7Angle_stab`).
2. Concrete `56 × 56` real signed-permutation unitary matrix `e7SeventhReflMat` preserving both
   `freudSymp` and `freudQuartic` (yielding `e7SeventhRefl : CompactE7`), whose square
   `e7SeventhReflMat ^ 2` is diagonal with `-1` on the `24`-dimensional `(12, 2)` block and `+1`
   on the `32`-dimensional `(32, 1)` block.
3. Exact conjugation `e7SeventhRefl * e7TorusAngle ψ * e7SeventhRefl⁻¹ = e7TorusAngle (e7WeylAngleAct (e7Refl 6) ψ)`.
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

/-! ### 1. Rank-7 Maximal Torus `e7TorusAngle`, `e7WeylAngleAct`, and `E₆` Stabilizer Embedding -/

/-- Rank-7 maximal torus parameterized directly by the 7 fundamental-weight angles `ψ : Fin 7 → ℝ`. -/
def e7TorusAngle (ψ : Fin 7 → ℝ) : CompactE7 :=
  let p := e7AngleToTorus ψ; e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Left action of `E7Weyl` on maximal-torus angles `ψ : Fin 7 → ℝ` dual to `M • c` on weights. -/
def e7WeylAngleAct (w : E7Weyl) (ψ : Fin 7 → ℝ) : Fin 7 → ℝ :=
  (w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ ψ

lemma e7WeylAngleAct_one (ψ : Fin 7 → ℝ) : e7WeylAngleAct 1 ψ = ψ := by
  have h1 : ((1 : E7Weyl)⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) = 1 := by
    ext i j; simp [Matrix.one_apply, show (1 : E7Weyl).val = 1 from rfl]
  rw [e7WeylAngleAct, h1, Matrix.one_mulVec]

lemma e7WeylAngleAct_mul (w₁ w₂ : E7Weyl) (ψ : Fin 7 → ℝ) :
    e7WeylAngleAct (w₁ * w₂) ψ = e7WeylAngleAct w₁ (e7WeylAngleAct w₂ ψ) := by
  have hm : ((w₁ * w₂)⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) =
      (w₁⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) * (w₂⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) := by
    rw [mul_inv_rev]; change (w₂⁻¹.val * w₁⁻¹.val)ᵀ.map (Int.cast : ℤ → ℝ) = _
    rw [Matrix.transpose_mul]; ext i j; simp [Matrix.mul_apply]
  rw [e7WeylAngleAct, e7WeylAngleAct, e7WeylAngleAct, hm, Matrix.mulVec_mulVec]

lemma e7Refl_mul_self (k : Fin 7) : e7Refl k * e7Refl k = 1 := E7Weyl.ext (by fin_cases k <;> decide)
lemma e7Refl_inv (k : Fin 7) : (e7Refl k)⁻¹ = e7Refl k := inv_eq_of_mul_eq_one_right (e7Refl_mul_self k)

lemma e7NegOne_inv : (CompactE7.e7NegOne)⁻¹ = CompactE7.e7NegOne :=
  inv_eq_of_mul_eq_one_right (E7Weyl.ext (by decide))

lemma e7WeylAngleAct_negOne (ψ : Fin 7 → ℝ) : e7WeylAngleAct CompactE7.e7NegOne ψ = -ψ := by
  rw [e7WeylAngleAct, e7NegOne_inv]
  have h : (CompactE7.e7NegOne.valᵀ.map (Int.cast : ℤ → ℝ)) = -(1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CompactE7.e7NegOne]
  rw [h, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Decomposition of fundamental-weight angles `ψ : Fin 7 → ℝ` into `U(1)` and `E₆` angles. -/
def e7AngleToU1 (ψ : Fin 7 → ℝ) : ℝ := -(ψ 6 / 3)
def e7AngleToE6 (ψ : Fin 7 → ℝ) : Fin 6 → ℝ :=
  let s := e7AngleToU1 ψ
  ![ψ 0 + 2 * s, ψ 1 + 3 * s, ψ 2 + 4 * s, ψ 3 + 6 * s, ψ 4 + 5 * s, ψ 5 + 4 * s]

lemma e7TorusAngle_eq_u1_e6 (ψ : Fin 7 → ℝ) :
    e7TorusAngle ψ = u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ)) := rfl

lemma e7AngleToU1_neg (ψ : Fin 7 → ℝ) : e7AngleToU1 (-ψ) = -e7AngleToU1 ψ := by
  simp only [e7AngleToU1, Pi.neg_apply]; ring

lemma e7AngleToE6_neg (ψ : Fin 7 → ℝ) : e7AngleToE6 (-ψ) = -e7AngleToE6 ψ := by
  ext i; fin_cases i <;> (simp [e7AngleToE6, e7AngleToU1]; ring)

lemma e7Stab_one : e7Stab (1 : E6Weyl) = 1 := E7Weyl.ext <| by
  ext i j
  have hcol : (e7Stab (1 : E6Weyl)) • (Pi.single j (1 : ℤ) : Fin 7 → ℤ) = Pi.single j 1 :=
    e7Proj6_chargeQ_injective (by rw [e7Stab_smul, e7Proj6_stabAct, one_smul]) (by rw [e7Stab_smul, e7ChargeQ_stabAct])
  have hi : ((e7Stab (1 : E6Weyl)).val *ᵥ Pi.single j (1 : ℤ)) i = (Pi.single j (1 : ℤ) : Fin 7 → ℤ) i := congrFun hcol i
  change (e7Stab (1 : E6Weyl)).val i j = (1 : Matrix (Fin 7) (Fin 7) ℤ) i j
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi

lemma e7Stab_mul (A B : E6Weyl) : e7Stab (A * B) = e7Stab A * e7Stab B := E7Weyl.ext <| by
  ext i j
  have hcol : (e7Stab (A * B)) • (Pi.single j (1 : ℤ) : Fin 7 → ℤ) = (e7Stab A * e7Stab B) • (Pi.single j (1 : ℤ) : Fin 7 → ℤ) :=
    e7Proj6_chargeQ_injective
      (by rw [mul_smul, e7Stab_smul, e7Stab_smul, e7Stab_smul, e7Proj6_stabAct, e7Proj6_stabAct, e7Proj6_stabAct, mul_smul])
      (by rw [mul_smul, e7Stab_smul, e7Stab_smul, e7Stab_smul, e7ChargeQ_stabAct, e7ChargeQ_stabAct, e7ChargeQ_stabAct])
  have hi : ((e7Stab (A * B)).val *ᵥ Pi.single j (1 : ℤ)) i = ((e7Stab A * e7Stab B).val *ᵥ Pi.single j (1 : ℤ)) i :=
    congrFun hcol i
  simpa [Matrix.mulVec_single] using hi

lemma e7Stab_inv (A : E6Weyl) : (e7Stab A)⁻¹ = e7Stab A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← e7Stab_mul, mul_inv_cancel, e7Stab_one])

lemma e7Stab_e6Refl (i : Fin 6) : e7Stab (e6Refl i) = e7Refl i.castSucc := by
  fin_cases i <;> decide

private lemma dot_e7_u1_e6 (c : Fin 7 → ℤ) (ψ : Fin 7 → ℝ) :
    (∑ i : Fin 7, (c i : ℝ) * ψ i) =
      (∑ i : Fin 6, (e7Proj6 c i : ℝ) * e7AngleToE6 ψ i) - (e7ChargeQ c : ℝ) * e7AngleToU1 ψ := by
  simp only [Fin.sum_univ_seven, Fin.sum_univ_six, e7Proj6, e7ChargeQ, e7AngleToE6, e7AngleToU1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private lemma dot_e7WeylAngleAct (w : E7Weyl) (c : Fin 7 → ℤ) (ψ : Fin 7 → ℝ) :
    (∑ i : Fin 7, (c i : ℝ) * e7WeylAngleAct w ψ i) = ∑ i : Fin 7, ((w⁻¹ • c) i : ℝ) * ψ i := by
  have h1 : dotProduct (fun i => (c i : ℝ)) ((w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ ψ) =
      dotProduct ((w⁻¹.val.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (c i : ℝ))) ψ := by
    rw [Matrix.dotProduct_mulVec]; congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  simpa [e7WeylAngleAct, dotProduct, Matrix.mulVec, HSMul.hSMul, SMul.smul] using h1

private lemma dot_e6WeylAngleAct (A : E6Weyl) (x : Fin 6 → ℤ) (φ : Fin 6 → ℝ) :
    (∑ i : Fin 6, (x i : ℝ) * e6WeylAngleAct A φ i) = ∑ i : Fin 6, ((A⁻¹ • x) i : ℝ) * φ i := by
  have h1 : dotProduct (fun i => (x i : ℝ)) ((A⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ φ) =
      dotProduct ((A⁻¹.val.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ))) φ := by
    rw [Matrix.dotProduct_mulVec]; congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  simpa [e6WeylAngleAct, dotProduct, Matrix.mulVec, HSMul.hSMul, SMul.smul] using h1

lemma e7Angle_stab (A : E6Weyl) (ψ : Fin 7 → ℝ) :
    e7AngleToU1 (e7WeylAngleAct (e7Stab A) ψ) = e7AngleToU1 ψ ∧
    e7AngleToE6 (e7WeylAngleAct (e7Stab A) ψ) = e6WeylAngleAct A (e7AngleToE6 ψ) := by
  have hu : e7AngleToU1 (e7WeylAngleAct (e7Stab A) ψ) = e7AngleToU1 ψ := by
    have h6 := dot_e7WeylAngleAct (e7Stab A) e7Omega6 ψ
    rw [e7Stab_inv, e7Stab_fix_omega6] at h6
    simp only [e7Omega6, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add] at h6
    simp only [e7AngleToU1, h6]
  refine ⟨hu, funext fun k => ?_⟩
  have hk := dot_e7WeylAngleAct (e7Stab A) (Pi.single k.castSucc 1) ψ
  rw [dot_e7_u1_e6, dot_e7_u1_e6, hu, e7Stab_inv, e7Stab_smul, e7Proj6_stabAct, e7ChargeQ_stabAct,
    ← dot_e6WeylAngleAct] at hk
  have hp : e7Proj6 (Pi.single k.castSucc (1 : ℤ) : Fin 7 → ℤ) = Pi.single k 1 := by
    ext j; simp [e7Proj6, Pi.single_apply, Fin.castSucc_inj]
  rw [hp] at hk
  have hL : (∑ i : Fin 6, ((Pi.single k (1 : ℤ) : Fin 6 → ℤ) i : ℝ) * e7AngleToE6 (e7WeylAngleAct (e7Stab A) ψ) i) =
      e7AngleToE6 (e7WeylAngleAct (e7Stab A) ψ) k := by
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun h => (h (Finset.mem_univ k)).elim)]; simp
  have hR : (∑ i : Fin 6, ((Pi.single k (1 : ℤ) : Fin 6 → ℤ) i : ℝ) * e6WeylAngleAct A (e7AngleToE6 ψ) i) =
      e6WeylAngleAct A (e7AngleToE6 ψ) k := by
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun h => (h (Finset.mem_univ k)).elim)]; simp
  rw [hL, hR] at hk; linarith

/-! ### 2. Concrete 7th Simple Reflection `e7SeventhRefl ∈ CompactE7 ⊂ USp(56)` -/

private def s7PermFun (i : Fin 56) : Fin 56 :=
  if i.1 = 0 then ⟨29, by omega⟩
  else if i.1 = 1 then ⟨30, by omega⟩
  else if i.1 = 2 then ⟨55, by omega⟩
  else if i.1 = 3 then ⟨28, by omega⟩
  else if h1 : 12 ≤ i.1 ∧ i.1 < 20 then ⟨i.1 + 27, by omega⟩
  else if i.1 = 28 then ⟨3, by omega⟩
  else if i.1 = 29 then ⟨0, by omega⟩
  else if i.1 = 30 then ⟨1, by omega⟩
  else if h2 : 39 ≤ i.1 ∧ i.1 < 47 then ⟨i.1 - 27, by omega⟩
  else if i.1 = 55 then ⟨2, by omega⟩
  else i

private lemma s7PermFun_invol (i : Fin 56) : s7PermFun (s7PermFun i) = i := by
  revert i; decide

private def s7Perm : Equiv.Perm (Fin 56) :=
  ⟨s7PermFun, s7PermFun, s7PermFun_invol, s7PermFun_invol⟩

/-- Indicator of the `24`-dimensional `(12, 2)` block moved by `e7SeventhRefl` (fixed `32` indices are `(32, 1)`). -/
def isSpin12Blk24 (i : Fin 56) : Bool :=
  decide (i.1 ≤ 3 ∨ (12 ≤ i.1 ∧ i.1 < 20) ∨ (28 ≤ i.1 ∧ i.1 ≤ 30) ∨ (39 ≤ i.1 ∧ i.1 < 47) ∨ i.1 = 55)

private def s7Sign (i : Fin 56) : ℂ :=
  if i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 29 ∨ (39 ≤ i.1 ∧ i.1 < 47) ∨ i.1 = 55 then -1 else 1

/-- Explicit `56 × 56` real monomial unitary matrix realizing the 7th simple reflection `e7Refl 6`. -/
def e7SeventhReflMat : Mat56C :=
  Matrix.of fun i j => if s7Perm i = j then s7Sign i else 0

private lemma s7Perm_invol (i : Fin 56) : s7Perm (s7Perm i) = i := s7PermFun_invol i
private lemma s7Sign_star (i : Fin 56) : star (s7Sign i) = s7Sign i := by unfold s7Sign; split_ifs <;> simp
private lemma s7Sign_sq (i : Fin 56) : s7Sign i * s7Sign i = 1 := by unfold s7Sign; split_ifs <;> ring

private lemma s7Sign_mul_perm (i : Fin 56) : s7Sign i * s7Sign (s7Perm i) = if isSpin12Blk24 i then -1 else 1 := by
  have h : ∀ k : Fin 56,
      ((k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 29 ∨ (39 ≤ k.1 ∧ k.1 < 47) ∨ k.1 = 55) ↔
       ¬((s7Perm k).1 = 1 ∨ (s7Perm k).1 = 3 ∨ (s7Perm k).1 = 29 ∨ (39 ≤ (s7Perm k).1 ∧ (s7Perm k).1 < 47) ∨ (s7Perm k).1 = 55)) ↔
      isSpin12Blk24 k = true := by decide
  have hfix : ∀ k : Fin 56, isSpin12Blk24 k = false →
      ¬(k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 29 ∨ (39 ≤ k.1 ∧ k.1 < 47) ∨ k.1 = 55) ∧ s7Perm k = k := by decide
  unfold s7Sign; cases hb : isSpin12Blk24 i
  · obtain ⟨hn, hpk⟩ := hfix i hb; rw [hpk, if_neg hn]; simp
  · have hiff := (h i).mpr hb; by_cases hk : i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 29 ∨ (39 ≤ i.1 ∧ i.1 < 47) ∨ i.1 = 55
    · rw [if_pos hk, if_neg (hiff.mp hk)]; simp
    · rw [if_neg hk, if_pos (not_not.mp (mt hiff.mpr hk))]; simp

private lemma e7SeventhReflMat_unit : e7SeventhReflMat ∈ Matrix.unitaryGroup (Fin 56) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, e7SeventhReflMat, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, s7Sign_star, s7Sign_sq]
  · rw [if_neg h, if_neg (fun hp => h (s7Perm.injective hp.symm)), star_zero, mul_zero]

lemma e7SeventhReflMat_sq :
    e7SeventhReflMat * e7SeventhReflMat = Matrix.diagonal (fun i : Fin 56 => if isSpin12Blk24 i then (-1 : ℂ) else 1) := by
  ext i j
  simp only [Matrix.mul_apply, e7SeventhReflMat, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, s7Perm_invol, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, s7Sign_mul_perm]
  · rw [if_neg h, if_neg h, mul_zero]

private lemma toFreud56_e7SeventhReflMat_mulVec (v : Vec56C) :
    let p := toFreud56 v
    let a := (toAlbertC p.2.1).1; let x₁ := (toAlbertC p.2.1).2.1
    let x₂ := (toAlbertC p.2.1).2.2.1; let x₃ := (toAlbertC p.2.1).2.2.2
    let b := (toAlbertC p.2.2.1).1; let y₁ := (toAlbertC p.2.2.1).2.1
    let y₂ := (toAlbertC p.2.2.1).2.2.1; let y₃ := (toAlbertC p.2.2.1).2.2.2
    toFreud56 (e7SeventhReflMat *ᵥ v) =
      (b 1, ofAlbertC (![-b 2, p.2.2.2, -b 0], x₁, y₂, x₃),
       ofAlbertC (![a 2, -p.1, a 0], y₁, -x₂, y₃), -a 1) := by
  have hrow (i : Fin 56) : (e7SeventhReflMat *ᵥ v) i = s7Sign i * v (s7Perm i) := by
    simp only [e7SeventhReflMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Prod.ext ?_ (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) ?_))
  · change (e7SeventhReflMat *ᵥ v) 0 = v 29; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
  · rw [toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · fin_cases k
      · change (e7SeventhReflMat *ᵥ v) 1 = -v 30; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
      · change (e7SeventhReflMat *ᵥ v) 2 = v 55; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
      · change (e7SeventhReflMat *ᵥ v) 3 = -v 28; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨1 + (3 + j.1), _⟩ = v ⟨1 + (3 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨1 + (11 + j.1), _⟩ = v ⟨28 + (11 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨1 + (19 + j.1), _⟩ = v ⟨1 + (19 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
  · rw [toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · fin_cases k
      · change (e7SeventhReflMat *ᵥ v) 28 = v 3; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
      · change (e7SeventhReflMat *ᵥ v) 29 = -v 0; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
      · change (e7SeventhReflMat *ᵥ v) 30 = v 1; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨28 + (3 + j.1), _⟩ = v ⟨28 + (3 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨28 + (11 + j.1), _⟩ = -v ⟨1 + (11 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
    · change (e7SeventhReflMat *ᵥ v) ⟨28 + (19 + j.1), _⟩ = v ⟨28 + (19 + j.1), _⟩
      rw [hrow]; fin_cases j <;> simp [s7Sign, s7Perm, s7PermFun]
  · change (e7SeventhReflMat *ᵥ v) 55 = -v 2; rw [hrow]; simp [s7Sign, s7Perm, s7PermFun]

private lemma octMulC_dot_polar_left (a b c d : OctC) :
    dotProduct (octMulC a c) (octMulC b d) + dotProduct (octMulC b c) (octMulC a d) =
      2 * dotProduct a b * dotProduct c d := by
  have hcd (x : OctC) : dotProduct (octMulC x c) (octMulC x d) = dotProduct x x * dotProduct c d := by
    have h := octMulC_norm x (c + d)
    rw [octMulC_add_right, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, add_dotProduct,
      add_dotProduct, octMulC_norm x c, octMulC_norm x d, dotProduct_comm (octMulC x d) (octMulC x c), dotProduct_comm d c] at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h)
  have h := hcd (a + b)
  rw [octMulC_add_left, octMulC_add_left, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
    dotProduct_add, dotProduct_add, hcd a, hcd b, dotProduct_comm b a] at h
  linear_combination h

private lemma octMulC_dot_polar_right (a b c d : OctC) :
    dotProduct (octMulC c a) (octMulC d b) + dotProduct (octMulC c b) (octMulC d a) =
      2 * dotProduct a b * dotProduct c d := by
  have h := octMulC_dot_polar_left (octConjC a) (octConjC b) (octConjC c) (octConjC d)
  rw [← octConjC_mul, ← octConjC_mul, ← octConjC_mul, ← octConjC_mul,
    dot_octConjC, dot_octConjC, dot_octConjC, dot_octConjC] at h
  exact h

private lemma freudQuartic_s7_aux (α β : ℂ) (a b : Fin 3 → ℂ) (x₁ x₂ x₃ y₁ y₂ y₃ : OctC) :
    freudQuartic (ofFreud56 (b 1, ofAlbertC (![-b 2, β, -b 0], x₁, y₂, x₃),
        ofAlbertC (![a 2, -α, a 0], y₁, -x₂, y₃), -a 1)) =
      freudQuartic (ofFreud56 (α, ofAlbertC (a, x₁, x₂, x₃), ofAlbertC (b, y₁, y₂, y₃), β)) := by
  have hd (u w : Fin 3 → ℂ) : dotProduct u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by simp [dotProduct, Fin.sum_univ_three]
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnegL (u w : OctC) : octMulC (-u) w = -octMulC u w := by simpa using octMulC_smul_left (-1) u w
  have hnegR (u w : OctC) : octMulC u (-w) = -octMulC u w := by simpa using octMulC_smul_right (-1) u w
  have hnegC (u : OctC) : octConjC (-u) = -octConjC u := by simpa using octConjC_smul (-1) u
  have hcyc1 : dotProduct x₁ (octConjC (octMulC y₂ x₃)) = dotProduct y₂ (octConjC (octMulC x₃ x₁)) :=
    dot_octConjC_mul_cyc x₁ y₂ x₃
  have hcyc2 : dotProduct y₁ (octConjC (octMulC x₂ y₃)) = dotProduct x₂ (octConjC (octMulC y₃ y₁)) :=
    dot_octConjC_mul_cyc y₁ x₂ y₃
  have hcyc3 : dotProduct x₁ (octConjC (octMulC x₂ y₃)) = dotProduct y₃ (octConjC (octMulC x₁ x₂)) :=
    (dot_octConjC_mul_cyc y₃ x₁ x₂).symm
  have hcyc4 : dotProduct y₃ (octConjC (octMulC x₁ y₂)) = dotProduct x₁ (octConjC (octMulC y₂ y₃)) :=
    (dot_octConjC_mul_cyc x₁ y₂ y₃).trans (dot_octConjC_mul_cyc y₂ y₃ x₁) |>.symm
  have hcyc5 : dotProduct y₁ (octConjC (octMulC y₂ x₃)) = dotProduct x₃ (octConjC (octMulC y₁ y₂)) :=
    (dot_octConjC_mul_cyc x₃ y₁ y₂).symm
  have hcyc6 : dotProduct x₃ (octConjC (octMulC y₁ x₂)) = dotProduct y₁ (octConjC (octMulC x₂ x₃)) :=
    (dot_octConjC_mul_cyc y₁ x₂ x₃).trans (dot_octConjC_mul_cyc x₂ x₃ y₁) |>.symm
  have hcyc7 : dotProduct x₂ (octConjC (octMulC x₃ x₁)) = dotProduct x₁ (octConjC (octMulC x₂ x₃)) :=
    (dot_octConjC_mul_cyc x₁ x₂ x₃).symm
  have hcyc8 : dotProduct y₂ (octConjC (octMulC y₃ y₁)) = dotProduct y₁ (octConjC (octMulC y₂ y₃)) :=
    (dot_octConjC_mul_cyc y₁ y₂ y₃).symm
  have hpolL := octMulC_dot_polar_left x₂ y₂ x₃ y₃
  have hpolR := octMulC_dot_polar_right x₂ y₂ x₁ y₁
  simp only [freudQuartic, toFreud56_ofFreud56, albertDetC_eq_blocks, albertSharpC_eq_blocks,
    dotProduct_eq_albertC, toAlbertC_ofAlbertC, hd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg,
    hnegL, hnegR, hnegC, dot_octConjC, smul_eq_mul,
    dotProduct_comm (octConjC (octMulC x₂ x₃)) y₁, dotProduct_comm (octConjC (octMulC y₂ x₃)) y₁,
    dotProduct_comm (octConjC (octMulC x₃ x₁)) y₂, dotProduct_comm (octConjC (octMulC x₃ x₁)) x₂,
    dotProduct_comm (octConjC (octMulC x₁ x₂)) y₃, dotProduct_comm (octConjC (octMulC x₁ y₂)) y₃,
    dotProduct_comm y₂ x₂, hcyc1, hcyc2, hcyc3, hcyc4, hcyc5, hcyc6, hcyc7, hcyc8]
  linear_combination
    (dotProduct (octMulC y₂ x₃) (octMulC x₂ y₃) + dotProduct (octMulC x₂ x₃) (octMulC y₂ y₃) +
      dotProduct (octMulC x₁ y₂) (octMulC y₁ x₂) + dotProduct (octMulC x₁ x₂) (octMulC y₁ y₂)) * h2 +
    2 * hpolL + 2 * hpolR

/-- **Concrete 7th Simple Reflection `e7SeventhRefl ∈ CompactE7 ⊂ USp(56)`** preserving both
`freudSymp` and `freudQuartic`. -/
def e7SeventhRefl : CompactE7 :=
  ⟨⟨e7SeventhReflMat, e7SeventhReflMat_unit⟩,
   fun v w => by
     have hd (a b : Fin 3 → ℂ) : dotProduct a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by simp [dotProduct, Fin.sum_univ_three]
     simp only [freudSymp, toFreud56_e7SeventhReflMat_mulVec, dotProduct_eq_albertC, toAlbertC_ofAlbertC, hd,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct_neg, neg_dotProduct]; ring,
   fun v => by
     have hv : v = ofFreud56 ((toFreud56 v).1,
         ofAlbertC ((toAlbertC (toFreud56 v).2.1).1, (toAlbertC (toFreud56 v).2.1).2.1,
           (toAlbertC (toFreud56 v).2.1).2.2.1, (toAlbertC (toFreud56 v).2.1).2.2.2),
         ofAlbertC ((toAlbertC (toFreud56 v).2.2.1).1, (toAlbertC (toFreud56 v).2.2.1).2.1,
           (toAlbertC (toFreud56 v).2.2.1).2.2.1, (toAlbertC (toFreud56 v).2.2.1).2.2.2),
         (toFreud56 v).2.2.2) :=
       freud56_ext (by
         rw [toFreud56_ofFreud56]
         exact Prod.ext rfl (Prod.ext (ofAlbertC_toAlbertC _).symm (Prod.ext (ofAlbertC_toAlbertC _).symm rfl)))
     have hmv : e7SeventhReflMat *ᵥ v = ofFreud56 ((toAlbertC (toFreud56 v).2.2.1).1 1,
         ofAlbertC (![-(toAlbertC (toFreud56 v).2.2.1).1 2, (toFreud56 v).2.2.2, -(toAlbertC (toFreud56 v).2.2.1).1 0],
           (toAlbertC (toFreud56 v).2.1).2.1, (toAlbertC (toFreud56 v).2.2.1).2.2.1, (toAlbertC (toFreud56 v).2.1).2.2.2),
         ofAlbertC (![(toAlbertC (toFreud56 v).2.1).1 2, -(toFreud56 v).1, (toAlbertC (toFreud56 v).2.1).1 0],
           (toAlbertC (toFreud56 v).2.2.1).2.1, -(toAlbertC (toFreud56 v).2.1).2.2.1, (toAlbertC (toFreud56 v).2.2.1).2.2.2),
         -(toAlbertC (toFreud56 v).2.1).1 1) :=
       freud56_ext (by rw [toFreud56_ofFreud56]; exact toFreud56_e7SeventhReflMat_mulVec v)
     rw [hmv]; conv_rhs => rw [hv]
     exact freudQuartic_s7_aux _ _ _ _ _ _ _ _ _ _⟩

/-! ### 3. Exact Action of `e7Torus` on `Freud56` and Conjugation by `e7SeventhRefl` -/

lemma toFreud56_e7Torus_mulVec (s₀ a₁ a₂ : ℝ) (θ : Fin 4 → ℝ) (v : Vec56C) :
    let X := (toFreud56 v).2.1; let Y := (toFreud56 v).2.2.1
    let a := (toAlbertC X).1; let x₁ := (toAlbertC X).2.1; let x₂ := (toAlbertC X).2.2.1; let x₃ := (toAlbertC X).2.2.2
    let b := (toAlbertC Y).1; let y₁ := (toAlbertC Y).2.1; let y₂ := (toAlbertC Y).2.2.1; let y₃ := (toAlbertC Y).2.2.2
    toFreud56 ((e7Torus s₀ a₁ a₂ θ).1.1 *ᵥ v) =
      (phaseC (-3 * s₀) * (toFreud56 v).1,
       ofAlbertC (![phaseC (s₀ + 2 * a₁) * a 0, phaseC (s₀ + 2 * a₂) * a 1, phaseC (s₀ - 2 * (a₁ + a₂)) * a 2],
         phaseC (s₀ - a₁) • ((rot8Mat (f4Ang1 θ)).map Complex.ofReal *ᵥ x₁),
         phaseC (s₀ - a₂) • ((rot8Mat (f4Ang2 θ)).map Complex.ofReal *ᵥ x₂),
         phaseC (s₀ + a₁ + a₂) • ((rot8Mat (f4Ang3 θ)).map Complex.ofReal *ᵥ x₃)),
       ofAlbertC (![phaseC (-s₀ - 2 * a₁) * b 0, phaseC (-s₀ - 2 * a₂) * b 1, phaseC (-s₀ + 2 * (a₁ + a₂)) * b 2],
         phaseC (-s₀ + a₁) • ((rot8Mat (f4Ang1 θ)).map Complex.ofReal *ᵥ y₁),
         phaseC (-s₀ + a₂) • ((rot8Mat (f4Ang2 θ)).map Complex.ofReal *ᵥ y₂),
         phaseC (-s₀ - a₁ - a₂) • ((rot8Mat (f4Ang3 θ)).map Complex.ofReal *ᵥ y₃)),
       phaseC (3 * s₀) * (toFreud56 v).2.2.2) := by
  have hpc (t : ℝ) : (starRingEnd ℂ) (phaseC t) = phaseC (-t) := (phaseC_neg t).symm
  have h6mat : (e6Torus a₁ a₂ θ).1.1 =
      blockAlbertMatC (Matrix.diagonal ![phaseC (2 * a₁), phaseC (2 * a₂), phaseC (-2 * (a₁ + a₂))])
        (phaseC (-a₁) • (rot8Mat (f4Ang1 θ)).map Complex.ofReal)
        (phaseC (-a₂) • (rot8Mat (f4Ang2 θ)).map Complex.ofReal)
        (phaseC (a₁ + a₂) • (rot8Mat (f4Ang3 θ)).map Complex.ofReal) := by
    change e6PhaseMat a₁ a₂ * (f4ToE6 (f4Torus θ)).1.1 = _
    rw [e6PhaseMat, f4Torus_e6Mat, blockAlbertMatC_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
  have h6cmat : (CompactE6Group.e6ChargeConj (e6Torus a₁ a₂ θ)).1.1 =
      blockAlbertMatC (Matrix.diagonal ![phaseC (-2 * a₁), phaseC (-2 * a₂), phaseC (2 * (a₁ + a₂))])
        (phaseC a₁ • (rot8Mat (f4Ang1 θ)).map Complex.ofReal)
        (phaseC a₂ • (rot8Mat (f4Ang2 θ)).map Complex.ofReal)
        (phaseC (-a₁ - a₂) • (rot8Mat (f4Ang3 θ)).map Complex.ofReal) := by
    change (e6Torus a₁ a₂ θ).1.1.map (starRingEnd ℂ) = _
    rw [h6mat]; ext i j
    obtain ⟨u, rfl⟩ := albertEquiv.surjective i; obtain ⟨w, rfl⟩ := albertEquiv.surjective j
    simp only [Matrix.map_apply, blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with k | (m | (m | m)) <;> rcases w with l | (n | (n | n)) <;> try (simp; done)
    · fin_cases k <;> fin_cases l <;>
        (simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply];
         try simp; try (rw [hpc]; try (congr 1; ring)))
    all_goals
      (simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.map_apply,
         smul_eq_mul, map_mul, Complex.conj_ofReal, hpc]; congr 2; ring)
  change toFreud56 ((u1E7Mat s₀ * blockFreud56 1 (e6Torus a₁ a₂ θ).1.1 (CompactE6Group.e6ChargeConj (e6Torus a₁ a₂ θ)).1.1 1) *ᵥ v) = _
  rw [u1E7Mat, blockFreud56_mul, mul_one, mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
    toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  refine Prod.ext rfl (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) rfl))
  · dsimp only
    rw [toAlbertC_smul, h6mat, toAlbertC_blockAlbertMatC_mulVec, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · fin_cases k <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ← mul_assoc, ← phaseC_add]; try (congr 2; ring))
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]; congr 2
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]; congr 2
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]; congr 2; ring
  · dsimp only
    rw [toAlbertC_smul, h6cmat, toAlbertC_blockAlbertMatC_mulVec, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · fin_cases k <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ← mul_assoc, ← phaseC_add]; try (congr 2; ring))
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]
    · dsimp only; rw [Matrix.smul_mulVec, smul_smul, ← phaseC_add]; congr 2; ring

/-- **Exact Conjugation for the 7th Simple Reflection:** `e7SeventhRefl` realizes `e7Refl 6` on `e7TorusAngle`. -/
theorem e7SeventhRefl_conj_e7TorusAngle (ψ : Fin 7 → ℝ) :
    e7SeventhRefl * e7TorusAngle ψ * e7SeventhRefl⁻¹ = e7TorusAngle (e7WeylAngleAct (e7Refl 6) ψ) := by
  have hact_psi : e7WeylAngleAct (e7Refl 6) ψ = ![ψ 0, ψ 1, ψ 2, ψ 3, ψ 4, ψ 5, ψ 5 - ψ 6] := by
    rw [e7WeylAngleAct, e7Refl_inv]
    have hval (i j : Fin 7) : (e7Refl 6).val i j = e7ReflMat 6 i j := rfl
    ext i; fin_cases i <;>
      (simp [hval, e7ReflMat, e7Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]; try ring)
  set p := e7AngleToTorus ψ
  set s := p.1; set α₁ := p.2.1; set α₂ := p.2.2.1; set θ := p.2.2.2
  have hp' : e7AngleToTorus (e7WeylAngleAct (e7Refl 6) ψ) = ((s + 2 * α₂) / 3, α₁ + 2 * (α₂ - s) / 3, (4 * s - α₂) / 3, θ) := by
    rw [hact_psi]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun k => ?_)))
    · simp only [s, α₂, p, e7AngleToTorus, e6AngleToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [s, α₁, α₂, p, e7AngleToTorus, e6AngleToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [s, α₂, p, e7AngleToTorus, e6AngleToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · fin_cases k <;>
        (simp only [θ, p, e7AngleToTorus, e6AngleToTorus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => freud56_ext <| ?_
  change toFreud56 ((e7SeventhReflMat * (e7Torus s α₁ α₂ θ).1.1) *ᵥ Pi.single idx 1) =
    toFreud56 (((e7TorusAngle (e7WeylAngleAct (e7Refl 6) ψ)).1.1 * e7SeventhReflMat) *ᵥ Pi.single idx 1)
  rw [show e7TorusAngle (e7WeylAngleAct (e7Refl 6) ψ) = e7Torus ((s + 2 * α₂) / 3) (α₁ + 2 * (α₂ - s) / 3) ((4 * s - α₂) / 3) θ by
    unfold e7TorusAngle; rw [hp']]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    toFreud56_e7SeventhReflMat_mulVec, toFreud56_e7Torus_mulVec s α₁ α₂ θ,
    toFreud56_e7Torus_mulVec ((s + 2 * α₂) / 3) (α₁ + 2 * (α₂ - s) / 3) ((4 * s - α₂) / 3) θ,
    toFreud56_e7SeventhReflMat_mulVec]
  simp only [toAlbertC_ofAlbertC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.mulVec_neg, smul_neg]
  have hp {x y : ℝ} (h : x = y) : phaseC x = phaseC y := congrArg phaseC h
  refine Prod.ext ?_ (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) ?_))
  · rw [hp (by ring : -s - 2 * α₂ = -3 * ((s + 2 * α₂) / 3))]
  · rw [toAlbertC_ofAlbertC, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hp (by ring : -s + 2 * (α₁ + α₂) = (s + 2 * α₂) / 3 + 2 * (α₁ + 2 * (α₂ - s) / 3))]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hp (by ring : 3 * s = (s + 2 * α₂) / 3 + 2 * ((4 * s - α₂) / 3))]
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [hp (by ring : -s - 2 * α₁ = (s + 2 * α₂) / 3 - 2 * (α₁ + 2 * (α₂ - s) / 3 + (4 * s - α₂) / 3))]; ring
    · rw [hp (by ring : s - α₁ = (s + 2 * α₂) / 3 - (α₁ + 2 * (α₂ - s) / 3))]
    · rw [hp (by ring : -s + α₂ = (s + 2 * α₂) / 3 - (4 * s - α₂) / 3)]
    · rw [hp (by ring : s + α₁ + α₂ = (s + 2 * α₂) / 3 + (α₁ + 2 * (α₂ - s) / 3) + (4 * s - α₂) / 3)]
  · rw [toAlbertC_ofAlbertC, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hp (by ring : s - 2 * (α₁ + α₂) = -((s + 2 * α₂) / 3) - 2 * (α₁ + 2 * (α₂ - s) / 3))]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hp (by ring : -3 * s = -((s + 2 * α₂) / 3) - 2 * ((4 * s - α₂) / 3))]; ring
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [hp (by ring : s + 2 * α₁ = -((s + 2 * α₂) / 3) + 2 * (α₁ + 2 * (α₂ - s) / 3 + (4 * s - α₂) / 3))]
    · rw [hp (by ring : -s + α₁ = -((s + 2 * α₂) / 3) + (α₁ + 2 * (α₂ - s) / 3))]
    · rw [hp (by ring : s - α₂ = -((s + 2 * α₂) / 3) + (4 * s - α₂) / 3)]
    · rw [hp (by ring : -s - α₁ - α₂ = -((s + 2 * α₂) / 3) - (α₁ + 2 * (α₂ - s) / 3) - (4 * s - α₂) / 3)]
  · rw [hp (by ring : s + 2 * α₂ = 3 * ((s + 2 * α₂) / 3))]; ring

end
end EverythingIsALie.CompactLie.E7Weyl
