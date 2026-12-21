/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepD8TamYamBridge

/-!
# The Non-Abelian SymTFT `Z(Vec_{D₈}) = 𝒟(D₈)`

Constructs the 22-anyon Drinfeld center / quantum double `𝒟(D₈)` directly from `D₈ = DihedralGroup 4`:
1. Exact Gaussian integer arithmetic in `ℤ[i]` (`ZGauss`).
2. Conjugacy classes `C₁, C_{r²}, C_r, C_s, C_{rs}`, centralizers, all 22 simple anyons `D8Anyon`,
   and conjugation-invariant orthonormal class-pair characters `anyonChar` (matching `RepD8.d8Char`
   on the electric sector `C₁`).
3. Modular `S` and `T` matrices derived directly from the Dijkgraaf–Pasquier–Roche `D₈ × D₈`
   commuting-pair group sum, quantum dimensions (`8` Abelian `d = 1`, `14` non-Abelian `d = 2`,
   `∑ d_x² = 64 = |D₈|²`), spin spectrum (`14` bosons, `6` fermions, `1` semion, `1` antisemion),
   symmetry, reality, `Sᴴ * S = 1`, `S² = 1`, and `(S * T)³ = S²`.
4. Verlinde fusion integrality (`verlindeCoeff : D8Anyon → D8Anyon → D8Anyon → ℕ`) across all `22³`
   triples, exact `Rep(D₈) = TY(ℤ₂ × ℤ₂)` closure on the electric sector, and the closed transparent
   `ℤ₂³` Abelian bosonic subcategory.

Complete classification of all 11 bosonic Lagrangian boundary vectors, Davydov `(H, ψ)`
characterization, bulk dualities, and axiom-independence counterexamples live in
`NonAbelianSymTFTD8Lagrangian.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.SymTFTD8

open scoped Matrix
open EverythingIsALie.Gauge EverythingIsALie.GeneralizedSymmetries.RepD8

/-! ### 1. Exact Gaussian Integer Arithmetic in `ℤ[i]` -/

/-- Exact element `re + im · i` of the Gaussian integer ring `ℤ[i]`. -/
@[ext] structure ZGauss where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZGauss

def negOne : ZGauss := ⟨-1, 0⟩
def imUnit : ZGauss := ⟨0, 1⟩
def negImUnit : ZGauss := ⟨0, -1⟩
def ofInt (n : ℤ) : ZGauss := ⟨n, 0⟩
def conj (x : ZGauss) : ZGauss := ⟨x.re, -x.im⟩
instance : Zero ZGauss := ⟨⟨0, 0⟩⟩
instance : One ZGauss := ⟨⟨1, 0⟩⟩
instance : Add ZGauss := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul ZGauss := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : AddCommMonoid ZGauss where
  add_assoc x y z := ZGauss.ext (Int.add_assoc x.re y.re z.re) (Int.add_assoc x.im y.im z.im)
  zero_add x := ZGauss.ext (Int.zero_add x.re) (Int.zero_add x.im)
  add_zero x := ZGauss.ext (Int.add_zero x.re) (Int.add_zero x.im)
  nsmul := nsmulRec
  add_comm x y := ZGauss.ext (Int.add_comm x.re y.re) (Int.add_comm x.im y.im)
lemma conj_zero : (0 : ZGauss).conj = 0 := rfl
lemma zero_mul (x : ZGauss) : (0 : ZGauss) * x = 0 :=
  ZGauss.ext (by change 0 * x.re - 0 * x.im = 0; omega) (by change 0 * x.im + 0 * x.re = 0; omega)
lemma mul_zero (x : ZGauss) : x * (0 : ZGauss) = 0 :=
  ZGauss.ext (by change x.re * 0 - x.im * 0 = 0; omega) (by change x.re * 0 + x.im * 0 = 0; omega)
noncomputable def eval (x : ZGauss) : ℂ := (x.re : ℂ) + (x.im : ℂ) * Complex.I
lemma eval_zero : (0 : ZGauss).eval = 0 := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I = 0; simp
lemma eval_one : (1 : ZGauss).eval = 1 := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I = 1; simp
lemma eval_ofInt (n : ℤ) : (ofInt n).eval = (n : ℂ) := by simp [eval, ofInt]
lemma eval_negOne : negOne.eval = -1 := by simp [eval, negOne]
lemma eval_imUnit : imUnit.eval = Complex.I := by simp [eval, imUnit]
lemma eval_negImUnit : negImUnit.eval = -Complex.I := by simp [eval, negImUnit]
lemma eval_add (x y : ZGauss) : (x + y).eval = x.eval + y.eval := by
  change ((x.re + y.re : ℤ) : ℂ) + ((x.im + y.im : ℤ) : ℂ) * Complex.I = _; simp only [eval, Int.cast_add]; ring
lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → ZGauss) : (∑ k ∈ s, f k).eval = ∑ k ∈ s, (f k).eval := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
lemma eval_mul (x y : ZGauss) : (x * y).eval = x.eval * y.eval := by
  change ((x.re * y.re - x.im * y.im : ℤ) : ℂ) + ((x.re * y.im + x.im * y.re : ℤ) : ℂ) * Complex.I = _
  simp only [eval, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(x.im : ℂ) * (y.im : ℂ) * Complex.I_sq
lemma eval_conj (x : ZGauss) : x.conj.eval = star x.eval := by
  simp only [eval, conj, Int.cast_neg, star_add, star_mul', Complex.star_def, map_intCast, Complex.conj_I]; ring
lemma eval_eq_one_iff (z : ZGauss) : z.eval = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact eval_one⟩
  have hre : (z.re : ℝ) = 1 := by simpa [eval] using congrArg Complex.re h
  have him : (z.im : ℝ) = 0 := by simpa [eval] using congrArg Complex.im h
  exact ZGauss.ext (by exact_mod_cast hre) (by exact_mod_cast him)

end ZGauss

/-! ### 2. `D₈ = DihedralGroup 4`, Conjugacy Classes, Centralizers, and All 22 Anyons -/

/-- The dihedral group `D₈ = DihedralGroup 4` of order `8`. -/
abbrev D8 := DihedralGroup 4

/-- Explicit eight-element list of `D₈` for fast finite sums. -/
def d8List : List D8 :=
  [DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3,
   DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2, DihedralGroup.sr 3]

lemma sum_d8_list {α : Type*} [AddCommMonoid α] (f : D8 → α) :
    ∑ g : D8, f g =
      f (DihedralGroup.r 0) + f (DihedralGroup.r 1) + f (DihedralGroup.r 2) + f (DihedralGroup.r 3) +
      f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) + f (DihedralGroup.sr 2) + f (DihedralGroup.sr 3) := by
  have h1 : ∑ g : D8, f g = ∑ k : ZMod 4, f (DihedralGroup.r k) + ∑ k : ZMod 4, f (DihedralGroup.sr k) := by
    rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm
      (fun x => f (DihedralGroup.equivSum.symm x)) f (fun _ => rfl), Fintype.sum_sum_type]; rfl
  have hz4 : ∀ h : ZMod 4 → α, ∑ k : ZMod 4, h k = h 0 + h 1 + h 2 + h 3 := fun h => by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; abel
  rw [h1, hz4, hz4]; abel

/-- Canonical conjugacy-class representatives and class predicates of `D₈`. -/
def rep1 : D8 := DihedralGroup.r 0
def repZ : D8 := DihedralGroup.r 2
def repR : D8 := DihedralGroup.r 1
def repS : D8 := DihedralGroup.sr 0
def repRS : D8 := DihedralGroup.sr 1
def isClass1 (g : D8) : Bool := decide (g = DihedralGroup.r 0)
def isClassZ (g : D8) : Bool := decide (g = DihedralGroup.r 2)
def isClassR (g : D8) : Bool := decide (g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3)
def isClassS (g : D8) : Bool := decide (g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2)
def isClassRS (g : D8) : Bool := decide (g = DihedralGroup.sr 1 ∨ g = DihedralGroup.sr 3)

private lemma class_iff_isConj (P : D8 → Bool) (rep g : D8)
    (h1 : P g = true → ∃ k : D8, k * rep * k⁻¹ = g) (h2 : ∀ k : D8, P (k * rep * k⁻¹) = true) :
    P g = true ↔ IsConj rep g := by
  refine ⟨fun hg => ?_, fun ⟨u, hu⟩ => ?_⟩
  · rcases h1 hg with ⟨k, hk⟩
    exact ⟨Units.mkOfMulEqOne k k⁻¹ (mul_inv_cancel k), by change k * rep = g * k; rw [← hk, inv_mul_cancel_right]⟩
  · have heq : (u : D8) * rep * (u : D8)⁻¹ = g := by
      have h : (u : D8) * rep = g * (u : D8) := hu; rw [h, mul_inv_cancel_right]
    rw [← heq]; exact h2 (u : D8)

theorem isClass1_iff_isConj (g : D8) : isClass1 g = true ↔ IsConj rep1 g := class_iff_isConj isClass1 rep1 g (by revert g; decide) (by decide)
theorem isClassZ_iff_isConj (g : D8) : isClassZ g = true ↔ IsConj repZ g := class_iff_isConj isClassZ repZ g (by revert g; decide) (by decide)
theorem isClassR_iff_isConj (g : D8) : isClassR g = true ↔ IsConj repR g := class_iff_isConj isClassR repR g (by revert g; decide) (by decide)
theorem isClassS_iff_isConj (g : D8) : isClassS g = true ↔ IsConj repS g := class_iff_isConj isClassS repS g (by revert g; decide) (by decide)
theorem isClassRS_iff_isConj (g : D8) : isClassRS g = true ↔ IsConj repRS g := class_iff_isConj isClassRS repRS g (by revert g; decide) (by decide)

/-- The five conjugacy classes partition `D₈` with sizes `1 + 1 + 2 + 2 + 2 = 8`. -/
theorem d8_class_partition :
    (Finset.univ.filter (fun g : D8 => isClass1 g = true)).card = 1 ∧
    (Finset.univ.filter (fun g : D8 => isClassZ g = true)).card = 1 ∧
    (Finset.univ.filter (fun g : D8 => isClassR g = true)).card = 2 ∧
    (Finset.univ.filter (fun g : D8 => isClassS g = true)).card = 2 ∧
    (Finset.univ.filter (fun g : D8 => isClassRS g = true)).card = 2 ∧
    (∀ g : D8, isClass1 g = true ∨ isClassZ g = true ∨ isClassR g = true ∨
      isClassS g = true ∨ isClassRS g = true) := by decide

theorem centralizer_classZ (h : D8) : repZ * h = h * repZ := by revert h; decide
theorem centralizer_classR (g : D8) (hg : isClassR g = true) (h : D8) : g * h = h * g ↔ h = 1 ∨ h = g ∨ h = g * g ∨ h = g * g * g := by revert g hg h; decide
theorem centralizer_classS (g : D8) (hg : isClassS g = true) (h : D8) : g * h = h * g ↔ h = 1 ∨ h = repZ ∨ h = g ∨ h = repZ * g := by revert g hg h; decide
theorem centralizer_classRS (g : D8) (hg : isClassRS g = true) (h : D8) : g * h = h * g ↔ h = 1 ∨ h = repZ ∨ h = g ∨ h = repZ * g := by revert g hg h; decide

/-- The 22 simple anyons of `𝒟(D₈)` indexed by conjugacy class and centralizer irrep. -/
inductive D8Anyon where
  | c1_00 | c1_01 | c1_10 | c1_11 | c1_rho | cz_00 | cz_01 | cz_10 | cz_11 | cz_rho
  | cr_0  | cr_1  | cr_2  | cr_3  | cs_00  | cs_01 | cs_10 | cs_11 | crs_00 | crs_01 | crs_10 | crs_11
  deriving DecidableEq, Repr

instance : Fintype D8Anyon where
  elems := {.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho, .cz_00, .cz_01, .cz_10, .cz_11, .cz_rho,
            .cr_0, .cr_1, .cr_2, .cr_3, .cs_00, .cs_01, .cs_10, .cs_11, .crs_00, .crs_01, .crs_10, .crs_11}
  complete := by intro x; cases x <;> decide

theorem card_d8Anyon : Fintype.card D8Anyon = 22 := by decide

/-- Canonical ordering index `0..21` on `D8Anyon`. -/
def anyonIdx : D8Anyon → Fin 22
  | .c1_00 => 0  | .c1_01 => 1  | .c1_10 => 2  | .c1_11 => 3  | .c1_rho => 4
  | .cz_00 => 5  | .cz_01 => 6  | .cz_10 => 7  | .cz_11 => 8  | .cz_rho => 9
  | .cr_0  => 10 | .cr_1  => 11 | .cr_2  => 12 | .cr_3  => 13
  | .cs_00 => 14 | .cs_01 => 15 | .cs_10 => 16 | .cs_11 => 17
  | .crs_00 => 18 | .crs_01 => 19 | .crs_10 => 20 | .crs_11 => 21

lemma sum_d8Anyon {α : Type*} [AddCommMonoid α] (f : D8Anyon → α) :
    ∑ x : D8Anyon, f x =
      f .c1_00 + f .c1_01 + f .c1_10 + f .c1_11 + f .c1_rho + f .cz_00 + f .cz_01 + f .cz_10 +
      f .cz_11 + f .cz_rho + f .cr_0 + f .cr_1 + f .cr_2 + f .cr_3 + f .cs_00 + f .cs_01 +
      f .cs_10 + f .cs_11 + f .crs_00 + f .crs_01 + f .crs_10 + f .crs_11 := by
  change ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho, .cz_00, .cz_01, .cz_10, .cz_11, .cz_rho,
           .cr_0, .cr_1, .cr_2, .cr_3, .cs_00, .cs_01, .cs_10, .cs_11, .crs_00, .crs_01, .crs_10, .crs_11}
    : Finset D8Anyon).sum f = _
  simp [Finset.sum_insert, add_assoc]

/-- Conjugacy-class membership and canonical representative for each simple anyon. -/
def inAnyonClass (x : D8Anyon) (g : D8) : Bool :=
  match x with
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .c1_rho => isClass1 g
  | .cz_00 | .cz_01 | .cz_10 | .cz_11 | .cz_rho => isClassZ g
  | .cr_0 | .cr_1 | .cr_2 | .cr_3 => isClassR g
  | .cs_00 | .cs_01 | .cs_10 | .cs_11 => isClassS g
  | .crs_00 | .crs_01 | .crs_10 | .crs_11 => isClassRS g

def classRep : D8Anyon → D8
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .c1_rho => rep1
  | .cz_00 | .cz_01 | .cz_10 | .cz_11 | .cz_rho => repZ
  | .cr_0 | .cr_1 | .cr_2 | .cr_3 => repR
  | .cs_00 | .cs_01 | .cs_10 | .cs_11 => repS
  | .crs_00 | .crs_01 | .crs_10 | .crs_11 => repRS

private def d8Char1DZ (a b : ZMod 2) (h : D8) : ZGauss :=
  let bit : ZMod 2 := match h with | DihedralGroup.r k => a * parity4 k | DihedralGroup.sr k => a * parity4 k + b
  if bit = 0 then 1 else ZGauss.negOne
private def d8CharRhoZ : D8 → ZGauss
  | DihedralGroup.r k => if k = 0 then ZGauss.ofInt 2 else if k = 2 then ZGauss.ofInt (-2) else 0
  | DihedralGroup.sr _ => 0
private def z2x2CharZ (p q : Bool) (g h : D8) : ZGauss :=
  if h = 1 then 1 else if h = repZ then (if p then ZGauss.negOne else 1)
  else if h = g then (if q then ZGauss.negOne else 1) else (if xor p q then ZGauss.negOne else 1)
private def z4CharZ (j : Fin 4) (g h : D8) : ZGauss :=
  let m : Fin 4 := if h = 1 then 0 else if h = g then 1 else if h = g * g then 2 else 3
  match (j.val * m.val) % 4 with | 0 => 1 | 1 => ZGauss.imUnit | 2 => ZGauss.negOne | _ => ZGauss.negImUnit

/-- Exact `ℤ[i]`-valued class-pair centralizer character `χ_x(g, h)` of `x ∈ 𝒟(D₈)`. -/
def anyonCharZ (x : D8Anyon) (g h : D8) : ZGauss :=
  if g * h = h * g then match x with
    | .c1_00 => if isClass1 g then d8Char1DZ 0 0 h else 0 | .c1_01 => if isClass1 g then d8Char1DZ 0 1 h else 0
    | .c1_10 => if isClass1 g then d8Char1DZ 1 0 h else 0 | .c1_11 => if isClass1 g then d8Char1DZ 1 1 h else 0
    | .c1_rho => if isClass1 g then d8CharRhoZ h else 0
    | .cz_00 => if isClassZ g then d8Char1DZ 0 0 h else 0 | .cz_01 => if isClassZ g then d8Char1DZ 0 1 h else 0
    | .cz_10 => if isClassZ g then d8Char1DZ 1 0 h else 0 | .cz_11 => if isClassZ g then d8Char1DZ 1 1 h else 0
    | .cz_rho => if isClassZ g then d8CharRhoZ h else 0
    | .cr_0 => if isClassR g then z4CharZ 0 g h else 0 | .cr_1 => if isClassR g then z4CharZ 1 g h else 0
    | .cr_2 => if isClassR g then z4CharZ 2 g h else 0 | .cr_3 => if isClassR g then z4CharZ 3 g h else 0
    | .cs_00 => if isClassS g then z2x2CharZ false false g h else 0 | .cs_01 => if isClassS g then z2x2CharZ false true g h else 0
    | .cs_10 => if isClassS g then z2x2CharZ true false g h else 0 | .cs_11 => if isClassS g then z2x2CharZ true true g h else 0
    | .crs_00 => if isClassRS g then z2x2CharZ false false g h else 0 | .crs_01 => if isClassRS g then z2x2CharZ false true g h else 0
    | .crs_10 => if isClassRS g then z2x2CharZ true false g h else 0 | .crs_11 => if isClassRS g then z2x2CharZ true true g h else 0
  else 0

/-- Complex class-pair centralizer character `χ_x(g, h)` of the simple anyon `x` in `𝒟(D₈)`. -/
noncomputable def anyonChar (x : D8Anyon) (g h : D8) : ℂ := (anyonCharZ x g h).eval

/-- Embedding of `Rep(D₈) = TY(ℤ₂ × ℤ₂)` simple objects into the electric sector `C₁`. -/
def electricOfTY : TYObj (ZMod 2 × ZMod 2) → D8Anyon
  | some (0, 0) => .c1_00 | some (0, 1) => .c1_01
  | some (1, 0) => .c1_10 | some (1, 1) => .c1_11 | none => .c1_rho

private lemma tyObj_z2x2_cases (u : TYObj (ZMod 2 × ZMod 2)) :
    u = none ∨ u = some (0, 0) ∨ u = some (0, 1) ∨ u = some (1, 0) ∨ u = some (1, 1) := by
  rcases u with _ | ⟨a, b⟩
  · exact Or.inl rfl
  · rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

/-- The electric class-pair characters at `g = 1` coincide with `RepD8.d8Char`. -/
theorem anyonChar_electric_eq_d8Char (u : TYObj (ZMod 2 × ZMod 2)) (h : D8) :
    anyonChar (electricOfTY u) 1 h = (d8Char u h : ℂ) := by
  have hc1 : isClass1 (1 : D8) = true := by decide
  rcases stdRepD8_eval_r with ⟨_, hr1, hr2, hr3⟩
  rcases stdRepD8_eval_sr with ⟨hs0, hs1, hs2, hs3⟩
  rcases tyObj_z2x2_cases u with rfl | rfl | rfl | rfl | rfl
  · rcases h with k | k <;> rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      (simp [electricOfTY, anyonChar, anyonCharZ, d8CharRhoZ, hc1, d8Char, hr1, hr2, hr3,
        hs0, hs1, hs2, hs3, Matrix.trace, Fin.sum_univ_two, ZGauss.eval_ofInt, ZGauss.eval_zero,
        show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 2 by decide]; try norm_num)
  all_goals
    rcases h with k | k <;> rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      simp [electricOfTY, anyonChar, anyonCharZ, d8Char1DZ, hc1, d8Char_some,
        char1DHom_r, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3,
        zmod2Sign_zero, zmod2Sign_one, ZGauss.eval_one, ZGauss.eval_negOne,
        show (1 : ZMod 2) + 1 = 0 by decide]

private lemma isClass1_conj (g k : D8) : isClass1 (k * g * k⁻¹) = isClass1 g := by revert g k; decide
private lemma isClassZ_conj (g k : D8) : isClassZ (k * g * k⁻¹) = isClassZ g := by revert g k; decide
private lemma isClassR_conj (g k : D8) : isClassR (k * g * k⁻¹) = isClassR g := by revert g k; decide
private lemma isClassS_conj (g k : D8) : isClassS (k * g * k⁻¹) = isClassS g := by revert g k; decide
private lemma isClassRS_conj (g k : D8) : isClassRS (k * g * k⁻¹) = isClassRS g := by revert g k; decide
private lemma d8Char1DZ_conj (a b : ZMod 2) (h k : D8) : d8Char1DZ a b (k * h * k⁻¹) = d8Char1DZ a b h := by revert a b h k; decide
private lemma d8CharRhoZ_conj (h k : D8) : d8CharRhoZ (k * h * k⁻¹) = d8CharRhoZ h := by revert h k; decide
private lemma z2x2CharZ_conj (p q : Bool) (g h k : D8) : z2x2CharZ p q (k * g * k⁻¹) (k * h * k⁻¹) = z2x2CharZ p q g h := by revert p q g h k; decide
private lemma z4CharZ_conj (j : Fin 4) (g h k : D8) : z4CharZ j (k * g * k⁻¹) (k * h * k⁻¹) = z4CharZ j g h := by revert j g h k; decide

/-- Every class-pair character is invariant under simultaneous conjugation in `D₈`. -/
theorem anyonChar_conj (x : D8Anyon) (g h k : D8) :
    anyonChar x (k * g * k⁻¹) (k * h * k⁻¹) = anyonChar x g h := by
  unfold anyonChar; congr 1
  have hcomm : (k * g * k⁻¹) * (k * h * k⁻¹) = (k * h * k⁻¹) * (k * g * k⁻¹) ↔ g * h = h * g := by
    refine ⟨fun hc => mul_left_cancel (mul_right_cancel (by simpa [mul_assoc] using hc :
        k * (g * h) * k⁻¹ = k * (h * g) * k⁻¹)), fun hc => ?_⟩
    calc (k * g * k⁻¹) * (k * h * k⁻¹) = k * (g * h) * k⁻¹ := by group
      _ = k * (h * g) * k⁻¹ := by rw [hc]
      _ = (k * h * k⁻¹) * (k * g * k⁻¹) := by group
  cases x <;> simp only [anyonCharZ, hcomm, isClass1_conj, isClassZ_conj, isClassR_conj,
    isClassS_conj, isClassRS_conj, d8Char1DZ_conj, d8CharRhoZ_conj, z2x2CharZ_conj, z4CharZ_conj]

private lemma anyonCharZ_eq_zero_of_not_class (x : D8Anyon) (g h : D8) (hg : inAnyonClass x g = false) :
    anyonCharZ x g h = 0 := by cases x <;> simp only [inAnyonClass] at hg <;> simp [anyonCharZ, hg]
private lemma foldl_add_d8List (f : D8 → ZGauss) (init : ZGauss) :
    d8List.foldl (fun acc g => acc + f g) init = init + ∑ g : D8, f g := by rw [sum_d8_list]; simp [d8List, add_assoc]

private def orthoSumZ (x y : D8Anyon) : ZGauss :=
  d8List.foldl (fun acc g => if inAnyonClass x g && inAnyonClass y g then
    d8List.foldl (fun acc' h => acc' + (anyonCharZ x g h).conj * anyonCharZ y g h) acc else acc) 0

private lemma orthoSumZ_eq_sum (x y : D8Anyon) :
    orthoSumZ x y = ∑ g : D8, ∑ h : D8, (anyonCharZ x g h).conj * anyonCharZ y g h := by
  have hstep : ∀ acc g, (if inAnyonClass x g && inAnyonClass y g then
      d8List.foldl (fun acc' h => acc' + (anyonCharZ x g h).conj * anyonCharZ y g h) acc else acc) =
      acc + ∑ h : D8, (anyonCharZ x g h).conj * anyonCharZ y g h := fun acc g => by
    by_cases hxy : inAnyonClass x g && inAnyonClass y g
    · rw [if_pos hxy, foldl_add_d8List]
    · rw [if_neg hxy, Finset.sum_eq_zero fun h _ => ?_, add_zero]
      cases hx : inAnyonClass x g <;> cases hy : inAnyonClass y g
      · rw [anyonCharZ_eq_zero_of_not_class x g h hx, ZGauss.conj_zero, ZGauss.zero_mul]
      · rw [anyonCharZ_eq_zero_of_not_class x g h hx, ZGauss.conj_zero, ZGauss.zero_mul]
      · rw [anyonCharZ_eq_zero_of_not_class y g h hy, ZGauss.mul_zero]
      · simp [hx, hy] at hxy
  unfold orthoSumZ; simp_rw [hstep]; rw [foldl_add_d8List, zero_add]

/-- The 22 class-pair characters form an orthonormal basis on commuting pairs in `D₈ × D₈`. -/
theorem anyonChar_orthonormal (x y : D8Anyon) :
    (1 / 8 : ℂ) * ∑ g : D8, ∑ h : D8, star (anyonChar x g h) * anyonChar y g h =
      if x = y then 1 else 0 := by
  have hz : orthoSumZ x y = if x = y then ZGauss.ofInt 8 else 0 := by cases x <;> (revert y; decide)
  have hsum : (∑ g : D8, ∑ h : D8, star (anyonChar x g h) * anyonChar y g h) = (orthoSumZ x y).eval := by
    rw [orthoSumZ_eq_sum]; simp only [anyonChar, ZGauss.eval_sum, ZGauss.eval_mul, ZGauss.eval_conj]
  rw [hsum, hz]; split_ifs
  · rw [ZGauss.eval_ofInt]; norm_num
  · rw [ZGauss.eval_zero]; ring

/-! ### 3. Modular `S`-Matrix, `T`-Matrix, Quantum Dimensions, and `SL(2, ℤ)` Relations -/

/-- Modular `S`-matrix of `𝒟(D₈)` defined directly by the Dijkgraaf–Pasquier–Roche
commuting-pair group sum over `D₈ × D₈`. -/
noncomputable def sMatrix : Matrix D8Anyon D8Anyon ℂ :=
  Matrix.of fun x y => (1 / 8 : ℂ) * ∑ g : D8, ∑ h : D8,
    if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0

private def sMatrixSumZ (x y : D8Anyon) : ZGauss :=
  d8List.foldl (fun acc g => if inAnyonClass x g then
    d8List.foldl (fun acc' h => if inAnyonClass y h && decide (g * h = h * g) then
      acc' + (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else acc') acc else acc) 0

private lemma sMatrixSumZ_eq_sum (x y : D8Anyon) :
    sMatrixSumZ x y = ∑ g : D8, ∑ h : D8,
      if g * h = h * g then (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else 0 := by
  have hinner : ∀ g, (fun acc' h => if inAnyonClass y h && decide (g * h = h * g) then
        acc' + (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else acc') =
      (fun acc' h => acc' + if g * h = h * g then (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else 0) :=
    fun g => funext fun acc' => funext fun h => by
      by_cases hy : inAnyonClass y h
      · by_cases hc : g * h = h * g <;> simp [hy, hc]
      · simp only [hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split_ifs
        · rw [anyonCharZ_eq_zero_of_not_class y h g (Bool.eq_false_iff.mpr hy), ZGauss.conj_zero, ZGauss.mul_zero, add_zero]
        · rw [add_zero]
  have houter : ∀ acc g, (if inAnyonClass x g then d8List.foldl (fun acc' h =>
        if inAnyonClass y h && decide (g * h = h * g) then
          acc' + (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else acc') acc else acc) =
      acc + ∑ h : D8, if g * h = h * g then (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else 0 := fun acc g => by
    by_cases hx : inAnyonClass x g
    · rw [if_pos hx, hinner g, foldl_add_d8List]
    · rw [if_neg hx, Finset.sum_eq_zero fun h _ => ?_, add_zero]
      split_ifs
      · rw [anyonCharZ_eq_zero_of_not_class x g h (Bool.eq_false_iff.mpr hx), ZGauss.conj_zero, ZGauss.zero_mul]
      · rfl
  unfold sMatrixSumZ; simp_rw [houter]; rw [foldl_add_d8List, zero_add]

/-- Exact integer entry `8 · S_{x,y}` extracted from the `D₈ × D₈` DPR group sum. -/
def sMatrixInt (x y : D8Anyon) : ℤ := (sMatrixSumZ x y).re

/-- Closed-form integer table of `8 · S` for fast algebraic reduction. -/
def sMatrixTable : D8Anyon → D8Anyon → ℤ
  | .c1_00, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 2
  | .c1_01, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .cr_0 | .cr_1 | .cr_2 | .cr_3 => 2 | _ => -2
  | .c1_10, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .cs_00 | .cs_01 | .cs_10 | .cs_11 => 2 | _ => -2
  | .c1_11, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .crs_00 | .crs_01 | .crs_10 | .crs_11 => 2 | _ => -2
  | .c1_rho, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 2 | .c1_rho => 4 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => -2 | .cz_rho => -4 | _ => 0
  | .cz_00, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .cr_0 | .cr_2 | .cs_00 | .cs_01 | .crs_00 | .crs_01 => 2 | _ => -2
  | .cz_01, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .cr_0 | .cr_2 | .cs_10 | .cs_11 | .crs_10 | .crs_11 => 2 | _ => -2
  | .cz_10, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .cr_1 | .cr_3 | .cs_00 | .cs_01 | .crs_10 | .crs_11 => 2 | _ => -2
  | .cz_11, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .cr_1 | .cr_3 | .cs_10 | .cs_11 | .crs_00 | .crs_01 => 2 | _ => -2
  | .cz_rho, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 2 | .c1_rho => -4 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => -2 | .cz_rho => 4 | _ => 0
  | .cr_0, y => match y with | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 2 | .c1_10 | .c1_11 | .cz_10 | .cz_11 => -2 | .cr_0 => 4 | .cr_2 => -4 | _ => 0
  | .cr_1, y => match y with | .c1_00 | .c1_01 | .cz_10 | .cz_11 => 2 | .c1_10 | .c1_11 | .cz_00 | .cz_01 => -2 | .cr_3 => 4 | .cr_1 => -4 | _ => 0
  | .cr_2, y => match y with | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 2 | .c1_10 | .c1_11 | .cz_10 | .cz_11 => -2 | .cr_2 => 4 | .cr_0 => -4 | _ => 0
  | .cr_3, y => match y with | .c1_00 | .c1_01 | .cz_10 | .cz_11 => 2 | .c1_10 | .c1_11 | .cz_00 | .cz_01 => -2 | .cr_1 => 4 | .cr_3 => -4 | _ => 0
  | .cs_00, y => match y with | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 2 | .c1_01 | .c1_11 | .cz_01 | .cz_11 => -2 | .cs_00 => 4 | .cs_01 => -4 | _ => 0
  | .cs_01, y => match y with | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 2 | .c1_01 | .c1_11 | .cz_01 | .cz_11 => -2 | .cs_01 => 4 | .cs_00 => -4 | _ => 0
  | .cs_10, y => match y with | .c1_00 | .c1_10 | .cz_01 | .cz_11 => 2 | .c1_01 | .c1_11 | .cz_00 | .cz_10 => -2 | .cs_10 => 4 | .cs_11 => -4 | _ => 0
  | .cs_11, y => match y with | .c1_00 | .c1_10 | .cz_01 | .cz_11 => 2 | .c1_01 | .c1_11 | .cz_00 | .cz_10 => -2 | .cs_11 => 4 | .cs_10 => -4 | _ => 0
  | .crs_00, y => match y with | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 2 | .c1_01 | .c1_10 | .cz_01 | .cz_10 => -2 | .crs_00 => 4 | .crs_01 => -4 | _ => 0
  | .crs_01, y => match y with | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 2 | .c1_01 | .c1_10 | .cz_01 | .cz_10 => -2 | .crs_01 => 4 | .crs_00 => -4 | _ => 0
  | .crs_10, y => match y with | .c1_00 | .c1_11 | .cz_01 | .cz_10 => 2 | .c1_01 | .c1_10 | .cz_00 | .cz_11 => -2 | .crs_10 => 4 | .crs_11 => -4 | _ => 0
  | .crs_11, y => match y with | .c1_00 | .c1_11 | .cz_01 | .cz_10 => 2 | .c1_01 | .c1_10 | .cz_00 | .cz_11 => -2 | .crs_11 => 4 | .crs_10 => -4 | _ => 0

private theorem sMatrixSumZ_values (x y : D8Anyon) : sMatrixSumZ x y = ZGauss.ofInt (sMatrixTable x y) := by
  cases x <;> (revert y; decide)

/-- Evaluated integer entries of `8 · S`, proved directly from the `D₈ × D₈` DPR group sum. -/
theorem sMatrixInt_values (x y : D8Anyon) : sMatrixInt x y = sMatrixTable x y := by
  unfold sMatrixInt; rw [sMatrixSumZ_values]; rfl

theorem sMatrix_eq_int_div_eight (x y : D8Anyon) : sMatrix x y = (sMatrixInt x y : ℂ) / 8 := by
  have hsum : (∑ g : D8, ∑ h : D8, if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0) =
      (sMatrixSumZ x y).eval := by
    rw [sMatrixSumZ_eq_sum]; simp only [ZGauss.eval_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · simp only [anyonChar, ZGauss.eval_mul, ZGauss.eval_conj]
    · simp [ZGauss.eval_zero]
  change (1 / 8 : ℂ) * _ = _; rw [hsum, sMatrixSumZ_values, ZGauss.eval_ofInt, sMatrixInt_values]; ring

/-- Topological spin (modular `T`-twist) `θ_x = χ_x(g, g) / χ_x(g, 1)` for `g ∈ class(x)`. -/
noncomputable def tTwist (x : D8Anyon) : ℂ := anyonChar x (classRep x) (classRep x) / anyonChar x (classRep x) 1

def tTwistZ : D8Anyon → ZGauss
  | .cz_rho | .cr_2 | .cs_01 | .cs_11 | .crs_01 | .crs_11 => ZGauss.negOne
  | .cr_1 => ZGauss.imUnit | .cr_3 => ZGauss.negImUnit | _ => 1

private def tTwistInvZ : D8Anyon → ZGauss
  | .cz_rho | .cr_2 | .cs_01 | .cs_11 | .crs_01 | .crs_11 => ZGauss.negOne
  | .cr_1 => ZGauss.negImUnit | .cr_3 => ZGauss.imUnit | _ => 1

theorem tTwist_eq_eval (x : D8Anyon) : tTwist x = (tTwistZ x).eval := by
  have hnum : anyonCharZ x (classRep x) (classRep x) = tTwistZ x * anyonCharZ x (classRep x) 1 := by revert x; decide
  have hden : anyonChar x (classRep x) 1 ≠ 0 := by
    rw [anyonChar, (by revert x; decide : anyonCharZ x (classRep x) 1 =
      ZGauss.ofInt (if x = .c1_rho ∨ x = .cz_rho then 2 else 1)), ZGauss.eval_ofInt]
    split_ifs <;> norm_num
  unfold tTwist; rw [anyonChar, hnum, ZGauss.eval_mul]; exact mul_div_cancel_right₀ (tTwistZ x).eval hden

/-- The topological twist is independent of the choice of representative `g ∈ class(x)`. -/
theorem tTwist_indep_of_rep (x : D8Anyon) (g : D8) (hg : inAnyonClass x g = true) :
    anyonChar x g g / anyonChar x g 1 = tTwist x := by
  rcases (by revert x g hg; decide : ∃ k : D8, k * classRep x * k⁻¹ = g) with ⟨k, hk⟩
  rw [← hk, anyonChar_conj x (classRep x) (classRep x) k, ← show k * (1 : D8) * k⁻¹ = 1 by simp,
    anyonChar_conj x (classRep x) 1 k, tTwist]

/-- Predicate picking out the 14 bosonic simple anyons (`θ_x = 1`). -/
def isBoson (x : D8Anyon) : Bool := decide (tTwistZ x = 1)
theorem tTwist_eq_one_iff (x : D8Anyon) : tTwist x = 1 ↔ isBoson x = true := by
  rw [tTwist_eq_eval, ZGauss.eval_eq_one_iff, isBoson, decide_eq_true_eq]

/-- Exact topological spin spectrum of `𝒟(D₈)`: `14` bosons, `6` fermions, `1` semion, `1` antisemion. -/
theorem tTwist_spectrum :
    (Finset.univ.filter (fun x : D8Anyon => tTwistZ x = 1)).card = 14 ∧
    (Finset.univ.filter (fun x : D8Anyon => tTwistZ x = ZGauss.negOne)).card = 6 ∧
    (Finset.univ.filter (fun x : D8Anyon => tTwistZ x = ZGauss.imUnit)).card = 1 ∧
    (Finset.univ.filter (fun x : D8Anyon => tTwistZ x = ZGauss.negImUnit)).card = 1 ∧
    (∀ x : D8Anyon, tTwist x = 1 ∨ tTwist x = -1 ∨ tTwist x = Complex.I ∨ tTwist x = -Complex.I) := by
  refine ⟨by decide, by decide, by decide, by decide, fun x => ?_⟩
  rw [tTwist_eq_eval]; cases x <;> simp [tTwistZ, ZGauss.eval_one, ZGauss.eval_negOne, ZGauss.eval_imUnit, ZGauss.eval_negImUnit]

/-- Quantum dimension `d_x` derived from the vacuum row of `sMatrix`. -/
def qDim (x : D8Anyon) : ℕ := (sMatrixInt .c1_00 x).toNat
theorem qDim_eval (x : D8Anyon) :
    qDim x = match x with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 2 := by
  unfold qDim; rw [sMatrixInt_values]; cases x <;> rfl
theorem sMatrix_vac_eq_qDim (x : D8Anyon) : sMatrix .c1_00 x = (qDim x : ℂ) / 8 := by
  rw [sMatrix_eq_int_div_eight, sMatrixInt_values, qDim_eval]; cases x <;> norm_num [sMatrixTable]

/-- `𝒟(D₈)` has `8` Abelian (`d = 1`) and `14` non-Abelian (`d = 2`) anyons, with `∑ d_x² = 64 = |D₈|²`. -/
theorem qDim_spectrum_and_total :
    (Finset.univ.filter (fun x : D8Anyon => qDim x = 1)).card = 8 ∧
    (Finset.univ.filter (fun x : D8Anyon => qDim x = 2)).card = 14 ∧
    ∑ x : D8Anyon, qDim x ^ 2 = (Fintype.card D8) ^ 2 := by
  refine ⟨by simp only [qDim_eval]; decide, by simp only [qDim_eval]; decide, ?_⟩
  rw [(by simp only [qDim_eval]; decide : ∑ x : D8Anyon, qDim x ^ 2 = 64), d8_card]; norm_num

theorem sMatrix_symm (x y : D8Anyon) : sMatrix x y = sMatrix y x := by
  rw [sMatrix_eq_int_div_eight, sMatrix_eq_int_div_eight, sMatrixInt_values, sMatrixInt_values]
  congr 1; exact_mod_cast (by revert x y; decide : sMatrixTable x y = sMatrixTable y x)
theorem sMatrix_real (x y : D8Anyon) : star (sMatrix x y) = sMatrix x y := by rw [sMatrix_eq_int_div_eight]; simp
theorem sMatrix_sq : sMatrix * sMatrix = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hint : ∑ z : D8Anyon, sMatrixInt x z * sMatrixInt z y = if x = y then 64 else 0 := by
    simp only [sMatrixInt_values]; revert x y; decide
  have hsum : ∑ z : D8Anyon, sMatrix x z * sMatrix z y = ((∑ z : D8Anyon, sMatrixInt x z * sMatrixInt z y : ℤ) : ℂ) / 64 := by
    simp only [sMatrix_eq_int_div_eight, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hsum, hint]; split_ifs <;> norm_num
theorem sMatrix_unitary : sMatrixᴴ * sMatrix = 1 := by
  have hH : sMatrixᴴ = sMatrix := by ext x y; rw [Matrix.conjTranspose_apply, sMatrix_real, sMatrix_symm]
  rw [hH, sMatrix_sq]

theorem modular_ST_cube : (sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix := by
  let T : Matrix D8Anyon D8Anyon ℂ := Matrix.diagonal tTwist
  let Tinv : Matrix D8Anyon D8Anyon ℂ := Matrix.diagonal (fun x => (tTwistInvZ x).eval)
  have hTinvT : Tinv * T = 1 := by
    ext x y; simp only [T, Tinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      tTwist_eq_eval, ← ZGauss.eval_mul]
    have hmul : tTwistInvZ x * tTwistZ x = 1 := by revert x; decide
    split_ifs <;> simp [hmul, ZGauss.eval_one]
  have hSTS : sMatrix * T * sMatrix = Tinv * sMatrix * Tinv := by
    ext x y
    have hz : (∑ z : D8Anyon, ZGauss.ofInt (sMatrixInt x z) * tTwistZ z * ZGauss.ofInt (sMatrixInt z y)) =
        tTwistInvZ x * ZGauss.ofInt (8 * sMatrixInt x y) * tTwistInvZ y := by
      simp only [sMatrixInt_values]; revert x y; decide
    have hlhs : (sMatrix * T * sMatrix) x y =
        (∑ z : D8Anyon, ZGauss.ofInt (sMatrixInt x z) * tTwistZ z * ZGauss.ofInt (sMatrixInt z y)).eval / 64 := by
      rw [Matrix.mul_apply]; simp only [T, Matrix.mul_diagonal, sMatrix_eq_int_div_eight, tTwist_eq_eval,
        ZGauss.eval_sum, ZGauss.eval_mul, ZGauss.eval_ofInt, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hrhs : (Tinv * sMatrix * Tinv) x y = (tTwistInvZ x * ZGauss.ofInt (8 * sMatrixInt x y) * tTwistInvZ y).eval / 64 := by
      simp only [Tinv, Matrix.mul_diagonal, Matrix.diagonal_mul, sMatrix_eq_int_div_eight,
        ZGauss.eval_mul, ZGauss.eval_ofInt, Int.cast_mul, Int.cast_ofNat]; ring
    rw [hlhs, hrhs, hz]
  change (sMatrix * T) ^ 3 = sMatrix * sMatrix
  calc (sMatrix * T) ^ 3 = (sMatrix * T * sMatrix) * (T * sMatrix * T) := by simp only [pow_three, Matrix.mul_assoc]
    _ = Tinv * sMatrix * (Tinv * T) * sMatrix * T := by rw [hSTS]; simp only [Matrix.mul_assoc]
    _ = Tinv * (sMatrix * sMatrix) * T := by rw [hTinvT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = sMatrix * sMatrix := by rw [sMatrix_sq, Matrix.mul_one, hTinvT]

/-! ### 4. Verlinde Fusion Integrality and Embedded Subcategories -/

/-- Exact integer numerator `512 · N_{a,b}^c` and fusion coefficients `N_{a,b}^c : ℕ` of `𝒟(D₈)`. -/
def verlindeNum (a b c : D8Anyon) : ℤ :=
  ∑ x : D8Anyon, sMatrixInt a x * sMatrixInt b x * sMatrixInt c x * (8 / (qDim x : ℤ))
def verlindeCoeff (a b c : D8Anyon) : ℕ := (verlindeNum a b c / 512).toNat
def verlindeNumFast (a b c : D8Anyon) : ℤ :=
  ∑ x : D8Anyon, let sa := sMatrixTable a x
    if sa = 0 then 0 else sa * sMatrixTable b x * sMatrixTable c x *
      (match x with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 8 | _ => 4)

private lemma verlindeNum_eq_fast (a b c : D8Anyon) : verlindeNum a b c = verlindeNumFast a b c := by
  unfold verlindeNum verlindeNumFast; refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only; rw [sMatrixInt_values, sMatrixInt_values, sMatrixInt_values, qDim_eval]
  split_ifs with h
  · simp [h]
  · cases x <;> rfl
private lemma verlindeNumFast_comm12 (a b c : D8Anyon) : verlindeNumFast a b c = verlindeNumFast b a c := by
  rw [← verlindeNum_eq_fast, ← verlindeNum_eq_fast]; exact Finset.sum_congr rfl fun x _ => by ring
private lemma verlindeNumFast_comm23 (a b c : D8Anyon) : verlindeNumFast a b c = verlindeNumFast a c b := by
  rw [← verlindeNum_eq_fast, ← verlindeNum_eq_fast]; exact Finset.sum_congr rfl fun x _ => by ring
private theorem verlindeNumFast_sorted (a b c : D8Anyon)
    (hab : anyonIdx a ≤ anyonIdx b) (hbc : anyonIdx b ≤ anyonIdx c) :
    0 ≤ verlindeNumFast a b c ∧ verlindeNumFast a b c % 512 = 0 := by revert a b c hab hbc; decide
private theorem verlindeNum_divisible (a b c : D8Anyon) :
    0 ≤ verlindeNum a b c ∧ verlindeNum a b c % 512 = 0 := by
  rw [verlindeNum_eq_fast]
  have step : ∀ x y z : D8Anyon, anyonIdx x ≤ anyonIdx y → 0 ≤ verlindeNumFast x y z ∧ verlindeNumFast x y z % 512 = 0 := by
    intro x y z hxy; by_cases hyz : anyonIdx y ≤ anyonIdx z
    · exact verlindeNumFast_sorted x y z hxy hyz
    · rw [verlindeNumFast_comm23]; by_cases hxz : anyonIdx x ≤ anyonIdx z
      · exact verlindeNumFast_sorted x z y hxz (le_of_not_ge hyz)
      · rw [verlindeNumFast_comm12]; exact verlindeNumFast_sorted z x y (le_of_not_ge hxz) hxy
  by_cases hab : anyonIdx a ≤ anyonIdx b
  · exact step a b c hab
  · rw [verlindeNumFast_comm12]; exact step b a c (le_of_not_ge hab)

/-- Verlinde fusion integrality: every Verlinde sum of `𝒟(D₈)` equals `verlindeCoeff a b c`. -/
theorem verlinde_nonneg_int (a b c : D8Anyon) :
    ∑ x : D8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x = (verlindeCoeff a b c : ℂ) := by
  have hterm : ∀ x : D8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x =
      ((sMatrixInt a x * sMatrixInt b x * sMatrixInt c x * (8 / (qDim x : ℤ)) : ℤ) : ℂ) / 512 := fun x => by
    rw [sMatrix_real, sMatrix_eq_int_div_eight a x, sMatrix_eq_int_div_eight b x,
      sMatrix_eq_int_div_eight c x, sMatrix_vac_eq_qDim x]
    have hqC : (qDim x : ℂ) * ((8 / (qDim x : ℤ) : ℤ) : ℂ) = 8 := by
      exact_mod_cast (by simp only [qDim_eval]; cases x <;> decide : (qDim x : ℤ) * (8 / (qDim x : ℤ)) = 8)
    have hqne : (qDim x : ℂ) ≠ 0 := by exact_mod_cast (by simp only [qDim_eval]; cases x <;> decide : 0 < qDim x).ne'
    field_simp [hqne]; push_cast
    linear_combination -64 * (sMatrixInt a x : ℂ) * (sMatrixInt b x : ℂ) * (sMatrixInt c x : ℂ) * hqC
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum]
  change ((verlindeNum a b c : ℤ) : ℂ) / 512 = (verlindeCoeff a b c : ℂ)
  rcases verlindeNum_divisible a b c with ⟨hnonneg, hmod⟩
  have hdivC : (verlindeCoeff a b c : ℂ) * 512 = (verlindeNum a b c : ℂ) := by
    exact_mod_cast (show ((verlindeCoeff a b c : ℕ) : ℤ) * 512 = verlindeNum a b c by
      unfold verlindeCoeff; rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by norm_num))]; omega)
  rw [← hdivC]; ring

/-- Helper rewriting `verlindeCoeff` via `verlindeNumFast` for fast `decide` proofs. -/
theorem verlindeCoeff_eq_fast (a b c : D8Anyon) : verlindeCoeff a b c = (verlindeNumFast a b c / 512).toNat := by
  unfold verlindeCoeff; rw [verlindeNum_eq_fast]

/-- The electric sector `{c1_00, c1_01, c1_10, c1_11, c1_rho}` closes under Verlinde fusion
and reproduces the exact `Rep(D₈) = TY(ℤ₂ × ℤ₂)` fusion ring. -/
theorem verlindeCoeff_RepD8 :
    (∀ u v w : TYObj (ZMod 2 × ZMod 2),
      verlindeCoeff (electricOfTY u) (electricOfTY v) (electricOfTY w) = tyFusionCoeff u v w) ∧
    (∀ a b : D8Anyon, a ∈ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset D8Anyon) →
      b ∈ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset D8Anyon) →
      ∀ c : D8Anyon, c ∉ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset D8Anyon) →
      verlindeCoeff a b c = 0) := by
  simp only [verlindeCoeff_eq_fast]
  refine ⟨fun u v w => ?_, by decide⟩
  rcases tyObj_z2x2_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases tyObj_z2x2_cases v with rfl | rfl | rfl | rfl | rfl <;>
    rcases tyObj_z2x2_cases w with rfl | rfl | rfl | rfl | rfl <;> (simp [tyFusionCoeff, electricOfTY]; try decide)

/-- The 8 Abelian anyons (`d = 1`) are all mutually transparent bosons (`S_{a,b} = 1/8`, `θ = 1`)
forming a closed `ℤ₂³` symmetric fusion subcategory. -/
theorem abelian_bosons_transparent_subcategory :
    let abel : Finset D8Anyon := {.c1_00, .c1_01, .c1_10, .c1_11, .cz_00, .cz_01, .cz_10, .cz_11}
    (∀ a ∈ abel, qDim a = 1 ∧ tTwist a = 1) ∧ (∀ a ∈ abel, ∀ b ∈ abel, sMatrix a b = 1 / 8) ∧
    (∀ a ∈ abel, ∀ b ∈ abel, ∀ c : D8Anyon, c ∉ abel → verlindeCoeff a b c = 0) ∧
    (∀ a ∈ abel, verlindeCoeff a a .c1_00 = 1) := by
  dsimp only
  refine ⟨fun a ha => ⟨by rw [qDim_eval]; revert a ha; decide, by rw [tTwist_eq_one_iff]; revert a ha; decide⟩,
    fun a ha b hb => ?_, by simp only [verlindeCoeff_eq_fast]; decide, by simp only [verlindeCoeff_eq_fast]; decide⟩
  rw [sMatrix_eq_int_div_eight, sMatrixInt_values, (by revert a ha b hb; decide : sMatrixTable a b = 1)]; norm_num

end EverythingIsALie.GeneralizedSymmetries.SymTFTD8
