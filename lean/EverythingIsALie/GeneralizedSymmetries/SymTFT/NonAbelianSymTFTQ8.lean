/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepQ8TamYamBridge
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8

/-!
# The Non-Abelian SymTFT `Z(Vec_{Q₈}) = 𝒟(Q₈)`

Constructs the 22-anyon Drinfeld center `Z(Vec_{Q₈}) = 𝒟(Q₈)` directly from the quaternion
group `Q₈`:
1. **Conjugacy Classes, Centralizers, & 22 Anyons:** The five conjugacy classes
   `{1}, {-1}, {±i}, {±j}, {±k}` with centralizers `Q₈, Q₈, ℤ₄, ℤ₄, ℤ₄` yield 22 simple
   anyons `Q8Anyon` and conjugation-invariant orthonormal class-pair characters `anyonChar`
   matching `RepQ8.q8Char` on the electric sector `C₁`.
2. **Modular `S`, `T`, Spin Census, & `SL(2, ℤ)` Relations:** Derives `S` and `T` directly
   from the Lusztig / Coste–Gannon–Ruelle commuting-pair formula on `Q₈`, proving
   `∑ d_a² = 64`, spin census `(12, 4, 3, 3)` (bosons, fermions, semions, antisemions),
   `S = Sᵀ`, `Sᴴ S = 1`, `S² = 1`, and `(S T)³ = S²`.
3. **Verlinde Fusion Integrality & `Rep(Q₈)` Closure:** Proves Verlinde integrality across
   all `22³ = 10,648` fusion triples (`verlinde_integrality`) and exact `Rep(Q₈) = TY(ℤ₂ × ℤ₂)`
   closure on the electric sector (`verlindeCoeff_RepQ8`).

Complete classification of all 6 bosonic Lagrangian boundary vectors, Davydov `(H, 1)`
characterization, bulk separation from `𝒟(D₈)`, and master theorem live in
`NonAbelianSymTFTQ8Lagrangian.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepQ8

open scoped Matrix
open EverythingIsALie.Gauge EverythingIsALie.GeneralizedSymmetries.RepD8
open EverythingIsALie.GeneralizedSymmetries.SymTFTD8 (ZGauss)

/-! ### 1. Conjugacy Classes, Centralizers, and All 22 Anyons of `𝒟(Q₈)` -/

/-- Explicit eight-element list of `Q₈` for fast finite sums. -/
def q8List : List Q8 := [.one, .negOne, .i, .negI, .j, .negJ, .k, .negK]

/-- Canonical conjugacy-class representatives and class predicates of `Q₈`. -/
def rep1 : Q8 := .one
def repZ : Q8 := .negOne
def repI : Q8 := .i
def repJ : Q8 := .j
def repK : Q8 := .k
def isClass1 (g : Q8) : Bool := decide (g = .one)
def isClassZ (g : Q8) : Bool := decide (g = .negOne)
def isClassI (g : Q8) : Bool := decide (g = .i ∨ g = .negI)
def isClassJ (g : Q8) : Bool := decide (g = .j ∨ g = .negJ)
def isClassK (g : Q8) : Bool := decide (g = .k ∨ g = .negK)

private lemma class_iff_isConj (P : Q8 → Bool) (rep g : Q8)
    (h1 : P g = true → ∃ q : Q8, q * rep * q⁻¹ = g) (h2 : ∀ q : Q8, P (q * rep * q⁻¹) = true) :
    P g = true ↔ IsConj rep g := by
  refine ⟨fun hg => ?_, fun ⟨u, hu⟩ => ?_⟩
  · rcases h1 hg with ⟨q, hq⟩
    exact ⟨Units.mkOfMulEqOne q q⁻¹ (mul_inv_cancel q), by change q * rep = g * q; rw [← hq, inv_mul_cancel_right]⟩
  · have heq : (u : Q8) * rep * (u : Q8)⁻¹ = g := by
      have h : (u : Q8) * rep = g * (u : Q8) := hu; rw [h, mul_inv_cancel_right]
    rw [← heq]; exact h2 (u : Q8)

theorem isClass1_iff_isConj (g : Q8) : isClass1 g = true ↔ IsConj rep1 g := class_iff_isConj isClass1 rep1 g (by revert g; decide) (by decide)
theorem isClassZ_iff_isConj (g : Q8) : isClassZ g = true ↔ IsConj repZ g := class_iff_isConj isClassZ repZ g (by revert g; decide) (by decide)
theorem isClassI_iff_isConj (g : Q8) : isClassI g = true ↔ IsConj repI g := class_iff_isConj isClassI repI g (by revert g; decide) (by decide)
theorem isClassJ_iff_isConj (g : Q8) : isClassJ g = true ↔ IsConj repJ g := class_iff_isConj isClassJ repJ g (by revert g; decide) (by decide)
theorem isClassK_iff_isConj (g : Q8) : isClassK g = true ↔ IsConj repK g := class_iff_isConj isClassK repK g (by revert g; decide) (by decide)

/-- The five conjugacy classes partition `Q₈` with sizes `1 + 1 + 2 + 2 + 2 = 8`. -/
theorem q8_class_partition :
    (Finset.univ.filter (fun g : Q8 => isClass1 g = true)).card = 1 ∧
    (Finset.univ.filter (fun g : Q8 => isClassZ g = true)).card = 1 ∧
    (Finset.univ.filter (fun g : Q8 => isClassI g = true)).card = 2 ∧
    (Finset.univ.filter (fun g : Q8 => isClassJ g = true)).card = 2 ∧
    (Finset.univ.filter (fun g : Q8 => isClassK g = true)).card = 2 ∧
    (∀ g : Q8, isClass1 g = true ∨ isClassZ g = true ∨ isClassI g = true ∨
      isClassJ g = true ∨ isClassK g = true) := by decide

theorem centralizer_classZ (h : Q8) : repZ * h = h * repZ := by revert h; decide
theorem centralizer_classI (g : Q8) (hg : isClassI g = true) (h : Q8) :
    g * h = h * g ↔ h = 1 ∨ h = g ∨ h = g * g ∨ h = g * g * g := by revert g hg h; decide
theorem centralizer_classJ (g : Q8) (hg : isClassJ g = true) (h : Q8) :
    g * h = h * g ↔ h = 1 ∨ h = g ∨ h = g * g ∨ h = g * g * g := by revert g hg h; decide
theorem centralizer_classK (g : Q8) (hg : isClassK g = true) (h : Q8) :
    g * h = h * g ↔ h = 1 ∨ h = g ∨ h = g * g ∨ h = g * g * g := by revert g hg h; decide

/-- The 22 simple anyons of `𝒟(Q₈)` indexed by conjugacy class and centralizer irrep. -/
inductive Q8Anyon where
  | c1_00 | c1_01 | c1_10 | c1_11 | c1_rho | cz_00 | cz_01 | cz_10 | cz_11 | cz_rho
  | ci_0 | ci_1 | ci_2 | ci_3 | cj_0 | cj_1 | cj_2 | cj_3 | ck_0 | ck_1 | ck_2 | ck_3
  deriving DecidableEq, Repr

instance : Fintype Q8Anyon where
  elems := {.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho, .cz_00, .cz_01, .cz_10, .cz_11, .cz_rho,
            .ci_0, .ci_1, .ci_2, .ci_3, .cj_0, .cj_1, .cj_2, .cj_3, .ck_0, .ck_1, .ck_2, .ck_3}
  complete := by intro x; cases x <;> decide

theorem card_q8Anyon : Fintype.card Q8Anyon = 22 := by decide

def anyonIdx : Q8Anyon → Fin 22
  | .c1_00 => 0  | .c1_01 => 1  | .c1_10 => 2  | .c1_11 => 3  | .c1_rho => 4
  | .cz_00 => 5  | .cz_01 => 6  | .cz_10 => 7  | .cz_11 => 8  | .cz_rho => 9
  | .ci_0  => 10 | .ci_1  => 11 | .ci_2  => 12 | .ci_3  => 13
  | .cj_0  => 14 | .cj_1  => 15 | .cj_2  => 16 | .cj_3  => 17
  | .ck_0  => 18 | .ck_1  => 19 | .ck_2  => 20 | .ck_3  => 21

lemma sum_q8Anyon {α : Type*} [AddCommMonoid α] (f : Q8Anyon → α) :
    ∑ x : Q8Anyon, f x =
      f .c1_00 + f .c1_01 + f .c1_10 + f .c1_11 + f .c1_rho + f .cz_00 + f .cz_01 + f .cz_10 +
      f .cz_11 + f .cz_rho + f .ci_0 + f .ci_1 + f .ci_2 + f .ci_3 + f .cj_0 + f .cj_1 +
      f .cj_2 + f .cj_3 + f .ck_0 + f .ck_1 + f .ck_2 + f .ck_3 := by
  change ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho, .cz_00, .cz_01, .cz_10, .cz_11, .cz_rho,
           .ci_0, .ci_1, .ci_2, .ci_3, .cj_0, .cj_1, .cj_2, .cj_3, .ck_0, .ck_1, .ck_2, .ck_3}
    : Finset Q8Anyon).sum f = _
  simp [Finset.sum_insert, add_assoc]

def inAnyonClass (x : Q8Anyon) (g : Q8) : Bool :=
  match x with
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .c1_rho => isClass1 g
  | .cz_00 | .cz_01 | .cz_10 | .cz_11 | .cz_rho => isClassZ g
  | .ci_0 | .ci_1 | .ci_2 | .ci_3 => isClassI g
  | .cj_0 | .cj_1 | .cj_2 | .cj_3 => isClassJ g
  | .ck_0 | .ck_1 | .ck_2 | .ck_3 => isClassK g

def classRep : Q8Anyon → Q8
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .c1_rho => rep1
  | .cz_00 | .cz_01 | .cz_10 | .cz_11 | .cz_rho => repZ
  | .ci_0 | .ci_1 | .ci_2 | .ci_3 => repI
  | .cj_0 | .cj_1 | .cj_2 | .cj_3 => repJ
  | .ck_0 | .ck_1 | .ck_2 | .ck_3 => repK

private def q8Char1DZ (a b : ZMod 2) (h : Q8) : ZGauss :=
  if a * (q8Ab h).1 + b * (q8Ab h).2 = 0 then 1 else ZGauss.negOne
private def q8CharRhoZ : Q8 → ZGauss
  | .one => ZGauss.ofInt 2 | .negOne => ZGauss.ofInt (-2) | _ => 0
private def z4CharZ (m : Fin 4) (g h : Q8) : ZGauss :=
  let p : Fin 4 := if h = 1 then 0 else if h = g then 1 else if h = g * g then 2 else 3
  match (m.val * p.val) % 4 with | 0 => 1 | 1 => ZGauss.imUnit | 2 => ZGauss.negOne | _ => ZGauss.negImUnit

/-- Exact `ℤ[i]`-valued class-pair centralizer character `χ_x(g, h)` of `x ∈ 𝒟(Q₈)`. -/
def anyonCharZ (x : Q8Anyon) (g h : Q8) : ZGauss :=
  if g * h = h * g then match x with
    | .c1_00 => if isClass1 g then q8Char1DZ 0 0 h else 0 | .c1_01 => if isClass1 g then q8Char1DZ 0 1 h else 0
    | .c1_10 => if isClass1 g then q8Char1DZ 1 0 h else 0 | .c1_11 => if isClass1 g then q8Char1DZ 1 1 h else 0
    | .c1_rho => if isClass1 g then q8CharRhoZ h else 0
    | .cz_00 => if isClassZ g then q8Char1DZ 0 0 h else 0 | .cz_01 => if isClassZ g then q8Char1DZ 0 1 h else 0
    | .cz_10 => if isClassZ g then q8Char1DZ 1 0 h else 0 | .cz_11 => if isClassZ g then q8Char1DZ 1 1 h else 0
    | .cz_rho => if isClassZ g then q8CharRhoZ h else 0
    | .ci_0 => if isClassI g then z4CharZ 0 g h else 0 | .ci_1 => if isClassI g then z4CharZ 1 g h else 0
    | .ci_2 => if isClassI g then z4CharZ 2 g h else 0 | .ci_3 => if isClassI g then z4CharZ 3 g h else 0
    | .cj_0 => if isClassJ g then z4CharZ 0 g h else 0 | .cj_1 => if isClassJ g then z4CharZ 1 g h else 0
    | .cj_2 => if isClassJ g then z4CharZ 2 g h else 0 | .cj_3 => if isClassJ g then z4CharZ 3 g h else 0
    | .ck_0 => if isClassK g then z4CharZ 0 g h else 0 | .ck_1 => if isClassK g then z4CharZ 1 g h else 0
    | .ck_2 => if isClassK g then z4CharZ 2 g h else 0 | .ck_3 => if isClassK g then z4CharZ 3 g h else 0
  else 0

/-- Complex class-pair centralizer character `χ_x(g, h)` of the simple anyon `x ∈ 𝒟(Q₈)`. -/
noncomputable def anyonChar (x : Q8Anyon) (g h : Q8) : ℂ := (anyonCharZ x g h).eval

/-- Embedding of `Rep(Q₈) = TY(ℤ₂ × ℤ₂)` simple objects into the electric sector `C₁`. -/
def electricOfTY : TYObj (ZMod 2 × ZMod 2) → Q8Anyon
  | some (0, 0) => .c1_00 | some (0, 1) => .c1_01
  | some (1, 0) => .c1_10 | some (1, 1) => .c1_11 | none => .c1_rho

private lemma tyObj_z2x2_cases (u : TYObj (ZMod 2 × ZMod 2)) :
    u = none ∨ u = some (0, 0) ∨ u = some (0, 1) ∨ u = some (1, 0) ∨ u = some (1, 1) := by
  rcases u with _ | ⟨a, b⟩
  · exact Or.inl rfl
  · rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

/-- The electric class-pair characters at `g = 1` coincide with `RepQ8.q8Char`. -/
theorem anyonChar_electric_eq_q8Char (u : TYObj (ZMod 2 × ZMod 2)) (h : Q8) :
    anyonChar (electricOfTY u) 1 h = q8Char u h := by
  have hc1 : isClass1 (1 : Q8) = true := by decide
  rcases tyObj_z2x2_cases u with rfl | rfl | rfl | rfl | rfl
  · cases h <;> simp [electricOfTY, anyonChar, anyonCharZ, q8CharRhoZ, hc1, q8Char_none,
      ZGauss.eval_ofInt, ZGauss.eval_zero]
  all_goals
    cases h <;> simp [electricOfTY, anyonChar, anyonCharZ, q8Char1DZ, hc1, q8Char_some,
      q8Char1DHom, q8Ab, zmod2Sign_zero, zmod2Sign_one, ZGauss.eval_one, ZGauss.eval_negOne,
      show (1 : ZMod 2) + 1 = 0 by decide]

private lemma isClass1_conj (g q : Q8) : isClass1 (q * g * q⁻¹) = isClass1 g := by revert g q; decide
private lemma isClassZ_conj (g q : Q8) : isClassZ (q * g * q⁻¹) = isClassZ g := by revert g q; decide
private lemma isClassI_conj (g q : Q8) : isClassI (q * g * q⁻¹) = isClassI g := by revert g q; decide
private lemma isClassJ_conj (g q : Q8) : isClassJ (q * g * q⁻¹) = isClassJ g := by revert g q; decide
private lemma isClassK_conj (g q : Q8) : isClassK (q * g * q⁻¹) = isClassK g := by revert g q; decide
private lemma q8Char1DZ_conj (a b : ZMod 2) (h q : Q8) : q8Char1DZ a b (q * h * q⁻¹) = q8Char1DZ a b h := by revert a b h q; decide
private lemma q8CharRhoZ_conj (h q : Q8) : q8CharRhoZ (q * h * q⁻¹) = q8CharRhoZ h := by revert h q; decide
private lemma z4CharZ_conj (m : Fin 4) (g h q : Q8) : z4CharZ m (q * g * q⁻¹) (q * h * q⁻¹) = z4CharZ m g h := by revert m g h q; decide

/-- Every class-pair character is invariant under simultaneous conjugation in `Q₈`. -/
theorem anyonChar_conj (x : Q8Anyon) (g h q : Q8) :
    anyonChar x (q * g * q⁻¹) (q * h * q⁻¹) = anyonChar x g h := by
  unfold anyonChar; congr 1
  have hcomm : (q * g * q⁻¹) * (q * h * q⁻¹) = (q * h * q⁻¹) * (q * g * q⁻¹) ↔ g * h = h * g := by
    refine ⟨fun hc => mul_left_cancel (mul_right_cancel (by simpa [mul_assoc] using hc :
        q * (g * h) * q⁻¹ = q * (h * g) * q⁻¹)), fun hc => ?_⟩
    calc (q * g * q⁻¹) * (q * h * q⁻¹) = q * (g * h) * q⁻¹ := by group
      _ = q * (h * g) * q⁻¹ := by rw [hc]
      _ = (q * h * q⁻¹) * (q * g * q⁻¹) := by group
  cases x <;> simp only [anyonCharZ, hcomm, isClass1_conj, isClassZ_conj, isClassI_conj,
    isClassJ_conj, isClassK_conj, q8Char1DZ_conj, q8CharRhoZ_conj, z4CharZ_conj]

private lemma anyonCharZ_eq_zero_of_not_class (x : Q8Anyon) (g h : Q8) (hg : inAnyonClass x g = false) :
    anyonCharZ x g h = 0 := by cases x <;> simp only [inAnyonClass] at hg <;> simp [anyonCharZ, hg]
private lemma foldl_add_q8List (f : Q8 → ZGauss) (init : ZGauss) :
    q8List.foldl (fun acc g => acc + f g) init = init + ∑ g : Q8, f g := by rw [sum_q8]; simp [q8List, add_assoc]

private def orthoSumZ (x y : Q8Anyon) : ZGauss :=
  q8List.foldl (fun acc g => if inAnyonClass x g && inAnyonClass y g then
    q8List.foldl (fun acc' h => acc' + (anyonCharZ x g h).conj * anyonCharZ y g h) acc else acc) 0

private lemma orthoSumZ_eq_sum (x y : Q8Anyon) :
    orthoSumZ x y = ∑ g : Q8, ∑ h : Q8, (anyonCharZ x g h).conj * anyonCharZ y g h := by
  have hstep : ∀ acc g, (if inAnyonClass x g && inAnyonClass y g then
      q8List.foldl (fun acc' h => acc' + (anyonCharZ x g h).conj * anyonCharZ y g h) acc else acc) =
      acc + ∑ h : Q8, (anyonCharZ x g h).conj * anyonCharZ y g h := fun acc g => by
    by_cases hxy : inAnyonClass x g && inAnyonClass y g
    · rw [if_pos hxy, foldl_add_q8List]
    · rw [if_neg hxy, Finset.sum_eq_zero fun h _ => ?_, add_zero]
      cases hx : inAnyonClass x g <;> cases hy : inAnyonClass y g
      · rw [anyonCharZ_eq_zero_of_not_class x g h hx, ZGauss.conj_zero, ZGauss.zero_mul]
      · rw [anyonCharZ_eq_zero_of_not_class x g h hx, ZGauss.conj_zero, ZGauss.zero_mul]
      · rw [anyonCharZ_eq_zero_of_not_class y g h hy, ZGauss.mul_zero]
      · simp [hx, hy] at hxy
  unfold orthoSumZ; simp_rw [hstep]; rw [foldl_add_q8List, zero_add]

/-- The 22 class-pair characters form an orthonormal basis on commuting pairs in `Q₈ × Q₈`. -/
theorem anyonChar_orthonormal (x y : Q8Anyon) :
    (1 / 8 : ℂ) * ∑ g : Q8, ∑ h : Q8, star (anyonChar x g h) * anyonChar y g h =
      if x = y then 1 else 0 := by
  have hz : orthoSumZ x y = if x = y then ZGauss.ofInt 8 else 0 := by cases x <;> (revert y; decide)
  have hsum : (∑ g : Q8, ∑ h : Q8, star (anyonChar x g h) * anyonChar y g h) = (orthoSumZ x y).eval := by
    rw [orthoSumZ_eq_sum]; simp only [anyonChar, ZGauss.eval_sum, ZGauss.eval_mul, ZGauss.eval_conj]
  rw [hsum, hz]; split_ifs
  · rw [ZGauss.eval_ofInt]; norm_num
  · rw [ZGauss.eval_zero]; ring

/-! ### 2. Modular `S`-Matrix, `T`-Matrix, Spin Census, and `SL(2, ℤ)` Relations -/

/-- Modular `S`-matrix of `𝒟(Q₈)` derived directly from the Lusztig / Coste–Gannon–Ruelle
commuting-pair formula on `Q₈ × Q₈`. -/
noncomputable def sMatrix : Matrix Q8Anyon Q8Anyon ℂ :=
  Matrix.of fun x y => (1 / 8 : ℂ) * ∑ g : Q8, ∑ h : Q8,
    if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0

private def sMatrixSumZ (x y : Q8Anyon) : ZGauss :=
  q8List.foldl (fun acc g => if inAnyonClass x g then
    q8List.foldl (fun acc' h => if inAnyonClass y h && decide (g * h = h * g) then
      acc' + (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else acc') acc else acc) 0

private lemma sMatrixSumZ_eq_sum (x y : Q8Anyon) :
    sMatrixSumZ x y = ∑ g : Q8, ∑ h : Q8,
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
  have houter : ∀ acc g, (if inAnyonClass x g then q8List.foldl (fun acc' h =>
        if inAnyonClass y h && decide (g * h = h * g) then
          acc' + (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else acc') acc else acc) =
      acc + ∑ h : Q8, if g * h = h * g then (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else 0 := fun acc g => by
    by_cases hx : inAnyonClass x g
    · rw [if_pos hx, hinner g, foldl_add_q8List]
    · rw [if_neg hx, Finset.sum_eq_zero fun h _ => ?_, add_zero]
      split_ifs
      · rw [anyonCharZ_eq_zero_of_not_class x g h (Bool.eq_false_iff.mpr hx), ZGauss.conj_zero, ZGauss.zero_mul]
      · rfl
  unfold sMatrixSumZ; simp_rw [houter]; rw [foldl_add_q8List, zero_add]

def sMatrixInt (x y : Q8Anyon) : ℤ := (sMatrixSumZ x y).re

/-- Closed-form integer table of `8 · S` for `𝒟(Q₈)`, proved equal to the `Q₈ × Q₈` sum. -/
def sMatrixTable : Q8Anyon → Q8Anyon → ℤ
  | .c1_00, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 2
  | .c1_01, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .ci_0 | .ci_1 | .ci_2 | .ci_3 => 2 | _ => -2
  | .c1_10, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .cj_0 | .cj_1 | .cj_2 | .cj_3 => 2 | _ => -2
  | .c1_11, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .c1_rho | .cz_rho | .ck_0 | .ck_1 | .ck_2 | .ck_3 => 2 | _ => -2
  | .c1_rho, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 2 | .c1_rho => 4 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => -2 | .cz_rho => -4 | _ => 0
  | .cz_00, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .ci_0 | .ci_2 | .cj_0 | .cj_2 | .ck_0 | .ck_2 => 2 | _ => -2
  | .cz_01, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .ci_0 | .ci_2 | .cj_1 | .cj_3 | .ck_1 | .ck_3 => 2 | _ => -2
  | .cz_10, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .ci_1 | .ci_3 | .cj_0 | .cj_2 | .ck_1 | .ck_3 => 2 | _ => -2
  | .cz_11, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | .ci_1 | .ci_3 | .cj_1 | .cj_3 | .ck_0 | .ck_2 => 2 | _ => -2
  | .cz_rho, y => match y with | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 2 | .c1_rho => -4 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => -2 | .cz_rho => 4 | _ => 0
  | .ci_0, y => match y with | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 2 | .c1_10 | .c1_11 | .cz_10 | .cz_11 => -2 | .ci_0 => 4 | .ci_2 => -4 | _ => 0
  | .ci_1, y => match y with | .c1_00 | .c1_01 | .cz_10 | .cz_11 => 2 | .c1_10 | .c1_11 | .cz_00 | .cz_01 => -2 | .ci_3 => 4 | .ci_1 => -4 | _ => 0
  | .ci_2, y => match y with | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 2 | .c1_10 | .c1_11 | .cz_10 | .cz_11 => -2 | .ci_2 => 4 | .ci_0 => -4 | _ => 0
  | .ci_3, y => match y with | .c1_00 | .c1_01 | .cz_10 | .cz_11 => 2 | .c1_10 | .c1_11 | .cz_00 | .cz_01 => -2 | .ci_1 => 4 | .ci_3 => -4 | _ => 0
  | .cj_0, y => match y with | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 2 | .c1_01 | .c1_11 | .cz_01 | .cz_11 => -2 | .cj_0 => 4 | .cj_2 => -4 | _ => 0
  | .cj_1, y => match y with | .c1_00 | .c1_10 | .cz_01 | .cz_11 => 2 | .c1_01 | .c1_11 | .cz_00 | .cz_10 => -2 | .cj_3 => 4 | .cj_1 => -4 | _ => 0
  | .cj_2, y => match y with | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 2 | .c1_01 | .c1_11 | .cz_01 | .cz_11 => -2 | .cj_2 => 4 | .cj_0 => -4 | _ => 0
  | .cj_3, y => match y with | .c1_00 | .c1_10 | .cz_01 | .cz_11 => 2 | .c1_01 | .c1_11 | .cz_00 | .cz_10 => -2 | .cj_1 => 4 | .cj_3 => -4 | _ => 0
  | .ck_0, y => match y with | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 2 | .c1_01 | .c1_10 | .cz_01 | .cz_10 => -2 | .ck_0 => 4 | .ck_2 => -4 | _ => 0
  | .ck_1, y => match y with | .c1_00 | .c1_11 | .cz_01 | .cz_10 => 2 | .c1_01 | .c1_10 | .cz_00 | .cz_11 => -2 | .ck_3 => 4 | .ck_1 => -4 | _ => 0
  | .ck_2, y => match y with | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 2 | .c1_01 | .c1_10 | .cz_01 | .cz_10 => -2 | .ck_2 => 4 | .ck_0 => -4 | _ => 0
  | .ck_3, y => match y with | .c1_00 | .c1_11 | .cz_01 | .cz_10 => 2 | .c1_01 | .c1_10 | .cz_00 | .cz_11 => -2 | .ck_1 => 4 | .ck_3 => -4 | _ => 0

private theorem sMatrixSumZ_values (x y : Q8Anyon) : sMatrixSumZ x y = ZGauss.ofInt (sMatrixTable x y) := by
  cases x <;> (revert y; decide)
theorem sMatrixInt_values (x y : Q8Anyon) : sMatrixInt x y = sMatrixTable x y := by
  unfold sMatrixInt; rw [sMatrixSumZ_values]; rfl
theorem sMatrix_eq_int_div_eight (x y : Q8Anyon) : sMatrix x y = (sMatrixInt x y : ℂ) / 8 := by
  have hsum : (∑ g : Q8, ∑ h : Q8, if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0) =
      (sMatrixSumZ x y).eval := by
    rw [sMatrixSumZ_eq_sum]; simp only [ZGauss.eval_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · simp only [anyonChar, ZGauss.eval_mul, ZGauss.eval_conj]
    · simp [ZGauss.eval_zero]
  change (1 / 8 : ℂ) * _ = _; rw [hsum, sMatrixSumZ_values, ZGauss.eval_ofInt, sMatrixInt_values]; ring

/-- Topological spin (modular `T`-twist) `θ_x = χ_x(g, g) / χ_x(g, 1)` for `g ∈ class(x)`. -/
noncomputable def tTwist (x : Q8Anyon) : ℂ := anyonChar x (classRep x) (classRep x) / anyonChar x (classRep x) 1
def tTwistZ : Q8Anyon → ZGauss
  | .cz_rho | .ci_2 | .cj_2 | .ck_2 => ZGauss.negOne
  | .ci_1 | .cj_1 | .ck_1 => ZGauss.imUnit
  | .ci_3 | .cj_3 | .ck_3 => ZGauss.negImUnit
  | _ => 1
private def tTwistInvZ : Q8Anyon → ZGauss
  | .cz_rho | .ci_2 | .cj_2 | .ck_2 => ZGauss.negOne
  | .ci_1 | .cj_1 | .ck_1 => ZGauss.negImUnit
  | .ci_3 | .cj_3 | .ck_3 => ZGauss.imUnit
  | _ => 1

theorem tTwist_eq_eval (x : Q8Anyon) : tTwist x = (tTwistZ x).eval := by
  have hnum : anyonCharZ x (classRep x) (classRep x) = tTwistZ x * anyonCharZ x (classRep x) 1 := by revert x; decide
  have hden : anyonChar x (classRep x) 1 ≠ 0 := by
    rw [anyonChar, (by revert x; decide : anyonCharZ x (classRep x) 1 =
      ZGauss.ofInt (if x = .c1_rho ∨ x = .cz_rho then 2 else 1)), ZGauss.eval_ofInt]
    split_ifs <;> norm_num
  unfold tTwist; rw [anyonChar, hnum, ZGauss.eval_mul]; exact mul_div_cancel_right₀ (tTwistZ x).eval hden

theorem tTwist_indep_of_rep (x : Q8Anyon) (g : Q8) (hg : inAnyonClass x g = true) :
    anyonChar x g g / anyonChar x g 1 = tTwist x := by
  rcases (by revert x g hg; decide : ∃ q : Q8, q * classRep x * q⁻¹ = g) with ⟨q, hq⟩
  rw [← hq, anyonChar_conj x (classRep x) (classRep x) q, ← show q * (1 : Q8) * q⁻¹ = 1 by simp,
    anyonChar_conj x (classRep x) 1 q, tTwist]

def isBoson (x : Q8Anyon) : Bool := decide (tTwistZ x = 1)
theorem tTwist_eq_one_iff (x : Q8Anyon) : tTwist x = 1 ↔ isBoson x = true := by
  rw [tTwist_eq_eval, ZGauss.eval_eq_one_iff, isBoson, decide_eq_true_eq]

/-- Exact spin census of `𝒟(Q₈)`: `12` bosons, `4` fermions, `3` semions, `3` antisemions. -/
theorem tTwist_spectrum :
    (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = 1)).card = 12 ∧
    (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.negOne)).card = 4 ∧
    (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.imUnit)).card = 3 ∧
    (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.negImUnit)).card = 3 ∧
    (∀ x : Q8Anyon, tTwist x = 1 ∨ tTwist x = -1 ∨ tTwist x = Complex.I ∨ tTwist x = -Complex.I) := by
  refine ⟨by decide, by decide, by decide, by decide, fun x => ?_⟩
  rw [tTwist_eq_eval]; cases x <;> simp [tTwistZ, ZGauss.eval_one, ZGauss.eval_negOne, ZGauss.eval_imUnit, ZGauss.eval_negImUnit]

def qDim (x : Q8Anyon) : ℕ := (sMatrixInt .c1_00 x).toNat
theorem qDim_eval (x : Q8Anyon) :
    qDim x = match x with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 2 := by
  unfold qDim; rw [sMatrixInt_values]; cases x <;> rfl
theorem sMatrix_vac_eq_qDim (x : Q8Anyon) : sMatrix .c1_00 x = (qDim x : ℂ) / 8 := by
  rw [sMatrix_eq_int_div_eight, sMatrixInt_values, qDim_eval]; cases x <;> norm_num [sMatrixTable]

/-- `𝒟(Q₈)` has `8` Abelian (`d = 1`) and `14` non-Abelian (`d = 2`) anyons, with `∑ d_x² = 64 = |Q₈|²`. -/
theorem qDim_spectrum_and_total :
    (Finset.univ.filter (fun x : Q8Anyon => qDim x = 1)).card = 8 ∧
    (Finset.univ.filter (fun x : Q8Anyon => qDim x = 2)).card = 14 ∧
    ∑ x : Q8Anyon, qDim x ^ 2 = (Fintype.card Q8) ^ 2 := by
  refine ⟨by simp only [qDim_eval]; decide, by simp only [qDim_eval]; decide, ?_⟩
  rw [(by simp only [qDim_eval]; decide : ∑ x : Q8Anyon, qDim x ^ 2 = 64), q8_card]; norm_num

theorem sMatrix_symm (x y : Q8Anyon) : sMatrix x y = sMatrix y x := by
  rw [sMatrix_eq_int_div_eight, sMatrix_eq_int_div_eight, sMatrixInt_values, sMatrixInt_values]
  congr 1; exact_mod_cast (by revert x y; decide : sMatrixTable x y = sMatrixTable y x)
theorem sMatrix_real (x y : Q8Anyon) : star (sMatrix x y) = sMatrix x y := by rw [sMatrix_eq_int_div_eight]; simp
theorem sMatrix_sq : sMatrix * sMatrix = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hint : ∑ z : Q8Anyon, sMatrixInt x z * sMatrixInt z y = if x = y then 64 else 0 := by
    simp only [sMatrixInt_values]; revert x y; decide
  have hsum : ∑ z : Q8Anyon, sMatrix x z * sMatrix z y = ((∑ z : Q8Anyon, sMatrixInt x z * sMatrixInt z y : ℤ) : ℂ) / 64 := by
    simp only [sMatrix_eq_int_div_eight, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hsum, hint]; split_ifs <;> norm_num
theorem sMatrix_unitary : sMatrixᴴ * sMatrix = 1 := by
  have hH : sMatrixᴴ = sMatrix := by ext x y; rw [Matrix.conjTranspose_apply, sMatrix_real, sMatrix_symm]
  rw [hH, sMatrix_sq]

theorem modular_ST_cube : (sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix := by
  let T : Matrix Q8Anyon Q8Anyon ℂ := Matrix.diagonal tTwist
  let Tinv : Matrix Q8Anyon Q8Anyon ℂ := Matrix.diagonal (fun x => (tTwistInvZ x).eval)
  have hTinvT : Tinv * T = 1 := by
    ext x y; simp only [T, Tinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      tTwist_eq_eval, ← ZGauss.eval_mul]
    have hmul : tTwistInvZ x * tTwistZ x = 1 := by revert x; decide
    split_ifs <;> simp [hmul, ZGauss.eval_one]
  have hSTS : sMatrix * T * sMatrix = Tinv * sMatrix * Tinv := by
    ext x y
    have hz : (∑ z : Q8Anyon, ZGauss.ofInt (sMatrixInt x z) * tTwistZ z * ZGauss.ofInt (sMatrixInt z y)) =
        tTwistInvZ x * ZGauss.ofInt (8 * sMatrixInt x y) * tTwistInvZ y := by
      simp only [sMatrixInt_values]; revert x y; decide
    have hlhs : (sMatrix * T * sMatrix) x y =
        (∑ z : Q8Anyon, ZGauss.ofInt (sMatrixInt x z) * tTwistZ z * ZGauss.ofInt (sMatrixInt z y)).eval / 64 := by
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

/-! ### 3. Verlinde Fusion Integrality Across All `22³` Triples & `Rep(Q₈)` Electric Closure -/

def verlindeNum (a b c : Q8Anyon) : ℤ :=
  ∑ x : Q8Anyon, sMatrixInt a x * sMatrixInt b x * sMatrixInt c x * (8 / (qDim x : ℤ))
def verlindeCoeff (a b c : Q8Anyon) : ℕ := (verlindeNum a b c / 512).toNat
def verlindeNumFast (a b c : Q8Anyon) : ℤ :=
  ∑ x : Q8Anyon, let sa := sMatrixTable a x
    if sa = 0 then 0 else sa * sMatrixTable b x * sMatrixTable c x *
      (match x with | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 8 | _ => 4)

private lemma verlindeNum_eq_fast (a b c : Q8Anyon) : verlindeNum a b c = verlindeNumFast a b c := by
  unfold verlindeNum verlindeNumFast; refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only; rw [sMatrixInt_values, sMatrixInt_values, sMatrixInt_values, qDim_eval]
  split_ifs with h
  · simp [h]
  · cases x <;> rfl
private lemma verlindeNumFast_comm12 (a b c : Q8Anyon) : verlindeNumFast a b c = verlindeNumFast b a c := by
  rw [← verlindeNum_eq_fast, ← verlindeNum_eq_fast]; exact Finset.sum_congr rfl fun x _ => by ring
private lemma verlindeNumFast_comm23 (a b c : Q8Anyon) : verlindeNumFast a b c = verlindeNumFast a c b := by
  rw [← verlindeNum_eq_fast, ← verlindeNum_eq_fast]; exact Finset.sum_congr rfl fun x _ => by ring
private theorem verlindeNumFast_sorted (a b c : Q8Anyon)
    (hab : anyonIdx a ≤ anyonIdx b) (hbc : anyonIdx b ≤ anyonIdx c) :
    0 ≤ verlindeNumFast a b c ∧ verlindeNumFast a b c % 512 = 0 := by revert a b c hab hbc; decide
private theorem verlindeNum_divisible (a b c : Q8Anyon) :
    0 ≤ verlindeNum a b c ∧ verlindeNum a b c % 512 = 0 := by
  rw [verlindeNum_eq_fast]
  have step : ∀ x y z : Q8Anyon, anyonIdx x ≤ anyonIdx y → 0 ≤ verlindeNumFast x y z ∧ verlindeNumFast x y z % 512 = 0 := by
    intro x y z hxy; by_cases hyz : anyonIdx y ≤ anyonIdx z
    · exact verlindeNumFast_sorted x y z hxy hyz
    · rw [verlindeNumFast_comm23]; by_cases hxz : anyonIdx x ≤ anyonIdx z
      · exact verlindeNumFast_sorted x z y hxz (le_of_not_ge hyz)
      · rw [verlindeNumFast_comm12]; exact verlindeNumFast_sorted z x y (le_of_not_ge hxz) hxy
  by_cases hab : anyonIdx a ≤ anyonIdx b
  · exact step a b c hab
  · rw [verlindeNumFast_comm12]; exact step b a c (le_of_not_ge hab)

/-- Verlinde fusion integrality across all `22³ = 10,648` fusion triples of `𝒟(Q₈)`. -/
theorem verlinde_integrality (a b c : Q8Anyon) :
    ∑ x : Q8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x = (verlindeCoeff a b c : ℂ) := by
  have hterm : ∀ x : Q8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x =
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

theorem verlindeCoeff_eq_fast (a b c : Q8Anyon) : verlindeCoeff a b c = (verlindeNumFast a b c / 512).toNat := by
  unfold verlindeCoeff; rw [verlindeNum_eq_fast]

/-- The electric sector `{c1_00, c1_01, c1_10, c1_11, c1_rho}` closes under Verlinde fusion
and reproduces the exact `Rep(Q₈) = TY(ℤ₂ × ℤ₂)` fusion ring. -/
theorem verlindeCoeff_RepQ8 :
    (∀ u v w : TYObj (ZMod 2 × ZMod 2),
      verlindeCoeff (electricOfTY u) (electricOfTY v) (electricOfTY w) = tyFusionCoeff u v w) ∧
    (∀ a b : Q8Anyon, a ∈ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset Q8Anyon) →
      b ∈ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset Q8Anyon) →
      ∀ c : Q8Anyon, c ∉ ({.c1_00, .c1_01, .c1_10, .c1_11, .c1_rho} : Finset Q8Anyon) →
      verlindeCoeff a b c = 0) := by
  simp only [verlindeCoeff_eq_fast]
  refine ⟨fun u v w => ?_, by decide⟩
  rcases tyObj_z2x2_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases tyObj_z2x2_cases v with rfl | rfl | rfl | rfl | rfl <;>
    rcases tyObj_z2x2_cases w with rfl | rfl | rfl | rfl | rfl <;> (simp [tyFusionCoeff, electricOfTY]; try decide)

end EverythingIsALie.GeneralizedSymmetries.RepQ8
