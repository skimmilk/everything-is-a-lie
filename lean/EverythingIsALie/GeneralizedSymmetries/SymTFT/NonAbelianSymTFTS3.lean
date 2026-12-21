/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The Non-Abelian SymTFT `Z(Vec_{S₃}) = 𝒟(S₃)`

Constructs the Drinfeld center / quantum double `𝒟(S₃)` directly from `S₃ = Equiv.Perm (Fin 3)`:
1. Conjugacy classes, centralizers, the eight simple anyons `A..H`, and conjugation-invariant
   orthonormal class-pair characters `anyonChar`.
2. Modular `S` and `T` matrices derived from the Dijkgraaf–Pasquier–Roche `S₃ × S₃` group sum,
   quantum dimensions `qDim`, symmetry, reality, `Sᴴ * S = 1`, `S² = 1`, and `(S * T)³ = S²`.
3. Verlinde fusion integrality (`verlindeCoeff`), `Rep(S₃)` embedding on `{A, B, C}`, and
   `C ⊗ F = G ⊕ H`.
4. The electric–magnetic `C ↔ F` bulk automorphism, counterexample `L_fake = A + B + C + F`,
   and the complete classification of all four bosonic Lagrangian boundary vectors
   `{L_triv, L_S3, L_Z3, L_Z2}`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.SymTFTS3

open scoped Matrix

/-! ### 1. Cube Root of Unity `ω` and Exact Cyclotomic Arithmetic in `ℤ[ω]` -/

/-- Primitive third root of unity `ω = exp(2πi / 3)`. -/
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_cube : omega ^ 3 = 1 := by
  unfold omega; rw [← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem omega_re : omega.re = -1 / 2 := by
  unfold omega
  rw [show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3 : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; ring

theorem omega_ne_one : omega ≠ 1 := fun h => by
  have := congrArg Complex.re h; rw [omega_re, Complex.one_re] at this; norm_num at this

theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  have hmul : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
    rw [show (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 by ring, omega_cube, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr omega_ne_one)

theorem omega_sq_ne_one : omega ^ 2 ≠ 1 := fun h => by
  have := congrArg Complex.re omega_sq_add_omega_add_one; rw [h] at this; simp [omega_re] at this; norm_num at this

theorem star_omega : star omega = omega ^ 2 := by
  have hconj : star omega = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    unfold omega; change starRingEnd ℂ (Complex.exp _) = _; rw [← Complex.exp_conj]
    congr 1; simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have h1 : omega * star omega = 1 := by rw [hconj, omega, ← Complex.exp_add]; simp
  have h2 : omega * omega ^ 2 = 1 := by rw [show omega * omega ^ 2 = omega ^ 3 by ring, omega_cube]
  exact mul_left_cancel₀ (fun h0 => by have := omega_cube; rw [h0] at this; norm_num at this) (h1.trans h2.symm)

theorem star_omega_sq : star (omega ^ 2) = omega := by
  rw [star_pow, star_omega, show (omega ^ 2) ^ 2 = omega ^ 3 * omega by ring, omega_cube, one_mul]

/-- Exact element `a + b · ω` of the Eisenstein integer ring `ℤ[ω]`. -/
@[ext] private structure ZOmega where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZOmega

private def negOne : ZOmega := ⟨-1, 0⟩
private def w : ZOmega := ⟨0, 1⟩
private def w2 : ZOmega := ⟨-1, -1⟩
private def ofInt (n : ℤ) : ZOmega := ⟨n, 0⟩
private def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩
private instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
private instance : One ZOmega := ⟨⟨1, 0⟩⟩
private instance : Add ZOmega := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Mul ZOmega := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
private instance : AddCommMonoid ZOmega where
  add_assoc x y z := ZOmega.ext (Int.add_assoc x.a y.a z.a) (Int.add_assoc x.b y.b z.b)
  zero_add x := ZOmega.ext (Int.zero_add x.a) (Int.zero_add x.b)
  add_zero x := ZOmega.ext (Int.add_zero x.a) (Int.add_zero x.b)
  nsmul := nsmulRec
  add_comm x y := ZOmega.ext (Int.add_comm x.a y.a) (Int.add_comm x.b y.b)

private noncomputable def eval (x : ZOmega) : ℂ := (x.a : ℂ) + (x.b : ℂ) * omega
private lemma eval_zero : (0 : ZOmega).eval = 0 := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omega = 0; simp
private lemma eval_one : (1 : ZOmega).eval = 1 := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omega = 1; simp
private lemma eval_ofInt (n : ℤ) : (ofInt n).eval = (n : ℂ) := by simp [eval, ofInt]
private lemma eval_negOne : negOne.eval = -1 := by simp [eval, negOne]
private lemma eval_w : w.eval = omega := by simp [eval, w]
private lemma eval_w2 : w2.eval = omega ^ 2 := by
  simp only [eval, w2, Int.cast_neg, Int.cast_one]; linear_combination -omega_sq_add_omega_add_one
private lemma eval_add (x y : ZOmega) : (x + y).eval = x.eval + y.eval := by
  change ((x.a + y.a : ℤ) : ℂ) + ((x.b + y.b : ℤ) : ℂ) * omega = _; simp only [eval, Int.cast_add]; ring
private lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → ZOmega) :
    (∑ i ∈ s, f i).eval = ∑ i ∈ s, (f i).eval := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
private lemma eval_mul (x y : ZOmega) : (x * y).eval = x.eval * y.eval := by
  change ((x.a * y.a - x.b * y.b : ℤ) : ℂ) + ((x.a * y.b + x.b * y.a - x.b * y.b : ℤ) : ℂ) * omega = _
  simp only [eval, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * omega_sq_add_omega_add_one
private lemma eval_conj (x : ZOmega) : x.conj.eval = star x.eval := by
  simp only [eval, conj, Int.cast_sub, Int.cast_neg, star_add, star_mul', Complex.star_def, map_intCast]
  rw [← Complex.star_def, star_omega]; linear_combination -(x.b : ℂ) * omega_sq_add_omega_add_one

end ZOmega

/-! ### 2. `S₃ = Equiv.Perm (Fin 3)`, Conjugacy Classes, Centralizers, and Simple Anyons -/

/-- The symmetric group `S₃ = Equiv.Perm (Fin 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)
/-- Transposition `(0 1)` representing the transposition conjugacy class `C_s`. -/
def swap01 : S3 := Equiv.swap 0 1
/-- 3-cycle `(0 1 2)` representing the 3-cycle conjugacy class `C_r`. -/
def cycle3 : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
/-- Membership in `C₁ = {1}`, `C_s` (transpositions), and `C_r` (3-cycles). -/
def isClass1 (g : S3) : Bool := decide (g = 1)
def isClassS (g : S3) : Bool := decide (Equiv.Perm.sign g = -1)
def isClassR (g : S3) : Bool := decide (g ≠ 1 ∧ Equiv.Perm.sign g = 1)

private lemma class_iff_isConj (P : S3 → Bool) (rep g : S3)
    (h1 : P g = true → ∃ k : S3, k * rep * k⁻¹ = g)
    (h2 : ∀ k : S3, P (k * rep * k⁻¹) = true) :
    P g = true ↔ IsConj rep g := by
  constructor
  · intro hg; rcases h1 hg with ⟨k, hk⟩
    exact ⟨Units.mkOfMulEqOne k k⁻¹ (mul_inv_cancel k), by
      change k * rep = g * k; rw [← hk, inv_mul_cancel_right]⟩
  · rintro ⟨u, hu⟩
    have heq : (u : S3) * rep * (u : S3)⁻¹ = g := by
      have h : (u : S3) * rep = g * (u : S3) := hu; rw [h, mul_inv_cancel_right]
    rw [← heq]; exact h2 (u : S3)

theorem isClass1_iff_isConj (g : S3) : isClass1 g = true ↔ IsConj (1 : S3) g := by
  simp [isClass1, eq_comm]
theorem isClassS_iff_isConj (g : S3) : isClassS g = true ↔ IsConj swap01 g :=
  class_iff_isConj isClassS swap01 g (by revert g; decide) (by decide)
theorem isClassR_iff_isConj (g : S3) : isClassR g = true ↔ IsConj cycle3 g :=
  class_iff_isConj isClassR cycle3 g (by revert g; decide) (by decide)

theorem s3_class_partition :
    (Finset.univ.filter (fun g : S3 => isClass1 g = true)).card = 1 ∧
    (Finset.univ.filter (fun g : S3 => isClassS g = true)).card = 3 ∧
    (Finset.univ.filter (fun g : S3 => isClassR g = true)).card = 2 ∧
    (∀ g : S3, isClass1 g = true ∨ isClassS g = true ∨ isClassR g = true) := by decide

theorem centralizer_classS (g : S3) (hg : isClassS g = true) (h : S3) :
    g * h = h * g ↔ h = 1 ∨ h = g := by revert g hg h; decide

theorem centralizer_classR (g : S3) (hg : isClassR g = true) (h : S3) :
    g * h = h * g ↔ h = 1 ∨ h = g ∨ h = g * g := by revert g hg h; decide

/-- The eight simple anyons of `𝒟(S₃)`:
`A = (1, 1)`, `B = (1, ε)`, `C = (1, ρ)`, `D = (s, +)`, `E = (s, -)`,
`F = (r, 1)`, `G = (r, ω)`, `H = (r, ω²)`. -/
inductive S3Anyon where | A | B | C | D | E | F | G | H deriving DecidableEq, Repr

instance : Fintype S3Anyon where
  elems := {.A, .B, .C, .D, .E, .F, .G, .H}
  complete := by intro x; cases x <;> decide

private lemma sum_s3Anyon {α : Type*} [AddCommMonoid α] (f : S3Anyon → α) :
    ∑ x : S3Anyon, f x = f .A + f .B + f .C + f .D + f .E + f .F + f .G + f .H := by
  change ({.A, .B, .C, .D, .E, .F, .G, .H} : Finset S3Anyon).sum f = _; simp [Finset.sum_insert, add_assoc]

/-- Number of fixed points of `h ∈ S₃` acting on `Fin 3` (`χ_ρ(h) = fix(h) - 1`). -/
def fixedPoints (h : S3) : ℕ := (Finset.univ.filter fun i : Fin 3 => h i = i).card
private lemma fixedPoints_conj (h k : S3) : fixedPoints (k * h * k⁻¹) = fixedPoints h := by revert h k; decide

/-- Conjugacy-class membership and representative associated to each simple anyon. -/
def inAnyonClass (x : S3Anyon) (g : S3) : Bool :=
  match x with | .A | .B | .C => isClass1 g | .D | .E => isClassS g | .F | .G | .H => isClassR g
def classRep : S3Anyon → S3 | .A | .B | .C => 1 | .D | .E => swap01 | .F | .G | .H => cycle3

private def anyonCharZ (x : S3Anyon) (g h : S3) : ZOmega :=
  if g * h = h * g then
    match x with
    | .A => if isClass1 g then 1 else 0
    | .B => if isClass1 g then ZOmega.ofInt (Equiv.Perm.sign h : ℤ) else 0
    | .C => if isClass1 g then ZOmega.ofInt ((fixedPoints h : ℤ) - 1) else 0
    | .D => if isClassS g then 1 else 0
    | .E => if isClassS g then (if h = 1 then 1 else ZOmega.negOne) else 0
    | .F => if isClassR g then 1 else 0
    | .G => if isClassR g then (if h = 1 then 1 else if h = g then ZOmega.w else ZOmega.w2) else 0
    | .H => if isClassR g then (if h = 1 then 1 else if h = g then ZOmega.w2 else ZOmega.w) else 0
  else 0

/-- Complex class-pair centralizer character `χ_x(g, h)` of the simple anyon `x` in `𝒟(S₃)`. -/
noncomputable def anyonChar (x : S3Anyon) (g h : S3) : ℂ := (anyonCharZ x g h).eval

/-- Every class-pair character is invariant under simultaneous conjugation in `S₃`. -/
theorem anyonChar_conj (x : S3Anyon) (g h k : S3) :
    anyonChar x (k * g * k⁻¹) (k * h * k⁻¹) = anyonChar x g h := by
  have h1 : ∀ a : S3, k * a * k⁻¹ = 1 ↔ a = 1 := fun a => by rw [mul_inv_eq_one, mul_eq_left]
  have hsign : ∀ a : S3, Equiv.Perm.sign (k * a * k⁻¹) = Equiv.Perm.sign a := fun a => by
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign k), mul_assoc, mul_inv_cancel, mul_one]
  have heq : k * h * k⁻¹ = k * g * k⁻¹ ↔ h = g :=
    ⟨fun h0 => mul_left_cancel (mul_right_cancel h0), fun h0 => by rw [h0]⟩
  have hcomm : (k * g * k⁻¹) * (k * h * k⁻¹) = (k * h * k⁻¹) * (k * g * k⁻¹) ↔ g * h = h * g := by
    constructor
    · intro hc; exact mul_left_cancel (mul_right_cancel (by simpa [mul_assoc] using hc :
        k * (g * h) * k⁻¹ = k * (h * g) * k⁻¹))
    · intro hc
      calc (k * g * k⁻¹) * (k * h * k⁻¹) = k * (g * h) * k⁻¹ := by group
        _ = k * (h * g) * k⁻¹ := by rw [hc]
        _ = (k * h * k⁻¹) * (k * g * k⁻¹) := by group
  have hc1 : isClass1 (k * g * k⁻¹) = isClass1 g := by simp [isClass1, h1]
  have hcS : isClassS (k * g * k⁻¹) = isClassS g := by simp [isClassS, hsign]
  have hcR : isClassR (k * g * k⁻¹) = isClassR g := by simp [isClassR, h1, hsign]
  unfold anyonChar anyonCharZ
  simp only [hcomm, hc1, hcS, hcR, hsign, fixedPoints_conj, h1, heq]

/-- The eight class-pair characters form an orthonormal basis on commuting pairs in `S₃ × S₃`. -/
theorem anyonChar_orthonormal (x y : S3Anyon) :
    (1 / 6 : ℂ) * ∑ g : S3, ∑ h : S3, star (anyonChar x g h) * anyonChar y g h =
      if x = y then 1 else 0 := by
  have hz : (∑ g : S3, ∑ h : S3, (anyonCharZ x g h).conj * anyonCharZ y g h) =
      if x = y then ZOmega.ofInt 6 else 0 := by revert x y; decide
  have hsum : (∑ g : S3, ∑ h : S3, star (anyonChar x g h) * anyonChar y g h) =
      (∑ g : S3, ∑ h : S3, (anyonCharZ x g h).conj * anyonCharZ y g h).eval := by
    simp only [anyonChar, ZOmega.eval_sum, ZOmega.eval_mul, ZOmega.eval_conj]
  rw [hsum, hz]; split_ifs
  · rw [ZOmega.eval_ofInt]; norm_num
  · rw [ZOmega.eval_zero]; ring

/-! ### 3. Modular `S`-Matrix, `T`-Matrix, Quantum Dimensions, and `SL(2, ℤ)` Relations -/

/-- Modular `S`-matrix of `𝒟(S₃)` defined directly by the Dijkgraaf–Pasquier–Roche
commuting-pair group sum over `S₃ × S₃`. -/
noncomputable def sMatrix : Matrix S3Anyon S3Anyon ℂ :=
  Matrix.of fun x y =>
    (1 / 6 : ℂ) * ∑ g : S3, ∑ h : S3,
      if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0

private def sMatrixSumZ (x y : S3Anyon) : ZOmega :=
  ∑ g : S3, ∑ h : S3,
    if g * h = h * g then (anyonCharZ x g h).conj * (anyonCharZ y h g).conj else 0

/-- Exact integer entry `6 · S_{x,y}` extracted from the group sum over `S₃ × S₃`. -/
def sMatrixInt (x y : S3Anyon) : ℤ := (sMatrixSumZ x y).a

private theorem sMatrixSumZ_b_eq_zero (x y : S3Anyon) : (sMatrixSumZ x y).b = 0 := by
  revert x y; decide

/-- Evaluated integer entries of `6 · S`, proved directly from the `S₃ × S₃` group sum. -/
theorem sMatrixInt_values (x y : S3Anyon) :
    sMatrixInt x y =
      match x with
      | .A => match y with | .A | .B => 1 | .D | .E => 3 | _ => 2
      | .B => match y with | .A | .B => 1 | .D | .E => -3 | _ => 2
      | .C => match y with | .A | .B => 2 | .C => 4 | .D | .E => 0 | _ => -2
      | .D => match y with | .A | .D => 3 | .B | .E => -3 | _ => 0
      | .E => match y with | .A | .E => 3 | .B | .D => -3 | _ => 0
      | .F => match y with | .A | .B => 2 | .F => 4 | .D | .E => 0 | _ => -2
      | .G => match y with | .A | .B => 2 | .H => 4 | .D | .E => 0 | _ => -2
      | .H => match y with | .A | .B => 2 | .G => 4 | .D | .E => 0 | _ => -2 := by
  revert x y; decide

theorem sMatrix_eq_int_div_six (x y : S3Anyon) : sMatrix x y = (sMatrixInt x y : ℂ) / 6 := by
  have hsum :
      (∑ g : S3, ∑ h : S3,
        if g * h = h * g then star (anyonChar x g h) * star (anyonChar y h g) else 0) =
      (sMatrixSumZ x y).eval := by
    simp only [sMatrixSumZ, ZOmega.eval_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · simp only [anyonChar, ZOmega.eval_mul, ZOmega.eval_conj]
    · simp [ZOmega.eval_zero]
  change (1 / 6 : ℂ) * _ = _
  rw [hsum, ZOmega.eval, sMatrixSumZ_b_eq_zero x y]
  simp only [sMatrixInt, Int.cast_zero, zero_mul, add_zero]; ring

/-- Topological spin (modular `T`-twist) `θ_x = χ_x(g, g) / χ_x(g, 1)` for `g ∈ class(x)`. -/
noncomputable def tTwist (x : S3Anyon) : ℂ :=
  anyonChar x (classRep x) (classRep x) / anyonChar x (classRep x) 1

private def tTwistZ : S3Anyon → ZOmega | .E => ZOmega.negOne | .G => ZOmega.w | .H => ZOmega.w2 | _ => 1
private def tTwistInvZ : S3Anyon → ZOmega | .E => ZOmega.negOne | .G => ZOmega.w2 | .H => ZOmega.w | _ => 1

private theorem tTwist_eq_eval (x : S3Anyon) : tTwist x = (tTwistZ x).eval := by
  have hnum : anyonCharZ x (classRep x) (classRep x) = tTwistZ x * anyonCharZ x (classRep x) 1 := by
    revert x; decide
  have hden : anyonChar x (classRep x) 1 ≠ 0 := by
    rw [anyonChar, (by revert x; decide : anyonCharZ x (classRep x) 1 = ZOmega.ofInt (if x = .C then 2 else 1)),
      ZOmega.eval_ofInt]; split_ifs <;> norm_num
  unfold tTwist; rw [anyonChar, hnum, ZOmega.eval_mul]
  exact mul_div_cancel_right₀ (tTwistZ x).eval hden

/-- The topological twist is independent of the choice of representative `g ∈ class(x)`. -/
theorem tTwist_indep_of_rep (x : S3Anyon) (g : S3) (hg : inAnyonClass x g = true) :
    anyonChar x g g / anyonChar x g 1 = tTwist x := by
  rcases (by revert x g hg; decide : ∃ k : S3, k * classRep x * k⁻¹ = g) with ⟨k, hk⟩
  rw [← hk, anyonChar_conj x (classRep x) (classRep x) k, ← show k * (1 : S3) * k⁻¹ = 1 by simp,
    anyonChar_conj x (classRep x) 1 k, tTwist]

/-- Explicit topological spins `T = diag(1, 1, 1, 1, -1, 1, ω, ω²)`. -/
theorem tTwist_values :
    tTwist .A = 1 ∧ tTwist .B = 1 ∧ tTwist .C = 1 ∧ tTwist .D = 1 ∧
    tTwist .E = -1 ∧ tTwist .F = 1 ∧ tTwist .G = omega ∧ tTwist .H = omega ^ 2 := by
  simp only [tTwist_eq_eval, tTwistZ, ZOmega.eval_one, ZOmega.eval_negOne,
    ZOmega.eval_w, ZOmega.eval_w2, and_self]

/-- Exactly the five anyons `A, B, C, D, F` are bosonic (`θ_x = 1`). -/
theorem tTwist_eq_one_iff (x : S3Anyon) :
    tTwist x = 1 ↔ x = .A ∨ x = .B ∨ x = .C ∨ x = .D ∨ x = .F := by
  rcases tTwist_values with ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩
  cases x <;> simp only [hA, hB, hC, hD, hE, hF, hG, hH, reduceCtorEq, or_self, or_true,
    true_or, iff_false]
  · norm_num
  · exact omega_ne_one
  · exact omega_sq_ne_one

/-- Quantum dimension `d_x` derived from the vacuum row of `sMatrix`. -/
def qDim (x : S3Anyon) : ℕ := (sMatrixInt .A x).toNat

private theorem qDim_eval (x : S3Anyon) :
    qDim x = match x with | .A | .B => 1 | .D | .E => 3 | _ => 2 := by
  unfold qDim; rw [sMatrixInt_values]; cases x <;> rfl

theorem sMatrix_A_eq_qDim (x : S3Anyon) : sMatrix .A x = (qDim x : ℂ) / 6 := by
  rw [sMatrix_eq_int_div_six, sMatrixInt_values, qDim_eval]; cases x <;> norm_num

theorem qDim_eq_six_mul_sMatrix_re (x : S3Anyon) : (qDim x : ℝ) = 6 * (sMatrix .A x).re := by
  rw [sMatrix_A_eq_qDim]; simp; ring

theorem qDim_values :
    qDim .A = 1 ∧ qDim .B = 1 ∧ qDim .C = 2 ∧ qDim .D = 3 ∧
    qDim .E = 3 ∧ qDim .F = 2 ∧ qDim .G = 2 ∧ qDim .H = 2 := by simp only [qDim_eval, and_self]

theorem total_qDim_sq : ∑ x : S3Anyon, qDim x ^ 2 = (Fintype.card S3) ^ 2 := by
  rw [(by simp only [qDim_eval]; decide : ∑ x : S3Anyon, qDim x ^ 2 = 36),
    Fintype.card_perm, Fintype.card_fin]; norm_num

theorem sMatrix_symm (x y : S3Anyon) : sMatrix x y = sMatrix y x := by
  rw [sMatrix_eq_int_div_six, sMatrix_eq_int_div_six, sMatrixInt_values, sMatrixInt_values]
  cases x <;> cases y <;> rfl

theorem sMatrix_real (x y : S3Anyon) : star (sMatrix x y) = sMatrix x y := by
  rw [sMatrix_eq_int_div_six]; simp

theorem sMatrix_sq : sMatrix * sMatrix = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hint : ∑ z : S3Anyon, sMatrixInt x z * sMatrixInt z y = if x = y then 36 else 0 := by
    simp only [sMatrixInt_values]; revert x y; decide
  have hsum : ∑ z : S3Anyon, sMatrix x z * sMatrix z y =
      ((∑ z : S3Anyon, sMatrixInt x z * sMatrixInt z y : ℤ) : ℂ) / 36 := by
    simp only [sMatrix_eq_int_div_six, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hsum, hint]; split_ifs <;> norm_num

theorem sMatrix_unitary : sMatrixᴴ * sMatrix = 1 := by
  have hH : sMatrixᴴ = sMatrix := by ext x y; rw [Matrix.conjTranspose_apply, sMatrix_real, sMatrix_symm]
  rw [hH, sMatrix_sq]

theorem modular_ST_cube : (sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix := by
  let T : Matrix S3Anyon S3Anyon ℂ := Matrix.diagonal tTwist
  let Tinv : Matrix S3Anyon S3Anyon ℂ := Matrix.diagonal (fun x => (tTwistInvZ x).eval)
  have hTinvT : Tinv * T = 1 := by
    ext x y
    simp only [T, Tinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      tTwist_eq_eval, ← ZOmega.eval_mul]
    have hmul : tTwistInvZ x * tTwistZ x = 1 := by revert x; decide
    split_ifs <;> simp [hmul, ZOmega.eval_one]
  have hSTS : sMatrix * T * sMatrix = Tinv * sMatrix * Tinv := by
    ext x y
    have hz : (∑ z : S3Anyon, ZOmega.ofInt (sMatrixInt x z) * tTwistZ z * ZOmega.ofInt (sMatrixInt z y)) =
        tTwistInvZ x * ZOmega.ofInt (6 * sMatrixInt x y) * tTwistInvZ y := by
      simp only [sMatrixInt_values]; revert x y; decide
    have hlhs : (sMatrix * T * sMatrix) x y =
        (∑ z : S3Anyon, ZOmega.ofInt (sMatrixInt x z) * tTwistZ z * ZOmega.ofInt (sMatrixInt z y)).eval / 36 := by
      rw [Matrix.mul_apply]
      simp only [T, Matrix.mul_diagonal, sMatrix_eq_int_div_six, tTwist_eq_eval,
        ZOmega.eval_sum, ZOmega.eval_mul, ZOmega.eval_ofInt, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hrhs : (Tinv * sMatrix * Tinv) x y =
        (tTwistInvZ x * ZOmega.ofInt (6 * sMatrixInt x y) * tTwistInvZ y).eval / 36 := by
      simp only [Tinv, Matrix.mul_diagonal, Matrix.diagonal_mul, sMatrix_eq_int_div_six,
        ZOmega.eval_mul, ZOmega.eval_ofInt, Int.cast_mul, Int.cast_ofNat]; ring
    rw [hlhs, hrhs, hz]
  change (sMatrix * T) ^ 3 = sMatrix * sMatrix
  calc (sMatrix * T) ^ 3
      = (sMatrix * T * sMatrix) * (T * sMatrix * T) := by simp only [pow_three, Matrix.mul_assoc]
    _ = Tinv * sMatrix * (Tinv * T) * sMatrix * T := by rw [hSTS]; simp only [Matrix.mul_assoc]
    _ = Tinv * (sMatrix * sMatrix) * T := by rw [hTinvT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = sMatrix * sMatrix := by rw [sMatrix_sq, Matrix.mul_one, hTinvT]

/-! ### 4. Verlinde Fusion Integrality and `Rep(S₃)` Embedding -/

private def verlindeNum (a b c : S3Anyon) : ℤ :=
  ∑ x : S3Anyon, sMatrixInt a x * sMatrixInt b x * sMatrixInt c x * (6 / (qDim x : ℤ))

/-- Fusion coefficients `N_{a,b}^c : ℕ` of `𝒟(S₃)` derived from `sMatrix` via the Verlinde formula. -/
def verlindeCoeff (a b c : S3Anyon) : ℕ := (verlindeNum a b c / 216).toNat

private theorem verlindeNum_divisible (a b c : S3Anyon) :
    0 ≤ verlindeNum a b c ∧ verlindeNum a b c % 216 = 0 := by
  unfold verlindeNum; simp only [sMatrixInt_values, qDim_eval]; revert a b c; decide

/-- Verlinde fusion integrality: every Verlinde sum of `𝒟(S₃)` equals `verlindeCoeff a b c`. -/
theorem verlinde_nonneg_int (a b c : S3Anyon) :
    ∑ x : S3Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .A x =
      (verlindeCoeff a b c : ℂ) := by
  have hterm : ∀ x : S3Anyon,
      sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .A x =
        ((sMatrixInt a x * sMatrixInt b x * sMatrixInt c x * (6 / (qDim x : ℤ)) : ℤ) : ℂ) / 216 := by
    intro x
    rw [sMatrix_real, sMatrix_eq_int_div_six a x, sMatrix_eq_int_div_six b x,
      sMatrix_eq_int_div_six c x, sMatrix_A_eq_qDim x]
    have hqC : (qDim x : ℂ) * ((6 / (qDim x : ℤ) : ℤ) : ℂ) = 6 := by
      exact_mod_cast (by simp only [qDim_eval]; cases x <;> decide : (qDim x : ℤ) * (6 / (qDim x : ℤ)) = 6)
    have hqne : (qDim x : ℂ) ≠ 0 := by
      exact_mod_cast (by simp only [qDim_eval]; cases x <;> decide : 0 < qDim x).ne'
    field_simp [hqne]; push_cast
    linear_combination -36 * (sMatrixInt a x : ℂ) * (sMatrixInt b x : ℂ) * (sMatrixInt c x : ℂ) * hqC
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum]
  change ((verlindeNum a b c : ℤ) : ℂ) / 216 = (verlindeCoeff a b c : ℂ)
  rcases verlindeNum_divisible a b c with ⟨hnonneg, hmod⟩
  have hdivC : (verlindeCoeff a b c : ℂ) * 216 = (verlindeNum a b c : ℂ) := by
    exact_mod_cast (show ((verlindeCoeff a b c : ℕ) : ℤ) * 216 = verlindeNum a b c by
      unfold verlindeCoeff; rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by norm_num))]; omega)
  rw [← hdivC]; ring

/-- The electric sector `{A, B, C}` closes under Verlinde fusion and recovers `Rep(S₃)`. -/
theorem verlindeCoeff_RepS3 :
    verlindeCoeff .C .C .A = 1 ∧ verlindeCoeff .C .C .B = 1 ∧ verlindeCoeff .C .C .C = 1 ∧
    verlindeCoeff .B .B .A = 1 ∧ verlindeCoeff .B .C .C = 1 ∧
    (∀ a b : S3Anyon, a ∈ ({.A, .B, .C} : Finset S3Anyon) →
      b ∈ ({.A, .B, .C} : Finset S3Anyon) →
      ∀ c : S3Anyon, c ∉ ({.A, .B, .C} : Finset S3Anyon) → verlindeCoeff a b c = 0) := by
  simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; decide

/-- The non-invertible electric–magnetic fusion `C ⊗ F = G ⊕ H` has no bosonic summands. -/
theorem verlindeCoeff_C_F :
    verlindeCoeff .C .F .G = 1 ∧ verlindeCoeff .C .F .H = 1 ∧
    (∀ c : S3Anyon, c ≠ .G → c ≠ .H → verlindeCoeff .C .F c = 0) := by
  simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; decide

/-! ### 5. Bulk Automorphism (`C ↔ F`) and Classification of Lagrangian Boundary Vectors -/

/-- The electric–magnetic bulk autoequivalence of `𝒟(S₃)` swapping `C ↔ F`. -/
def cfSwap : S3Anyon ≃ S3Anyon where
  toFun | .C => .F | .F => .C | x => x
  invFun | .C => .F | .F => .C | x => x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem cfSwap_preserves_sMatrix (x y : S3Anyon) : sMatrix (cfSwap x) (cfSwap y) = sMatrix x y := by
  rw [sMatrix_eq_int_div_six, sMatrix_eq_int_div_six, sMatrixInt_values, sMatrixInt_values]
  cases x <;> cases y <;> rfl
theorem cfSwap_preserves_tTwist (x : S3Anyon) : tTwist (cfSwap x) = tTwist x := by
  cases x <;> simp [cfSwap, tTwist_values]
theorem cfSwap_preserves_verlinde (a b c : S3Anyon) :
    verlindeCoeff (cfSwap a) (cfSwap b) (cfSwap c) = verlindeCoeff a b c := by
  simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; revert a b c; decide

/-- A bosonic modular-invariant Lagrangian boundary vector of `Z(Vec_{S₃})`:
unique vacuum, bosonic support (`θ_x = 1`), `S`-invariance (`S n = n`), and
Verlinde algebra-multiplication positivity (`n_a n_b ≤ ∑_c N_{a,b}^c n_c`). -/
def IsLagrangianVector (n : S3Anyon → ℕ) : Prop :=
  n .A = 1 ∧
  (∀ x : S3Anyon, 0 < n x → tTwist x = 1) ∧
  (∀ x : S3Anyon, ∑ y : S3Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ∧
  (∀ a b : S3Anyon, n a * n b ≤ ∑ c : S3Anyon, verlindeCoeff a b c * n c)

/-- The four canonical gapped boundaries (`Rep(S₃)`, `Vec_{S₃}`, `ℤ₃`, `ℤ₂`) and the
modular-invariant non-algebra counterexample `L_fake = A + B + C + F`. -/
def L_triv : S3Anyon → ℕ | .A => 1 | .B => 1 | .C => 2 | _ => 0
def L_S3 : S3Anyon → ℕ | .A => 1 | .C => 1 | .D => 1 | _ => 0
def L_Z3 : S3Anyon → ℕ | .A => 1 | .B => 1 | .F => 2 | _ => 0
def L_Z2 : S3Anyon → ℕ | .A => 1 | .D => 1 | .F => 1 | _ => 0
def L_fake : S3Anyon → ℕ | .A => 1 | .B => 1 | .C => 1 | .F => 1 | _ => 0

private lemma sInv_iff_int (n : S3Anyon → ℕ) (x : S3Anyon) :
    (∑ y : S3Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ↔
      (∑ y : S3Anyon, sMatrixInt x y * (n y : ℤ) = 6 * (n x : ℤ)) := by
  have hlhs : ∑ y : S3Anyon, sMatrix x y * (n y : ℂ) =
      ((∑ y : S3Anyon, sMatrixInt x y * (n y : ℤ) : ℤ) : ℂ) / 6 := by
    simp only [sMatrix_eq_int_div_six, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  refine ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  exact_mod_cast (show ((∑ y : S3Anyon, sMatrixInt x y * (n y : ℤ) : ℤ) : ℂ) = ((6 * (n x : ℤ) : ℤ) : ℂ) by
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linear_combination 6 * h)

/-- `L_fake = A + B + C + F` is bosonic with unique vacuum and `S`-invariant,
yet violates the Verlinde algebra-multiplication inequality at `(C, F)`. -/
theorem L_fake_modular_bosonic_not_lagrangian :
    L_fake .A = 1 ∧
    (∀ x : S3Anyon, 0 < L_fake x → tTwist x = 1) ∧
    (∀ x : S3Anyon, ∑ y : S3Anyon, sMatrix x y * (L_fake y : ℂ) = (L_fake x : ℂ)) ∧
    ¬ IsLagrangianVector L_fake := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx; rw [tTwist_eq_one_iff]; revert x hx; decide
  · intro x; rw [sInv_iff_int]; simp only [sMatrixInt_values]; revert x; decide
  · intro h
    have hcf := h.2.2.2 .C .F
    have hval : ∑ c : S3Anyon, verlindeCoeff .C .F c * L_fake c = 0 := by
      simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; decide
    rw [hval] at hcf; simp [L_fake] at hcf

private lemma lagrangian_of_decidable (n : S3Anyon → ℕ) (hA : n .A = 1)
    (hB : ∀ x : S3Anyon, 0 < n x → x = .A ∨ x = .B ∨ x = .C ∨ x = .D ∨ x = .F)
    (hS : ∀ x : S3Anyon, ∑ y : S3Anyon, sMatrixInt x y * (n y : ℤ) = 6 * (n x : ℤ))
    (hV : ∀ a b : S3Anyon, n a * n b ≤ ∑ c : S3Anyon, verlindeCoeff a b c * n c) :
    IsLagrangianVector n :=
  ⟨hA, fun x hx => (tTwist_eq_one_iff x).mpr (hB x hx), fun x => (sInv_iff_int n x).mpr (hS x), hV⟩

/-- Complete classification of all bosonic modular-invariant Lagrangian boundary vectors of
`Z(Vec_{S₃})`: there are exactly four, corresponding to the four conjugacy classes of subgroups
of `S₃` (`{1}`, `S₃`, `ℤ₃`, `ℤ₂`). -/
theorem isLagrangianVector_iff (n : S3Anyon → ℕ) :
    IsLagrangianVector n ↔ n = L_triv ∨ n = L_S3 ∨ n = L_Z3 ∨ n = L_Z2 := by
  constructor
  · rintro ⟨hA, hbos, hS, hV⟩
    have hzero : ∀ x : S3Anyon, x = .E ∨ x = .G ∨ x = .H → n x = 0 := by
      intro x hx; by_contra hne
      have ht := (tTwist_eq_one_iff x).mp (hbos x (Nat.pos_of_ne_zero hne))
      cases x <;> simp at hx ht
    have hE : n .E = 0 := hzero .E (Or.inl rfl)
    have hG : n .G = 0 := hzero .G (Or.inr (Or.inl rfl))
    have hH : n .H = 0 := hzero .H (Or.inr (Or.inr rfl))
    have hSA := (sInv_iff_int n .A).mp (hS .A)
    have hSD := (sInv_iff_int n .D).mp (hS .D)
    rw [sum_s3Anyon] at hSA hSD
    simp only [sMatrixInt_values, hA, hE, hG, hH] at hSA hSD
    have hcf : n .C * n .F = 0 := by
      have hineq := hV .C .F; rw [sum_s3Anyon] at hineq
      have h0 : verlindeCoeff .C .F .A = 0 ∧ verlindeCoeff .C .F .B = 0 ∧
          verlindeCoeff .C .F .C = 0 ∧ verlindeCoeff .C .F .D = 0 ∧
          verlindeCoeff .C .F .E = 0 ∧ verlindeCoeff .C .F .F = 0 := by
        simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; decide
      simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2,
        verlindeCoeff_C_F.1, verlindeCoeff_C_F.2.1, hG, hH] at hineq; omega
    have hcase :
        (n .B = 1 ∧ n .C = 2 ∧ n .D = 0 ∧ n .F = 0) ∨ (n .B = 0 ∧ n .C = 1 ∧ n .D = 1 ∧ n .F = 0) ∨
        (n .B = 1 ∧ n .C = 0 ∧ n .D = 0 ∧ n .F = 2) ∨ (n .B = 0 ∧ n .C = 0 ∧ n .D = 1 ∧ n .F = 1) := by
      rcases Nat.mul_eq_zero.mp hcf with hC0 | hF0 <;> omega
    rcases hcase with ⟨hB, hC, hD, hF⟩ | ⟨hB, hC, hD, hF⟩ | ⟨hB, hC, hD, hF⟩ | ⟨hB, hC, hD, hF⟩
    · left; funext x; cases x <;> simp [L_triv, hA, hB, hC, hD, hE, hF, hG, hH]
    · right; left; funext x; cases x <;> simp [L_S3, hA, hB, hC, hD, hE, hF, hG, hH]
    · right; right; left; funext x; cases x <;> simp [L_Z3, hA, hB, hC, hD, hE, hF, hG, hH]
    · right; right; right; funext x; cases x <;> simp [L_Z2, hA, hB, hC, hD, hE, hF, hG, hH]
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact lagrangian_of_decidable _ rfl (by decide)
        (by simp only [sMatrixInt_values]; decide)
        (by simp only [verlindeCoeff, verlindeNum, sMatrixInt_values, qDim_eval]; decide)

/-- Every Lagrangian boundary vector has total quantum dimension `∑_y n_y d_y = |S₃| = 6`. -/
theorem lagrangian_total_qDim {n : S3Anyon → ℕ} (hn : IsLagrangianVector n) :
    ∑ y : S3Anyon, n y * qDim y = Fintype.card S3 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rcases (isLagrangianVector_iff n).mp hn with rfl | rfl | rfl | rfl <;>
    simp only [qDim_eval] <;> decide

/-- The `C ↔ F` bulk automorphism exchanges `L_triv ↔ L_Z3` and `L_S3 ↔ L_Z2`. -/
theorem cfSwap_lagrangian_duality :
    (fun x => L_triv (cfSwap x)) = L_Z3 ∧ (fun x => L_S3 (cfSwap x)) = L_Z2 :=
  ⟨funext fun x => by cases x <;> rfl, funext fun x => by cases x <;> rfl⟩

/-- The four Lagrangian boundary vectors are pairwise distinct. -/
theorem lagrangian_four_distinct :
    L_triv ≠ L_S3 ∧ L_triv ≠ L_Z3 ∧ L_triv ≠ L_Z2 ∧ L_S3 ≠ L_Z3 ∧ L_S3 ≠ L_Z2 ∧ L_Z3 ≠ L_Z2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    (first | exact absurd (congrFun h .B) (by decide) | exact absurd (congrFun h .C) (by decide))

/-! ### 6. Master Summary Theorem -/

/-- Master summary theorem for the non-Abelian SymTFT `Z(Vec_{S₃}) = 𝒟(S₃)`. -/
theorem nonabelian_symtft_s3_master :
    (∑ x : S3Anyon, qDim x ^ 2 = (Fintype.card S3) ^ 2) ∧
    (∀ x y : S3Anyon, sMatrix x y = sMatrix y x) ∧
    (∀ x y : S3Anyon, star (sMatrix x y) = sMatrix x y) ∧
    (sMatrixᴴ * sMatrix = 1) ∧
    (sMatrix * sMatrix = 1) ∧
    ((sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix) ∧
    (∀ a b c : S3Anyon,
      ∑ x : S3Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .A x =
        (verlindeCoeff a b c : ℂ)) ∧
    (verlindeCoeff .C .C .A = 1 ∧ verlindeCoeff .C .C .B = 1 ∧ verlindeCoeff .C .C .C = 1) ∧
    (∀ x y : S3Anyon, sMatrix (cfSwap x) (cfSwap y) = sMatrix x y) ∧
    (∀ x : S3Anyon, tTwist (cfSwap x) = tTwist x) ∧
    (¬ IsLagrangianVector L_fake) ∧
    (∀ n : S3Anyon → ℕ, IsLagrangianVector n ↔ n = L_triv ∨ n = L_S3 ∨ n = L_Z3 ∨ n = L_Z2) :=
  ⟨total_qDim_sq, sMatrix_symm, sMatrix_real, sMatrix_unitary, sMatrix_sq, modular_ST_cube,
    verlinde_nonneg_int, ⟨verlindeCoeff_RepS3.1, verlindeCoeff_RepS3.2.1, verlindeCoeff_RepS3.2.2.1⟩,
    cfSwap_preserves_sMatrix, cfSwap_preserves_tTwist,
    L_fake_modular_bosonic_not_lagrangian.2.2.2, isLagrangianVector_iff⟩

end EverythingIsALie.GeneralizedSymmetries.SymTFTS3
