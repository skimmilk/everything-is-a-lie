/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Pi

/-!
# Arf `ℤ₂` Invariant and Brown–Kervaire `ℤ₈` Quadratic Gauss-Sum Invariant (Core Theory)

1. Nondegenerate `ℤ₄`-valued quadratic enhancements `(B, q)` on `Fin n → ZMod 2` (`QuadZ4 n`),
   Brown–Kervaire Gauss sum `brownSum Q = ∑ x, i ^ (q x).val`, isometries, and orthogonal direct
   sums `orthSum`.
2. Atomic blocks `rp2QuadPlus` (`P_+`), `rp2QuadMinus` (`P_-`), `hypEvenQuad` (`H_0`), and
   `hypOddQuad` (`H_1`), plus the orthogonal classification of every nondegenerate `QuadZ4 n`
   (and purely hyperbolic decomposition when `B` is symplectic).
3. Brown's theorem (existence & uniqueness of `brownKervaire Q : ZMod 8`), orthogonal additivity,
   mod-2 parity, and symplectic `4 ∣ β` restriction (`β ∈ {0, 4}`).
4. Symplectic `ℤ₂`-quadratic refinements (`SympQuadZ2 g`), Arf `ℤ₂` invariant (`arfInv`), and the
   exact `Spin ↪ Pin⁻` bridge `brownKervaire S.toQuadZ4 = 4 * lift28 (arfInv S)`.
-/

namespace EverythingIsALie.Topology.ArfBrownKervaire

open Complex Real BigOperators

noncomputable section

/-! ## Part 1: Modular Lifts and Eighth-Root Phase Arithmetic -/

/-- Canonical lift `ZMod 2 → ZMod 4` (`0 ↦ 0, 1 ↦ 1`) and `ZMod 2 → ZMod 8`. -/
def lift24 (a : ZMod 2) : ZMod 4 := (a.val : ZMod 4)
def lift28 (a : ZMod 2) : ZMod 8 := (a.val : ZMod 8)
@[simp] lemma lift24_zero : lift24 0 = 0 := rfl
@[simp] lemma lift24_one : lift24 1 = 1 := rfl
@[simp] lemma lift28_zero : lift28 0 = 0 := rfl
@[simp] lemma lift28_one : lift28 1 = 1 := rfl
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have := a.val_lt; rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · exact Or.inl ((ZMod.val_injective 2) h)
  · exact Or.inr ((ZMod.val_injective 2) h)
lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have := a.val_lt; rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 by omega) with h | h | h | h
  · exact Or.inl ((ZMod.val_injective 4) h)
  · exact Or.inr (Or.inl ((ZMod.val_injective 4) h))
  · exact Or.inr (Or.inr (Or.inl ((ZMod.val_injective 4) h)))
  · exact Or.inr (Or.inr (Or.inr ((ZMod.val_injective 4) h)))

lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
lemma two_mul_lift24_add (a b : ZMod 2) : 2 * lift24 (a + b) = 2 * lift24 a + 2 * lift24 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
lemma lift24_add (a b : ZMod 2) : lift24 (a + b) = lift24 a + lift24 b + 2 * lift24 (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
lemma two_mul_lift24_inj {a b : ZMod 2} (h : 2 * lift24 a = 2 * lift24 b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> first | rfl | exact absurd h (by decide)
lemma complex_I_pow_mod4 (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma complex_I_pow_zmod4_add (a b : ZMod 4) : Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, complex_I_pow_mod4, pow_add]
lemma complex_I_pow_two_mul_lift24 (a : ZMod 2) : Complex.I ^ (2 * lift24 a).val = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases a with rfl | rfl
  · change Complex.I ^ 0 = (-1 : ℂ) ^ 0; simp
  · change Complex.I ^ 2 = (-1 : ℂ) ^ 1; simp [Complex.I_sq]

lemma cexp_brown_add (a b : ZMod 8) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℝ) / 8)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / 8)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℝ) / 8)) := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  set q : ℕ := (a.val + b.val) / 8
  have hdiv : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 8 * (q : ℤ) := by
    have := ZMod.val_add a b; have := Nat.div_add_mod (a.val + b.val) 8; omega
  have hc : (((a + b).val : ℝ) : ℂ) = (a.val : ℂ) + (b.val : ℂ) - 8 * (q : ℂ) := by exact_mod_cast hdiv
  exact ⟨-(q : ℤ), by simp only [Complex.ofReal_natCast, hc, Int.cast_neg, Int.cast_natCast]; ring⟩

lemma cexp_brown_inj {a b : ZMod 8}
    (h : Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / 8)) =
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℝ) / 8))) : a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hq : ((a.val : ℂ) / 8) = ((b.val : ℂ) / 8) + (k : ℂ) :=
    mul_left_cancel₀ h2piI (by push_cast at hk ⊢; linear_combination hk)
  have hz : (a.val : ℤ) = (b.val : ℤ) + 8 * k := Int.cast_injective (α := ℂ) (by push_cast; linear_combination 8 * hq)
  exact (ZMod.val_injective 8) (by have := a.val_lt; have := b.val_lt; omega)

lemma sqrt2_sq_eq_two : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
lemma sqrt2_mul_cexp_brown_one :
    (Real.sqrt 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((1 : ZMod 8).val : ℝ) / 8)) = 1 + Complex.I := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (((1 : ZMod 8).val : ℝ) / 8) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    rw [show (1 : ZMod 8).val = 1 from rfl]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by simpa [sq] using sqrt2_sq_eq_two
  push_cast; linear_combination (1 / 2 + 1 / 2 * Complex.I) * hsq
lemma sqrt2_mul_cexp_brown_seven :
    (Real.sqrt 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((7 : ZMod 8).val : ℝ) / 8)) = 1 - Complex.I := by
  have hper : Complex.exp (2 * Real.pi * Complex.I * (((7 : ZMod 8).val : ℝ) / 8)) =
      Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, by rw [show (7 : ZMod 8).val = 7 from rfl]; push_cast; ring⟩
  rw [hper, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by simpa [sq] using sqrt2_sq_eq_two
  push_cast; linear_combination (1 / 2 - 1 / 2 * Complex.I) * hsq
lemma cexp_brown_four : Complex.exp (2 * Real.pi * Complex.I * (((4 : ZMod 8).val : ℝ) / 8)) = -1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (((4 : ZMod 8).val : ℝ) / 8) = Real.pi * Complex.I by
    rw [show (4 : ZMod 8).val = 4 from rfl]; push_cast; ring, Complex.exp_pi_mul_I]

/-! ## Part 2: Nondegenerate `ℤ₄`-Quadratic Enhancements, Isometries, and Orthogonal Direct Sums -/

/-- A nondegenerate `ℤ₄`-valued quadratic enhancement `(B, q)` on `Fin n → ZMod 2`. -/
structure QuadZ4 (n : ℕ) where
  B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2
  q : (Fin n → ZMod 2) → ZMod 4
  B_add_left : ∀ x y z, B (x + y) z = B x z + B y z
  B_symm : ∀ x y, B x y = B y x
  B_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  q_add : ∀ x y, q (x + y) = q x + q y + 2 * lift24 (B x y)

namespace QuadZ4
variable {n : ℕ} (Q : QuadZ4 n)
lemma B_zero_left (y : Fin n → ZMod 2) : Q.B 0 y = 0 := by have h := Q.B_add_left 0 0 y; rw [zero_add] at h; linear_combination -h
lemma B_zero_right (x : Fin n → ZMod 2) : Q.B x 0 = 0 := by rw [Q.B_symm]; exact Q.B_zero_left x
lemma B_add_right (x y z : Fin n → ZMod 2) : Q.B x (y + z) = Q.B x y + Q.B x z := by rw [Q.B_symm, Q.B_add_left, Q.B_symm y x, Q.B_symm z x]
lemma B_smul_left (c : ZMod 2) (x y : Fin n → ZMod 2) : Q.B (c • x) y = c * Q.B x y := by rcases zmod2_cases c with rfl | rfl <;> simp [Q.B_zero_left]
lemma B_smul_right (c : ZMod 2) (x y : Fin n → ZMod 2) : Q.B x (c • y) = c * Q.B x y := by rw [Q.B_symm, Q.B_smul_left, Q.B_symm]
lemma q_zero : Q.q 0 = 0 := by have h := Q.q_add 0 0; rw [zero_add, Q.B_zero_left, lift24_zero, mul_zero, add_zero] at h; linear_combination -h
lemma q_smul (c : ZMod 2) (x : Fin n → ZMod 2) : Q.q (c • x) = lift24 c * Q.q x := by rcases zmod2_cases c with rfl | rfl <;> simp [Q.q_zero]
lemma two_mul_q_add_B_self (x : Fin n → ZMod 2) : 2 * Q.q x + 2 * lift24 (Q.B x x) = 0 := by
  have hxx : x + x = 0 := by ext i; change x i + x i = 0; rcases zmod2_cases (x i) with h | h <;> (rw [h]; decide)
  have h := Q.q_add x x; rw [hxx, Q.q_zero, ← two_mul] at h; exact h.symm
lemma q_eq_one_or_three {x : Fin n → ZMod 2} (h : Q.B x x = 1) : Q.q x = 1 ∨ Q.q x = 3 := by
  have h2 := Q.two_mul_q_add_B_self x; rw [h] at h2
  rcases zmod4_cases (Q.q x) with ha | ha | ha | ha <;> rw [ha] at h2 <;> first | (left; exact ha) | (right; exact ha) | exact absurd h2 (by decide)
lemma q_eq_zero_or_two {x : Fin n → ZMod 2} (h : Q.B x x = 0) : Q.q x = 0 ∨ Q.q x = 2 := by
  have h2 := Q.two_mul_q_add_B_self x; rw [h] at h2
  rcases zmod4_cases (Q.q x) with ha | ha | ha | ha <;> rw [ha] at h2 <;> first | (left; exact ha) | (right; exact ha) | exact absurd h2 (by decide)
/-- The Brown–Kervaire Gauss sum `∑ x, i ^ (q x).val`. -/
def brownSum : ℂ := ∑ x : Fin n → ZMod 2, Complex.I ^ (Q.q x).val
end QuadZ4

abbrev brownSum {n : ℕ} (Q : QuadZ4 n) : ℂ := Q.brownSum

/-- Isometry between two nondegenerate `ℤ₄`-quadratic spaces. -/
structure QuadZ4Equiv {m n : ℕ} (Q₁ : QuadZ4 m) (Q₂ : QuadZ4 n) where
  toLinearEquiv : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)
  map_q : ∀ x, Q₂.q (toLinearEquiv x) = Q₁.q x

namespace QuadZ4Equiv
def refl {n : ℕ} (Q : QuadZ4 n) : QuadZ4Equiv Q Q := ⟨LinearEquiv.refl (ZMod 2) _, fun _ => rfl⟩
def trans {m n k : ℕ} {Q₁ : QuadZ4 m} {Q₂ : QuadZ4 n} {Q₃ : QuadZ4 k}
    (e₁ : QuadZ4Equiv Q₁ Q₂) (e₂ : QuadZ4Equiv Q₂ Q₃) : QuadZ4Equiv Q₁ Q₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun x => by simp [e₁.map_q, e₂.map_q]⟩
lemma map_B {m n : ℕ} {Q₁ : QuadZ4 m} {Q₂ : QuadZ4 n} (e : QuadZ4Equiv Q₁ Q₂) (x y : Fin m → ZMod 2) :
    Q₂.B (e.toLinearEquiv x) (e.toLinearEquiv y) = Q₁.B x y := by
  apply two_mul_lift24_inj; have h1 := Q₂.q_add (e.toLinearEquiv x) (e.toLinearEquiv y)
  rw [← map_add, e.map_q, e.map_q, e.map_q, Q₁.q_add] at h1; exact add_left_cancel h1.symm
lemma dim_eq {m n : ℕ} {Q₁ : QuadZ4 m} {Q₂ : QuadZ4 n} (e : QuadZ4Equiv Q₁ Q₂) : m = n := by
  have h := Fintype.card_congr e.toLinearEquiv.toEquiv
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
lemma brownSum_eq {m n : ℕ} {Q₁ : QuadZ4 m} {Q₂ : QuadZ4 n} (e : QuadZ4Equiv Q₁ Q₂) : brownSum Q₁ = brownSum Q₂ := by
  simp only [brownSum, QuadZ4.brownSum]; rw [← e.toLinearEquiv.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun x _ => by change _ = Complex.I ^ (Q₂.q (e.toLinearEquiv x)).val; rw [e.map_q]
end QuadZ4Equiv

/-- Linear equivalence splitting `Fin (m + k) → ZMod 2` into `(Fin m → ZMod 2) × (Fin k → ZMod 2)`. -/
def sumVecLinearEquiv (m k : ℕ) : (Fin (m + k) → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) × (Fin k → ZMod 2) where
  toFun z := (fun i => z (finSumFinEquiv (Sum.inl i)), fun j => z (finSumFinEquiv (Sum.inr j)))
  invFun p t := match finSumFinEquiv.symm t with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext t; dsimp only; rcases h : finSumFinEquiv.symm t with i | j <;> (dsimp only; rw [finSumFinEquiv.symm_apply_eq.mp h])
  right_inv p := by ext i <;> simp

/-- Orthogonal direct sum `Q₁ ⊕ Q₂` on `Fin (m + k) → ZMod 2`. -/
def QuadZ4.orthSum {m k : ℕ} (Q₁ : QuadZ4 m) (Q₂ : QuadZ4 k) : QuadZ4 (m + k) where
  B z w := Q₁.B (sumVecLinearEquiv m k z).1 (sumVecLinearEquiv m k w).1 + Q₂.B (sumVecLinearEquiv m k z).2 (sumVecLinearEquiv m k w).2
  q z := Q₁.q (sumVecLinearEquiv m k z).1 + Q₂.q (sumVecLinearEquiv m k z).2
  B_add_left x y z := by simp only [map_add, Prod.fst_add, Prod.snd_add, Q₁.B_add_left, Q₂.B_add_left]; ring
  B_symm x y := by rw [Q₁.B_symm, Q₂.B_symm]
  B_nondeg z hz := by
    apply (sumVecLinearEquiv m k).injective; rw [map_zero]; ext i
    · exact congrFun (Q₁.B_nondeg _ fun y => by simpa [Q₂.B_zero_right] using hz ((sumVecLinearEquiv m k).symm (y, 0))) i
    · exact congrFun (Q₂.B_nondeg _ fun y => by simpa [Q₁.B_zero_right] using hz ((sumVecLinearEquiv m k).symm (0, y))) i
  q_add x y := by simp only [map_add, Prod.fst_add, Prod.snd_add, Q₁.q_add, Q₂.q_add, two_mul_lift24_add]; ring

theorem brownSum_orthSum {m k : ℕ} (Q₁ : QuadZ4 m) (Q₂ : QuadZ4 k) :
    brownSum (Q₁.orthSum Q₂) = brownSum Q₁ * brownSum Q₂ := by
  simp only [brownSum, QuadZ4.brownSum, QuadZ4.orthSum]
  rw [← (sumVecLinearEquiv m k).symm.toEquiv.sum_comp]
  simp only [LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]; simp_rw [complex_I_pow_zmod4_add, ← Finset.mul_sum, ← Finset.sum_mul]

def QuadZ4Equiv.orthSumCongr {m₁ n₁ m₂ n₂ : ℕ} {Q₁ : QuadZ4 m₁} {Q₁' : QuadZ4 n₁} {Q₂ : QuadZ4 m₂} {Q₂' : QuadZ4 n₂}
    (e₁ : QuadZ4Equiv Q₁ Q₁') (e₂ : QuadZ4Equiv Q₂ Q₂') : QuadZ4Equiv (Q₁.orthSum Q₂) (Q₁'.orthSum Q₂') where
  toLinearEquiv := (sumVecLinearEquiv m₁ m₂).trans ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans (sumVecLinearEquiv n₁ n₂).symm)
  map_q z := by simp only [QuadZ4.orthSum, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, e₁.map_q, e₂.map_q]

/-! ## Part 3: Atomic Blocks (`P_+`, `P_-`, `H_0`, `H_1`) and Orthogonal Classification -/

def emptyQuad : QuadZ4 0 :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ _ _ => by simp, fun _ _ => rfl, fun x _ => Subsingleton.elim x 0, fun _ _ => by simp⟩

/-- 1D `Pin⁻` generator `P_+` (`ℝℙ²` with `q(1) = +1 ∈ ZMod 4`, `β = 1`). -/
def rp2QuadPlus : QuadZ4 1 :=
  ⟨fun x y => x 0 * y 0, fun x => lift24 (x 0), fun _ _ _ => by simp [add_mul], fun _ _ => mul_comm _ _,
    fun x hx => by ext i; fin_cases i; simpa using hx (fun _ => 1), fun x y => by simpa [Pi.add_apply] using lift24_add (x 0) (y 0)⟩

/-- 1D `Pin⁻` generator `P_-` (`ℝℙ²` with `q(1) = -1 = 3 ∈ ZMod 4`, `β = 7`). -/
def rp2QuadMinus : QuadZ4 1 :=
  ⟨fun x y => x 0 * y 0, fun x => 3 * lift24 (x 0), fun _ _ _ => by simp [add_mul], fun _ _ => mul_comm _ _,
    fun x hx => by ext i; fin_cases i; simpa using hx (fun _ => 1),
    fun x y => by simp only [Pi.add_apply]; rcases zmod2_cases (x 0) with hx | hx <;> rcases zmod2_cases (y 0) with hy | hy <;> rw [hx, hy] <;> decide⟩

/-- 2D even hyperbolic block `H_0` (`Arf = 0`, `β = 0`). -/
def hypEvenQuad : QuadZ4 2 :=
  ⟨fun x y => x 0 * y 1 + x 1 * y 0, fun x => 2 * lift24 (x 0 * x 1),
    fun _ _ _ => by simp only [Pi.add_apply]; ring, fun _ _ => by ring,
    fun x hx => by ext i; fin_cases i <;> [simpa using hx ![0, 1]; simpa using hx ![1, 0]],
    fun x y => by
      simp only [Pi.add_apply]
      rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
      rcases zmod2_cases (y 0) with h2 | h2 <;> rcases zmod2_cases (y 1) with h3 | h3 <;> rw [h0, h1, h2, h3] <;> decide⟩

/-- 2D odd hyperbolic block `H_1` (`Arf = 1`, `β = 4`). -/
def hypOddQuad : QuadZ4 2 :=
  ⟨fun x y => x 0 * y 1 + x 1 * y 0, fun x => 2 * lift24 (x 0 * x 0 + x 0 * x 1 + x 1 * x 1),
    fun _ _ _ => by simp only [Pi.add_apply]; ring, fun _ _ => by ring,
    fun x hx => by ext i; fin_cases i <;> [simpa using hx ![0, 1]; simpa using hx ![1, 0]],
    fun x y => by
      simp only [Pi.add_apply]
      rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
      rcases zmod2_cases (y 0) with h2 | h2 <;> rcases zmod2_cases (y 1) with h3 | h3 <;> rw [h0, h1, h2, h3] <;> decide⟩

private def fin2PairEquiv : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
  ⟨fun x => (x 0, x 1), fun p => ![p.1, p.2], fun x => by ext i; fin_cases i <;> rfl, fun p => by ext <;> rfl⟩

lemma brownSum_rp2QuadPlus : brownSum rp2QuadPlus = 1 + Complex.I := by
  simp only [brownSum, QuadZ4.brownSum, rp2QuadPlus]; rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, sum_zmod2]
  change Complex.I ^ 0 + Complex.I ^ 1 = 1 + Complex.I; simp
lemma brownSum_rp2QuadMinus : brownSum rp2QuadMinus = 1 - Complex.I := by
  simp only [brownSum, QuadZ4.brownSum, rp2QuadMinus]; rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, sum_zmod2]
  change Complex.I ^ 0 + Complex.I ^ 3 = 1 - Complex.I; simp [pow_succ]; ring
lemma brownSum_hypEvenQuad : brownSum hypEvenQuad = 2 := by
  simp only [brownSum, QuadZ4.brownSum, hypEvenQuad]
  rw [← fin2PairEquiv.symm.sum_comp, Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  change (Complex.I ^ 0 + Complex.I ^ 0) + (Complex.I ^ 0 + Complex.I ^ 2) = 2; simp [Complex.I_sq]; norm_num
lemma brownSum_hypOddQuad : brownSum hypOddQuad = -2 := by
  simp only [brownSum, QuadZ4.brownSum, hypOddQuad]
  rw [← fin2PairEquiv.symm.sum_comp, Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  change (Complex.I ^ 0 + Complex.I ^ 2) + (Complex.I ^ 2 + Complex.I ^ 2) = -2; simp [Complex.I_sq]; norm_num

/-- The four atomic indecomposable blocks of nondegenerate `ℤ₄`-quadratic spaces over `𝔽₂`. -/
inductive QuadZ4Block where | pPlus | pMinus | hEven | hOdd deriving DecidableEq

namespace QuadZ4Block
abbrev dim : QuadZ4Block → ℕ | pPlus => 1 | pMinus => 1 | hEven => 2 | hOdd => 2
def toQuad : (b : QuadZ4Block) → QuadZ4 b.dim
  | pPlus => rp2QuadPlus | pMinus => rp2QuadMinus | hEven => hypEvenQuad | hOdd => hypOddQuad
def beta : QuadZ4Block → ZMod 8 | pPlus => 1 | pMinus => 7 | hEven => 0 | hOdd => 4

lemma brownSum_toQuad (b : QuadZ4Block) :
    brownSum b.toQuad = (Real.sqrt 2 : ℂ) ^ b.dim * Complex.exp (2 * Real.pi * Complex.I * ((b.beta.val : ℝ) / 8)) := by
  cases b with
  | pPlus => simpa [dim, toQuad, beta, brownSum_rp2QuadPlus] using sqrt2_mul_cexp_brown_one.symm
  | pMinus => simpa [dim, toQuad, beta, brownSum_rp2QuadMinus] using sqrt2_mul_cexp_brown_seven.symm
  | hEven => simp [dim, toQuad, beta, brownSum_hypEvenQuad, sqrt2_sq_eq_two]
  | hOdd => simp only [dim, toQuad, beta, brownSum_hypOddQuad, sqrt2_sq_eq_two, cexp_brown_four]; norm_num

lemma beta_parity (b : QuadZ4Block) : b.beta.val % 2 = b.dim % 2 := by cases b <;> decide
end QuadZ4Block

def blockListDim : List QuadZ4Block → ℕ | [] => 0 | b :: bs => b.dim + blockListDim bs
def blockListQuad : (L : List QuadZ4Block) → QuadZ4 (blockListDim L)
  | [] => emptyQuad | b :: bs => b.toQuad.orthSum (blockListQuad bs)

lemma brownSum_blockListQuad (L : List QuadZ4Block) :
    brownSum (blockListQuad L) = (Real.sqrt 2 : ℂ) ^ (blockListDim L) *
      Complex.exp (2 * Real.pi * Complex.I * (((L.map QuadZ4Block.beta).sum.val : ℝ) / 8)) := by
  induction L with
  | nil =>
    change (∑ _x : Fin 0 → ZMod 2, Complex.I ^ 0) = (Real.sqrt 2 : ℂ) ^ 0 * Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod 8).val : ℝ) / 8))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique]; simp
  | cons b bs ih =>
    simp only [blockListDim, blockListQuad, List.map_cons, List.sum_cons, brownSum_orthSum, b.brownSum_toQuad, ih, pow_add, cexp_brown_add]; ring

private lemma zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; change x i + x i = 0; rcases zmod2_cases (x i) with h | h <;> (rw [h]; decide)

private lemma exists_fin_equiv {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ (m : ℕ), Nonempty (W ≃ₗ[ZMod 2] (Fin m → ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) W
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) W) := Fintype.ofFinite _
  exact ⟨Fintype.card _, ⟨(b.reindex (Fintype.equivFin _)).equivFun⟩⟩

private lemma dim_eq_add_of_prod_equiv {n k m : ℕ} (e : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin m → ZMod 2)) : n = k + m := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_add] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h

private def restrictQuad {n m : ℕ} (Q : QuadZ4 n) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (eW : W ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (hnd : ∀ w : W, (∀ w' : W, Q.B w.1 w'.1 = 0) → w.1 = 0) : QuadZ4 m :=
  ⟨fun x y => Q.B (eW.symm x).1 (eW.symm y).1, fun x => Q.q (eW.symm x).1,
    fun _ _ _ => by simp [map_add, Q.B_add_left], fun _ _ => Q.B_symm _ _,
    fun x hx => by apply eW.symm.injective; rw [map_zero]; exact Subtype.ext (hnd (eW.symm x) fun w' => by simpa [eW.symm_apply_apply] using hx (eW w')),
    fun _ _ => by simp [map_add, Q.q_add]⟩

private lemma split_diag_block {n : ℕ} (Q : QuadZ4 n) {v : Fin n → ZMod 2} (hv : Q.B v v = 1) :
    ∃ (b : QuadZ4Block) (m : ℕ) (Q' : QuadZ4 m), (b = .pPlus ∨ b = .pMinus) ∧ m < n ∧ Nonempty (QuadZ4Equiv Q (b.toQuad.orthSum Q')) := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ⟨⟨fun x => Q.B v x, Q.B_add_right v⟩, fun c x => by simp [Q.B_smul_right]⟩
  let W := LinearMap.ker φ
  let eSplit : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) × W :=
    { toFun := fun x => (fun _ => Q.B v x, ⟨x + Q.B v x • v, by
        simp only [W, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Q.B_add_right, Q.B_smul_right, hv, mul_one]
        rcases zmod2_cases (Q.B v x) with h | h <;> rw [h] <;> decide⟩)
      invFun := fun p => p.1 0 • v + p.2.1
      map_add' := fun x y => Prod.ext (funext fun _ => Q.B_add_right v x y)
        (Subtype.ext (by change x + y + Q.B v (x + y) • v = (x + Q.B v x • v) + (y + Q.B v y • v); rw [Q.B_add_right, add_smul]; abel))
      map_smul' := fun c x => Prod.ext (funext fun _ => Q.B_smul_right c v x)
        (Subtype.ext (by change c • x + Q.B v (c • x) • v = c • (x + Q.B v x • v); rw [Q.B_smul_right, smul_add, smul_smul]))
      left_inv := fun x => by dsimp only; rw [add_comm x _, ← add_assoc, zmod2_vec_add_self, zero_add]
      right_inv := fun ⟨c, w⟩ => by
        have hw : Q.B v w.1 = 0 := LinearMap.mem_ker.mp w.2
        refine Prod.ext (funext fun i => by fin_cases i; simp [Q.B_add_right, Q.B_smul_right, hv, hw]) (Subtype.ext ?_)
        change c 0 • v + w.1 + Q.B v (c 0 • v + w.1) • v = w.1
        rw [Q.B_add_right, Q.B_smul_right, hv, hw, mul_one, add_zero, add_comm (c 0 • v) w.1, add_assoc, zmod2_vec_add_self, add_zero] }
  obtain ⟨m, ⟨eW⟩⟩ := exists_fin_equiv W
  have hdim : n = 1 + m := dim_eq_add_of_prod_equiv (eSplit.trans ((LinearEquiv.refl (ZMod 2) _).prodCongr eW)).toEquiv
  have hrecon : ∀ x : Fin n → ZMod 2, x = Q.B v x • v + (eSplit x).2.1 := fun x => (eSplit.symm_apply_apply x).symm
  let Q' : QuadZ4 m := restrictQuad Q W eW fun w hw => Q.B_nondeg w.1 fun y => by
    have hwv : Q.B v w.1 = 0 := LinearMap.mem_ker.mp w.2
    conv_lhs => rw [hrecon y]
    rw [Q.B_add_right, Q.B_smul_right, Q.B_symm w.1 v, hwv, mul_zero, zero_add, hw (eSplit y).2]
  have hmap : ∀ x : Fin n → ZMod 2, Q.q x = lift24 (Q.B v x) * Q.q v + Q.q (eSplit x).2.1 := fun x => by
    have hw : Q.B v (eSplit x).2.1 = 0 := LinearMap.mem_ker.mp (eSplit x).2.2
    conv_lhs => rw [hrecon x]
    rw [Q.q_add, Q.q_smul, Q.B_smul_left, hw, mul_zero, lift24_zero, mul_zero, add_zero]
  let eTot : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin (1 + m) → ZMod 2) :=
    eSplit.trans (((LinearEquiv.refl (ZMod 2) _).prodCongr eW).trans (sumVecLinearEquiv 1 m).symm)
  have heTot : ∀ x, sumVecLinearEquiv 1 m (eTot x) = ((eSplit x).1, eW (eSplit x).2) := fun x => by
    simp [eTot, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  rcases Q.q_eq_one_or_three hv with hqv | hqv
  · refine ⟨.pPlus, m, Q', Or.inl rfl, by omega, ⟨⟨eTot, fun x => ?_⟩⟩⟩
    change rp2QuadPlus.q (sumVecLinearEquiv 1 m (eTot x)).1 + Q'.q (sumVecLinearEquiv 1 m (eTot x)).2 = Q.q x
    rw [heTot x]; simp only [rp2QuadPlus, Q', restrictQuad, eW.symm_apply_apply, hmap x, hqv, mul_one]; rfl
  · refine ⟨.pMinus, m, Q', Or.inr rfl, by omega, ⟨⟨eTot, fun x => ?_⟩⟩⟩
    change rp2QuadMinus.q (sumVecLinearEquiv 1 m (eTot x)).1 + Q'.q (sumVecLinearEquiv 1 m (eTot x)).2 = Q.q x
    rw [heTot x]; simp only [rp2QuadMinus, Q', restrictQuad, eW.symm_apply_apply, hmap x, hqv, mul_comm]; rfl

private lemma split_symp_block {n : ℕ} (hn : 0 < n) (Q : QuadZ4 n) (hsymp : ∀ x, Q.B x x = 0) :
    ∃ (b : QuadZ4Block) (m : ℕ) (Q' : QuadZ4 m),
      (b = .hEven ∨ b = .hOdd) ∧ (∀ x, Q'.B x x = 0) ∧ m < n ∧ Nonempty (QuadZ4Equiv Q (b.toQuad.orthSum Q')) := by
  let u₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have hv₀_ex : ∃ v, Q.B u₀ v = 1 := by
    by_contra hall
    have h0 : u₀ = 0 := Q.B_nondeg u₀ fun y => (zmod2_cases (Q.B u₀ y)).elim id fun h => absurd ⟨y, h⟩ hall
    have := congrFun h0 ⟨0, hn⟩; simp [u₀] at this
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hpair : ∃ u v : Fin n → ZMod 2, Q.B u v = 1 ∧ ((Q.q u = 0 ∧ Q.q v = 0) ∨ (Q.q u = 2 ∧ Q.q v = 2)) := by
    rcases Q.q_eq_zero_or_two (hsymp u₀) with hu | hu <;> rcases Q.q_eq_zero_or_two (hsymp v₀) with hv | hv
    · exact ⟨u₀, v₀, hv₀, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨u₀, u₀ + v₀, by rw [Q.B_add_right, hsymp, hv₀, zero_add], Or.inl ⟨hu, by rw [Q.q_add, hu, hv, hv₀]; decide⟩⟩
    · exact ⟨v₀, u₀ + v₀, by rw [Q.B_add_right, Q.B_symm, hv₀, hsymp, add_zero], Or.inl ⟨hv, by rw [Q.q_add, hu, hv, hv₀]; decide⟩⟩
    · exact ⟨u₀, v₀, hv₀, Or.inr ⟨hu, hv⟩⟩
  obtain ⟨u, v, huv, hquv⟩ := hpair
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    ⟨⟨fun x => (Q.B v x, Q.B u x), fun x y => Prod.ext (Q.B_add_right v x y) (Q.B_add_right u x y)⟩,
      fun c x => Prod.ext (Q.B_smul_right c v x) (Q.B_smul_right c u x)⟩
  let W := LinearMap.ker φ
  have hker_iff : ∀ w : W, Q.B v w.1 = 0 ∧ Q.B u w.1 = 0 := fun w => Prod.mk.inj (LinearMap.mem_ker.mp w.2)
  let eSplit : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) × W :=
    { toFun := fun x => (![Q.B v x, Q.B u x], ⟨x + Q.B v x • u + Q.B u x • v, LinearMap.mem_ker.mpr (Prod.ext
        (by change Q.B v (x + Q.B v x • u + Q.B u x • v) = 0
            rw [Q.B_add_right, Q.B_add_right, Q.B_smul_right, Q.B_smul_right, Q.B_symm v u, huv, hsymp, mul_one, mul_zero, add_zero]
            rcases zmod2_cases (Q.B v x) with h | h <;> rw [h] <;> decide)
        (by change Q.B u (x + Q.B v x • u + Q.B u x • v) = 0
            rw [Q.B_add_right, Q.B_add_right, Q.B_smul_right, Q.B_smul_right, huv, hsymp, mul_one, mul_zero, add_zero]
            rcases zmod2_cases (Q.B u x) with h | h <;> rw [h] <;> decide))⟩)
      invFun := fun p => p.1 0 • u + p.1 1 • v + p.2.1
      map_add' := fun x y => Prod.ext (by ext i; fin_cases i <;> simp [Q.B_add_right])
        (Subtype.ext (by change x + y + Q.B v (x + y) • u + Q.B u (x + y) • v = (x + Q.B v x • u + Q.B u x • v) + (y + Q.B v y • u + Q.B u y • v); rw [Q.B_add_right, Q.B_add_right, add_smul, add_smul]; abel))
      map_smul' := fun c x => Prod.ext (by ext i; fin_cases i <;> simp [Q.B_smul_right])
        (Subtype.ext (by change c • x + Q.B v (c • x) • u + Q.B u (c • x) • v = c • (x + Q.B v x • u + Q.B u x • v); rw [Q.B_smul_right, Q.B_smul_right, smul_add, smul_add, smul_smul, smul_smul]))
      left_inv := fun x => by
        change ![Q.B v x, Q.B u x] 0 • u + ![Q.B v x, Q.B u x] 1 • v + (x + Q.B v x • u + Q.B u x • v) = x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : Q.B v x • u + Q.B u x • v + (x + Q.B v x • u + Q.B u x • v) = x + (Q.B v x • u + Q.B v x • u) + (Q.B u x • v + Q.B u x • v) := by abel
        rw [h1, zmod2_vec_add_self, zmod2_vec_add_self, add_zero, add_zero]
      right_inv := fun ⟨c, w⟩ => by
        obtain ⟨hwv, hwu⟩ := hker_iff w
        refine Prod.ext (by ext i; fin_cases i <;> simp [Q.B_add_right, Q.B_smul_right, Q.B_symm v u, huv, hsymp, hwv, hwu]) (Subtype.ext ?_)
        change c 0 • u + c 1 • v + w.1 + Q.B v (c 0 • u + c 1 • v + w.1) • u + Q.B u (c 0 • u + c 1 • v + w.1) • v = w.1
        simp only [Q.B_add_right, Q.B_smul_right, Q.B_symm v u, huv, hsymp, hwv, hwu, mul_one, mul_zero, add_zero, zero_add]
        have h1 : c 0 • u + c 1 • v + w.1 + c 0 • u + c 1 • v = w.1 + (c 0 • u + c 0 • u) + (c 1 • v + c 1 • v) := by abel
        rw [h1, zmod2_vec_add_self, zmod2_vec_add_self, add_zero, add_zero] }
  obtain ⟨m, ⟨eW⟩⟩ := exists_fin_equiv W
  have hdim : n = 2 + m := dim_eq_add_of_prod_equiv (eSplit.trans ((LinearEquiv.refl (ZMod 2) _).prodCongr eW)).toEquiv
  have hrecon : ∀ x : Fin n → ZMod 2, x = Q.B v x • u + Q.B u x • v + (eSplit x).2.1 := fun x =>
    (eSplit.symm_apply_apply x).symm
  let Q' : QuadZ4 m := restrictQuad Q W eW fun w hw => Q.B_nondeg w.1 fun y => by
    obtain ⟨hwv, hwu⟩ := hker_iff w
    conv_lhs => rw [hrecon y]
    rw [Q.B_add_right, Q.B_add_right, Q.B_smul_right, Q.B_smul_right, Q.B_symm w.1 u, Q.B_symm w.1 v,
      hwu, hwv, mul_zero, mul_zero, add_zero, zero_add, hw (eSplit y).2]
  have hq_decomp : ∀ x : Fin n → ZMod 2,
      Q.q x = lift24 (Q.B v x) * Q.q u + lift24 (Q.B u x) * Q.q v + 2 * lift24 (Q.B v x * Q.B u x) + Q.q (eSplit x).2.1 := fun x => by
    obtain ⟨hwv, hwu⟩ := hker_iff (eSplit x).2
    conv_lhs => rw [hrecon x]
    rw [Q.q_add, Q.q_add, Q.q_smul, Q.q_smul, Q.B_smul_left, Q.B_smul_right, huv, mul_one,
      Q.B_add_left, Q.B_smul_left, Q.B_smul_left, hwu, hwv, mul_zero, mul_zero, add_zero, lift24_zero, mul_zero, add_zero]
  let eTot : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 + m) → ZMod 2) :=
    eSplit.trans (((LinearEquiv.refl (ZMod 2) _).prodCongr eW).trans (sumVecLinearEquiv 2 m).symm)
  have heTot : ∀ x, sumVecLinearEquiv 2 m (eTot x) = ((eSplit x).1, eW (eSplit x).2) := fun x => by
    simp [eTot, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  rcases hquv with ⟨hqu, hqv⟩ | ⟨hqu, hqv⟩
  · refine ⟨.hEven, m, Q', Or.inl rfl, fun _ => hsymp _, by omega, ⟨⟨eTot, fun x => ?_⟩⟩⟩
    change hypEvenQuad.q (sumVecLinearEquiv 2 m (eTot x)).1 + Q'.q (sumVecLinearEquiv 2 m (eTot x)).2 = Q.q x
    rw [heTot x]; simp only [hypEvenQuad, Q', restrictQuad, eW.symm_apply_apply, hq_decomp x, hqu, hqv]; simp [eSplit]
  · refine ⟨.hOdd, m, Q', Or.inr rfl, fun _ => hsymp _, by omega, ⟨⟨eTot, fun x => ?_⟩⟩⟩
    change hypOddQuad.q (sumVecLinearEquiv 2 m (eTot x)).1 + Q'.q (sumVecLinearEquiv 2 m (eTot x)).2 = Q.q x
    rw [heTot x]; simp only [hypOddQuad, Q', restrictQuad, eW.symm_apply_apply, hq_decomp x, hqu, hqv]
    dsimp only [eSplit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1
    rcases zmod2_cases (Q.B v x) with ha | ha <;> rcases zmod2_cases (Q.B u x) with hb | hb <;> rw [ha, hb] <;> decide

/-- **Classification of Nondegenerate `ℤ₄`-Quadratic Spaces over `𝔽₂`:**
Every `Q : QuadZ4 n` is isometric to an orthogonal direct sum of blocks from `{P_+, P_-, H_0, H_1}`. -/
theorem exists_block_decomposition {n : ℕ} (Q : QuadZ4 n) :
    ∃ L : List QuadZ4Block, Nonempty (QuadZ4Equiv Q (blockListQuad L)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[], ⟨⟨LinearEquiv.refl (ZMod 2) _, fun x => by rw [Subsingleton.elim x 0, Q.q_zero]; rfl⟩⟩⟩
    | succ k =>
      by_cases hodd : ∃ v : Fin (k + 1) → ZMod 2, Q.B v v = 1
      · obtain ⟨v, hv⟩ := hodd; obtain ⟨b, m, Q', _, hm_lt, ⟨e₁⟩⟩ := split_diag_block Q hv
        obtain ⟨L, ⟨e₂⟩⟩ := ih m hm_lt Q'; exact ⟨b :: L, ⟨e₁.trans ((QuadZ4Equiv.refl b.toQuad).orthSumCongr e₂)⟩⟩
      · have hsymp : ∀ x, Q.B x x = 0 := fun x => (zmod2_cases (Q.B x x)).elim id fun h => absurd ⟨x, h⟩ hodd
        obtain ⟨b, m, Q', _, _, hm_lt, ⟨e₁⟩⟩ := split_symp_block (Nat.succ_pos k) Q hsymp
        obtain ⟨L, ⟨e₂⟩⟩ := ih m hm_lt Q'; exact ⟨b :: L, ⟨e₁.trans ((QuadZ4Equiv.refl b.toQuad).orthSumCongr e₂)⟩⟩

/-- **Classification of Symplectic `ℤ₄`-Quadratic Spaces:**
If `∀ x, Q.B x x = 0`, then `Q` decomposes purely into hyperbolic blocks `H_0` and `H_1`. -/
theorem exists_symplectic_block_decomposition {n : ℕ} (Q : QuadZ4 n) (hsymp : ∀ x, Q.B x x = 0) :
    ∃ L : List QuadZ4Block, (∀ b ∈ L, b = .hEven ∨ b = .hOdd) ∧ Nonempty (QuadZ4Equiv Q (blockListQuad L)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[], fun _ h => by simp at h, ⟨⟨LinearEquiv.refl (ZMod 2) _, fun x => by rw [Subsingleton.elim x 0, Q.q_zero]; rfl⟩⟩⟩
    | succ k =>
      obtain ⟨b, m, Q', hb, hQ'_symp, hm_lt, ⟨e₁⟩⟩ := split_symp_block (Nat.succ_pos k) Q hsymp
      obtain ⟨L, hL, ⟨e₂⟩⟩ := ih m hm_lt Q' hQ'_symp
      exact ⟨b :: L, fun c hc => (List.mem_cons.mp hc).elim (· ▸ hb) (hL c), ⟨e₁.trans ((QuadZ4Equiv.refl b.toQuad).orthSumCongr e₂)⟩⟩

/-! ## Part 4: Brown's Theorem, Additivity, Parity, and Symplectic Restriction -/

/-- **Brown's Theorem (Existence & Uniqueness):**
For every nondegenerate `Q : QuadZ4 n`, there exists a unique `β : ZMod 8` such that
`brownSum Q = (√2)^n * exp(2πi β / 8)`. -/
theorem existsUnique_brownKervaire {n : ℕ} (Q : QuadZ4 n) :
    ∃! β : ZMod 8, brownSum Q = (Real.sqrt 2 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * ((β.val : ℝ) / 8)) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_block_decomposition Q
  refine ⟨(L.map QuadZ4Block.beta).sum, by rw [e.brownSum_eq, brownSum_blockListQuad, e.dim_eq], ?_⟩
  intro β hβ
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have heq : brownSum Q = (Real.sqrt 2 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * (((L.map QuadZ4Block.beta).sum.val : ℝ) / 8)) := by
    rw [e.brownSum_eq, brownSum_blockListQuad, e.dim_eq]
  exact cexp_brown_inj (mul_left_cancel₀ hsqrt_ne (hβ.symm.trans heq))

/-- The Brown–Kervaire `ℤ₈` invariant `β(Q) ∈ ZMod 8`. -/
def brownKervaire {n : ℕ} (Q : QuadZ4 n) : ZMod 8 := Classical.choose (existsUnique_brownKervaire Q).exists
theorem brownSum_eq_brownKervaire {n : ℕ} (Q : QuadZ4 n) :
    brownSum Q = (Real.sqrt 2 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire Q).val : ℝ) / 8)) :=
  Classical.choose_spec (existsUnique_brownKervaire Q).exists
theorem brownKervaire_eq_of_brownSum {n : ℕ} {Q : QuadZ4 n} {β : ZMod 8}
    (h : brownSum Q = (Real.sqrt 2 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * ((β.val : ℝ) / 8))) :
    brownKervaire Q = β := (existsUnique_brownKervaire Q).unique (brownSum_eq_brownKervaire Q) h
theorem brownKervaire_eq_of_equiv {m n : ℕ} {Q₁ : QuadZ4 m} {Q₂ : QuadZ4 n} (e : QuadZ4Equiv Q₁ Q₂) :
    brownKervaire Q₁ = brownKervaire Q₂ :=
  brownKervaire_eq_of_brownSum (by rw [e.brownSum_eq, brownSum_eq_brownKervaire Q₂, e.dim_eq])
/-- **Orthogonal Additivity:** `β(Q₁ ⊕ Q₂) = β(Q₁) + β(Q₂)` in `ZMod 8`. -/
theorem brownKervaire_orthSum {m k : ℕ} (Q₁ : QuadZ4 m) (Q₂ : QuadZ4 k) :
    brownKervaire (Q₁.orthSum Q₂) = brownKervaire Q₁ + brownKervaire Q₂ := by
  apply brownKervaire_eq_of_brownSum
  rw [brownSum_orthSum, brownSum_eq_brownKervaire Q₁, brownSum_eq_brownKervaire Q₂, pow_add, cexp_brown_add]; ring
theorem brownKervaire_rp2QuadPlus : brownKervaire rp2QuadPlus = 1 := brownKervaire_eq_of_brownSum (QuadZ4Block.brownSum_toQuad .pPlus)
theorem brownKervaire_rp2QuadMinus : brownKervaire rp2QuadMinus = 7 := brownKervaire_eq_of_brownSum (QuadZ4Block.brownSum_toQuad .pMinus)
theorem brownKervaire_hypEvenQuad : brownKervaire hypEvenQuad = 0 := brownKervaire_eq_of_brownSum (QuadZ4Block.brownSum_toQuad .hEven)
theorem brownKervaire_hypOddQuad : brownKervaire hypOddQuad = 4 := brownKervaire_eq_of_brownSum (QuadZ4Block.brownSum_toQuad .hOdd)

private lemma blockList_beta_parity (L : List QuadZ4Block) :
    (L.map QuadZ4Block.beta).sum.val % 2 = blockListDim L % 2 := by
  induction L with
  | nil => simp [blockListDim]
  | cons b bs ih =>
    simp only [blockListDim, List.map_cons, List.sum_cons]
    have hval : (b.beta + (bs.map QuadZ4Block.beta).sum).val = (b.beta.val + (bs.map QuadZ4Block.beta).sum.val) % 8 := ZMod.val_add _ _
    have hb := b.beta_parity; omega

/-- **Parity Theorem:** For every nondegenerate `Q : QuadZ4 n`, `β(Q) ≡ n (mod 2)`. -/
theorem brownKervaire_parity {n : ℕ} (Q : QuadZ4 n) : (brownKervaire Q).val % 2 = n % 2 := by
  obtain ⟨L, ⟨e⟩⟩ := exists_block_decomposition Q
  have hβ : brownKervaire Q = (L.map QuadZ4Block.beta).sum :=
    brownKervaire_eq_of_brownSum (by rw [e.brownSum_eq, brownSum_blockListQuad, e.dim_eq])
  rw [hβ, e.dim_eq]; exact blockList_beta_parity L

private lemma blockList_symplectic (L : List QuadZ4Block) (hL : ∀ b ∈ L, b = .hEven ∨ b = .hOdd) :
    Even (blockListDim L) ∧ ((L.map QuadZ4Block.beta).sum = 0 ∨ (L.map QuadZ4Block.beta).sum = 4) := by
  induction L with
  | nil => exact ⟨Even.zero, Or.inl rfl⟩
  | cons b bs ih =>
    have hb := hL b (List.mem_cons_self ..)
    obtain ⟨heven, hsum⟩ := ih fun c hc => hL c (List.mem_cons_of_mem b hc)
    simp only [blockListDim, List.map_cons, List.sum_cons]
    rcases hb with rfl | rfl
    · exact ⟨Even.add ⟨1, rfl⟩ heven, hsum.elim (fun h => Or.inl (by simp [QuadZ4Block.beta, h])) (fun h => Or.inr (by simp [QuadZ4Block.beta, h]))⟩
    · exact ⟨Even.add ⟨1, rfl⟩ heven, hsum.elim (fun h => Or.inr (by simp [QuadZ4Block.beta, h])) (fun h => Or.inl (by rw [h]; decide))⟩

/-- **Symplectic Mod-4 Restriction:** Whenever `∀ x, Q.B x x = 0`, `n` is even and `brownKervaire Q ∈ {0, 4}`. -/
theorem brownKervaire_symplectic {n : ℕ} (Q : QuadZ4 n) (hsymp : ∀ x, Q.B x x = 0) :
    Even n ∧ (brownKervaire Q = 0 ∨ brownKervaire Q = 4) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_symplectic_block_decomposition Q hsymp
  have hβ : brownKervaire Q = (L.map QuadZ4Block.beta).sum :=
    brownKervaire_eq_of_brownSum (by rw [e.brownSum_eq, brownSum_blockListQuad, e.dim_eq])
  rw [hβ, e.dim_eq]; exact blockList_symplectic L hL

/-! ## Part 5: Symplectic `ℤ₂`-Quadratic Refinements, Arf Invariant, and `Spin ↪ Pin⁻` Bridge -/

/-- A nondegenerate symplectic `ℤ₂`-quadratic refinement `(ω, q₂)` on `Fin (2 * g) → ZMod 2`. -/
structure SympQuadZ2 (g : ℕ) where
  ω : (Fin (2 * g) → ZMod 2) → (Fin (2 * g) → ZMod 2) → ZMod 2
  q₂ : (Fin (2 * g) → ZMod 2) → ZMod 2
  ω_add_left : ∀ x y z, ω (x + y) z = ω x z + ω y z
  ω_symm : ∀ x y, ω x y = ω y x
  ω_alt : ∀ x, ω x x = 0
  ω_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0
  q₂_add : ∀ x y, q₂ (x + y) = q₂ x + q₂ y + ω x y

/-- Canonical `Spin ↪ Pin⁻` embedding `q₂ ↦ 2 * lift(q₂)` into `QuadZ4 (2 * g)`. -/
def SympQuadZ2.toQuadZ4 {g : ℕ} (S : SympQuadZ2 g) : QuadZ4 (2 * g) :=
  ⟨S.ω, fun x => 2 * lift24 (S.q₂ x), S.ω_add_left, S.ω_symm, S.ω_nondeg,
    fun x y => by rw [S.q₂_add, two_mul_lift24_add, two_mul_lift24_add]⟩

lemma brownSum_toQuadZ4 {g : ℕ} (S : SympQuadZ2 g) :
    brownSum S.toQuadZ4 = ∑ x : Fin (2 * g) → ZMod 2, (-1 : ℂ) ^ (S.q₂ x).val := by
  simp only [brownSum, QuadZ4.brownSum, SympQuadZ2.toQuadZ4]
  exact Finset.sum_congr rfl fun x _ => complex_I_pow_two_mul_lift24 (S.q₂ x)

/-- Existence and uniqueness of the Arf `ℤ₂` invariant from `∑ x, (-1)^(q₂ x) = 2^g * (-1)^Arf`. -/
theorem existsUnique_arfInv {g : ℕ} (S : SympQuadZ2 g) :
    ∃! a : ZMod 2, (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (S.q₂ x).val) = (2 : ℤ) ^ g * (-1 : ℤ) ^ a.val := by
  have hsumC : (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℂ) ^ (S.q₂ x).val) =
      (2 : ℂ) ^ g * Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire S.toQuadZ4).val : ℝ) / 8)) := by
    rw [← brownSum_toQuadZ4, brownSum_eq_brownKervaire, pow_mul, sqrt2_sq_eq_two]
  have huniq : ∀ a b : ZMod 2, (2 : ℤ) ^ g * (-1 : ℤ) ^ a.val = (2 : ℤ) ^ g * (-1 : ℤ) ^ b.val → a = b := fun a b h => by
    have h1 := mul_left_cancel₀ (pow_ne_zero g (by norm_num : (2 : ℤ) ≠ 0)) h
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rfl
    · rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] at h1; norm_num at h1
    · rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] at h1; norm_num at h1
    · rfl
  rcases (brownKervaire_symplectic S.toQuadZ4 S.ω_alt).2 with h0 | h4
  · have hval : (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (S.q₂ x).val) = (2 : ℤ) ^ g * (-1 : ℤ) ^ (0 : ZMod 2).val :=
      Int.cast_injective (α := ℂ) (by push_cast; rw [hsumC, h0]; simp)
    exact ⟨0, hval, fun b hb => huniq b 0 (hb.symm.trans hval)⟩
  · have hval : (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (S.q₂ x).val) = (2 : ℤ) ^ g * (-1 : ℤ) ^ (1 : ZMod 2).val :=
      Int.cast_injective (α := ℂ) (by push_cast; rw [hsumC, h4, cexp_brown_four, show (1 : ZMod 2).val = 1 from rfl]; simp)
    exact ⟨1, hval, fun b hb => huniq b 1 (hb.symm.trans hval)⟩

/-- The Arf `ℤ₂` invariant `Arf(q₂) ∈ ZMod 2`. -/
def arfInv {g : ℕ} (S : SympQuadZ2 g) : ZMod 2 := Classical.choose (existsUnique_arfInv S).exists
theorem arfSum_eq {g : ℕ} (S : SympQuadZ2 g) :
    (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (S.q₂ x).val) = (2 : ℤ) ^ g * (-1 : ℤ) ^ (arfInv S).val :=
  Classical.choose_spec (existsUnique_arfInv S).exists
theorem arfInv_eq_of_sum {g : ℕ} {S : SympQuadZ2 g} {a : ZMod 2}
    (h : (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (S.q₂ x).val) = (2 : ℤ) ^ g * (-1 : ℤ) ^ a.val) :
    arfInv S = a := (existsUnique_arfInv S).unique (arfSum_eq S) h

/-- **Exact `Spin ↪ Pin⁻` Bridge:** `β(2 · lift(q₂)) = 4 · Arf(q₂)` in `ZMod 8`. -/
theorem brownKervaire_toQuadZ4 {g : ℕ} (S : SympQuadZ2 g) :
    brownKervaire S.toQuadZ4 = 4 * lift28 (arfInv S) := by
  apply brownKervaire_eq_of_brownSum
  rw [brownSum_toQuadZ4, pow_mul, sqrt2_sq_eq_two]
  have hcast : (∑ x : Fin (2 * g) → ZMod 2, (-1 : ℂ) ^ (S.q₂ x).val) =
      (2 : ℂ) ^ g * (-1 : ℂ) ^ (arfInv S).val := by exact_mod_cast arfSum_eq S
  rw [hcast]; congr 1
  rcases zmod2_cases (arfInv S) with h | h <;> rw [h]
  · change (-1 : ℂ) ^ 0 = Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod 8).val : ℝ) / 8)); simp
  · change (-1 : ℂ) ^ 1 = Complex.exp (2 * Real.pi * Complex.I * (((4 : ZMod 8).val : ℝ) / 8))
    rw [cexp_brown_four]; simp

end

end EverythingIsALie.Topology.ArfBrownKervaire
