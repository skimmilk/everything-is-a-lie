/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Kitaev's 16-Fold Way: Minimal Modular Extensions of `sVec = {1, ψ}`

Constructs all 16 minimal modular extensions `ℳ_ν` (`ν ∈ ℤ₁₆`) of the super-Tannakian category
`sVec = {1, ψ}` from first principles:

1. **Primitive 16th Roots of Unity & Parity (`isEven16`, `zeta16Pow`):** Exact algebra of
   `ζ₁₆^ν = exp(2πi ν / 16)` on `ZMod 16`, including `ζ₁₆^ν = 1 ↔ ν = 0` and mod-4 signs.
2. **Even-`ν` Abelian Minimal Modular Extensions (`EvenAnyon = {1, ψ, v₁, v₂}`):** Total quantum
   dimension `D = 2`, unit quantum dimensions, spins `(1, -1, ζ₁₆^ν, ζ₁₆^ν)`, exact `ℤ₂ × ℤ₂`
   (`ν ≡ 0 mod 4`) and `ℤ₄` (`ν ≡ 2 mod 4`) fusion rings, modular `S`-matrix derived from the
   ribbon formula `S_{a,b} = (1/D) ∑_c N_{a,b̄}^c d_c θ_c / (θ_a θ_b)`, unitarity, `S² = C`,
   projective modular relation `(S T)³ = exp(2πi ν / 16) S²`, and Verlinde integrality.
3. **Odd-`ν` Ising-Type Non-Abelian Extensions (`OddAnyon = {1, ψ, σ}`):** Quantum dimensions
   `(1, 1, √2)`, total dimension `D = 2`, spins `(1, -1, ζ₁₆^ν)`, Ising fusion `σ ⊗ σ = 1 ⊕ ψ`,
   ribbon `S`-matrix, unitarity, `S² = 1`, `(S T)³ = exp(2πi ν / 16) S²`, and Verlinde integrality.
4. **Unified Family `ℳ_ν` (`ν : ZMod 16`), Transparent Fermion, & Exact Gapped-Boundary
   Classification:** Proves `Sᵀ = S`, `Sᴴ S = 1`, `S² = C`, exact Gauss sum `τ_+ = 2 exp(2πi ν / 16)`,
   `(S T)³ = exp(2πi ν / 16) S²`, Verlinde integrality, `sVec` monodromy (`+1` on `{1, ψ}`, `-1` on
   all vortices), and `(∃ v, IsLagrangian16 ν v) ↔ ν = 0` (Toric Code has exactly two bosonic
   Lagrangian boundaries `1 ⊕ v₁` and `1 ⊕ v₂`; all 15 other entries, including the 3-fermion
   `SO(8)₁` theory at `ν = 8`, admit none).
-/

namespace EverythingIsALie.Gauge.SixteenfoldWay

open scoped Matrix BigOperators

/-! ### 1. Parity on `ℤ₁₆` and Primitive 16th Root of Unity `ζ₁₆^ν = exp(2πi ν / 16)` -/

/-- Parity predicate on `ℤ₁₆`: `true` for the 8 Abelian even-`ν` theories, `false` for the 8 Ising-type odd-`ν` theories. -/
def isEven16 (ν : ZMod 16) : Bool := decide (ν.val % 2 = 0)
/-- Mod-4 divisibility predicate on `ℤ₁₆`: distinguishes `ℤ₂ × ℤ₂` fusion (`ν ≡ 0 mod 4`) from `ℤ₄` fusion (`ν ≡ 2 mod 4`). -/
def isMod4Zero (ν : ZMod 16) : Bool := decide (ν.val % 4 = 0)

theorem isEven16_add (ν₁ ν₂ : ZMod 16) : isEven16 (ν₁ + ν₂) = (isEven16 ν₁ == isEven16 ν₂) := by
  unfold isEven16; rw [ZMod.val_add]
  by_cases h1 : ν₁.val % 2 = 0 <;> by_cases h2 : ν₂.val % 2 = 0 <;> simp [h1, h2] <;> omega

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_sq_C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
lemma sqrt2_ne_zero_C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt2_ne_zero

/-- Primitive 16th root power `ζ₁₆^ν = exp(2πi ν / 16) = exp(πi ν / 8)`. -/
noncomputable def zeta16Pow (ν : ZMod 16) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ν.val : ℂ) / 16)

lemma zeta16Pow_ne_zero (ν : ZMod 16) : zeta16Pow ν ≠ 0 := Complex.exp_ne_zero _
lemma zeta16Pow_zero : zeta16Pow 0 = 1 := by simp [zeta16Pow]
lemma zeta16Pow_one : zeta16Pow 1 = Complex.exp (Real.pi * Complex.I / 8) := by
  unfold zeta16Pow; congr 1; rw [show (1 : ZMod 16).val = 1 from rfl]; push_cast; ring
lemma zeta16Pow_four : zeta16Pow 4 = Complex.I := by
  unfold zeta16Pow; rw [show (4 : ZMod 16).val = 4 from rfl,
    show (2 : ℂ) * Real.pi * Complex.I * ((4 : ℕ) : ℂ) / 16 = Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I
lemma zeta16Pow_eight : zeta16Pow 8 = -1 := by
  unfold zeta16Pow; rw [show (8 : ZMod 16).val = 8 from rfl,
    show (2 : ℂ) * Real.pi * Complex.I * ((8 : ℕ) : ℂ) / 16 = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem zeta16Pow_add (ν₁ ν₂ : ZMod 16) : zeta16Pow (ν₁ + ν₂) = zeta16Pow ν₁ * zeta16Pow ν₂ := by
  unfold zeta16Pow; rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  set q : ℕ := (ν₁.val + ν₂.val) / 16
  refine ⟨-(q : ℤ), ?_⟩
  have hC : (((ν₁.val + ν₂.val) % 16 : ℕ) : ℂ) + 16 * (q : ℂ) = (ν₁.val : ℂ) + (ν₂.val : ℂ) := by
    exact_mod_cast Nat.mod_add_div (ν₁.val + ν₂.val) 16
  rw [ZMod.val_add, Int.cast_neg, Int.cast_natCast]
  linear_combination (2 * Real.pi * Complex.I / 16) * hC

lemma zeta16Pow_neg (ν : ZMod 16) : zeta16Pow (-ν) = (zeta16Pow ν)⁻¹ := by
  apply mul_left_cancel₀ (zeta16Pow_ne_zero ν)
  rw [← zeta16Pow_add, add_neg_cancel, zeta16Pow_zero, mul_inv_cancel₀ (zeta16Pow_ne_zero ν)]

lemma zeta16Pow_star (ν : ZMod 16) : star (zeta16Pow ν) = (zeta16Pow ν)⁻¹ := by
  unfold zeta16Pow; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring

lemma zeta16Pow_mul_star (ν : ZMod 16) : zeta16Pow ν * star (zeta16Pow ν) = 1 := by
  rw [zeta16Pow_star, mul_inv_cancel₀ (zeta16Pow_ne_zero ν)]

theorem zeta16Pow_eq_one_iff (ν : ZMod 16) : zeta16Pow ν = 1 ↔ ν = 0 := by
  constructor
  · intro h; rw [zeta16Pow, Complex.exp_eq_one_iff] at h; rcases h with ⟨k, hk⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hq : (ν.val : ℂ) / 16 = (k : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hk)
    have hZ : (ν.val : ℤ) = 16 * k := by
      exact_mod_cast (show (ν.val : ℂ) = ((16 * k : ℤ) : ℂ) by push_cast; linear_combination 16 * hq)
    have hlt := ν.val_lt; exact (ZMod.val_eq_zero ν).mp (by omega)
  · rintro rfl; exact zeta16Pow_zero

lemma zeta16Pow_pow_four_even {ν : ZMod 16} (he : isEven16 ν = true) :
    zeta16Pow ν ^ 4 = if isMod4Zero ν then 1 else -1 := by
  rw [show zeta16Pow ν ^ 4 = zeta16Pow (ν + ν + ν + ν) by simp only [zeta16Pow_add]; ring]
  have hmod2 : ν.val % 2 = 0 := by simpa [isEven16] using he
  have hlt := ν.val_lt
  by_cases h4z : ν.val % 4 = 0
  · rw [show isMod4Zero ν = true by simp [isMod4Zero, h4z], if_pos rfl,
      show ν + ν + ν + ν = 0 by rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_add, ZMod.val_add]; omega,
      zeta16Pow_zero]
  · rw [show isMod4Zero ν = false by simp [isMod4Zero, h4z]]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ν + ν + ν + ν = 8 by
      apply ZMod.val_injective; rw [ZMod.val_add, ZMod.val_add, ZMod.val_add]
      change (((ν.val + ν.val) % 16 + ν.val) % 16 + ν.val) % 16 = 8; omega, zeta16Pow_eight]

lemma zeta16Pow_inv_pow_four_even {ν : ZMod 16} (he : isEven16 ν = true) :
    (zeta16Pow ν)⁻¹ ^ 4 = if isMod4Zero ν then 1 else -1 := by
  rw [inv_pow, zeta16Pow_pow_four_even he]; split_ifs <;> norm_num

lemma zeta16Pow_inv_sq_star_even {ν : ZMod 16} (he : isEven16 ν = true) :
    star ((zeta16Pow ν)⁻¹ ^ 2) = (if isMod4Zero ν then (1 : ℂ) else -1) * (zeta16Pow ν)⁻¹ ^ 2 := by
  have hz := zeta16Pow_ne_zero ν; have h4 := zeta16Pow_pow_four_even he
  rw [star_pow, star_inv₀, zeta16Pow_star, inv_inv]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [show zeta16Pow ν ^ 2 * zeta16Pow ν ^ 2 = zeta16Pow ν ^ 4 by ring,
    show zeta16Pow ν ^ 2 * ((if isMod4Zero ν then (1 : ℂ) else -1) * (zeta16Pow ν)⁻¹ ^ 2) =
      if isMod4Zero ν then (1 : ℂ) else -1 by field_simp, h4]

/-! ### 2. Even-`ν` Abelian Theories (`EvenAnyon = {1, ψ, v₁, v₂}`) -/

/-- Simple objects of the 8 even-`ν` Abelian minimal modular extensions of `sVec`. -/
inductive EvenAnyon where | one | psi | v1 | v2 deriving DecidableEq, Repr

instance : Fintype EvenAnyon where
  elems := {.one, .psi, .v1, .v2}
  complete := by intro x; cases x <;> decide

lemma sum_evenAnyon {α : Type*} [AddCommMonoid α] (f : EvenAnyon → α) :
    ∑ x : EvenAnyon, f x = f .one + f .psi + f .v1 + f .v2 := by
  change ({.one, .psi, .v1, .v2} : Finset EvenAnyon).sum f = f .one + f .psi + f .v1 + f .v2
  simp [Finset.sum_insert, add_assoc]

/-- Abelian fusion product on `EvenAnyon`: `ℤ₂ × ℤ₂` when `mod4Zero = true`, `ℤ₄` when `mod4Zero = false`. -/
def evenMul (mod4Zero : Bool) : EvenAnyon → EvenAnyon → EvenAnyon
  | .one, b => b | a, .one => a | .psi, .psi => .one
  | .psi, .v1 => .v2 | .v1, .psi => .v2 | .psi, .v2 => .v1 | .v2, .psi => .v1
  | .v1, .v1 => if mod4Zero then .one else .psi | .v2, .v2 => if mod4Zero then .one else .psi
  | .v1, .v2 => if mod4Zero then .psi else .one | .v2, .v1 => if mod4Zero then .psi else .one

/-- Charge conjugation (dual object) on `EvenAnyon`: identity for `ℤ₂ × ℤ₂`, swaps `v₁ ↔ v₂` for `ℤ₄`. -/
def evenDual (mod4Zero : Bool) : EvenAnyon → EvenAnyon
  | .one => .one | .psi => .psi
  | .v1 => if mod4Zero then .v1 else .v2 | .v2 => if mod4Zero then .v2 else .v1

/-- Exact group isomorphisms identifying `evenMul true` with `ℤ₂ × ℤ₂` and `evenMul false` with `ℤ₄`. -/
def evenToZ2xZ2 : EvenAnyon ≃ ZMod 2 × ZMod 2 where
  toFun | .one => (0, 0) | .psi => (1, 1) | .v1 => (1, 0) | .v2 => (0, 1)
  invFun | (0, 0) => .one | (1, 1) => .psi | (1, 0) => .v1 | (0, 1) => .v2
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

def evenToZ4 : EvenAnyon ≃ ZMod 4 where
  toFun | .one => 0 | .psi => 2 | .v1 => 1 | .v2 => 3
  invFun | 0 => .one | 2 => .psi | 1 => .v1 | 3 => .v2
  left_inv x := by cases x <;> rfl
  right_inv y := by fin_cases y <;> rfl

theorem evenMul_group_isomorphisms (a b : EvenAnyon) :
    evenToZ2xZ2 (evenMul true a b) = evenToZ2xZ2 a + evenToZ2xZ2 b ∧
    evenToZ4 (evenMul false a b) = evenToZ4 a + evenToZ4 b := by
  constructor <;> (revert a b; decide)

/-- Fusion coefficients, quantum dimensions, twists, and modular `(S, T, C)` of the even-`ν` theories. -/
def evenN (ν : ZMod 16) (a b c : EvenAnyon) : ℕ := if evenMul (isMod4Zero ν) a b = c then 1 else 0
lemma evenN_comm (ν : ZMod 16) (a b c : EvenAnyon) : evenN ν a b c = evenN ν b a c := by
  unfold evenN; generalize isMod4Zero ν = m; revert m a b c; decide
lemma evenN_assoc (ν : ZMod 16) (a b c d : EvenAnyon) :
    ∑ e : EvenAnyon, evenN ν a b e * evenN ν e c d = ∑ f : EvenAnyon, evenN ν b c f * evenN ν a f d := by
  unfold evenN; generalize isMod4Zero ν = m; revert m a b c d; decide

def evenDim : EvenAnyon → ℝ := fun _ => 1
noncomputable def evenTwist (ν : ZMod 16) : EvenAnyon → ℂ
  | .one => 1 | .psi => -1 | .v1 => zeta16Pow ν | .v2 => zeta16Pow ν
noncomputable def evenS (ν : ZMod 16) : Matrix EvenAnyon EvenAnyon ℂ := Matrix.of fun a b =>
  (1 / 2 : ℂ) * ∑ c : EvenAnyon,
    (evenN ν a (evenDual (isMod4Zero ν) b) c : ℂ) * (evenDim c : ℂ) *
      (evenTwist ν c / (evenTwist ν a * evenTwist ν b))
noncomputable def evenT (ν : ZMod 16) : Matrix EvenAnyon EvenAnyon ℂ := Matrix.diagonal (evenTwist ν)
def evenChargeConj (ν : ZMod 16) : Matrix EvenAnyon EvenAnyon ℂ :=
  Matrix.of fun a b => if a = evenDual (isMod4Zero ν) b then 1 else 0

/-- Exact closed form of the ribbon `S`-matrix for every even `ν ∈ ℤ₁₆`. -/
theorem evenS_eval (ν : ZMod 16) (a b : EvenAnyon) :
    evenS ν a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, _ | _, .one | .psi, .psi => 1
      | .psi, .v1 | .psi, .v2 | .v1, .psi | .v2, .psi => -1
      | .v1, .v1 | .v2, .v2 => (zeta16Pow ν)⁻¹ ^ 2
      | .v1, .v2 | .v2, .v1 => -((zeta16Pow ν)⁻¹ ^ 2) := by
  have hz := zeta16Pow_ne_zero ν
  unfold evenS; simp only [Matrix.of_apply, sum_evenAnyon]; congr 1
  cases hm : isMod4Zero ν <;> cases a <;> cases b <;>
    simp [evenN, evenMul, evenDual, evenDim, evenTwist, hm] <;>
    first | exact hz | field_simp [hz]

theorem evenS_symm (ν : ZMod 16) : (evenS ν)ᵀ = evenS ν := by
  ext a b; cases a <;> cases b <;> simp [Matrix.transpose_apply, evenS_eval]

theorem evenS_unitary {ν : ZMod 16} (he : isEven16 ν = true) : (evenS ν)ᴴ * evenS ν = 1 := by
  have hstar : star ((zeta16Pow ν)⁻¹ ^ 2) * (zeta16Pow ν)⁻¹ ^ 2 = 1 := by
    rw [zeta16Pow_inv_sq_star_even he, mul_assoc, ← sq, ← pow_mul, zeta16Pow_inv_pow_four_even he]
    split_ifs <;> norm_num
  ext a b; rw [Matrix.mul_apply, sum_evenAnyon, Matrix.one_apply]
  cases a <;> cases b <;>
    simp only [Matrix.conjTranspose_apply, evenS_eval, star_mul', star_div₀, star_one, star_ofNat,
      star_neg, ↓reduceIte, reduceCtorEq] <;>
    first | ring1 | linear_combination (1 / 2 : ℂ) * hstar | linear_combination -(1 / 2 : ℂ) * hstar

theorem evenS_sq_eq_chargeConj {ν : ZMod 16} (he : isEven16 ν = true) :
    evenS ν * evenS ν = evenChargeConj ν := by
  have hu4 : ((zeta16Pow ν)⁻¹ ^ 2) ^ 2 = if isMod4Zero ν then 1 else -1 := by
    rw [← pow_mul]; exact zeta16Pow_inv_pow_four_even he
  ext a b; rw [Matrix.mul_apply, sum_evenAnyon]; simp only [evenS_eval, evenChargeConj, Matrix.of_apply]
  cases hm : isMod4Zero ν <;> (
    rw [hm] at hu4; simp only [Bool.false_eq_true, ↓reduceIte] at hu4
    cases a <;> cases b <;> simp only [evenDual, ↓reduceIte, reduceCtorEq, Bool.false_eq_true] <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * hu4 | linear_combination -(1 / 2 : ℂ) * hu4)

theorem even_gauss_sum (ν : ZMod 16) :
    ∑ a : EvenAnyon, (evenDim a : ℂ) ^ 2 * evenTwist ν a = 2 * zeta16Pow ν := by
  rw [sum_evenAnyon]; simp only [evenDim, evenTwist, Complex.ofReal_one, one_pow, one_mul]; ring

theorem even_modular_ST3 (ν : ZMod 16) :
    (evenS ν * evenT ν) ^ 3 = zeta16Pow ν • (evenS ν * evenS ν) := by
  have hz := zeta16Pow_ne_zero ν; set α : ℂ := zeta16Pow ν; set u : ℂ := α⁻¹ ^ 2
  have huα : u * α = α⁻¹ := by dsimp [u]; field_simp
  have hST : ∀ a b : EvenAnyon, (evenS ν * evenT ν) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .psi, .one | .v1, .one | .v2, .one | .v1, .psi | .v2, .psi => 1
      | .one, .psi | .psi, .psi => -1
      | .one, .v1 | .one, .v2 => α | .psi, .v1 | .psi, .v2 => -α
      | .v1, .v1 | .v2, .v2 => α⁻¹ | .v1, .v2 | .v2, .v1 => -α⁻¹ := by
    intro a b; rw [Matrix.mul_apply, sum_evenAnyon]
    cases a <;> cases b <;>
      simp only [evenT, Matrix.diagonal_apply, ↓reduceIte, reduceCtorEq, mul_zero, add_zero, zero_add,
        evenS_eval, evenTwist] <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * huα | linear_combination -(1 / 2 : ℂ) * huα
  have hST2 : ∀ a b : EvenAnyon, ((evenS ν * evenT ν) * (evenS ν * evenT ν)) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .one, .psi | .one, .v1 | .one, .v2 | .psi, .v1 | .psi, .v2 => α
      | .psi, .one | .psi, .psi => -α | .v1, .one | .v2, .one => 1 | .v1, .psi | .v2, .psi => -1
      | .v1, .v1 | .v2, .v2 => u | .v1, .v2 | .v2, .v1 => -u := by
    intro a b; rw [Matrix.mul_apply, sum_evenAnyon]; simp only [hST]
    cases a <;> cases b <;> dsimp [u] <;> ring
  have hαinv : α * u ^ 2 = u * α⁻¹ := by dsimp [u]; field_simp
  rw [pow_succ, pow_two]; ext a b
  simp only [Matrix.mul_apply, sum_evenAnyon, Matrix.smul_apply, smul_eq_mul, hST2, hST, evenS_eval]
  cases a <;> cases b <;>
    first | ring1 | linear_combination -(1 / 2 : ℂ) * hαinv | linear_combination (1 / 2 : ℂ) * hαinv

theorem even_verlinde {ν : ZMod 16} (he : isEven16 ν = true) (a b c : EvenAnyon) :
    ∑ x : EvenAnyon, evenS ν a x * evenS ν b x * star (evenS ν c x) / evenS ν .one x =
      (evenN ν a b c : ℂ) := by
  have hustar := zeta16Pow_inv_sq_star_even he
  have hu2 : ((zeta16Pow ν)⁻¹ ^ 2) ^ 2 = if isMod4Zero ν then (1 : ℂ) else -1 := by
    rw [← pow_mul]; exact zeta16Pow_inv_pow_four_even he
  rw [sum_evenAnyon]
  cases hm : isMod4Zero ν <;> (
    rw [hm] at hu2 hustar; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hu2 hustar
    cases a <;> cases b <;> cases c <;>
      simp only [evenS_eval, evenN, evenMul, hm, ↓reduceIte, reduceCtorEq, Bool.false_eq_true,
        star_mul', star_div₀, star_one, star_ofNat, star_neg, hustar, Nat.cast_one, Nat.cast_zero] <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * hu2 | linear_combination -(1 / 2 : ℂ) * hu2)

/-! ### 3. Odd-`ν` Ising-Type Non-Abelian Theories (`OddAnyon = {1, ψ, σ}`) -/

/-- Simple objects of the 8 odd-`ν` Ising-type minimal modular extensions of `sVec`. -/
inductive OddAnyon where | one | psi | sigma deriving DecidableEq, Repr

instance : Fintype OddAnyon where
  elems := {.one, .psi, .sigma}
  complete := by intro x; cases x <;> decide

lemma sum_oddAnyon {α : Type*} [AddCommMonoid α] (f : OddAnyon → α) :
    ∑ x : OddAnyon, f x = f .one + f .psi + f .sigma := by
  change ({.one, .psi, .sigma} : Finset OddAnyon).sum f = f .one + f .psi + f .sigma
  simp [Finset.sum_insert, add_assoc]

/-- Ising fusion coefficients `N_{a,b}^c` shared by all 8 odd-`ν` theories. -/
def oddN : OddAnyon → OddAnyon → OddAnyon → ℕ
  | .one, b, c => if b = c then 1 else 0 | a, .one, c => if a = c then 1 else 0
  | .psi, .psi, .one => 1 | .psi, .sigma, .sigma => 1 | .sigma, .psi, .sigma => 1
  | .sigma, .sigma, .one => 1 | .sigma, .sigma, .psi => 1 | _, _, _ => 0

lemma oddN_comm (a b c : OddAnyon) : oddN a b c = oddN b a c := by revert a b c; decide
lemma oddN_assoc (a b c d : OddAnyon) :
    ∑ e : OddAnyon, oddN a b e * oddN e c d = ∑ f : OddAnyon, oddN b c f * oddN a f d := by
  revert a b c d; decide

noncomputable def oddDim : OddAnyon → ℝ | .one => 1 | .psi => 1 | .sigma => Real.sqrt 2
noncomputable def oddTwist (ν : ZMod 16) : OddAnyon → ℂ | .one => 1 | .psi => -1 | .sigma => zeta16Pow ν
noncomputable def oddS (ν : ZMod 16) : Matrix OddAnyon OddAnyon ℂ := Matrix.of fun a b =>
  (1 / 2 : ℂ) * ∑ c : OddAnyon,
    (oddN a b c : ℂ) * (oddDim c : ℂ) * (oddTwist ν c / (oddTwist ν a * oddTwist ν b))
noncomputable def oddT (ν : ZMod 16) : Matrix OddAnyon OddAnyon ℂ := Matrix.diagonal (oddTwist ν)

theorem oddS_eval (ν : ZMod 16) (a b : OddAnyon) :
    oddS ν a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .one, .psi | .psi, .one | .psi, .psi => 1
      | .one, .sigma | .sigma, .one => (Real.sqrt 2 : ℂ)
      | .psi, .sigma | .sigma, .psi => -(Real.sqrt 2 : ℂ)
      | .sigma, .sigma => 0 := by
  have hz := zeta16Pow_ne_zero ν
  unfold oddS; simp only [Matrix.of_apply, sum_oddAnyon]; congr 1
  cases a <;> cases b <;> simp [oddN, oddDim, oddTwist] <;>
    first | exact hz | (field_simp [hz] <;> ring)

theorem oddS_symm (ν : ZMod 16) : (oddS ν)ᵀ = oddS ν := by
  ext a b; cases a <;> cases b <;> simp [Matrix.transpose_apply, oddS_eval]

theorem oddS_star (ν : ZMod 16) (a b : OddAnyon) : star (oddS ν a b) = oddS ν a b := by
  rw [oddS_eval]; cases a <;> cases b <;> simp [Complex.conj_ofReal]

theorem oddS_sq (ν : ZMod 16) : oddS ν * oddS ν = 1 := by
  ext a b; rw [Matrix.mul_apply, sum_oddAnyon]; simp only [oddS_eval, Matrix.one_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq] <;>
    first | ring1 | linear_combination (1 / 4 : ℂ) * sqrt2_sq_C
          | linear_combination -(1 / 4 : ℂ) * sqrt2_sq_C
          | linear_combination (1 / 2 : ℂ) * sqrt2_sq_C

theorem oddS_unitary (ν : ZMod 16) : (oddS ν)ᴴ * oddS ν = 1 := by
  have hH : (oddS ν)ᴴ = oddS ν := by
    ext a b; simp [Matrix.conjTranspose_apply, oddS_star,
      show oddS ν b a = oddS ν a b from congrFun (congrFun (oddS_symm ν) a) b]
  rw [hH, oddS_sq]

theorem odd_gauss_sum (ν : ZMod 16) :
    ∑ a : OddAnyon, (oddDim a : ℂ) ^ 2 * oddTwist ν a = 2 * zeta16Pow ν := by
  rw [sum_oddAnyon]; simp only [oddDim, oddTwist, Complex.ofReal_one, one_pow, one_mul, sqrt2_sq_C]; ring

theorem odd_modular_ST3 (ν : ZMod 16) : (oddS ν * oddT ν) ^ 3 = zeta16Pow ν • (oddS ν * oddS ν) := by
  set α : ℂ := zeta16Pow ν
  have hST : ∀ a b : OddAnyon, (oddS ν * oddT ν) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .psi, .one => 1 | .one, .psi | .psi, .psi => -1
      | .one, .sigma => (Real.sqrt 2 : ℂ) * α | .psi, .sigma => -(Real.sqrt 2 : ℂ) * α
      | .sigma, .one | .sigma, .psi => (Real.sqrt 2 : ℂ) | .sigma, .sigma => 0 := by
    intro a b; rw [Matrix.mul_apply, sum_oddAnyon]
    cases a <;> cases b <;>
      simp only [oddT, Matrix.diagonal_apply, ↓reduceIte, reduceCtorEq, mul_zero, add_zero, zero_add,
        oddS_eval, oddTwist] <;> ring
  have hST2 : ∀ a b : OddAnyon, ((oddS ν * oddT ν) * (oddS ν * oddT ν)) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .one, .psi => α | .psi, .one | .psi, .psi => -α
      | .one, .sigma | .psi, .sigma => (Real.sqrt 2 : ℂ) * α
      | .sigma, .one => (Real.sqrt 2 : ℂ) | .sigma, .psi => -(Real.sqrt 2 : ℂ) | .sigma, .sigma => 0 := by
    intro a b; rw [Matrix.mul_apply, sum_oddAnyon]; simp only [hST]
    cases a <;> cases b <;>
      first | ring1 | linear_combination (1 / 4 : ℂ) * α * sqrt2_sq_C
            | linear_combination -(1 / 4 : ℂ) * α * sqrt2_sq_C
  rw [oddS_sq, pow_succ, pow_two]; ext a b; rw [Matrix.mul_apply, sum_oddAnyon]
  simp only [hST2, hST, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq, mul_one, mul_zero] <;>
    first | ring1 | linear_combination (1 / 4 : ℂ) * α * sqrt2_sq_C
          | linear_combination (1 / 2 : ℂ) * α * sqrt2_sq_C

theorem odd_verlinde (ν : ZMod 16) (a b c : OddAnyon) :
    ∑ x : OddAnyon, oddS ν a x * oddS ν b x * star (oddS ν c x) / oddS ν .one x = (oddN a b c : ℂ) := by
  have h2ne := sqrt2_ne_zero_C
  rw [sum_oddAnyon]; simp_rw [oddS_star]; simp only [oddS_eval, oddN]
  cases a <;> cases b <;> cases c <;>
    simp only [↓reduceIte, reduceCtorEq, Nat.cast_one, Nat.cast_zero] <;> field_simp <;>
    (try simp only [sqrt2_sq_C]) <;> ring

/-! ### 4. Unified 16-Fold Way Family `ℳ_ν` (`ν : ZMod 16`) -/

/-- Simple-object type indexed by parity (`true` → `EvenAnyon`, `false` → `OddAnyon`). -/
abbrev KitaevParityObj : Bool → Type | true => EvenAnyon | false => OddAnyon
instance : ∀ b : Bool, DecidableEq (KitaevParityObj b)
  | true => inferInstanceAs (DecidableEq EvenAnyon) | false => inferInstanceAs (DecidableEq OddAnyon)
instance : ∀ b : Bool, Fintype (KitaevParityObj b)
  | true => inferInstanceAs (Fintype EvenAnyon) | false => inferInstanceAs (Fintype OddAnyon)

/-- Simple objects of `ℳ_ν` (`4` objects if `ν` is even, `3` if `ν` is odd). -/
abbrev KitaevObj (ν : ZMod 16) : Type := KitaevParityObj (isEven16 ν)

def kitaev16OneAux : (b : Bool) → KitaevParityObj b | true => .one | false => .one
def kitaev16PsiAux : (b : Bool) → KitaevParityObj b | true => .psi | false => .psi
def kitaev16DualAux : (b : Bool) → ZMod 16 → KitaevParityObj b → KitaevParityObj b
  | true, ν => evenDual (isMod4Zero ν) | false, _ => id
def kitaev16NAux : (b : Bool) → ZMod 16 → KitaevParityObj b → KitaevParityObj b → KitaevParityObj b → ℕ
  | true, ν => evenN ν | false, _ => oddN
noncomputable def kitaev16DimAux : (b : Bool) → KitaevParityObj b → ℝ | true => evenDim | false => oddDim
noncomputable def kitaev16TwistAux : (b : Bool) → ZMod 16 → KitaevParityObj b → ℂ
  | true, ν => evenTwist ν | false, ν => oddTwist ν
noncomputable def kitaev16SAux : (b : Bool) → ZMod 16 → Matrix (KitaevParityObj b) (KitaevParityObj b) ℂ
  | true, ν => evenS ν | false, ν => oddS ν
noncomputable def kitaev16TAux : (b : Bool) → ZMod 16 → Matrix (KitaevParityObj b) (KitaevParityObj b) ℂ
  | true, ν => evenT ν | false, ν => oddT ν
def kitaev16ChargeConjAux : (b : Bool) → ZMod 16 → Matrix (KitaevParityObj b) (KitaevParityObj b) ℂ
  | true, ν => evenChargeConj ν | false, _ => 1

abbrev kitaev16One (ν : ZMod 16) : KitaevObj ν := kitaev16OneAux (isEven16 ν)
abbrev kitaev16Psi (ν : ZMod 16) : KitaevObj ν := kitaev16PsiAux (isEven16 ν)
abbrev kitaev16Dual (ν : ZMod 16) : KitaevObj ν → KitaevObj ν := kitaev16DualAux (isEven16 ν) ν
abbrev kitaev16N (ν : ZMod 16) : KitaevObj ν → KitaevObj ν → KitaevObj ν → ℕ := kitaev16NAux (isEven16 ν) ν
noncomputable abbrev kitaev16Dim (ν : ZMod 16) : KitaevObj ν → ℝ := kitaev16DimAux (isEven16 ν)
def kitaev16TotalDim : ℝ := 2
noncomputable abbrev kitaev16Twist (ν : ZMod 16) : KitaevObj ν → ℂ := kitaev16TwistAux (isEven16 ν) ν
noncomputable abbrev kitaev16S (ν : ZMod 16) : Matrix (KitaevObj ν) (KitaevObj ν) ℂ := kitaev16SAux (isEven16 ν) ν
noncomputable abbrev kitaev16T (ν : ZMod 16) : Matrix (KitaevObj ν) (KitaevObj ν) ℂ := kitaev16TAux (isEven16 ν) ν
abbrev kitaev16ChargeConj (ν : ZMod 16) : Matrix (KitaevObj ν) (KitaevObj ν) ℂ := kitaev16ChargeConjAux (isEven16 ν) ν
/-- Chiral central charge phase `exp(2πi ν / 16) = exp(2πi (ν / 2) / 8)` (`c_- = ν / 2 mod 8`) of `ℳ_ν`. -/
noncomputable def kitaev16ChiralPhase (ν : ZMod 16) : ℂ := zeta16Pow ν

lemma kitaev16_parity_cases {P : (b : Bool) → ZMod 16 → Prop} (ν : ZMod 16)
    (he : isEven16 ν = true → P true ν) (ho : isEven16 ν = false → P false ν) :
    P (isEven16 ν) ν := by
  cases h : isEven16 ν with | true => exact he h | false => exact ho h

theorem kitaev16_card (ν : ZMod 16) : Fintype.card (KitaevObj ν) = if isEven16 ν then 4 else 3 :=
  kitaev16_parity_cases (P := fun b _ => Fintype.card (KitaevParityObj b) = if b then 4 else 3) ν
    (fun _ => by decide) (fun _ => by decide)

theorem kitaev16_totalDim_sq (ν : ZMod 16) : ∑ a : KitaevObj ν, kitaev16Dim ν a ^ 2 = kitaev16TotalDim ^ 2 :=
  kitaev16_parity_cases (P := fun b _ => ∑ a : KitaevParityObj b, kitaev16DimAux b a ^ 2 = kitaev16TotalDim ^ 2) ν
    (fun _ => by rw [sum_evenAnyon]; simp [kitaev16DimAux, evenDim, kitaev16TotalDim]; norm_num)
    (fun _ => by rw [sum_oddAnyon]; simp [kitaev16DimAux, oddDim, kitaev16TotalDim]; norm_num)

theorem kitaev16Dim_mul (ν : ZMod 16) (a b : KitaevObj ν) :
    kitaev16Dim ν a * kitaev16Dim ν b = ∑ c : KitaevObj ν, (kitaev16N ν a b c : ℝ) * kitaev16Dim ν c := by
  revert a b
  exact kitaev16_parity_cases (P := fun p ν => ∀ a b : KitaevParityObj p,
      kitaev16DimAux p a * kitaev16DimAux p b = ∑ c : KitaevParityObj p, (kitaev16NAux p ν a b c : ℝ) * kitaev16DimAux p c) ν
    (fun _ a b => by cases hm : isMod4Zero ν <;> cases a <;> cases b <;>
      simp [kitaev16DimAux, kitaev16NAux, evenDim, evenN, evenMul, hm, sum_evenAnyon])
    (fun _ a b => by cases a <;> cases b <;> simp [kitaev16DimAux, kitaev16NAux, oddDim, oddN, sum_oddAnyon]
                     nlinarith [sqrt2_sq])

theorem kitaev16N_comm (ν : ZMod 16) (a b c : KitaevObj ν) : kitaev16N ν a b c = kitaev16N ν b a c := by
  revert a b c
  exact kitaev16_parity_cases (P := fun p ν => ∀ a b c : KitaevParityObj p, kitaev16NAux p ν a b c = kitaev16NAux p ν b a c) ν
    (fun _ => evenN_comm ν) (fun _ => oddN_comm)

theorem kitaev16N_assoc (ν : ZMod 16) (a b c d : KitaevObj ν) :
    ∑ e : KitaevObj ν, kitaev16N ν a b e * kitaev16N ν e c d =
      ∑ f : KitaevObj ν, kitaev16N ν b c f * kitaev16N ν a f d := by
  revert a b c d
  exact kitaev16_parity_cases (P := fun p ν => ∀ a b c d : KitaevParityObj p,
      ∑ e : KitaevParityObj p, kitaev16NAux p ν a b e * kitaev16NAux p ν e c d =
        ∑ f : KitaevParityObj p, kitaev16NAux p ν b c f * kitaev16NAux p ν a f d) ν
    (fun _ => evenN_assoc ν) (fun _ => oddN_assoc)

theorem kitaev16S_symm (ν : ZMod 16) : (kitaev16S ν)ᵀ = kitaev16S ν :=
  kitaev16_parity_cases (P := fun p ν => (kitaev16SAux p ν)ᵀ = kitaev16SAux p ν) ν
    (fun _ => evenS_symm ν) (fun _ => oddS_symm ν)

theorem kitaev16S_unitary (ν : ZMod 16) : (kitaev16S ν)ᴴ * kitaev16S ν = 1 :=
  kitaev16_parity_cases (P := fun p ν => (kitaev16SAux p ν)ᴴ * kitaev16SAux p ν = 1) ν
    (fun he => evenS_unitary he) (fun _ => oddS_unitary ν)

theorem kitaev16S_sq_eq_chargeConj (ν : ZMod 16) : kitaev16S ν * kitaev16S ν = kitaev16ChargeConj ν :=
  kitaev16_parity_cases (P := fun p ν => kitaev16SAux p ν * kitaev16SAux p ν = kitaev16ChargeConjAux p ν) ν
    (fun he => evenS_sq_eq_chargeConj he) (fun _ => oddS_sq ν)

theorem kitaev16_gauss_sum (ν : ZMod 16) :
    ∑ a : KitaevObj ν, (kitaev16Dim ν a : ℂ) ^ 2 * kitaev16Twist ν a =
      (kitaev16TotalDim : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.val : ℂ) / 16) :=
  kitaev16_parity_cases (P := fun p ν =>
      ∑ a : KitaevParityObj p, (kitaev16DimAux p a : ℂ) ^ 2 * kitaev16TwistAux p ν a = 2 * zeta16Pow ν) ν
    (fun _ => even_gauss_sum ν) (fun _ => odd_gauss_sum ν)

/-- **Modular Relation for All 16 Theories:** `(S T)³ = exp(2πi ν / 16) • S²`. -/
theorem kitaev16_modular_ST3 (ν : ZMod 16) :
    (kitaev16S ν * kitaev16T ν) ^ 3 =
      Complex.exp (2 * Real.pi * Complex.I * (ν.val : ℂ) / 16) • (kitaev16S ν * kitaev16S ν) :=
  kitaev16_parity_cases (P := fun p ν =>
      (kitaev16SAux p ν * kitaev16TAux p ν) ^ 3 = zeta16Pow ν • (kitaev16SAux p ν * kitaev16SAux p ν)) ν
    (fun _ => even_modular_ST3 ν) (fun _ => odd_modular_ST3 ν)

/-- **Verlinde Formula and Integrality for All 16 Theories.** -/
theorem kitaev16_verlinde (ν : ZMod 16) (a b c : KitaevObj ν) :
    ∑ x : KitaevObj ν,
      kitaev16S ν a x * kitaev16S ν b x * star (kitaev16S ν c x) /
        kitaev16S ν (kitaev16One ν) x = (kitaev16N ν a b c : ℂ) := by
  revert a b c
  exact kitaev16_parity_cases (P := fun p ν => ∀ a b c : KitaevParityObj p,
      ∑ x : KitaevParityObj p,
        kitaev16SAux p ν a x * kitaev16SAux p ν b x * star (kitaev16SAux p ν c x) /
          kitaev16SAux p ν (kitaev16OneAux p) x = (kitaev16NAux p ν a b c : ℂ)) ν
    (fun he => even_verlinde he) (fun _ => odd_verlinde ν)

/-- Every `ℳ_ν` is a minimal modular extension of `sVec = {1, ψ}`: `θ_ψ = -1`, `d_ψ = 1`, `ψ ⊗ ψ = 1`,
and monodromy `S_{ψ,a} / S_{1,a}` equals `+1` on `{1, ψ}` and `-1` on every vortex `a ∉ {1, ψ}`. -/
theorem kitaev16_transparent_fermion (ν : ZMod 16) :
    kitaev16Twist ν (kitaev16Psi ν) = -1 ∧ kitaev16Dim ν (kitaev16Psi ν) = 1 ∧
    (∀ c : KitaevObj ν, kitaev16N ν (kitaev16Psi ν) (kitaev16Psi ν) c = if c = kitaev16One ν then 1 else 0) ∧
    (∀ a : KitaevObj ν,
      kitaev16S ν (kitaev16Psi ν) a / kitaev16S ν (kitaev16One ν) a =
        if a = kitaev16One ν ∨ a = kitaev16Psi ν then 1 else -1) :=
  kitaev16_parity_cases (P := fun p ν =>
      kitaev16TwistAux p ν (kitaev16PsiAux p) = -1 ∧ kitaev16DimAux p (kitaev16PsiAux p) = 1 ∧
      (∀ c : KitaevParityObj p, kitaev16NAux p ν (kitaev16PsiAux p) (kitaev16PsiAux p) c =
        if c = kitaev16OneAux p then 1 else 0) ∧
      (∀ a : KitaevParityObj p,
        kitaev16SAux p ν (kitaev16PsiAux p) a / kitaev16SAux p ν (kitaev16OneAux p) a =
          if a = kitaev16OneAux p ∨ a = kitaev16PsiAux p then 1 else -1)) ν
    (fun _ => ⟨rfl, rfl, fun c => by cases c <;> simp [kitaev16NAux, kitaev16OneAux, kitaev16PsiAux, evenN, evenMul],
      fun a => by cases a <;> simp [kitaev16SAux, kitaev16OneAux, kitaev16PsiAux, evenS_eval]⟩)
    (fun _ => ⟨rfl, rfl, fun c => by cases c <;> simp [kitaev16NAux, kitaev16OneAux, kitaev16PsiAux, oddN],
      fun a => by cases a <;> simp [kitaev16SAux, kitaev16OneAux, kitaev16PsiAux, oddS_eval]⟩)

/-! ### 5. Exact Bosonic Lagrangian Boundary Classification (`ν = 0` Uniqueness) -/

/-- A bosonic modular-invariant Lagrangian boundary vector of `ℳ_ν`. -/
def IsLagrangian16Aux (p : Bool) (ν : ZMod 16) (v : KitaevParityObj p → ℕ) : Prop :=
  v (kitaev16OneAux p) = 1 ∧
  (∀ a : KitaevParityObj p, 0 < v a → kitaev16TwistAux p ν a = 1) ∧
  (∀ a : KitaevParityObj p, ∑ b : KitaevParityObj p, kitaev16SAux p ν a b * (v b : ℂ) = (v a : ℂ)) ∧
  ∑ a : KitaevParityObj p, (v a : ℝ) * kitaev16DimAux p a = kitaev16TotalDim

abbrev IsLagrangian16 (ν : ZMod 16) (v : KitaevObj ν → ℕ) : Prop := IsLagrangian16Aux (isEven16 ν) ν v

/-- The electric (`1 ⊕ v₁`) and magnetic (`1 ⊕ v₂`) Lagrangian boundaries of the Toric Code (`ν = 0`). -/
def toricElectricBoundary : EvenAnyon → ℕ | .one => 1 | .v1 => 1 | _ => 0
def toricMagneticBoundary : EvenAnyon → ℕ | .one => 1 | .v2 => 1 | _ => 0

/-- Exact classification of Lagrangian boundaries for Toric Code `ℳ_0`: `1 ⊕ v₁` and `1 ⊕ v₂`. -/
theorem kitaev16_zero_lagrangian_classify (v : KitaevObj 0 → ℕ) :
    IsLagrangian16 0 v ↔ v = toricElectricBoundary ∨ v = toricMagneticBoundary := by
  change IsLagrangian16Aux true 0 v ↔ v = toricElectricBoundary ∨ v = toricMagneticBoundary
  have hS0 : ∀ a b : EvenAnyon, evenS 0 a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, _ | _, .one | .psi, .psi | .v1, .v1 | .v2, .v2 => 1
      | .psi, .v1 | .psi, .v2 | .v1, .psi | .v2, .psi | .v1, .v2 | .v2, .v1 => -1 := by
    intro a b; rw [evenS_eval, zeta16Pow_zero]; cases a <;> cases b <;> norm_num
  constructor
  · rintro ⟨hv1, hbos, _, hdim⟩
    simp only [kitaev16OneAux] at hv1
    have hvpsi : v .psi = 0 := by
      by_contra hne; have h := hbos .psi (Nat.pos_of_ne_zero hne)
      simp [kitaev16TwistAux, evenTwist] at h; norm_num at h
    rw [sum_evenAnyon] at hdim
    simp only [kitaev16DimAux, evenDim, hv1, hvpsi, Nat.cast_one, Nat.cast_zero, mul_one, add_zero,
      kitaev16TotalDim] at hdim
    have hsum : v .v1 + v .v2 = 1 := by
      exact_mod_cast (show ((v .v1 + v .v2 : ℕ) : ℝ) = (1 : ℝ) by push_cast; linarith)
    rcases (show (v .v1 = 1 ∧ v .v2 = 0) ∨ (v .v1 = 0 ∧ v .v2 = 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext a; cases a <;> simp [toricElectricBoundary, hv1, hvpsi, h1, h2]
    · right; ext a; cases a <;> simp [toricMagneticBoundary, hv1, hvpsi, h1, h2]
  · rintro (rfl | rfl)
    · refine ⟨rfl, fun a ha => ?_, fun a => ?_, ?_⟩
      · cases a <;> simp [toricElectricBoundary] at ha <;> simp [kitaev16TwistAux, evenTwist, zeta16Pow_zero]
      · rw [sum_evenAnyon]; cases a <;> simp [kitaev16SAux, hS0, toricElectricBoundary] <;> norm_num
      · rw [sum_evenAnyon]; simp [toricElectricBoundary, kitaev16DimAux, evenDim, kitaev16TotalDim]; norm_num
    · refine ⟨rfl, fun a ha => ?_, fun a => ?_, ?_⟩
      · cases a <;> simp [toricMagneticBoundary] at ha <;> simp [kitaev16TwistAux, evenTwist, zeta16Pow_zero]
      · rw [sum_evenAnyon]; cases a <;> simp [kitaev16SAux, hS0, toricMagneticBoundary] <;> norm_num
      · rw [sum_evenAnyon]; simp [toricMagneticBoundary, kitaev16DimAux, evenDim, kitaev16TotalDim]; norm_num

/-- **Exact Gapped-Boundary Classification across the 16-Fold Way:**
`ℳ_ν` admits a bosonic Lagrangian boundary vector if and only if `ν = 0` (Toric Code). -/
theorem kitaev16_lagrangian_iff (ν : ZMod 16) : (∃ v : KitaevObj ν → ℕ, IsLagrangian16 ν v) ↔ ν = 0 := by
  constructor
  · intro hex; by_contra hne0
    have hzne : zeta16Pow ν ≠ 1 := fun h => hne0 ((zeta16Pow_eq_one_iff ν).mp h)
    revert hex
    exact kitaev16_parity_cases (P := fun p ν => ¬ ∃ v : KitaevParityObj p → ℕ, IsLagrangian16Aux p ν v) ν
      (fun _ ⟨v, hv1, hbos, _, hdim⟩ => by
        simp only [kitaev16OneAux] at hv1
        have hvpsi : v .psi = 0 := by by_contra h; have ht := hbos .psi (Nat.pos_of_ne_zero h); simp [kitaev16TwistAux, evenTwist] at ht; norm_num at ht
        have hvv1 : v .v1 = 0 := by by_contra h; exact hzne (hbos .v1 (Nat.pos_of_ne_zero h))
        have hvv2 : v .v2 = 0 := by by_contra h; exact hzne (hbos .v2 (Nat.pos_of_ne_zero h))
        rw [sum_evenAnyon] at hdim; simp [kitaev16DimAux, evenDim, kitaev16TotalDim, hv1, hvpsi, hvv1, hvv2] at hdim)
      (fun _ ⟨v, hv1, hbos, _, hdim⟩ => by
        simp only [kitaev16OneAux] at hv1
        have hvpsi : v .psi = 0 := by by_contra h; have ht := hbos .psi (Nat.pos_of_ne_zero h); simp [kitaev16TwistAux, oddTwist] at ht; norm_num at ht
        have hvsig : v .sigma = 0 := by by_contra h; exact hzne (hbos .sigma (Nat.pos_of_ne_zero h))
        rw [sum_oddAnyon] at hdim; simp [kitaev16DimAux, oddDim, kitaev16TotalDim, hv1, hvpsi, hvsig] at hdim)
  · rintro rfl; exact ⟨toricElectricBoundary, (kitaev16_zero_lagrangian_classify toricElectricBoundary).mpr (Or.inl rfl)⟩

/-- Sanity check at `ν = 8` (3-fermion `SO(8)₁`): every nontrivial anyon is a fermion (`θ = -1`),
`c_- = 4 mod 8`, and no bosonic Lagrangian boundary exists. -/
theorem kitaev16_three_fermion_no_lagrangian :
    (∀ a : KitaevObj 8, a ≠ kitaev16One 8 → kitaev16Twist 8 a = -1) ∧
    (¬ ∃ v : KitaevObj 8 → ℕ, IsLagrangian16 8 v) :=
  ⟨fun a ha => by cases a with
    | one => exact absurd rfl ha | psi => rfl | v1 => exact zeta16Pow_eight | v2 => exact zeta16Pow_eight,
   fun h => absurd ((kitaev16_lagrangian_iff 8).mp h) (by decide)⟩

/-- Sanity checks: distinct Toric Code boundaries and nontrivial `ν = 4` Semion² spins. -/
example : toricElectricBoundary ≠ toricMagneticBoundary ∧
    kitaev16Twist 4 (.v1 : EvenAnyon) = Complex.I ∧ kitaev16ChiralPhase 8 = -1 :=
  ⟨fun h => by have := congrFun h .v1; simp [toricElectricBoundary, toricMagneticBoundary] at this,
    zeta16Pow_four, zeta16Pow_eight⟩

end EverythingIsALie.Gauge.SixteenfoldWay
