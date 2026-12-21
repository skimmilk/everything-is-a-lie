/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible
import EverythingIsALie.TQFT.MTC.FibonacciMTCAndSymTFT

/-!
# Ising Modular Tensor Category (`Ising = SU(2)₂`) and Master Summary

Constructs the canonical non-group-theoretical Ising modular tensor category (`SU(2)₂`) from first
principles and unifies the Fibonacci, Doubled Fibonacci SymTFT, and Ising MTC classifications:

1. **Primitive 16th Root of Unity `ζ₁₆ = exp(iπ/8)` & `√2`:** Establishes `ζ₁₆² = (1 + i)/√2`,
   `ζ₁₆⁴ = i`, `ζ₁₆⁸ = -1`, and unitarity.
2. **Fusion Ring & Unitary `F`-Symbols (`TY(ℤ₂, +1)`):** Three simple objects `IsingObj = {1, ψ, σ}`
   with `d_1 = d_ψ = 1`, `d_σ = √2`, total dimension `D = 2`, non-group-theoretical irrationality
   obstruction `√2 ∉ ℚ`, exact identification with `tyFSymbol (zmodBicharacter 2) 1`, unitarity,
   and the full pentagon theorem across all `3⁹ = 19,683` labellings.
3. **`R`-Symbols, Ribbon Twists, Balancing, & Both Hexagon Equations:** Exact braiding `R^{ψψ}_1 = -1`,
   `R^{ψσ}_σ = R^{σψ}_σ = -i`, `R^{σσ}_1 = exp(-iπ/8)`, `R^{σσ}_ψ = exp(3iπ/8)`, twists
   `θ = (1, -1, exp(iπ/8))`, balancing `R^{ab}_c R^{ba}_c = θ_c / (θ_a θ_b)`, and both Mac Lane
   hexagon equations across all `3⁶ = 729` labellings.
4. **Modular Data, Chiral Central Charge `c_- = 1/2`, Verlinde Integrality, & Chiral Obstruction:**
   Derives `S = (1/2) !![1, 1, √2; 1, 1, -√2; √2, -√2, 0]` from the ribbon formula, proves
   `S = Sᵀ`, `Sᴴ S = 1`, `S² = 1`, exact Gauss sum `∑ d_a² θ_a = 2 exp(iπ/8)`, projective modular
   relation `(S T)³ = exp(2πi (1/2) / 8) S²`, Verlinde integrality across all `3³ = 27` triples,
   and non-existence of any bosonic Lagrangian boundary vector for chiral `Ising`.
5. **Master Summary Theorem (`fibonacci_and_ising_mtc_master`).**
-/

namespace EverythingIsALie.TQFT.NonGroupMTC
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix
open EverythingIsALie.Gauge

/-! ### 1. Primitive 16th Root of Unity `ζ₁₆ = exp(iπ/8)` -/

/-- Primitive 16th root of unity `ζ₁₆ = exp(iπ/8)`. -/
noncomputable def zeta16 : ℂ := Complex.exp (Real.pi * Complex.I / 8)

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_sq_C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
lemma sqrt2_ne_zero_C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt2_ne_zero
lemma inv_sqrt2_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by rw [← mul_inv, ← sq, sqrt2_sq]
lemma inv_sqrt2_mul_C : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have h := congrArg ((↑) : ℝ → ℂ) inv_sqrt2_mul; simpa using h

lemma zeta16_ne_zero : zeta16 ≠ 0 := Complex.exp_ne_zero _
lemma zeta16_star : star zeta16 = zeta16⁻¹ := by
  unfold zeta16; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
lemma zeta16_mul_star : zeta16 * star zeta16 = 1 := by rw [zeta16_star, mul_inv_cancel₀ zeta16_ne_zero]

/-- Exact value `ζ₁₆² = exp(iπ/4) = (1 + i) / √2`. -/
theorem zeta16_pow_two : zeta16 ^ 2 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  unfold zeta16; rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 8) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]; push_cast
  have h2 := sqrt2_ne_zero_C; field_simp; linear_combination (1 + Complex.I) * sqrt2_sq_C

theorem zeta16_pow_four : zeta16 ^ 4 = Complex.I := by
  calc zeta16 ^ 4 = (zeta16 ^ 2) ^ 2 := by ring
    _ = ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 := by rw [zeta16_pow_two]
    _ = (1 + 2 * Complex.I + Complex.I ^ 2) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
    _ = Complex.I := by rw [Complex.I_sq, sqrt2_sq_C]; ring

lemma zeta16_inv_sq : zeta16⁻¹ ^ 2 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hz2 : zeta16 ^ 2 ≠ 0 := pow_ne_zero 2 zeta16_ne_zero
  apply mul_left_cancel₀ hz2
  have h1 : zeta16 ^ 2 * zeta16⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ zeta16_ne_zero, one_pow]
  rw [h1, zeta16_pow_two]
  have h2 := sqrt2_ne_zero_C; field_simp
  calc (Real.sqrt 2 : ℂ) ^ 2 = 2 := sqrt2_sq_C
    _ = (1 + Complex.I) * (1 - Complex.I) := by
        calc (2 : ℂ) = 1 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
          _ = (1 + Complex.I) * (1 - Complex.I) := by ring

lemma zeta16_pow_six : zeta16 ^ 6 = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  calc zeta16 ^ 6 = zeta16 ^ 4 * zeta16 ^ 2 := by ring
    _ = Complex.I * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) := by rw [zeta16_pow_four, zeta16_pow_two]
    _ = (Complex.I + Complex.I ^ 2) / (Real.sqrt 2 : ℂ) := by ring
    _ = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by rw [Complex.I_sq]; ring

lemma zeta16_ne_one : zeta16 ≠ 1 := by
  intro h; have h4 := congrArg (· ^ 4) h; rw [zeta16_pow_four, one_pow] at h4
  have him := congrArg Complex.im h4; simp at him

/-! ### 2. Ising Fusion Ring (`IsingObj`), `TY(ℤ₂, +1)` `F`-Symbols, and Full Pentagon -/

/-- Simple objects of the Ising MTC (`SU(2)₂`): vacuum `1`, fermion `ψ`, and non-Abelian anyon `σ`. -/
inductive IsingObj where | one | psi | sigma deriving DecidableEq, Repr

instance : Fintype IsingObj where
  elems := {.one, .psi, .sigma}
  complete := by intro x; cases x <;> decide

lemma sum_isingObj {α : Type*} [AddCommMonoid α] (f : IsingObj → α) :
    ∑ x : IsingObj, f x = f .one + f .psi + f .sigma := by
  change ({.one, .psi, .sigma} : Finset IsingObj).sum f = f .one + f .psi + f .sigma
  simp [Finset.sum_insert, add_assoc]

/-- Multiplicity-free fusion coefficients `N_{a,b}^c` of `Ising`. -/
def isingN : IsingObj → IsingObj → IsingObj → ℕ
  | .one, b, c => if b = c then 1 else 0
  | a, .one, c => if a = c then 1 else 0
  | .psi, .psi, .one => 1
  | .psi, .sigma, .sigma => 1
  | .sigma, .psi, .sigma => 1
  | .sigma, .sigma, .one => 1
  | .sigma, .sigma, .psi => 1
  | _, _, _ => 0

theorem isingN_le_one (a b c : IsingObj) : isingN a b c ≤ 1 := by revert a b c; decide
theorem isingN_comm (a b c : IsingObj) : isingN a b c = isingN b a c := by revert a b c; decide
theorem isingN_assoc (a b c d : IsingObj) :
    ∑ e : IsingObj, isingN a b e * isingN e c d = ∑ f : IsingObj, isingN b c f * isingN a f d := by
  revert a b c d; decide

/-- Quantum dimensions `d_1 = 1, d_ψ = 1, d_σ = √2` and total dimension `D_Ising = 2`. -/
noncomputable def isingDim : IsingObj → ℝ | .one => 1 | .psi => 1 | .sigma => Real.sqrt 2
def isingTotalDim : ℝ := 2

theorem isingDim_mul (a b : IsingObj) :
    isingDim a * isingDim b = ∑ c : IsingObj, (isingN a b c : ℝ) * isingDim c := by
  cases a <;> cases b <;> simp [isingDim, isingN, sum_isingObj]; nlinarith [sqrt2_sq]

theorem sum_isingDim_sq : ∑ a : IsingObj, isingDim a ^ 2 = isingTotalDim ^ 2 := by
  simp [sum_isingObj, isingDim, isingTotalDim]; norm_num

/-- Non-invertibility of `σ` and irrationality `d_σ = √2 ∉ ℚ` obstructing group-theoretical realization. -/
theorem ising_non_group_theoretical :
    (¬ ∃ x : IsingObj, ∀ c : IsingObj, isingN .sigma x c = if c = .one then 1 else 0) ∧
    Irrational (isingDim .sigma) := by
  refine ⟨?_, irrational_sqrt_two⟩
  rintro ⟨x, hx⟩; cases x with
  | one => have h := hx .one; simp [isingN] at h
  | psi => have h := hx .one; simp [isingN] at h
  | sigma => have h := hx .psi; simp [isingN] at h

/-- Admissibility and unitary real `F`-symbols `[F^{a,b,c}_d]_{e,f}` of `Ising = TY(ℤ₂, +1)`. -/
def isingAdmissible (a b c d e f : IsingObj) : Prop :=
  isingN a b e = 1 ∧ isingN e c d = 1 ∧ isingN b c f = 1 ∧ isingN a f d = 1
instance (a b c d e f : IsingObj) : Decidable (isingAdmissible a b c d e f) := by
  unfold isingAdmissible; infer_instance

noncomputable def isingF (a b c d e f : IsingObj) : ℝ :=
  if isingAdmissible a b c d e f then
    match a, b, c, d, e, f with
    | .psi, .sigma, .psi, .sigma, .sigma, .sigma => -1
    | .sigma, .psi, .sigma, .psi, .sigma, .sigma => -1
    | .sigma, .sigma, .sigma, .sigma, .psi, .psi => -(Real.sqrt 2)⁻¹
    | .sigma, .sigma, .sigma, .sigma, _, _ => (Real.sqrt 2)⁻¹
    | _, _, _, _, _, _ => 1
  else 0

lemma isingF_eq_zero_of_not_admissible {a b c d e f : IsingObj} (h : ¬ isingAdmissible a b c d e f) :
    isingF a b c d e f = 0 := by simp [isingF, h]

theorem isingF_triangle_norm {a b c d e f : IsingObj} (hadm : isingAdmissible a b c d e f)
    (htriv : a = .one ∨ b = .one ∨ c = .one) : isingF a b c d e f = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [isingF, hadm] at htriv ⊢

/-- Row and column orthogonality / unitarity of the Ising `F`-matrices. -/
theorem isingF_orthogonal_left (a b c d e₁ e₂ : IsingObj) :
    ∑ f : IsingObj, isingF a b c d e₁ f * isingF a b c d e₂ f =
      if e₁ = e₂ ∧ isingN a b e₁ = 1 ∧ isingN e₁ c d = 1 then 1 else 0 := by
  rw [sum_isingObj]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e₁ <;> cases e₂ <;>
    simp [isingF, isingAdmissible, isingN, inv_sqrt2_mul] <;> norm_num

theorem isingF_orthogonal_right (a b c d f₁ f₂ : IsingObj) :
    ∑ e : IsingObj, isingF a b c d e f₁ * isingF a b c d e f₂ =
      if f₁ = f₂ ∧ isingN b c f₁ = 1 ∧ isingN a f₁ d = 1 then 1 else 0 := by
  rw [sum_isingObj]
  cases a <;> cases b <;> cases c <;> cases d <;> cases f₁ <;> cases f₂ <;>
    simp [isingF, isingAdmissible, isingN, inv_sqrt2_mul] <;> norm_num

/-- Bijection `IsingObj ≃ TYObj (ZMod 2)` identifying `Ising` with `TY(ℤ₂, +1)`. -/
def isingToTY : IsingObj ≃ TYObj (ZMod 2) where
  toFun | .one => some 0 | .psi => some 1 | .sigma => none
  invFun | some 0 => .one | some 1 => .psi | none => .sigma
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | a; rfl; fin_cases a <;> rfl

theorem isingN_eq_tyFusionCoeff (a b c : IsingObj) :
    isingN a b c = tyFusionCoeff (isingToTY a) (isingToTY b) (isingToTY c) := by
  revert a b c; decide

/-- Exact equality of `isingF` with Tambara–Yamagami `TY(ℤ₂, χ_std, +1)` `F`-symbols. -/
theorem isingF_eq_tyFSymbol (a b c d e f : IsingObj) :
    (isingF a b c d e f : ℂ) =
      tyFSymbol (zmodBicharacter 2) 1 (isingToTY a) (isingToTY b) (isingToTY c)
        (isingToTY d) (isingToTY e) (isingToTY f) := by
  unfold isingF tyFSymbol isingAdmissible
  simp only [isingN_eq_tyFusionCoeff]
  split_ifs with h
  · rcases h with ⟨h1, h2, h3, h4⟩
    cases a <;> cases b <;> cases e <;> simp only [isingToTY, tyFusionCoeff] at h1 <;> try contradiction
    all_goals cases c <;> cases d <;> simp only [isingToTY, tyFusionCoeff] at h2 <;> try contradiction
    all_goals cases f <;> simp only [isingToTY, tyFusionCoeff] at h3 h4 <;> try contradiction
    all_goals simp [isingToTY, zmod2Bicharacter_eval, ZMod.card]
  · simp

/-- **Full Pentagon Theorem for `Ising`** across all `3⁹ = 19,683` simple-object labellings. -/
theorem ising_pentagon (a b c d e f g k l : IsingObj) :
    isingF f c d e g l * isingF a b l e f k =
      ∑ h : IsingObj, isingF a b c g f h * isingF a h d e g k * isingF b c d k h l := by
  have hty := tyFSymbol_pentagon (zmodBicharacter_spec (by omega : 1 ≤ 2)) (by norm_num : (1 : ℂ) ^ 2 = 1)
    (isingToTY a) (isingToTY b) (isingToTY c) (isingToTY d) (isingToTY e)
    (isingToTY f) (isingToTY g) (isingToTY l) (isingToTY k)
  have hsum : ∑ r : TYObj (ZMod 2),
      tyFSymbol (zmodBicharacter 2) 1 (isingToTY a) (isingToTY b) (isingToTY c) (isingToTY g) (isingToTY f) r *
      tyFSymbol (zmodBicharacter 2) 1 (isingToTY a) r (isingToTY d) (isingToTY e) (isingToTY g) (isingToTY k) *
      tyFSymbol (zmodBicharacter 2) 1 (isingToTY b) (isingToTY c) (isingToTY d) (isingToTY k) r (isingToTY l) =
      ∑ h : IsingObj, (isingF a b c g f h : ℂ) * (isingF a h d e g k : ℂ) * (isingF b c d k h l : ℂ) := by
    rw [← Equiv.sum_comp isingToTY]
    refine Finset.sum_congr rfl fun h _ => by simp only [isingF_eq_tyFSymbol]
  have hC : ((isingF f c d e g l * isingF a b l e f k : ℝ) : ℂ) =
      ((∑ h : IsingObj, isingF a b c g f h * isingF a h d e g k * isingF b c d k h l : ℝ) : ℂ) := by
    push_cast; rw [isingF_eq_tyFSymbol, isingF_eq_tyFSymbol, hty, hsum]
  exact_mod_cast hC

/-! ### 3. `R`-Symbols, Ribbon Twists, Balancing, and Both Hexagon Equations -/

/-- Braiding `R`-symbols `R^{a,b}_c` of `Ising`: `R^{ψψ}_1 = -1`, `R^{ψσ}_σ = R^{σψ}_σ = -i`,
`R^{σσ}_1 = exp(-iπ/8)`, `R^{σσ}_ψ = exp(3iπ/8)`. -/
noncomputable def isingR (a b c : IsingObj) : ℂ :=
  if isingN a b c = 1 then
    match a, b, c with
    | .psi, .psi, .one => -1
    | .psi, .sigma, .sigma => -Complex.I
    | .sigma, .psi, .sigma => -Complex.I
    | .sigma, .sigma, .one => Complex.exp (-Real.pi * Complex.I / 8)
    | .sigma, .sigma, .psi => Complex.exp (3 * Real.pi * Complex.I / 8)
    | _, _, _ => 1
  else 0

/-- Ribbon topological twists `θ_1 = 1, θ_ψ = -1, θ_σ = exp(iπ/8)`. -/
noncomputable def isingTwist : IsingObj → ℂ
  | .one => 1 | .psi => -1 | .sigma => Complex.exp (Real.pi * Complex.I / 8)

lemma isingR_ss_one : isingR .sigma .sigma .one = zeta16⁻¹ := by
  simp only [isingR, isingN, ↓reduceIte]; unfold zeta16; rw [← Complex.exp_neg]; congr 1; ring
lemma isingR_ss_psi : isingR .sigma .sigma .psi = zeta16 ^ 3 := by
  simp only [isingR, isingN, ↓reduceIte]; unfold zeta16; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma isingTwist_sigma : isingTwist .sigma = zeta16 := rfl

/-- Unitarity of the Ising `R`-symbols. -/
theorem isingR_unitary (a b c : IsingObj) (h : isingN a b c = 1) :
    isingR a b c * star (isingR a b c) = 1 := by
  cases a <;> cases b <;> cases c <;> simp only [isingN] at h <;> try contradiction
  all_goals first
    | (simp [isingR, isingN]; done)
    | (rw [isingR_ss_one, ← zeta16_star, star_star, mul_comm, zeta16_mul_star])
    | (rw [isingR_ss_psi, star_pow, ← mul_pow, zeta16_mul_star, one_pow])

/-- Ribbon balancing axiom `R^{a,b}_c R^{b,a}_c = θ_c / (θ_a θ_b)` for `Ising`. -/
theorem ising_balancing (a b c : IsingObj) (h : isingN a b c = 1) :
    isingR a b c * isingR b a c = isingTwist c / (isingTwist a * isingTwist b) := by
  have hz := zeta16_ne_zero
  cases a <;> cases b <;> cases c <;> simp only [isingN] at h <;> try contradiction
  all_goals first
    | (simp [isingR, isingN, isingTwist]; done)
    | (rw [isingR_ss_one, isingTwist, isingTwist_sigma]; field_simp)
    | (rw [isingR_ss_psi, isingTwist, isingTwist_sigma]; field_simp
       calc zeta16 ^ 8 = (zeta16 ^ 4) ^ 2 := by ring
         _ = -1 := by rw [zeta16_pow_four, Complex.I_sq])

private lemma ising_hex_identities :
    (zeta16⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) * zeta16⁻¹ =
      (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * (Real.sqrt 2 : ℂ)⁻¹) ∧
    (zeta16⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) * zeta16 ^ 3 =
      (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * (-(Real.sqrt 2 : ℂ)⁻¹)) ∧
    (zeta16 ^ 3 * (-(Real.sqrt 2 : ℂ)⁻¹) * zeta16 ^ 3 =
      (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ + (-(Real.sqrt 2 : ℂ)⁻¹) * (-Complex.I) * (-(Real.sqrt 2 : ℂ)⁻¹)) ∧
    (zeta16⁻¹ * (-Complex.I) = zeta16 ^ 3 * (-1) ∧ zeta16 ^ 3 * (-Complex.I) = zeta16⁻¹) := by
  have hz := zeta16_ne_zero; have h2 := sqrt2_ne_zero_C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc zeta16⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * zeta16⁻¹ = zeta16⁻¹ ^ 2 * (Real.sqrt 2 : ℂ)⁻¹ := by ring
      _ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) ^ 2 := by rw [zeta16_inv_sq]; ring
      _ = (1 - Complex.I) / 2 := by rw [sqrt2_sq_C]
      _ = _ := by
          have hr : (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ +
              (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ =
              ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 - Complex.I) := by ring
          rw [hr, inv_sqrt2_mul_C]; ring
  · calc zeta16⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * zeta16 ^ 3 = zeta16 ^ 2 * (Real.sqrt 2 : ℂ)⁻¹ := by field_simp
      _ = (1 + Complex.I) / (Real.sqrt 2 : ℂ) ^ 2 := by rw [zeta16_pow_two]; ring
      _ = (1 + Complex.I) / 2 := by rw [sqrt2_sq_C]
      _ = _ := by
          have hr : (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ +
              (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * (-(Real.sqrt 2 : ℂ)⁻¹) =
              ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by ring
          rw [hr, inv_sqrt2_mul_C]; ring
  · calc zeta16 ^ 3 * (-(Real.sqrt 2 : ℂ)⁻¹) * zeta16 ^ 3 = -(zeta16 ^ 6 * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) ^ 2 := by rw [zeta16_pow_six]; ring
      _ = (1 - Complex.I) / 2 := by rw [sqrt2_sq_C]
      _ = _ := by
          have hr : (Real.sqrt 2 : ℂ)⁻¹ * 1 * (Real.sqrt 2 : ℂ)⁻¹ +
              (-(Real.sqrt 2 : ℂ)⁻¹) * (-Complex.I) * (-(Real.sqrt 2 : ℂ)⁻¹) =
              ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 - Complex.I) := by ring
          rw [hr, inv_sqrt2_mul_C]; ring
  · rw [← zeta16_pow_four]; field_simp
  · rw [← zeta16_pow_four]; field_simp
    calc -zeta16 ^ 8 = -(zeta16 ^ 4) ^ 2 := by ring
      _ = 1 := by rw [zeta16_pow_four, Complex.I_sq]; ring

/-- **First Mac Lane Hexagon Equation for `Ising`** across all `3⁶ = 729` labellings. -/
theorem ising_hexagon1 (a b c d e g : IsingObj) :
    isingR a b e * (isingF b a c d e g : ℂ) * isingR a c g =
      ∑ f : IsingObj, (isingF a b c d e f : ℂ) * isingR a f d * (isingF b c a d f g : ℂ) := by
  by_cases hadm : isingN a b e = 1 ∧ isingN e c d = 1 ∧ isingN a c g = 1 ∧ isingN b g d = 1
  · rcases hadm with ⟨h1, h2, h3, h4⟩
    have ⟨hh00, hh01, hh11, hrot1, hrot2⟩ := ising_hex_identities
    cases a <;> cases b <;> cases e <;> simp only [isingN] at h1 <;> try contradiction
    all_goals cases c <;> cases d <;> simp only [isingN] at h2 <;> try contradiction
    all_goals cases g <;> simp only [isingN] at h3 h4 <;> try contradiction
    all_goals
      simp only [sum_isingObj, isingR_ss_one, isingR_ss_psi]
      simp only [isingF, isingAdmissible, isingN, isingR, ↓reduceIte, reduceCtorEq,
        Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_inv,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, and_self, and_true, and_false]
      try first | rfl | ring1 | linear_combination hh00 | linear_combination -hh00 | linear_combination hh01 | linear_combination -hh01 | linear_combination hh11 | linear_combination -hh11 | linear_combination hrot1 | linear_combination -hrot1 | linear_combination hrot2 | linear_combination -hrot2 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  · rw [show isingR a b e * (isingF b a c d e g : ℂ) * isingR a c g = 0 from by
      have hna : ¬ isingAdmissible b a c d e g := fun h =>
        hadm ⟨isingN_comm b a e ▸ h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      rw [isingF_eq_zero_of_not_admissible hna]; simp, Finset.sum_eq_zero fun f _ => by
      by_cases h1 : isingAdmissible a b c d e f
      · by_cases h2 : isingAdmissible b c a d f g
        · exact absurd ⟨h1.1, h1.2.1, isingN_comm c a g ▸ h2.2.2.1, h2.2.2.2⟩ hadm
        · rw [isingF_eq_zero_of_not_admissible h2]; simp
      · rw [isingF_eq_zero_of_not_admissible h1]; simp]

/-- **Second Mac Lane Hexagon Equation for `Ising`** across all `3⁶ = 729` labellings. -/
theorem ising_hexagon2 (a b c d f g : IsingObj) :
    isingR b c f * star (isingF a c b d g f : ℂ) * isingR a c g =
      ∑ e : IsingObj, star (isingF a b c d e f : ℂ) * isingR e c d * star (isingF c a b d g e : ℂ) := by
  have hreal : ∀ x y z w u v, star (isingF x y z w u v : ℂ) = (isingF x y z w u v : ℂ) :=
    fun _ _ _ _ _ _ => Complex.conj_ofReal _
  simp_rw [hreal]
  by_cases hadm : isingN b c f = 1 ∧ isingN a f d = 1 ∧ isingN a c g = 1 ∧ isingN g b d = 1
  · rcases hadm with ⟨h1, h2, h3, h4⟩
    have ⟨hh00, hh01, hh11, hrot1, hrot2⟩ := ising_hex_identities
    cases b <;> cases c <;> cases f <;> simp only [isingN] at h1 <;> try contradiction
    all_goals cases a <;> cases d <;> simp only [isingN] at h2 <;> try contradiction
    all_goals cases g <;> simp only [isingN] at h3 h4 <;> try contradiction
    all_goals
      simp only [sum_isingObj, isingR_ss_one, isingR_ss_psi]
      simp only [isingF, isingAdmissible, isingN, isingR, ↓reduceIte, reduceCtorEq,
        Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_inv,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, and_self, and_true, and_false]
      try first | rfl | ring1 | linear_combination hh00 | linear_combination -hh00 | linear_combination hh01 | linear_combination -hh01 | linear_combination hh11 | linear_combination -hh11 | linear_combination hrot1 | linear_combination -hrot1 | linear_combination hrot2 | linear_combination -hrot2 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  · rw [show isingR b c f * (isingF a c b d g f : ℂ) * isingR a c g = 0 from by
      have hna : ¬ isingAdmissible a c b d g f := fun h =>
        hadm ⟨isingN_comm c b f ▸ h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      rw [isingF_eq_zero_of_not_admissible hna]; simp, Finset.sum_eq_zero fun e _ => by
      by_cases h1 : isingAdmissible a b c d e f
      · by_cases h2 : isingAdmissible c a b d g e
        · exact absurd ⟨h1.2.2.1, h1.2.2.2, isingN_comm c a g ▸ h2.1, h2.2.1⟩ hadm
        · rw [isingF_eq_zero_of_not_admissible h2]; simp
      · rw [isingF_eq_zero_of_not_admissible h1]; simp]

/-! ### 4. Modular `S`, `T`, Chiral Central Charge `c_- = 1/2`, Verlinde, & No Boundary -/

/-- Modular `S`-matrix of `Ising` derived from `S_{a,b} = (1 / D) ∑_c N_{a,b}^c d_c θ_c / (θ_a θ_b)`. -/
noncomputable def isingS : Matrix IsingObj IsingObj ℂ := Matrix.of fun a b =>
  (1 / (isingTotalDim : ℂ)) *
    ∑ c : IsingObj, (isingN a b c : ℂ) * (isingDim c : ℂ) * (isingTwist c / (isingTwist a * isingTwist b))

/-- Modular `T`-matrix `diag(1, -1, exp(iπ/8))` of `Ising`. -/
noncomputable def isingT : Matrix IsingObj IsingObj ℂ := Matrix.diagonal isingTwist

/-- Exact evaluation `S = (1 / 2) !![1, 1, √2; 1, 1, -√2; √2, -√2, 0]` from the ribbon formula. -/
theorem isingS_eval (a b : IsingObj) :
    isingS a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .one, .psi | .psi, .one | .psi, .psi => 1
      | .one, .sigma | .sigma, .one => (Real.sqrt 2 : ℂ)
      | .psi, .sigma | .sigma, .psi => -(Real.sqrt 2 : ℂ)
      | .sigma, .sigma => 0 := by
  unfold isingS isingTotalDim; simp only [Matrix.of_apply, sum_isingObj]; push_cast; congr 1
  cases a <;> cases b <;> (simp [isingN, isingDim, isingTwist]; try ring)

theorem isingS_symm : isingS.transpose = isingS := by
  ext a b; cases a <;> cases b <;> simp [Matrix.transpose_apply, isingS_eval]

theorem isingS_star_eq (a b : IsingObj) : star (isingS a b) = isingS a b := by
  rw [isingS_eval]; cases a <;> cases b <;> simp [Complex.conj_ofReal]

theorem isingS_sq : isingS * isingS = 1 := by
  ext a b; rw [Matrix.mul_apply, sum_isingObj]; simp only [isingS_eval, Matrix.one_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq] <;>
    first | ring1 | linear_combination (1 / 4 : ℂ) * sqrt2_sq_C | linear_combination -(1 / 4 : ℂ) * sqrt2_sq_C | linear_combination (1 / 2 : ℂ) * sqrt2_sq_C

theorem isingS_unitary : isingS.conjTranspose * isingS = 1 := by
  have hconj : isingS.conjTranspose = isingS := by
    ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, isingS_eval]
  rw [hconj, isingS_sq]

lemma ising_central_charge_phase :
    Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) / 8) = zeta16 := by
  unfold zeta16; congr 1; ring

/-- Exact Gauss sum `τ_+ = ∑_a d_a² θ_a = 2 exp(2πi · (1/2) / 8)` (`c_- = 1/2`). -/
theorem ising_gauss_sum :
    ∑ a : IsingObj, (isingDim a : ℂ) ^ 2 * isingTwist a =
      (isingTotalDim : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) / 8) := by
  rw [sum_isingObj, ising_central_charge_phase, isingTwist_sigma]
  simp only [isingDim, isingTwist, isingTotalDim, Complex.ofReal_one,
    Complex.ofReal_ofNat, one_pow, mul_neg, mul_one, sqrt2_sq_C]
  ring

private lemma isingST_apply (a b : IsingObj) :
    (isingS * isingT) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .psi, .one => 1
      | .one, .psi | .psi, .psi => -1
      | .one, .sigma => (Real.sqrt 2 : ℂ) * zeta16
      | .psi, .sigma => -(Real.sqrt 2 : ℂ) * zeta16
      | .sigma, .one => (Real.sqrt 2 : ℂ)
      | .sigma, .psi => (Real.sqrt 2 : ℂ)
      | .sigma, .sigma => 0 := by
  rw [Matrix.mul_apply, sum_isingObj]
  cases a <;> cases b <;>
    simp only [isingT, Matrix.diagonal_apply, ↓reduceIte, reduceCtorEq, mul_zero, add_zero, zero_add,
      isingS_eval, isingTwist_sigma] <;> (try simp only [isingTwist]) <;> ring

/-- Projective modular relation `(S T)³ = exp(2πi · (1/2) / 8) · S²` (`c_- = 1/2`) for `Ising`. -/
theorem ising_modular_ST3 :
    (isingS * isingT) ^ 3 =
      Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) / 8) • (isingS * isingS) := by
  have hA2 : ∀ a b : IsingObj, ((isingS * isingT) * (isingS * isingT)) a b = (1 / 2 : ℂ) *
      match a, b with
      | .one, .one | .one, .psi => zeta16
      | .psi, .one | .psi, .psi => -zeta16
      | .one, .sigma | .psi, .sigma => (Real.sqrt 2 : ℂ) * zeta16
      | .sigma, .one => (Real.sqrt 2 : ℂ)
      | .sigma, .psi => -(Real.sqrt 2 : ℂ)
      | .sigma, .sigma => 0 := by
    intro a b; rw [Matrix.mul_apply, sum_isingObj]; simp only [isingST_apply]
    cases a <;> cases b <;> first | ring1 | linear_combination (1 / 4 : ℂ) * zeta16 * sqrt2_sq_C | linear_combination -(1 / 4 : ℂ) * zeta16 * sqrt2_sq_C
  rw [isingS_sq, ising_central_charge_phase, pow_succ, pow_two]
  ext a b; rw [Matrix.mul_apply, sum_isingObj]
  simp only [hA2, isingST_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq, mul_one, mul_zero] <;>
    first | ring1 | linear_combination (1 / 4 : ℂ) * zeta16 * sqrt2_sq_C | linear_combination (1 / 2 : ℂ) * zeta16 * sqrt2_sq_C

/-- **Verlinde Formula and Integrality for `Ising`** across all `3³ = 27` fusion triples. -/
theorem ising_verlinde (a b c : IsingObj) :
    ∑ x : IsingObj, isingS a x * isingS b x * star (isingS c x) / isingS .one x =
      (isingN a b c : ℂ) := by
  have h2ne := sqrt2_ne_zero_C
  rw [sum_isingObj]; simp_rw [isingS_star_eq]; simp only [isingS_eval, isingN]
  cases a <;> cases b <;> cases c <;>
    simp only [↓reduceIte, reduceCtorEq, Nat.cast_one, Nat.cast_zero] <;> field_simp <;>
    (try simp only [sqrt2_sq_C]) <;> ring

/-- A bosonic modular-invariant Lagrangian boundary vector of `Ising`. -/
def IsLagrangianVectorIsing (v : IsingObj → ℕ) : Prop :=
  v .one = 1 ∧ (∀ a : IsingObj, 0 < v a → isingTwist a = 1) ∧
  (∀ a : IsingObj, ∑ b : IsingObj, isingS a b * (v b : ℂ) = (v a : ℂ)) ∧
  ∑ a : IsingObj, (v a : ℝ) * isingDim a = isingTotalDim

/-- Chiral `Ising` admits **no** bosonic Lagrangian boundary vector (`c_- = 1/2 ≠ 0 mod 8`). -/
theorem ising_no_lagrangian : ¬ ∃ v : IsingObj → ℕ, IsLagrangianVectorIsing v := by
  rintro ⟨v, hv1, hbos, _, hdim⟩
  have hvpsi : v .psi = 0 := by
    by_contra hne
    have h := hbos .psi (Nat.pos_of_ne_zero hne); simp [isingTwist] at h; norm_num at h
  have hvsigma : v .sigma = 0 := by
    by_contra hne
    exact zeta16_ne_one (hbos .sigma (Nat.pos_of_ne_zero hne))
  rw [sum_isingObj, hv1, hvpsi, hvsigma] at hdim
  simp [isingDim, isingTotalDim] at hdim

/-! ### 5. Master Summary Theorem (`fibonacci_and_ising_mtc_master`) -/

/-- Master summary uniting the Fibonacci MTC (`c_- = 14/5`), Doubled Fibonacci SymTFT `Z(Fib)`
(`c_- = 0`, unique Lagrangian boundary `L = 1 ⊕ ττ̄`), and Ising MTC (`SU(2)₂`, `c_- = 1/2`). -/
theorem fibonacci_and_ising_mtc_master :
    -- Fibonacci MTC: Pentagon, both Hexagons, balancing, modular (S, T), Verlinde, irrationality, no boundary
    (∀ a b c d e f g k l : FibObj,
      fibF f c d e g l * fibF a b l e f k =
        ∑ h : FibObj, fibF a b c g f h * fibF a h d e g k * fibF b c d k h l) ∧
    (∀ a b c d e g : FibObj,
      fibR a b e * (fibF b a c d e g : ℂ) * fibR a c g =
        ∑ f : FibObj, (fibF a b c d e f : ℂ) * fibR a f d * (fibF b c a d f g : ℂ)) ∧
    (∀ a b c d f g : FibObj,
      fibR b c f * star (fibF a c b d g f : ℂ) * fibR a c g =
        ∑ e : FibObj, star (fibF a b c d e f : ℂ) * fibR e c d * star (fibF c a b d g e : ℂ)) ∧
    (fibS * fibS = 1 ∧
      (fibS * fibT) ^ 3 = Complex.exp (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8) • (fibS * fibS)) ∧
    (∀ a b c : FibObj,
      ∑ x : FibObj, fibS a x * fibS b x * star (fibS c x) / fibS .one x = (fibN a b c : ℂ)) ∧
    (Irrational (fibDim .tau) ∧ Irrational fibTotalDimSq ∧ ¬ ∃ v, IsLagrangianVectorFib v) ∧
    -- Doubled Fibonacci SymTFT Z(Fib): (ST)³ = S², Verlinde across 64 triples, unique boundary L = 1 ⊕ ττ̄
    (dfibS * dfibS = 1 ∧ (dfibS * dfibT) ^ 3 = dfibS * dfibS ∧
      (∀ a b c : DFibObj,
        ∑ x : DFibObj, dfibS a x * dfibS b x * star (dfibS c x) / dfibS (.one, .one) x = (dfibN a b c : ℂ)) ∧
      (∀ v : DFibObj → ℕ, IsLagrangianVectorDFib v ↔ v = dfibCanonicalLagrangian)) ∧
    -- Ising MTC (SU(2)₂): Pentagon, both Hexagons, modular (S, T), Verlinde across 27 triples, irrationality, no boundary
    (∀ a b c d e f g k l : IsingObj,
      isingF f c d e g l * isingF a b l e f k =
        ∑ h : IsingObj, isingF a b c g f h * isingF a h d e g k * isingF b c d k h l) ∧
    (∀ a b c d e g : IsingObj,
      isingR a b e * (isingF b a c d e g : ℂ) * isingR a c g =
        ∑ f : IsingObj, (isingF a b c d e f : ℂ) * isingR a f d * (isingF b c a d f g : ℂ)) ∧
    (∀ a b c d f g : IsingObj,
      isingR b c f * star (isingF a c b d g f : ℂ) * isingR a c g =
        ∑ e : IsingObj, star (isingF a b c d e f : ℂ) * isingR e c d * star (isingF c a b d g e : ℂ)) ∧
    (isingS * isingS = 1 ∧
      (isingS * isingT) ^ 3 = Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) / 8) • (isingS * isingS)) ∧
    (∀ a b c : IsingObj,
      ∑ x : IsingObj, isingS a x * isingS b x * star (isingS c x) / isingS .one x = (isingN a b c : ℂ)) ∧
    (Irrational (isingDim .sigma) ∧ ¬ ∃ v, IsLagrangianVectorIsing v) :=
  ⟨fib_pentagon, fib_hexagon1, fib_hexagon2, ⟨fibS_sq, fib_modular_ST3⟩, fib_verlinde,
   ⟨phi_irrational, fibTotalDimSq_irrational, fib_no_lagrangian⟩,
   ⟨dfibS_sq, dfib_modular_ST3, dfib_verlinde, dfib_lagrangian_unique⟩,
   ising_pentagon, ising_hexagon1, ising_hexagon2, ⟨isingS_sq, ising_modular_ST3⟩, ising_verlinde,
   ⟨irrational_sqrt_two, ising_no_lagrangian⟩⟩

end EverythingIsALie.TQFT.NonGroupMTC
