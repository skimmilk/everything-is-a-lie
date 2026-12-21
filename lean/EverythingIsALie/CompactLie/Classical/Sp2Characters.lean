/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.Spin5Sp2
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl

/-!
# Compact `Sp(2) ≅ Spin(5)` Characters, `ℤ₂` Parity, 2D Weyl Orthogonality, and `C₂ ≅ B₂` Clebsch–Gordan

Maximal torus `T² ⊂ Sp(2)` and center `Z(Sp(2)) = {±1}`, Weyl group `W(C₂) = (ℤ₂)² ⋊ S₂` of order `8`,
exact root-product and trigonometric factorizations of the `Sp(2)` Weyl denominator, all-weight
characters `sp2Char a b` with exact Weyl character and dimension formulas, bridges to concrete compact
`Sp(2)` and `SO(5)` representations `1, 4, 5, 10, 14` with `ℤ₂` parity, exact 2D Weyl-measure
`intervalIntegral` orthogonality on `T²`, general `4`-Pieri rule, and `C₂ ≅ B₂` tensor decompositions
`4 ⊗ 4 = 10 ⊕ 5 ⊕ 1`, `4 ⊗ 5 = 16 ⊕ 4`, and `5 ⊗ 5 = 14 ⊕ 10 ⊕ 1` with 2D Weyl-integral multiplicities.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev Mat2Sum := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)

private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by
  unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by
  unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (k : ℤ) (s t : ℝ) : eI k (s + t) = eI k s * eI k t := by
  unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_zero (k : ℤ) : eI k 0 = 1 := by simp [eI]
private lemma eI_zero_left (θ : ℝ) : eI 0 θ = 1 := by simp [eI]
private lemma eI_one_mul_neg_one (t : ℝ) : eI 1 t * eI (-1) t = 1 := by rw [eI_mul]; simp [eI]
private lemma eI_two (t : ℝ) : eI 2 t = eI 1 t * eI 1 t ∧ eI (-2) t = eI (-1) t * eI (-1) t :=
  ⟨by rw [eI_mul]; rfl, by rw [eI_mul]; rfl⟩
private lemma eI_double (t : ℝ) : eI 1 (t + t) = eI 2 t ∧ eI (-1) (t + t) = eI (-2) t :=
  ⟨by unfold eI; congr 1; push_cast; ring, by unfold eI; congr 1; push_cast; ring⟩
private lemma eI_pi (k : ℤ) : eI k Real.pi = (-1 : ℂ) ^ k := by
  unfold eI; rw [show (k : ℂ) * (Real.pi : ℂ) * Complex.I = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
private lemma eI_sub_inv_eq_sin (θ : ℝ) : eI 1 θ - eI (-1) θ = 2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]; unfold eI; field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; simp
private lemma eI_add_inv_eq_cos (θ : ℝ) : eI 1 θ + eI (-1) θ = 2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; unfold eI; simp; ring

/-! ### 1. Maximal Torus `T² ⊂ Sp(2)` and Center `Z(Sp(2)) = {±1}` -/

/-- Diagonal eigenvalues `(e^{iθ₁}, e^{iθ₂}, e^{-iθ₁}, e^{-iθ₂})` and torus embedding `T² ⊂ Sp(2)`. -/
def sp2TorusDiag (θ₁ θ₂ : ℝ) : Fin 2 ⊕ Fin 2 → ℂ
  | Sum.inl ⟨0, _⟩ => eI 1 θ₁ | Sum.inl ⟨1, _⟩ => eI 1 θ₂
  | Sum.inr ⟨0, _⟩ => eI (-1) θ₁ | Sum.inr ⟨1, _⟩ => eI (-1) θ₂
def sp2Torus (θ₁ θ₂ : ℝ) : CompactSp 2 :=
  ⟨⟨Matrix.diagonal (sp2TorusDiag θ₁ θ₂), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hst (k : ℤ) (t : ℝ) : eI k t * (starRingEnd ℂ) (eI k t) = 1 := by
      rw [← Complex.star_def, star_eI, eI_mul, add_neg_cancel, eI_zero_left]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp2TorusDiag, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal, hst]⟩,
   by
    have h1 (t : ℝ) : eI (-1) t * eI 1 t = 1 := by rw [eI_mul]; simp [eI]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp2TorusDiag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Matrix.diagonal, eI_one_mul_neg_one, h1]⟩
theorem sp2Torus_zero : sp2Torus 0 0 = 1 := Subtype.ext <| Subtype.ext <| by
  change Matrix.diagonal (sp2TorusDiag 0 0) = (1 : Mat2Sum); ext i j; fin_cases i <;> fin_cases j <;> simp [sp2TorusDiag, eI_zero]
theorem sp2Torus_add (θ₁ θ₂ φ₁ φ₂ : ℝ) : sp2Torus (θ₁ + φ₁) (θ₂ + φ₂) = sp2Torus θ₁ θ₂ * sp2Torus φ₁ φ₂ :=
  Subtype.ext <| Subtype.ext <| by
    change Matrix.diagonal (sp2TorusDiag (θ₁ + φ₁) (θ₂ + φ₂)) = Matrix.diagonal (sp2TorusDiag θ₁ θ₂) * Matrix.diagonal (sp2TorusDiag φ₁ φ₂)
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [sp2TorusDiag, eI_add]
theorem sp2Torus_pi_pi : sp2Torus Real.pi Real.pi = (-1 : CompactSp 2) := Subtype.ext <| Subtype.ext <| by
  change Matrix.diagonal (sp2TorusDiag Real.pi Real.pi) = -(1 : Mat2Sum); ext i j; fin_cases i <;> fin_cases j <;> simp [sp2TorusDiag, eI_pi]
theorem sp2NegOne_center (U : CompactSp 2) : (-1 : CompactSp 2) * U = U * (-1 : CompactSp 2) :=
  Subtype.ext <| Subtype.ext <| by change (-(1 : Mat2Sum)) * U.1.1 = U.1.1 * (-(1 : Mat2Sum)); simp

/-! ### 2. Weyl Group `W(C₂) = (ℤ₂)² ⋊ S₂`, Weyl Denominator, and Exact Factorizations -/

/-- The rank-2 hyperoctahedral Weyl group `W(C₂) = (ℤ₂)² ⋊ S₂` of order `8`. -/
abbrev WeylC2 := Bool × Bool × Bool
def weylC2Sign (w : WeylC2) : ℤ := (if w.1 then -1 else 1) * (if w.2.1 then -1 else 1) * (if w.2.2 then -1 else 1)
def weylC2Act1 (w : WeylC2) (m₁ m₂ : ℤ) : ℤ := (if w.1 then -1 else 1) * (if w.2.2 then m₂ else m₁)
def weylC2Act2 (w : WeylC2) (m₁ m₂ : ℤ) : ℤ := (if w.2.1 then -1 else 1) * (if w.2.2 then m₁ else m₂)
theorem card_weylC2 : Fintype.card WeylC2 = 8 := by decide

/-- Shifted highest weight `λ + ρ = (a + b + 2, b + 1)`, `W(C₂)` alternating sum `sp2WeylAlt`, and Weyl denominator `Δ = A_{0,0}`. -/
def sp2Shifted1 (a b : ℕ) : ℤ := (a : ℤ) + (b : ℤ) + 2
def sp2Shifted2 (b : ℕ) : ℤ := (b : ℤ) + 1
def sp2Freq1 (a b : ℕ) (w : WeylC2) : ℤ := weylC2Act1 w (sp2Shifted1 a b) (sp2Shifted2 b)
def sp2Freq2 (a b : ℕ) (w : WeylC2) : ℤ := weylC2Act2 w (sp2Shifted1 a b) (sp2Shifted2 b)
def sp2Alt (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑ w : WeylC2, (weylC2Sign w : ℂ) * eI (weylC2Act1 w m₁ m₂) θ₁ * eI (weylC2Act2 w m₁ m₂) θ₂
def sp2WeylAlt (a b : ℕ) (θ₁ θ₂ : ℝ) : ℂ := sp2Alt (sp2Shifted1 a b) (sp2Shifted2 b) θ₁ θ₂
def sp2WeylDenom (θ₁ θ₂ : ℝ) : ℂ := sp2WeylAlt 0 0 θ₁ θ₂
theorem sp2Alt_eq_det (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    sp2Alt m₁ m₂ θ₁ θ₂ = (eI m₁ θ₁ - eI (-m₁) θ₁) * (eI m₂ θ₂ - eI (-m₂) θ₂) -
      (eI m₂ θ₁ - eI (-m₂) θ₁) * (eI m₁ θ₂ - eI (-m₁) θ₂) := by
  unfold sp2Alt weylC2Sign weylC2Act1 weylC2Act2
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Int.cast_one, Int.cast_neg, Int.cast_mul]; ring
private lemma sp2Alt_self (m : ℤ) (θ₁ θ₂ : ℝ) : sp2Alt m m θ₁ θ₂ = 0 := by rw [sp2Alt_eq_det]; ring
private lemma sp2Alt_zero_right (m : ℤ) (θ₁ θ₂ : ℝ) : sp2Alt m 0 θ₁ θ₂ = 0 := by rw [sp2Alt_eq_det]; simp [eI_zero_left]

/-- Exact algebraic, positive-root, and trigonometric factorizations of `sp2WeylDenom` on `T²`. -/
theorem sp2WeylDenom_eq_factor (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ = (eI 1 θ₁ - eI (-1) θ₁) * (eI 1 θ₂ - eI (-1) θ₂) * ((eI 1 θ₁ + eI (-1) θ₁) - (eI 1 θ₂ + eI (-1) θ₂)) := by
  rw [sp2WeylDenom, sp2WeylAlt, sp2Alt_eq_det]
  change (eI 2 θ₁ - eI (-2) θ₁) * (eI 1 θ₂ - eI (-1) θ₂) - (eI 1 θ₁ - eI (-1) θ₁) * (eI 2 θ₂ - eI (-2) θ₂) = _
  rw [(eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]; ring
theorem sp2WeylDenom_eq_root_prod (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ = (eI 1 θ₁ - eI (-1) θ₁) * (eI 1 θ₂ - eI (-1) θ₂) *
      (eI 1 ((θ₁ + θ₂) / 2) - eI (-1) ((θ₁ + θ₂) / 2)) * (eI 1 ((θ₁ - θ₂) / 2) - eI (-1) ((θ₁ - θ₂) / 2)) := by
  rw [sp2WeylDenom_eq_factor, mul_assoc ((eI 1 θ₁ - eI (-1) θ₁) * (eI 1 θ₂ - eI (-1) θ₂))]; congr 1
  have h1 : eI 1 ((θ₁ + θ₂) / 2) * eI 1 ((θ₁ - θ₂) / 2) = eI 1 θ₁ := by rw [← eI_add]; congr 1; ring
  have h2 : eI (-1) ((θ₁ + θ₂) / 2) * eI (-1) ((θ₁ - θ₂) / 2) = eI (-1) θ₁ := by rw [← eI_add]; congr 1; ring
  have h3 : eI 1 ((θ₁ + θ₂) / 2) * eI (-1) ((θ₁ - θ₂) / 2) = eI 1 θ₂ := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : eI (-1) ((θ₁ + θ₂) / 2) * eI 1 ((θ₁ - θ₂) / 2) = eI (-1) θ₂ := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -(h1 + h2 - h3 - h4)
theorem sp2WeylDenom_eq_trig (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ = ((-8 * Real.sin θ₁ * Real.sin θ₂ * (Real.cos θ₁ - Real.cos θ₂) : ℝ) : ℂ) ∧
    sp2WeylDenom θ₁ θ₂ = ((16 * Real.sin θ₁ * Real.sin θ₂ * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [sp2WeylDenom_eq_factor, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_add_inv_eq_cos, eI_add_inv_eq_cos]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination (8 * (Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ) * ((Real.cos θ₁ : ℂ) - (Real.cos θ₂ : ℂ))) * Complex.I_sq
  · rw [sp2WeylDenom_eq_root_prod, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    linear_combination (16 * (Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ) * (Real.sin ((θ₁ + θ₂) / 2) : ℂ) * (Real.sin ((θ₁ - θ₂) / 2) : ℂ)) * hI4

/-! ### 3. All-Weight `Sp(2)` Character Function `sp2Char`, Weyl Dimension, and `ℤ₂` Parity -/

/-- `SU(2)` spin-`n/2` character `U_n(θ) = ∑_{j=0}^{n} e^{i(n - 2j)θ}` and its zero-shifted form. -/
def sp2ChebU (n : ℕ) (θ : ℝ) : ℂ := ∑ j ∈ Finset.range (n + 1), eI ((n : ℤ) - 2 * (j : ℤ)) θ
def sp2ChebU0 : ℕ → ℝ → ℂ | 0, _ => 0 | n + 1, θ => sp2ChebU n θ
private lemma sp2ChebU_zero (n : ℕ) : sp2ChebU n 0 = (n : ℂ) + 1 := by simp [sp2ChebU, eI_zero]
private lemma sp2ChebU_shift_pi (n : ℕ) (θ : ℝ) : sp2ChebU n (θ + Real.pi) = (-1 : ℂ) ^ n * sp2ChebU n θ := by
  unfold sp2ChebU; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [eI_add, eI_pi, show ((n : ℤ) - 2 * (j : ℤ)) = (n : ℤ) + 2 * (-(j : ℤ)) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, mul_one, zpow_natCast, mul_comm]
private lemma sp2ChebU0_mul_sin (n : ℕ) (θ : ℝ) : (eI 1 θ - eI (-1) θ) * sp2ChebU0 n θ = eI (n : ℤ) θ - eI (-(n : ℤ)) θ := by
  cases n with
  | zero => simp [sp2ChebU0, eI_zero_left]
  | succ m =>
    simp only [sp2ChebU0, sp2ChebU, Finset.mul_sum]
    have hterm (j : ℕ) : (eI 1 θ - eI (-1) θ) * eI ((m : ℤ) - 2 * (j : ℤ)) θ =
        eI ((m + 1 : ℤ) - 2 * (j : ℤ)) θ - eI ((m + 1 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) θ := by
      rw [sub_mul, eI_mul, eI_mul]; congr 2 <;> push_cast <;> ring
    simp_rw [hterm]; rw [Finset.sum_range_sub' (fun j => eI ((m + 1 : ℤ) - 2 * (j : ℤ)) θ) (m + 1)]; congr 1; congr 1; push_cast; ring
private lemma sp2ChebU0_mul_cos (n : ℕ) (θ : ℝ) :
    (eI 1 θ + eI (-1) θ) * sp2ChebU0 (n + 1) θ = sp2ChebU0 (n + 2) θ + sp2ChebU0 n θ := by
  cases n with
  | zero => simp [sp2ChebU0, sp2ChebU, Finset.sum_range_succ, eI_zero_left]
  | succ m =>
    simp only [sp2ChebU0, sp2ChebU, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (m + 2), eI 1 θ * eI ((m + 1 : ℕ) - 2 * (j : ℤ)) θ =
        ∑ j ∈ Finset.range (m + 2), eI ((m + 2 : ℕ) - 2 * (j : ℤ)) θ := Finset.sum_congr rfl fun j _ => by rw [eI_mul]; congr 1; push_cast; ring
    have h2 : ∑ j ∈ Finset.range (m + 2), eI (-1) θ * eI ((m + 1 : ℕ) - 2 * (j : ℤ)) θ =
        ∑ j ∈ Finset.range (m + 2), eI ((m : ℤ) - 2 * (j : ℤ)) θ := Finset.sum_congr rfl fun j _ => by rw [eI_mul]; congr 1; push_cast; ring
    rw [h1, h2, Finset.sum_range_succ (fun j => eI ((m : ℤ) - 2 * (j : ℤ)) θ) (m + 1),
      Finset.sum_range_succ (fun j => eI ((m + 2 : ℕ) - 2 * (j : ℤ)) θ) (m + 2),
      show eI ((m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) θ = eI ((m + 2 : ℕ) - 2 * ((m + 2 : ℕ) : ℤ)) θ by congr 1; push_cast; ring]; ring

/-- Explicit all-weight compact `Sp(2) ≅ Spin(5)` character `χ_{a,b}(θ₁, θ₂)` and Weyl dimension. -/
def sp2Char (a b : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (b + 1), ∑ i ∈ Finset.range (a + 1), sp2ChebU (a + k - i) θ₁ * sp2ChebU (k + i) θ₂
def sp2WeylDim (a b : ℕ) : ℕ := (a + 1) * (b + 1) * (a + b + 2) * (a + 2 * b + 3) / 6
theorem sp2WeylDim_dvd (a b : ℕ) : 6 ∣ (a + 1) * (b + 1) * (a + b + 2) * (a + 2 * b + 3) := by
  have hmod : ∀ x y : Fin 6, ((x.1 + 1) * (y.1 + 1) * (x.1 + y.1 + 2) * (x.1 + 2 * y.1 + 3)) % 6 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero <| by
    simpa only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using hmod ⟨a % 6, Nat.mod_lt a (by norm_num)⟩ ⟨b % 6, Nat.mod_lt b (by norm_num)⟩
theorem sp2WeylDim_low :
    sp2WeylDim 0 0 = 1 ∧ sp2WeylDim 1 0 = 4 ∧ sp2WeylDim 0 1 = 5 ∧ sp2WeylDim 2 0 = 10 ∧ sp2WeylDim 1 1 = 16 ∧ sp2WeylDim 0 2 = 14 := by decide

/-- **Exact Compact `Sp(2)` Weyl Character Formula on `T²`:** `Δ(θ₁, θ₂) · χ_{a,b}(θ₁, θ₂) = A_{a,b}(θ₁, θ₂)`. -/
theorem sp2_weyl_character_formula (a b : ℕ) (θ₁ θ₂ : ℝ) : sp2WeylDenom θ₁ θ₂ * sp2Char a b θ₁ θ₂ = sp2WeylAlt a b θ₁ θ₂ := by
  let s : ℂ := eI 1 θ₁ + eI (-1) θ₁; let t : ℂ := eI 1 θ₂ + eI (-1) θ₂
  let D (k : ℕ) : ℂ := sp2ChebU0 (a + k + 1) θ₁ * sp2ChebU0 k θ₂ - sp2ChebU0 k θ₁ * sp2ChebU0 (a + k + 1) θ₂
  have hinner (k : ℕ) : (s - t) * (∑ i ∈ Finset.range (a + 1), sp2ChebU (a + k - i) θ₁ * sp2ChebU (k + i) θ₂) = D (k + 1) - D k := by
    rw [Finset.mul_sum]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (a + 1)) : (s - t) * (sp2ChebU (a + k - i) θ₁ * sp2ChebU (k + i) θ₂) =
        (sp2ChebU0 (a + k + 2 - i) θ₁ * sp2ChebU0 (k + 1 + i) θ₂ - sp2ChebU0 (a + k + 2 - (i + 1)) θ₁ * sp2ChebU0 (k + 1 + (i + 1)) θ₂) +
        (sp2ChebU0 (a + k + 1 - (i + 1)) θ₁ * sp2ChebU0 (k + (i + 1)) θ₂ - sp2ChebU0 (a + k + 1 - i) θ₁ * sp2ChebU0 (k + i) θ₂) := by
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs1 := sp2ChebU0_mul_cos (a + k - i) θ₁; have ht1 := sp2ChebU0_mul_cos (k + i) θ₂
      change (s - t) * (sp2ChebU0 (a + k - i + 1) θ₁ * sp2ChebU0 (k + i + 1) θ₂) = _
      rw [show a + k + 2 - (i + 1) = a + k - i + 1 by omega, show a + k + 1 - (i + 1) = a + k - i by omega,
        show a + k + 2 - i = a + k - i + 2 by omega, show a + k + 1 - i = a + k - i + 1 by omega,
        show k + 1 + (i + 1) = k + i + 2 by omega, show k + 1 + i = k + i + 1 by omega, show k + (i + 1) = k + i + 1 by omega]
      linear_combination sp2ChebU0 (k + i + 1) θ₂ * hs1 - sp2ChebU0 (a + k - i + 1) θ₁ * ht1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun i => sp2ChebU0 (a + k + 2 - i) θ₁ * sp2ChebU0 (k + 1 + i) θ₂) (a + 1),
      Finset.sum_range_sub (fun i => sp2ChebU0 (a + k + 1 - i) θ₁ * sp2ChebU0 (k + i) θ₂) (a + 1),
      show a + k + 2 - (a + 1) = k + 1 by omega, show a + k + 1 - (a + 1) = k by omega,
      show k + 1 + (a + 1) = a + (k + 1) + 1 by omega, show k + (a + 1) = a + k + 1 by omega,
      show a + k + 2 = a + (k + 1) + 1 by omega]; simp only [Nat.sub_zero, add_zero, D]; ring
  have hsum : (s - t) * sp2Char a b θ₁ θ₂ = D (b + 1) := by
    unfold sp2Char; rw [Finset.mul_sum]; simp_rw [hinner, Finset.sum_range_sub D (b + 1)]; simp [D, sp2ChebU0]
  rw [sp2WeylDenom_eq_factor, mul_assoc, hsum, sp2WeylAlt, sp2Alt_eq_det,
    show sp2Shifted1 a b = ((a + (b + 1) + 1 : ℕ) : ℤ) by unfold sp2Shifted1; push_cast; ring,
    show sp2Shifted2 b = ((b + 1 : ℕ) : ℤ) by unfold sp2Shifted2; push_cast; ring,
    ← sp2ChebU0_mul_sin (a + (b + 1) + 1) θ₁, ← sp2ChebU0_mul_sin (b + 1) θ₂,
    ← sp2ChebU0_mul_sin (b + 1) θ₁, ← sp2ChebU0_mul_sin (a + (b + 1) + 1) θ₂]; simp only [D]; ring
theorem sp2Char_continuous (a b : ℕ) : Continuous (fun p : ℝ × ℝ => sp2Char a b p.1 p.2) := by
  have hU (n : ℕ) : Continuous (fun θ : ℝ => sp2ChebU n θ) := continuous_finsetSum _ fun _ _ =>
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ((hU _).comp continuous_fst).mul ((hU _).comp continuous_snd)

/-- Exact evaluation at `(0, 0)` equals the Weyl dimension `sp2WeylDim a b`. -/
theorem sp2Char_zero (a b : ℕ) : sp2Char a b 0 0 = (sp2WeylDim a b : ℂ) := by
  have hlin (n : ℕ) (x y : ℂ) : 6 * ∑ i ∈ Finset.range n, (x - (i : ℂ)) * (y + (i : ℂ)) =
      (n : ℂ) * (6 * x * y + 3 * ((n : ℂ) - 1) * (x - y) - ((n : ℂ) - 1) * (2 * (n : ℂ) - 1)) := by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hinner (k : ℕ) : 6 * ∑ i ∈ Finset.range (a + 1), sp2ChebU (a + k - i) 0 * sp2ChebU (k + i) 0 =
      ((a : ℂ) + 1) * (6 * ((k : ℂ) + 1) ^ 2 + 6 * (a : ℂ) * ((k : ℂ) + 1) + (a : ℂ) ^ 2 - (a : ℂ)) := by
    have hc : ∑ i ∈ Finset.range (a + 1), sp2ChebU (a + k - i) 0 * sp2ChebU (k + i) 0 =
        ∑ i ∈ Finset.range (a + 1), (((k : ℂ) + 1 + (a : ℂ)) - (i : ℂ)) * (((k : ℂ) + 1) + (i : ℂ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [sp2ChebU_zero, sp2ChebU_zero, Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; push_cast; ring
    rw [hc, hlin (a + 1) ((k : ℂ) + 1 + (a : ℂ)) ((k : ℂ) + 1)]; push_cast; ring
  have h6 : 6 * sp2Char a b 0 0 = ((a : ℂ) + 1) * ((b : ℂ) + 1) * ((a : ℂ) + (b : ℂ) + 2) * ((a : ℂ) + 2 * (b : ℂ) + 3) := by
    unfold sp2Char; induction b with
    | zero => rw [Finset.sum_range_one, hinner 0]; push_cast; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, hinner (m + 1)]; push_cast; ring
  have hcast : (6 : ℂ) * (sp2WeylDim a b : ℂ) = ((a : ℂ) + 1) * ((b : ℂ) + 1) * ((a : ℂ) + (b : ℂ) + 2) * ((a : ℂ) + 2 * (b : ℂ) + 3) := by
    exact_mod_cast Nat.mul_div_cancel' (sp2WeylDim_dvd a b)
  linear_combination (h6 - hcast) / 6

/-- Exact `ℤ₂` center shift on `T²` and parity at `-1 = sp2Torus π π`. -/
theorem sp2Char_shift_pi (a b : ℕ) (θ₁ θ₂ : ℝ) : sp2Char a b (θ₁ + Real.pi) (θ₂ + Real.pi) = (-1 : ℂ) ^ a * sp2Char a b θ₁ θ₂ := by
  unfold sp2Char; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [sp2ChebU_shift_pi, sp2ChebU_shift_pi]
  have hpow : (-1 : ℂ) ^ (a + k - i) * (-1 : ℂ) ^ (k + i) = (-1 : ℂ) ^ a := by
    rw [← pow_add, show a + k - i + (k + i) = a + 2 * k by have := Finset.mem_range.mp hi; omega, pow_add, pow_mul]; norm_num
  linear_combination (sp2ChebU (a + k - i) θ₁ * sp2ChebU (k + i) θ₂) * hpow
theorem sp2Char_center (a b : ℕ) : sp2Char a b Real.pi Real.pi = (-1 : ℂ) ^ a * (sp2WeylDim a b : ℂ) := by
  simpa [sp2Char_zero] using sp2Char_shift_pi a b 0 0

/-! ### 4. Real-Module Bridges for Concrete Compact `Sp(2)` and `SO(5)` Representations -/

/-- Trivial 1-dimensional complex representation of `CompactSp 2`. -/
def sp2TrivRep : CompactSp 2 →* Module.End ℂ ℂ where toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl
private lemma sp2Torus_trace (θ₁ θ₂ : ℝ) : (sp2Torus θ₁ θ₂).1.1.trace = eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂ := by
  simp [sp2Torus, sp2TorusDiag, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
private lemma sp2Torus_sq_trace (θ₁ θ₂ : ℝ) :
    ((sp2Torus θ₁ θ₂).1.1 * (sp2Torus θ₁ θ₂).1.1).trace = eI 2 θ₁ + eI (-2) θ₁ + eI 2 θ₂ + eI (-2) θ₂ := by
  have hsq : (sp2Torus θ₁ θ₂).1.1 * (sp2Torus θ₁ θ₂).1.1 = (sp2Torus (θ₁ + θ₁) (θ₂ + θ₂)).1.1 :=
    congrArg (fun U : CompactSp 2 => U.1.1) (sp2Torus_add θ₁ θ₂ θ₁ θ₂).symm
  rw [hsq, sp2Torus_trace, (eI_double θ₁).1, (eI_double θ₁).2, (eI_double θ₂).1, (eI_double θ₂).2]
private lemma sp2Char_00 (θ₁ θ₂ : ℝ) : sp2Char 0 0 θ₁ θ₂ = 1 := by simp [sp2Char, sp2ChebU, eI_zero_left]
private lemma sp2Char_10 (θ₁ θ₂ : ℝ) : sp2Char 1 0 θ₁ θ₂ = eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂ := by
  simp [sp2Char, sp2ChebU, Finset.sum_range_succ, eI_zero_left]; ring
private lemma sp2Char_01 (θ₁ θ₂ : ℝ) : sp2Char 0 1 θ₁ θ₂ = 1 + (eI 1 θ₁ + eI (-1) θ₁) * (eI 1 θ₂ + eI (-1) θ₂) := by
  simp [sp2Char, sp2ChebU, Finset.sum_range_succ, eI_zero_left]
private lemma sp2Char_20 (θ₁ θ₂ : ℝ) : sp2Char 2 0 θ₁ θ₂ =
    (eI 2 θ₁ + eI (-2) θ₁ + eI 2 θ₂ + eI (-2) θ₂) + (eI 1 θ₁ + eI (-1) θ₁) * (eI 1 θ₂ + eI (-1) θ₂) + 2 := by
  simp [sp2Char, sp2ChebU, Finset.sum_range_succ, eI_zero_left]; ring
private lemma sp2Char_11 (θ₁ θ₂ : ℝ) : sp2Char 1 1 θ₁ θ₂ =
    (eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂) * (eI 1 θ₁ + eI (-1) θ₁) * (eI 1 θ₂ + eI (-1) θ₂) := by
  simp only [sp2Char, sp2ChebU, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
  simp only [eI_zero_left, (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]
  linear_combination -2 * (eI 1 θ₁ + eI (-1) θ₁) * eI_one_mul_neg_one θ₂ - 2 * (eI 1 θ₂ + eI (-1) θ₂) * eI_one_mul_neg_one θ₁
private lemma sp2Char_02 (θ₁ θ₂ : ℝ) : sp2Char 0 2 θ₁ θ₂ =
    (eI 2 θ₁ + 1 + eI (-2) θ₁) * (eI 2 θ₂ + 1 + eI (-2) θ₂) + (eI 1 θ₁ + eI (-1) θ₁) * (eI 1 θ₂ + eI (-1) θ₂) + 1 := by
  simp [sp2Char, sp2ChebU, Finset.sum_range_succ, eI_zero_left]; ring
private lemma eI_pair (θ₁ θ₂ : ℝ) : eI 1 θ₁ * eI (-1) θ₁ * (eI 1 θ₂ * eI (-1) θ₂) = 1 := by
  rw [eI_one_mul_neg_one, eI_one_mul_neg_one, mul_one]

/-- Exact character bridges on `T²` for the concrete compact `Sp(2)` representations `1, 4, 5, 10`. -/
theorem sp2_concrete_groupChar_eq (θ₁ θ₂ : ℝ) :
    groupChar sp2TrivRep (sp2Torus θ₁ θ₂) = sp2Char 0 0 θ₁ θ₂ ∧ groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) = sp2Char 1 0 θ₁ θ₂ ∧
    groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂) = sp2Char 0 1 θ₁ θ₂ ∧ groupChar (spAdjGroupRep 2) (sp2Torus θ₁ θ₂) = sp2Char 2 0 θ₁ θ₂ := by
  refine ⟨by simp [groupChar, sp2TrivRep, sp2Char_00], by rw [groupChar, char_spFundGroupRep, sp2Torus_trace, sp2Char_10], ?_, ?_⟩
  · rw [groupChar, char_spAntisym2PrimGroupRep 2 (by norm_num), sp2Torus_trace, sp2Torus_sq_trace, sp2Char_01,
      (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]; linear_combination eI_one_mul_neg_one θ₁ + eI_one_mul_neg_one θ₂
  · rw [groupChar, char_spAdjGroupRep, sp2Torus_trace, sp2Torus_sq_trace, sp2Char_20,
      (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]; linear_combination eI_one_mul_neg_one θ₁ + eI_one_mul_neg_one θ₂
theorem sp2_concrete_groupChar_weylAlt (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ * groupChar sp2TrivRep (sp2Torus θ₁ θ₂) = sp2WeylAlt 0 0 θ₁ θ₂ ∧
    sp2WeylDenom θ₁ θ₂ * groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) = sp2WeylAlt 1 0 θ₁ θ₂ ∧
    sp2WeylDenom θ₁ θ₂ * groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂) = sp2WeylAlt 0 1 θ₁ θ₂ ∧
    sp2WeylDenom θ₁ θ₂ * groupChar (spAdjGroupRep 2) (sp2Torus θ₁ θ₂) = sp2WeylAlt 2 0 θ₁ θ₂ := by
  have h := sp2_concrete_groupChar_eq θ₁ θ₂
  exact ⟨by rw [h.1, sp2_weyl_character_formula], by rw [h.2.1, sp2_weyl_character_formula],
    by rw [h.2.2.1, sp2_weyl_character_formula], by rw [h.2.2.2, sp2_weyl_character_formula]⟩

/-- Exact `Sp(2) ≅ Spin(5)` tensor character decompositions on `T²`: `4⊗4 = 10⊕5⊕1`, `4⊗5 = 16⊕4`, `5⊗5 = 14⊕10⊕1`. -/
theorem sp2_tensor_char_decomps (θ₁ θ₂ : ℝ) :
    (sp2Char 1 0 θ₁ θ₂ * sp2Char 1 0 θ₁ θ₂ = sp2Char 2 0 θ₁ θ₂ + sp2Char 0 1 θ₁ θ₂ + sp2Char 0 0 θ₁ θ₂) ∧
    (sp2Char 1 0 θ₁ θ₂ * sp2Char 0 1 θ₁ θ₂ = sp2Char 1 1 θ₁ θ₂ + sp2Char 1 0 θ₁ θ₂) ∧
    (sp2Char 0 1 θ₁ θ₂ * sp2Char 0 1 θ₁ θ₂ = sp2Char 0 2 θ₁ θ₂ + sp2Char 2 0 θ₁ θ₂ + sp2Char 0 0 θ₁ θ₂) := by
  refine ⟨?_, by rw [sp2Char_10, sp2Char_01, sp2Char_11]; ring, ?_⟩
  · rw [sp2Char_10, sp2Char_20, sp2Char_01, sp2Char_00, (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]
    linear_combination 2 * eI_one_mul_neg_one θ₁ + 2 * eI_one_mul_neg_one θ₂
  · rw [sp2Char_01, sp2Char_02, sp2Char_20, sp2Char_00, (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]
    linear_combination 2 * (eI 1 θ₁ + eI (-1) θ₁) ^ 2 * eI_one_mul_neg_one θ₂ +
      2 * (eI 1 θ₂ + eI (-1) θ₂) ^ 2 * eI_one_mul_neg_one θ₁ + 4 * eI_one_mul_neg_one θ₁ + 4 * eI_one_mul_neg_one θ₂ - 4 * eI_pair θ₁ θ₂

/-- Direct bridge to the `SO(5)` representations `5`, `10 = Λ²(5)`, and `14 = Sym²₀(5)` along `spin5ToSO5`. -/
theorem sp2_spin5_so5_rep_chars (θ₁ θ₂ : ℝ) :
    ((LinearMap.trace ℝ (Fin 5 → ℝ) (soVecGroupRep 5 (spin5ToSO5 (sp2Torus θ₁ θ₂))) : ℝ) : ℂ) = sp2Char 0 1 θ₁ θ₂ ∧
    ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 (spin5ToSO5 (sp2Torus θ₁ θ₂))) : ℝ) : ℂ) = sp2Char 2 0 θ₁ θ₂ ∧
    ((LinearMap.trace ℝ (soSym2TracelessSpace 5) (soSym2TracelessGroupRep 5 (spin5ToSO5 (sp2Torus θ₁ θ₂))) : ℝ) : ℂ) = sp2Char 0 2 θ₁ θ₂ := by
  have h5 (φ₁ φ₂ : ℝ) : ((spin5ToSO5 (sp2Torus φ₁ φ₂)).1.1.trace : ℂ) = sp2Char 0 1 φ₁ φ₂ := by
    rw [spin5ToSO5_trace_eq_antisym2Prim_char]; exact (sp2_concrete_groupChar_eq φ₁ φ₂).2.2.1
  have hvec : ((LinearMap.trace ℝ (Fin 5 → ℝ) (soVecGroupRep 5 (spin5ToSO5 (sp2Torus θ₁ θ₂))) : ℝ) : ℂ) = sp2Char 0 1 θ₁ θ₂ := by
    rw [char_soVecGroupRep, h5]
  have hadj : ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 (spin5ToSO5 (sp2Torus θ₁ θ₂))) : ℝ) : ℂ) = sp2Char 2 0 θ₁ θ₂ := by
    have hsq : ((spin5ToSO5 (sp2Torus θ₁ θ₂)).1.1 * (spin5ToSO5 (sp2Torus θ₁ θ₂)).1.1).trace =
        (spin5ToSO5 (sp2Torus (θ₁ + θ₁) (θ₂ + θ₂))).1.1.trace :=
      congrArg Matrix.trace <| congrArg (fun O : CompactSO 5 => O.1.1) <|
        (map_mul spin5ToSO5 _ _).symm.trans (congrArg spin5ToSO5 (sp2Torus_add θ₁ θ₂ θ₁ θ₂).symm)
    rw [char_soAdjGroupRep, hsq]; push_cast
    rw [h5, h5, sp2Char_01, sp2Char_01, sp2Char_20, (eI_double θ₁).1, (eI_double θ₁).2, (eI_double θ₂).1, (eI_double θ₂).2,
      (eI_two θ₁).1, (eI_two θ₁).2, (eI_two θ₂).1, (eI_two θ₂).2]
    linear_combination (eI 1 θ₁ ^ 2 + eI (-1) θ₁ ^ 2) * eI_one_mul_neg_one θ₂ +
      (eI 1 θ₂ ^ 2 + eI (-1) θ₂ ^ 2) * eI_one_mul_neg_one θ₁ + 2 * eI_pair θ₁ θ₂
  refine ⟨hvec, hadj, ?_⟩
  have hdec := congrArg Complex.ofReal (char_soVec_sq_decomp 5 (by norm_num) (spin5ToSO5 (sp2Torus θ₁ θ₂)))
  push_cast at hdec; rw [hvec, hadj] at hdec; have h55 := (sp2_tensor_char_decomps θ₁ θ₂).2.2; rw [sp2Char_00] at h55
  linear_combination h55 - hdec

/-- Concrete `ℤ₂` center action on `4`, `5`, and `10` (matching `SO(5) ≅ Sp(2)/{±1}`). -/
theorem sp2_concrete_center_action :
    spFundGroupRep 2 (-1) = (-1 : ℂ) • LinearMap.id ∧ spAntisym2PrimGroupRep 2 (-1) = LinearMap.id ∧
    spAdjGroupRep 2 (-1) = LinearMap.id ∧ spin5ToSO5 (-1) = 1 :=
  ⟨LinearMap.ext fun v => funext fun i => by change ((-(1 : Mat2Sum)) *ᵥ v) i = (-1 : ℂ) * v i; simp [Matrix.neg_mulVec, Matrix.one_mulVec],
   LinearMap.ext fun X => Subtype.ext <| Matrix.ext fun i j => by change ((-(1 : Mat2Sum)) * X.1 * (-(1 : Mat2Sum))ᵀ) i j = X.1 i j; simp,
   LinearMap.ext fun X => Subtype.ext <| Matrix.ext fun i j => by change ((-(1 : Mat2Sum)) * X.1 * (-(1 : Mat2Sum))ᵀ) i j = X.1 i j; simp,
   (spin5ToSO5_ker_iff (-1)).mpr (Or.inr rfl)⟩

/-! ### 5. Exact 2D Weyl-Measure `intervalIntegral` Orthogonality on `T²` -/

private lemma sp2Alt_eq_weylAlt (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    sp2Alt m₁ m₂ θ₁ θ₂ = weylAlt (spCompactWeylData 2) ![m₁, m₂] ![θ₁, θ₂] := by
  rw [← spAlt_eq_weylAlt, sp2Alt_eq_det, spAlt_eq_det, Matrix.det_fin_two]; rfl
private lemma sp2Shift_isStrictDom (a b : ℕ) : (spCompactWeylData 2).IsStrictDom ![sp2Shifted1 a b, sp2Shifted2 b] :=
  spCompactWeylData_isStrictDom (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [sp2Shifted1, sp2Shifted2] at hij ⊢; omega)
    (fun i => by fin_cases i; { simp [sp2Shifted1]; omega }; { simp [sp2Shifted2] })
private lemma sp2Shift_eq_iff {a₁ b₁ a₂ b₂ : ℕ} : (![sp2Shifted1 a₁ b₁, sp2Shifted2 b₁] : Fin 2 → ℤ) = ![sp2Shifted1 a₂ b₂, sp2Shifted2 b₂] ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h => by have h0 := congrFun h 0; have h1 := congrFun h 1; simp [sp2Shifted1, sp2Shifted2] at h0 h1; exact ⟨by omega, by omega⟩,
   fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
private lemma card_sp2CompactWeylData : (Fintype.card (spCompactWeylData 2).W : ℂ) = 8 := by
  change (Fintype.card (WeylBC 2) : ℂ) = 8; rw [card_weylBC]; norm_num

/-- **Exact 2D `Sp(2)` Weyl-Alternating Orthogonality on `[0, 2π]²` for all `(a₁,b₁), (a₂,b₂) ∈ ℕ²`.** -/
theorem sp2_weylAlt_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        sp2WeylAlt a₁ b₁ θ₁ θ₂ * star (sp2WeylAlt a₂ b₂ θ₁ θ₂) = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  simp_rw [sp2WeylAlt, sp2Alt_eq_weylAlt]
  rw [← torusIntegral_two (fun θ => weylAlt (spCompactWeylData 2) ![sp2Shifted1 a₁ b₁, sp2Shifted2 b₁] θ * star (weylAlt (spCompactWeylData 2) ![sp2Shifted1 a₂ b₂, sp2Shifted2 b₂] θ)),
    ← card_sp2CompactWeylData, compact_weylAlt_orthogonality (spCompactWeylData 2) (sp2Shift_isStrictDom a₁ b₁) (sp2Shift_isStrictDom a₂ b₂)]
  simp only [sp2Shift_eq_iff]

/-- 2D Weyl-measure multiplicity inner product `⟨f, χ_{a,b}⟩_{Sp(2)}` on `T² = [0, 2π]²`. -/
def sp2WeylInner (f : ℝ → ℝ → ℂ) (a b : ℕ) : ℂ :=
  ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      f θ₁ θ₂ * star (sp2Char a b θ₁ θ₂) * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
private lemma sp2WeylInner_eq_weylAlt (f : ℝ → ℝ → ℂ) (a b : ℕ) :
    sp2WeylInner f a b = ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (sp2WeylDenom θ₁ θ₂ * f θ₁ θ₂) * star (sp2WeylAlt a b θ₁ θ₂) := by
  unfold sp2WeylInner; congr 1; apply intervalIntegral.integral_congr; intro θ₁ _; apply intervalIntegral.integral_congr; intro θ₂ _; dsimp only
  rw [show ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = sp2WeylDenom θ₁ θ₂ * star (sp2WeylDenom θ₁ θ₂) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← sp2_weyl_character_formula a b θ₁ θ₂, star_mul']; ring

/-- **Exact 2D Compact `Sp(2)` Weyl-Measure Character Orthogonality on `T²` for all `(a₁,b₁), (a₂,b₂) ∈ ℕ²`.** -/
theorem sp2_weyl_character_orthogonality (a₁ b₁ a₂ b₂ : ℕ) : sp2WeylInner (sp2Char a₁ b₁) a₂ b₂ = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  rw [sp2WeylInner_eq_weylAlt]; simp_rw [sp2_weyl_character_formula]; exact sp2_weylAlt_orthogonality a₁ b₁ a₂ b₂
/-- The four concrete compact `Sp(2)` group characters `1, 4, 5, 10` indexed by `Fin 4` and their exact `δ_{ij}` orthonormality. -/
def sp2ConcreteGroupChar : Fin 4 → CompactSp 2 → ℂ
  | ⟨0, _⟩ => groupChar sp2TrivRep | ⟨1, _⟩ => groupChar (spFundGroupRep 2)
  | ⟨2, _⟩ => groupChar (spAntisym2PrimGroupRep 2) | ⟨3, _⟩ => groupChar (spAdjGroupRep 2)
theorem sp2_concrete_groupChar_orthonormal (i j : Fin 4) :
    ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        sp2ConcreteGroupChar i (sp2Torus θ₁ θ₂) * star (sp2ConcreteGroupChar j (sp2Torus θ₁ θ₂)) *
        ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0 := by
  have h0 (θ₁ θ₂ : ℝ) := (sp2_concrete_groupChar_eq θ₁ θ₂).1; have h1 (θ₁ θ₂ : ℝ) := (sp2_concrete_groupChar_eq θ₁ θ₂).2.1
  have h2 (θ₁ θ₂ : ℝ) := (sp2_concrete_groupChar_eq θ₁ θ₂).2.2.1; have h3 (θ₁ θ₂ : ℝ) := (sp2_concrete_groupChar_eq θ₁ θ₂).2.2.2
  fin_cases i <;> fin_cases j <;> simp only [sp2ConcreteGroupChar, h0, h1, h2, h3] <;>
    (change sp2WeylInner (sp2Char _ _) _ _ = _; rw [sp2_weyl_character_orthogonality]; simp)

/-! ### 6. General `4`-Pieri Rule and 2D Weyl-Integral Multiplicity Extraction -/

private lemma sp2Alt_mul_fund (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    sp2Alt m₁ m₂ θ₁ θ₂ * (eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂) =
      sp2Alt (m₁ + 1) m₂ θ₁ θ₂ + sp2Alt (m₁ - 1) m₂ θ₁ θ₂ + sp2Alt m₁ (m₂ + 1) θ₁ θ₂ + sp2Alt m₁ (m₂ - 1) θ₁ θ₂ := by
  have hstep (m : ℤ) (t : ℝ) : (eI m t - eI (-m) t) * (eI 1 t + eI (-1) t) =
      (eI (m + 1) t - eI (-(m + 1)) t) + (eI (m - 1) t - eI (-(m - 1)) t) := by
    have h1 := eI_mul m 1 t; have h2 := eI_mul m (-1) t; have h3 := eI_mul (-m) 1 t; have h4 := eI_mul (-m) (-1) t
    rw [show -m + 1 = -(m - 1) by ring] at h3; rw [show -m + -1 = -(m + 1) by ring] at h4
    rw [show m + -1 = m - 1 by ring] at h2; linear_combination h1 + h2 - h3 - h4
  simp only [sp2Alt_eq_det]
  linear_combination (eI m₂ θ₂ - eI (-m₂) θ₂) * hstep m₁ θ₁ + (eI m₁ θ₁ - eI (-m₁) θ₁) * hstep m₂ θ₂ -
    (eI m₁ θ₂ - eI (-m₁) θ₂) * hstep m₂ θ₁ - (eI m₂ θ₁ - eI (-m₂) θ₁) * hstep m₁ θ₂

/-- **General `4`-Pieri Rule for `Sp(2) ≅ Spin(5)`:** exact multiplication of `sp2WeylAlt a b` by `χ₄`. -/
theorem sp2_fund_pieri_weylAlt (a b : ℕ) (θ₁ θ₂ : ℝ) :
    sp2WeylAlt a b θ₁ θ₂ * groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) =
      sp2WeylAlt (a + 1) b θ₁ θ₂ + (if a = 0 then 0 else sp2WeylAlt (a - 1) b θ₁ θ₂ + sp2WeylAlt (a - 1) (b + 1) θ₁ θ₂) +
      (if b = 0 then 0 else sp2WeylAlt (a + 1) (b - 1) θ₁ θ₂) := by
  rw [(sp2_concrete_groupChar_eq θ₁ θ₂).2.1, sp2Char_10, sp2WeylAlt, sp2Alt_mul_fund]
  have hp1 : sp2Alt (sp2Shifted1 a b + 1) (sp2Shifted2 b) θ₁ θ₂ = sp2WeylAlt (a + 1) b θ₁ θ₂ := by unfold sp2WeylAlt sp2Shifted1; congr 1; push_cast; ring
  have hm1 : sp2Alt (sp2Shifted1 a b - 1) (sp2Shifted2 b) θ₁ θ₂ = if a = 0 then 0 else sp2WeylAlt (a - 1) b θ₁ θ₂ := by
    cases a with
    | zero => simp [sp2Shifted1, sp2Shifted2, show (b : ℤ) + 2 - 1 = (b : ℤ) + 1 by ring, sp2Alt_self]
    | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold sp2WeylAlt sp2Shifted1; congr 1; push_cast; ring
  have hp2 : sp2Alt (sp2Shifted1 a b) (sp2Shifted2 b + 1) θ₁ θ₂ = if a = 0 then 0 else sp2WeylAlt (a - 1) (b + 1) θ₁ θ₂ := by
    cases a with
    | zero => simp [sp2Shifted1, sp2Shifted2, show (b : ℤ) + 1 + 1 = (b : ℤ) + 2 by ring, sp2Alt_self]
    | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold sp2WeylAlt sp2Shifted1 sp2Shifted2; congr 1; push_cast; ring
  have hm2 : sp2Alt (sp2Shifted1 a b) (sp2Shifted2 b - 1) θ₁ θ₂ = if b = 0 then 0 else sp2WeylAlt (a + 1) (b - 1) θ₁ θ₂ := by
    cases b with
    | zero => simp [sp2Shifted2, sp2Alt_zero_right]
    | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold sp2WeylAlt sp2Shifted1 sp2Shifted2; congr 1 <;> (push_cast; ring)
  rw [hp1, hm1, hp2, hm2]; split_ifs <;> ring
private lemma sp2WeylInner_of_list (l : List (ℕ × ℕ)) {f : ℝ → ℝ → ℂ}
    (hf : ∀ θ₁ θ₂ : ℝ, f θ₁ θ₂ = (l.map fun p => sp2Char p.1 p.2 θ₁ θ₂).sum) (a b : ℕ) :
    sp2WeylInner f a b = (l.map fun p => if p.1 = a ∧ p.2 = b then (1 : ℂ) else 0).sum := by
  have hmul (m : List (ℕ × ℕ)) (θ₁ θ₂ : ℝ) : sp2WeylDenom θ₁ θ₂ * (m.map fun p => sp2Char p.1 p.2 θ₁ θ₂).sum =
      ((m.map fun p => ![sp2Shifted1 p.1 p.2, sp2Shifted2 p.2]).map fun s => weylAlt (spCompactWeylData 2) s ![θ₁, θ₂]).sum := by
    induction m with | nil => simp | cons p t ih => simp [mul_add, sp2_weyl_character_formula, sp2WeylAlt, sp2Alt_eq_weylAlt, ih]
  rw [sp2WeylInner_eq_weylAlt]; simp_rw [hf, hmul, sp2WeylAlt, sp2Alt_eq_weylAlt]
  rw [← torusIntegral_two (fun θ => ((l.map fun p => ![sp2Shifted1 p.1 p.2, sp2Shifted2 p.2]).map fun s => weylAlt (spCompactWeylData 2) s θ).sum * star (weylAlt (spCompactWeylData 2) ![sp2Shifted1 a b, sp2Shifted2 b] θ)),
    ← card_sp2CompactWeylData, compact_weylAlt_listSum_orthogonality (spCompactWeylData 2)
    (l.map fun p => ![sp2Shifted1 p.1 p.2, sp2Shifted2 p.2])
    (fun s hs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact sp2Shift_isStrictDom p.1 p.2) (sp2Shift_isStrictDom a b), List.map_map]
  congr 1; exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, sp2Shift_eq_iff]

/-- **2D Weyl-Integral Multiplicity Extraction** for `4 ⊗ 4 = 10 ⊕ 5 ⊕ 1`, `4 ⊗ 5 = 16 ⊕ 4`, and `5 ⊗ 5 = 14 ⊕ 10 ⊕ 1`. -/
theorem sp2_tensor_weyl_multiplicities (a b : ℕ) :
    sp2WeylInner (fun θ₁ θ₂ => groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
      (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) ∧
    sp2WeylInner (fun θ₁ θ₂ => groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
      (if 1 = a ∧ 1 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) ∧
    sp2WeylInner (fun θ₁ θ₂ => groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
      (if 0 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) :=
  ⟨by simpa [add_assoc] using sp2WeylInner_of_list [(2, 0), (0, 1), (0, 0)]
        (fun θ₁ θ₂ => by simp [(sp2_concrete_groupChar_eq θ₁ θ₂).2.1, (sp2_tensor_char_decomps θ₁ θ₂).1, add_assoc]) a b,
   by simpa using sp2WeylInner_of_list [(1, 1), (1, 0)]
        (fun θ₁ θ₂ => by simp [(sp2_concrete_groupChar_eq θ₁ θ₂).2.1, (sp2_concrete_groupChar_eq θ₁ θ₂).2.2.1, (sp2_tensor_char_decomps θ₁ θ₂).2.1]) a b,
   by simpa [add_assoc] using sp2WeylInner_of_list [(0, 2), (2, 0), (0, 0)]
        (fun θ₁ θ₂ => by simp [(sp2_concrete_groupChar_eq θ₁ θ₂).2.2.1, (sp2_tensor_char_decomps θ₁ θ₂).2.2, add_assoc]) a b⟩

/-! ### 7. Master Summary Theorem -/

/-- Master summary of compact `Sp(2) ≅ Spin(5)` characters on `T²`, Weyl denominator factorizations,
all-weight Weyl character and dimension formulas, `ℤ₂` center parity, concrete `Sp(2)`/`SO(5)`
representation bridges, 2D Weyl-measure orthogonality, general `4`-Pieri rule, and `C₂ ≅ B₂`
tensor decompositions with 2D Weyl-integral multiplicity extraction. -/
theorem compact_sp2_characters_master :
    (∀ θ₁ θ₂ φ₁ φ₂ : ℝ, sp2Torus (θ₁ + φ₁) (θ₂ + φ₂) = sp2Torus θ₁ θ₂ * sp2Torus φ₁ φ₂) ∧ sp2Torus Real.pi Real.pi = (-1 : CompactSp 2) ∧
    (∀ θ₁ θ₂ : ℝ, sp2WeylDenom θ₁ θ₂ = ((-8 * Real.sin θ₁ * Real.sin θ₂ * (Real.cos θ₁ - Real.cos θ₂) : ℝ) : ℂ)) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ), sp2WeylDenom θ₁ θ₂ * sp2Char a b θ₁ θ₂ = sp2WeylAlt a b θ₁ θ₂) ∧
    (∀ a b : ℕ, sp2Char a b 0 0 = (sp2WeylDim a b : ℂ) ∧ sp2Char a b Real.pi Real.pi = (-1 : ℂ) ^ a * (sp2WeylDim a b : ℂ)) ∧
    (spFundGroupRep 2 (-1) = (-1 : ℂ) • LinearMap.id ∧ spAntisym2PrimGroupRep 2 (-1) = LinearMap.id ∧ spAdjGroupRep 2 (-1) = LinearMap.id) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ, sp2WeylInner (sp2Char a₁ b₁) a₂ b₂ = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0) ∧
    (∀ i j : Fin 4, ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        sp2ConcreteGroupChar i (sp2Torus θ₁ θ₂) * star (sp2ConcreteGroupChar j (sp2Torus θ₁ θ₂)) * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ), sp2WeylAlt a b θ₁ θ₂ * groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) =
        sp2WeylAlt (a + 1) b θ₁ θ₂ + (if a = 0 then 0 else sp2WeylAlt (a - 1) b θ₁ θ₂ + sp2WeylAlt (a - 1) (b + 1) θ₁ θ₂) +
        (if b = 0 then 0 else sp2WeylAlt (a + 1) (b - 1) θ₁ θ₂)) ∧
    (∀ a b : ℕ,
      sp2WeylInner (fun θ₁ θ₂ => groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
        (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) ∧
      sp2WeylInner (fun θ₁ θ₂ => groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
        (if 1 = a ∧ 1 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) ∧
      sp2WeylInner (fun θ₁ θ₂ => groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂) * groupChar (spAntisym2PrimGroupRep 2) (sp2Torus θ₁ θ₂)) a b =
        (if 0 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0)) :=
  ⟨sp2Torus_add, sp2Torus_pi_pi, fun θ₁ θ₂ => (sp2WeylDenom_eq_trig θ₁ θ₂).1, sp2_weyl_character_formula,
   fun a b => ⟨sp2Char_zero a b, sp2Char_center a b⟩, ⟨sp2_concrete_center_action.1, sp2_concrete_center_action.2.1, sp2_concrete_center_action.2.2.1⟩,
   sp2_weyl_character_orthogonality, sp2_concrete_groupChar_orthonormal, sp2_fund_pieri_weylAlt, sp2_tensor_weyl_multiplicities⟩

end
end EverythingIsALie.CompactLie