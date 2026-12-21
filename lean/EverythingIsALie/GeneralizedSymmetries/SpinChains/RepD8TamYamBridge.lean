/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Trace
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible

/-!
# Concrete `D₈` Representations, Characters, and `TY(ℤ₂ × ℤ₂)` Bicharacters

Constructs the non-Abelian dihedral group `D₈ = DihedralGroup 4` of order `8`, its five
irreducible real representations indexed by `TYObj (ZMod 2 × ZMod 2)`, its character ring
and Schur orthogonality, and the Tambara–Yamagami bicharacter data on `ℤ₂ × ℤ₂`:

1. **Concrete `D₈` Representations:** Four 1D real characters `char1DRep u` (`u : ZMod 2 × ZMod 2`)
   and the faithful 2D orthogonal representation `stdRepD8`.
2. **Characters & Fusion Ring:** Schur character orthogonality (`d8Char_orthogonality`),
   Burnside completeness (`∑ d_x² = 8`), exact `TY(ℤ₂ × ℤ₂)` character fusion (`d8Char_mul`),
   and integer representation dimensions (`d8Char x 1 = tyDim x` with `d(𝒟) = √4 = 2`).
3. **Pentagon Coherence, Anomaly Contrast, & Lagrangian Structure:** Proves
   `IsNondegenSymmBicharacter` and `SatisfiesTYPentagon` for `chiOff` and `chiDiag` at
   `ε = ±1` (`Rep(D₈)`, `Rep(Q₈)`, `Rep(H₈)`, `TY(ℤ₂ × ℤ₂, χ_diag, -1)`), separates
   `Rep(D₈)` (`ε = +1`) from `Rep(Q₈)` (`ε = -1`) via `F^{𝒟,𝒟,𝒟}_{𝒟; 0,0} = ±1/2`,
   contrasts anomaly-free non-invertible `Rep(D₈)` (`d(𝒟) = 2 ∈ ℕ`) against anomalous
   `TY(ℤ₂)` (`d(𝒟) = √2 ∉ ℕ`), and separates the alternating hyperbolic `chiOff`
   (`⟨(1,0)⟩ ⊕ ⟨(0,1)⟩`) from the non-alternating `chiDiag` (unique isotropic subgroup
   `⟨(1,1)⟩`, no hyperbolic splitting, no automorphism equivalence).

Explicit `D₈`-equivariant Clebsch–Gordan intertwiners and exact 6j recoupling matching
`tyFSymbol chiOff 1` are proved in `RepD8ClebschGordan6j.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepD8

open EverythingIsALie.Gauge Matrix

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-! ### 1. Concrete `D₈ = DihedralGroup 4` and Its Irreducible Real Representations -/

/-- `D₈ = DihedralGroup 4` has order `8`. -/
theorem d8_card : Fintype.card (DihedralGroup 4) = 8 := by simpa using (DihedralGroup.card (n := 4))

/-- `D₈` is non-Abelian: `r 1` and `sr 0` do not commute. -/
theorem d8_nonabelian :
    (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by
  intro h
  have h' : (DihedralGroup.sr (-1 : ZMod 4) : DihedralGroup 4) = DihedralGroup.sr 1 := by
    simpa [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] using h
  injection h' with hval; exact absurd hval (by decide)

/-- Real sign character `x ↦ (-1)^x` on `ZMod 2`. -/
def zmod2Sign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by simp [zmod2Sign]
lemma zmod2Sign_one : zmod2Sign 1 = -1 := by simp [zmod2Sign]

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_one_add_one, zmod2Sign_zero, zmod2Sign_one]

/-- Canonical ring homomorphism `ZMod 4 →+* ZMod 2` reducing rotation index modulo `2`. -/
def parity4 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

lemma parity4_0 : parity4 0 = 0 := by decide
lemma parity4_1 : parity4 1 = 1 := by decide
lemma parity4_2 : parity4 2 = 0 := by decide
lemma parity4_3 : parity4 3 = 1 := by decide
private lemma parity4_sub_eq_add (i j : ZMod 4) :
    parity4 (j - i) = parity4 i + parity4 j := by fin_cases i <;> fin_cases j <;> decide

/-- One-dimensional real character homomorphism `χ_{a,b} : D₈ →* ℝ` indexed by
`(a, b) : ZMod 2 × ZMod 2`, mapping `r k ↦ (-1)^(a k)` and `sr k ↦ (-1)^(a k + b)`. -/
def char1DHom (u : ZMod 2 × ZMod 2) : DihedralGroup 4 →* ℝ where
  toFun
    | DihedralGroup.r k => zmod2Sign (u.1 * parity4 k)
    | DihedralGroup.sr k => zmod2Sign (u.1 * parity4 k + u.2)
  map_one' := by change zmod2Sign (u.1 * parity4 0) = 1; simp [zmod2Sign_zero]
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · simp only [DihedralGroup.r_mul_r, map_add, mul_add, zmod2Sign_add]
    · simp only [DihedralGroup.r_mul_sr, parity4_sub_eq_add, mul_add, add_assoc, zmod2Sign_add]
    · simp only [DihedralGroup.sr_mul_r, map_add, mul_add, zmod2Sign_add]; ring
    · simp only [DihedralGroup.sr_mul_sr, parity4_sub_eq_add, mul_add, zmod2Sign_add]
      have h2 : zmod2Sign u.2 * zmod2Sign u.2 = 1 := by
        rcases zmod2_cases u.2 with hu | hu <;> rw [hu] <;> norm_num [zmod2Sign]
      linear_combination (zmod2Sign (u.1 * parity4 i) * zmod2Sign (u.1 * parity4 j)) * (-h2)

lemma char1DHom_r (u : ZMod 2 × ZMod 2) (k : ZMod 4) :
    char1DHom u (DihedralGroup.r k) = zmod2Sign (u.1 * parity4 k) := rfl
lemma char1DHom_sr (u : ZMod 2 × ZMod 2) (k : ZMod 4) :
    char1DHom u (DihedralGroup.sr k) = zmod2Sign (u.1 * parity4 k + u.2) := rfl

/-- One-dimensional real matrix representation `D₈ →* Mat_{1×1}(ℝ)` for `u : ZMod 2 × ZMod 2`. -/
def char1DRep (u : ZMod 2 × ZMod 2) : DihedralGroup 4 →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun g := Matrix.of fun _ _ => char1DHom u g
  map_one' := by ext i j; fin_cases i; fin_cases j; simp [map_one]
  map_mul' g h := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, map_mul]

/-- The 90-degree rotation matrix `R ∈ O(2)` of order `4`. -/
def rotMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The reflection matrix `S ∈ O(2)` across the horizontal axis. -/
def reflMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private lemma rotMat_pow_two : rotMat ^ 2 = !![-1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [rotMat, sq, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotMat_pow_three : rotMat ^ 3 = !![0, 1; -1, 0] := by
  rw [pow_succ, rotMat_pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotMat_pow_four : rotMat ^ 4 = 1 := by
  rw [pow_succ, rotMat_pow_three]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotMat_pow_mod (n : ℕ) : rotMat ^ (n % 4) = rotMat ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, rotMat_pow_four, one_pow, one_mul]
private lemma reflMat_mul_reflMat : reflMat * reflMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [reflMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotMat_mul_reflMat : rotMat * reflMat = reflMat * rotMat ^ 3 := by
  rw [rotMat_pow_three]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotMat_pow_mul_reflMat (k : ℕ) :
    rotMat ^ k * reflMat = reflMat * rotMat ^ (3 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, rotMat_mul_reflMat, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_add, show 3 * k + 3 = 3 * (k + 1) by omega]
private lemma zmod4_val_sub_mod (i j : ZMod 4) : (3 * i.val + j.val) % 4 = (j - i).val := by
  fin_cases i <;> fin_cases j <;> decide

/-- Faithful 2D orthogonal real matrix representation `ρ : D₈ →* Mat_{2×2}(ℝ)`,
sending `r k ↦ R^k` and `sr k ↦ S R^k`. -/
def stdRepD8 : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun
    | DihedralGroup.r k => rotMat ^ k.val
    | DihedralGroup.sr k => reflMat * rotMat ^ k.val
  map_one' := by change rotMat ^ (0 : ZMod 4).val = 1; simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · simp only [DihedralGroup.r_mul_r, ← pow_add, ← rotMat_pow_mod (i.val + j.val), ZMod.val_add]
    · simp only [DihedralGroup.r_mul_sr]
      rw [← zmod4_val_sub_mod, rotMat_pow_mod, pow_add, ← Matrix.mul_assoc,
        ← rotMat_pow_mul_reflMat, Matrix.mul_assoc]
    · simp only [DihedralGroup.sr_mul_r]
      rw [ZMod.val_add, rotMat_pow_mod, pow_add, Matrix.mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [← zmod4_val_sub_mod, rotMat_pow_mod, pow_add]
      calc rotMat ^ (3 * i.val) * rotMat ^ j.val
          = reflMat * (reflMat * rotMat ^ (3 * i.val)) * rotMat ^ j.val := by
              rw [← Matrix.mul_assoc reflMat, reflMat_mul_reflMat, one_mul]
        _ = (reflMat * rotMat ^ i.val) * (reflMat * rotMat ^ j.val) := by
              rw [← rotMat_pow_mul_reflMat]; simp [Matrix.mul_assoc]

private lemma val_zmod4_1 : (1 : ZMod 4).val = 1 := by decide
private lemma val_zmod4_2 : (2 : ZMod 4).val = 2 := by decide
private lemma val_zmod4_3 : (3 : ZMod 4).val = 3 := by decide

lemma stdRepD8_eval_r :
    stdRepD8 (DihedralGroup.r 0) = 1 ∧
    stdRepD8 (DihedralGroup.r 1) = !![0, -1; 1, 0] ∧
    stdRepD8 (DihedralGroup.r 2) = !![-1, 0; 0, -1] ∧
    stdRepD8 (DihedralGroup.r 3) = !![0, 1; -1, 0] :=
  ⟨by rw [DihedralGroup.r_zero, map_one],
   by change rotMat ^ (1 : ZMod 4).val = _; rw [val_zmod4_1, pow_one]; rfl,
   by change rotMat ^ (2 : ZMod 4).val = _; rw [val_zmod4_2, rotMat_pow_two],
   by change rotMat ^ (3 : ZMod 4).val = _; rw [val_zmod4_3, rotMat_pow_three]⟩

lemma stdRepD8_eval_sr :
    stdRepD8 (DihedralGroup.sr 0) = !![1, 0; 0, -1] ∧
    stdRepD8 (DihedralGroup.sr 1) = !![0, -1; -1, 0] ∧
    stdRepD8 (DihedralGroup.sr 2) = !![-1, 0; 0, 1] ∧
    stdRepD8 (DihedralGroup.sr 3) = !![0, 1; 1, 0] := by
  refine ⟨by change reflMat * rotMat ^ (0 : ZMod 4).val = _; simp [reflMat], ?_, ?_, ?_⟩
  · change reflMat * rotMat ^ (1 : ZMod 4).val = _; rw [val_zmod4_1, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reflMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · change reflMat * rotMat ^ (2 : ZMod 4).val = _; rw [val_zmod4_2, rotMat_pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [reflMat, Matrix.mul_apply, Fin.sum_univ_two]
  · change reflMat * rotMat ^ (3 : ZMod 4).val = _; rw [val_zmod4_3, rotMat_pow_three]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [reflMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma stdRepD8_eq_one_iff (g : DihedralGroup 4) : stdRepD8 g = 1 ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact map_one stdRepD8⟩
  rcases stdRepD8_eval_r with ⟨_, hr1, hr2, hr3⟩
  rcases stdRepD8_eval_sr with ⟨hs0, hs1, hs2, hs3⟩
  rcases g with k | k <;> rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · rfl
  · have := congrFun (congrFun (hr1.symm.trans h) 0) 0; norm_num at this
  · have := congrFun (congrFun (hr2.symm.trans h) 0) 0; norm_num at this
  · have := congrFun (congrFun (hr3.symm.trans h) 0) 0; norm_num at this
  · have := congrFun (congrFun (hs0.symm.trans h) 1) 1; norm_num at this
  · have := congrFun (congrFun (hs1.symm.trans h) 0) 0; norm_num at this
  · have := congrFun (congrFun (hs2.symm.trans h) 0) 0; norm_num at this
  · have := congrFun (congrFun (hs3.symm.trans h) 0) 0; norm_num at this

/-- `stdRepD8` is a faithful (injective) 2D representation of `D₈`. -/
theorem stdRepD8_injective : Function.Injective stdRepD8 := by
  intro g h hgh
  have h1 : stdRepD8 (g * h⁻¹) = 1 := by rw [map_mul, hgh, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.mp ((stdRepD8_eq_one_iff (g * h⁻¹)).mp h1)

/-- The image of `stdRepD8` is non-Abelian. -/
theorem stdRepD8_nonabelian :
    stdRepD8 (DihedralGroup.r 1) * stdRepD8 (DihedralGroup.sr 0) ≠
      stdRepD8 (DihedralGroup.sr 0) * stdRepD8 (DihedralGroup.r 1) := by
  intro h; rw [← map_mul, ← map_mul] at h; exact d8_nonabelian (stdRepD8_injective h)

/-- Every matrix in the image of `stdRepD8` is orthogonal (`Mᵀ M = I`). -/
theorem stdRepD8_orthogonal (g : DihedralGroup 4) : (stdRepD8 g)ᵀ * stdRepD8 g = 1 := by
  rcases stdRepD8_eval_r with ⟨hr0, hr1, hr2, hr3⟩
  rcases stdRepD8_eval_sr with ⟨hs0, hs1, hs2, hs3⟩
  rcases g with k | k <;> rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [hr0, hr1, hr2, hr3, hs0, hs1, hs2, hs3] <;>
    (ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-! ### 2. Character Table, Schur Orthogonality, Fusion Ring, & Representation Dimensions -/

/-- Characters of the five irreducible real representations of `D₈`, indexed by the
five simple objects of `TY(ℤ₂ × ℤ₂)`. -/
def d8Char : TYObj (ZMod 2 × ZMod 2) → DihedralGroup 4 → ℝ
  | some u, g => Matrix.trace (char1DRep u g)
  | none, g => Matrix.trace (stdRepD8 g)

lemma d8Char_some (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    d8Char (some u) g = char1DHom u g := by simp [d8Char, char1DRep, Matrix.trace]

private lemma d8Char_none_r (k : ZMod 4) :
    d8Char none (DihedralGroup.r k) = if k = 0 then 2 else if k = 2 then -2 else 0 := by
  rcases stdRepD8_eval_r with ⟨_, hr1, hr2, hr3⟩
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · simp [d8Char, Matrix.trace]
  · simp [d8Char, hr1, Matrix.trace, Fin.sum_univ_two, show (1 : ZMod 4) ≠ 0 by decide,
      show (1 : ZMod 4) ≠ 2 by decide]
  · simp [d8Char, hr2, Matrix.trace, Fin.sum_univ_two, show (2 : ZMod 4) ≠ 0 by decide]; norm_num
  · simp [d8Char, hr3, Matrix.trace, Fin.sum_univ_two, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]

private lemma d8Char_none_sr (k : ZMod 4) : d8Char none (DihedralGroup.sr k) = 0 := by
  rcases stdRepD8_eval_sr with ⟨hs0, hs1, hs2, hs3⟩
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    simp [d8Char, hs0, hs1, hs2, hs3, Matrix.trace, Fin.sum_univ_two]

private lemma sum_d8 {α : Type*} [AddCommMonoid α] (f : DihedralGroup 4 → α) :
    ∑ g : DihedralGroup 4, f g =
      ∑ k : ZMod 4, f (DihedralGroup.r k) + ∑ k : ZMod 4, f (DihedralGroup.sr k) := by
  rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm (fun x => f (DihedralGroup.equivSum.symm x)) f
    (fun _ => rfl), Fintype.sum_sum_type]; rfl

private lemma sum_zmod4 {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; abel

lemma sum_z2x2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 × ZMod 2 → α) :
    ∑ u : ZMod 2 × ZMod 2, f u = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [show (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; abel

/-- **Exact `TY(ℤ₂ × ℤ₂)` Character Fusion: `χ_u · χ_v = χ_{u + v}`.** -/
theorem d8Char_mul_some_some (u v : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    d8Char (some u) g * d8Char (some v) g = d8Char (some (u + v)) g := by
  rw [d8Char_some, d8Char_some, d8Char_some]
  rcases g with k | k
  · simp only [char1DHom_r, ← zmod2Sign_add, Prod.fst_add, add_mul]
  · simp only [char1DHom_sr, ← zmod2Sign_add, Prod.fst_add, Prod.snd_add, add_mul]; congr 1; ring

/-- **Exact `TY(ℤ₂ × ℤ₂)` Character Fusion: `χ_u · χ_ρ = χ_ρ`.** -/
theorem d8Char_mul_some_none (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    d8Char (some u) g * d8Char none g = d8Char none g := by
  rcases g with k | k
  · rw [d8Char_some, d8Char_none_r]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · rw [DihedralGroup.r_zero, map_one, one_mul]
    · simp [show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide]
    · simp [char1DHom_r, parity4_2, zmod2Sign_zero]
    · simp [show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · rw [d8Char_none_sr, mul_zero]

/-- **Exact `TY(ℤ₂ × ℤ₂)` Character Fusion: `χ_ρ · χ_u = χ_ρ`.** -/
theorem d8Char_mul_none_some (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    d8Char none g * d8Char (some u) g = d8Char none g := by rw [mul_comm, d8Char_mul_some_none]

/-- **Exact `TY(ℤ₂ × ℤ₂)` Character Fusion: `χ_ρ · χ_ρ = ∑_{u ∈ ℤ₂ × ℤ₂} χ_u`.** -/
theorem d8Char_mul_none_none (g : DihedralGroup 4) :
    d8Char none g * d8Char none g = ∑ u : ZMod 2 × ZMod 2, d8Char (some u) g := by
  rw [sum_z2x2]
  rcases g with k | k
  · rw [d8Char_none_r]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · simp only [d8Char_some, DihedralGroup.r_zero, map_one, ite_true]; norm_num
    · simp [d8Char_some, char1DHom_r, parity4_1, zmod2Sign_zero, zmod2Sign_one,
        show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide]
    · simp [d8Char_some, char1DHom_r, parity4_2, zmod2Sign_zero,
        show (2 : ZMod 4) ≠ 0 by decide]; norm_num
    · simp [d8Char_some, char1DHom_r, parity4_3, zmod2Sign_zero, zmod2Sign_one,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · rw [d8Char_none_sr]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      simp [d8Char_some, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3,
        zmod2_one_add_one, zmod2Sign_zero, zmod2Sign_one]

/-- **Unified `Rep(D₈)`–`TY(ℤ₂ × ℤ₂)` Fusion Ring Identity:** The character ring of `D₈`
realizes the exact Tambara–Yamagami fusion coefficients `tyFusionCoeff` on `ℤ₂ × ℤ₂`. -/
theorem d8Char_mul (x y : TYObj (ZMod 2 × ZMod 2)) (g : DihedralGroup 4) :
    d8Char x g * d8Char y g =
      ∑ z : TYObj (ZMod 2 × ZMod 2), (tyFusionCoeff x y z : ℝ) * d8Char z g := by
  cases x with
  | none =>
    cases y with
    | none => rw [d8Char_mul_none_none, Fintype.sum_option]; simp [tyFusionCoeff]
    | some v => rw [d8Char_mul_none_some, Fintype.sum_option]; simp [tyFusionCoeff]
  | some u =>
    cases y with
    | none => rw [d8Char_mul_some_none, Fintype.sum_option]; simp [tyFusionCoeff]
    | some v => rw [d8Char_mul_some_some, Fintype.sum_option]; simp [tyFusionCoeff]

private lemma sum_char1DHom (u : ZMod 2 × ZMod 2) :
    ∑ g : DihedralGroup 4, char1DHom u g = if u = 0 then 8 else 0 := by
  rw [sum_d8, sum_zmod4, sum_zmod4]
  rcases u with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [char1DHom_r, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3, zmod2Sign_zero]
    norm_num
  · simp [char1DHom_r, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3,
      zmod2Sign_zero, zmod2Sign_one, show ((0, 1) : ZMod 2 × ZMod 2) ≠ 0 by decide]; norm_num
  · simp [char1DHom_r, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3,
      zmod2Sign_zero, zmod2Sign_one, show ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 by decide]
  · simp [char1DHom_r, char1DHom_sr, parity4_0, parity4_1, parity4_2, parity4_3,
      zmod2_one_add_one, zmod2Sign_zero, zmod2Sign_one,
      show ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 by decide]

/-- **Schur Character Orthogonality on `D₈`:** The five characters `d8Char x` are
orthonormal under the normalized Haar inner product on `DihedralGroup 4`. -/
theorem d8Char_orthogonality (x y : TYObj (ZMod 2 × ZMod 2)) :
    (1 / 8 : ℝ) * ∑ g : DihedralGroup 4, d8Char x g * d8Char y g = if x = y then 1 else 0 := by
  have hsum_none : ∑ g : DihedralGroup 4, d8Char none g = 0 := by
    simp only [sum_d8, sum_zmod4, d8Char_none_r, d8Char_none_sr,
      show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 2 by decide, ite_true, ite_false]; norm_num
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [ite_true, sum_d8, sum_zmod4, d8Char_none_r, d8Char_none_sr,
        show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, ite_false]; norm_num
    | some v => simp_rw [d8Char_mul_none_some]; simp [hsum_none]
  | some u =>
    cases y with
    | none => simp_rw [d8Char_mul_some_none]; simp [hsum_none]
    | some v =>
      simp_rw [Option.some.injEq, d8Char_mul_some_some, d8Char_some]
      rw [sum_char1DHom]
      have huv : u + v = 0 ↔ u = v := by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
          rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl <;> decide
      simp only [huv]; split_ifs <;> norm_num

/-- **Burnside Completeness:** The squares of the dimensions of the five irreps sum to `|D₈| = 8`. -/
theorem d8Char_completeness :
    ∑ x : TYObj (ZMod 2 × ZMod 2), (d8Char x 1) ^ 2 = (Fintype.card (DihedralGroup 4) : ℝ) := by
  rw [d8_card, Fintype.sum_option, sum_z2x2]
  change (d8Char none (DihedralGroup.r 0)) ^ 2 + _ = _
  rw [d8Char_none_r]; norm_num [d8Char_some, map_one]

/-- The duality defect of `TY(ℤ₂ × ℤ₂)` has integer quantum dimension `√4 = 2`. -/
theorem tyDim_z2x2_none : tyDim (none : TYObj (ZMod 2 × ZMod 2)) = 2 := by
  unfold tyDim
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  rw [hcard, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Representation Dimension Matching:** For every simple object `x` of `TY(ℤ₂ × ℤ₂)`,
the classical representation dimension `d8Char x 1` (character at the identity, matching the
dimension of `ℝ¹` or `ℝ²` under the forgetful functor `Rep(D₈) → Vec_ℝ`) equals `tyDim x`. -/
theorem d8Char_one_eq_tyDim (x : TYObj (ZMod 2 × ZMod 2)) : d8Char x 1 = tyDim x := by
  cases x with
  | some u => rw [d8Char_some, map_one]; rfl
  | none =>
    rw [tyDim_z2x2_none]; change d8Char none (DihedralGroup.r 0) = 2; rw [d8Char_none_r]; simp

/-! ### 3. `TY(ℤ₂ × ℤ₂)` Bicharacters, Pentagon Coherence, & Anomaly Separation -/

/-- Off-diagonal symmetric bicharacter `χ_off((a₁, b₁), (a₂, b₂)) = (-1)^(a₁ b₂ + b₁ a₂)`
on `ℤ₂ × ℤ₂` (`Rep(D₈)` for `ε = +1`, `Rep(Q₈)` for `ε = -1`). -/
noncomputable def chiOff (u v : ZMod 2 × ZMod 2) : ℂ := zmodPhase 2 (u.1 * v.2 + u.2 * v.1)

/-- Diagonal symmetric bicharacter `χ_diag((a₁, b₁), (a₂, b₂)) = (-1)^(a₁ a₂ + b₁ b₂)`
on `ℤ₂ × ℤ₂` (`Rep(H₈)` for `ε = +1`). -/
noncomputable def chiDiag (u v : ZMod 2 × ZMod 2) : ℂ := zmodPhase 2 (u.1 * v.1 + u.2 * v.2)

lemma zmodPhase2_eval (x : ZMod 2) : zmodPhase 2 x = if x = 1 then -1 else 1 := by
  simpa [zmodBicharacter] using zmod2Bicharacter_eval x 1
lemma zmodPhase2_0 : zmodPhase 2 0 = 1 := by simp [zmodPhase2_eval]
lemma zmodPhase2_1 : zmodPhase 2 1 = -1 := by simp [zmodPhase2_eval]
lemma zmod2Sign_cast_eq_zmodPhase2 (x : ZMod 2) : ((zmod2Sign x : ℝ) : ℂ) = zmodPhase 2 x := by
  rcases zmod2_cases x with rfl | rfl <;> simp [zmod2Sign_zero, zmod2Sign_one, zmodPhase2_0, zmodPhase2_1]

private lemma zmodPhase2_add (a b : ZMod 2) : zmodPhase 2 (a + b) = zmodPhase 2 a * zmodPhase 2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_one_add_one, zmodPhase2_0, zmodPhase2_1]

private lemma zmodPhase2_star (a : ZMod 2) : star (zmodPhase 2 a) = zmodPhase 2 (-a) := by
  rcases zmod2_cases a with rfl | rfl
  · simp [zmodPhase2_0]
  · rw [show -(1 : ZMod 2) = 1 by decide, zmodPhase2_1]; simp

/-- `chiOff` is a nondegenerate symmetric unitary bicharacter on `ℤ₂ × ℤ₂`. -/
theorem chiOff_isNondegenSymmBicharacter : IsNondegenSymmBicharacter chiOff where
  zero_left b := by simp [chiOff, zmodPhase2_0]
  add_left a b c := by
    unfold chiOff
    rw [show (a + b).1 * c.2 + (a + b).2 * c.1 = (a.1 * c.2 + a.2 * c.1) + (b.1 * c.2 + b.2 * c.1)
      by simp [Prod.fst_add, Prod.snd_add]; ring, zmodPhase2_add]
  symm a b := by unfold chiOff; congr 1; ring
  star_eq a b := by
    unfold chiOff; rw [zmodPhase2_star]; congr 1; simp [Prod.fst_neg, Prod.snd_neg]; ring
  nondegen a ha := by
    rcases a with ⟨a1, a2⟩; have h1 := ha (0, 1); have h2 := ha (1, 0)
    rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl
    · rfl
    · simp [chiOff, zmodPhase2_1] at h2; norm_num at h2
    · simp [chiOff, zmodPhase2_1] at h1; norm_num at h1
    · simp [chiOff, zmodPhase2_1] at h1; norm_num at h1

/-- `chiDiag` is a nondegenerate symmetric unitary bicharacter on `ℤ₂ × ℤ₂`. -/
theorem chiDiag_isNondegenSymmBicharacter : IsNondegenSymmBicharacter chiDiag where
  zero_left b := by simp [chiDiag, zmodPhase2_0]
  add_left a b c := by
    unfold chiDiag
    rw [show (a + b).1 * c.1 + (a + b).2 * c.2 = (a.1 * c.1 + a.2 * c.2) + (b.1 * c.1 + b.2 * c.2)
      by simp [Prod.fst_add, Prod.snd_add]; ring, zmodPhase2_add]
  symm a b := by unfold chiDiag; congr 1; ring
  star_eq a b := by
    unfold chiDiag; rw [zmodPhase2_star]; congr 1; simp [Prod.fst_neg, Prod.snd_neg]; ring
  nondegen a ha := by
    rcases a with ⟨a1, a2⟩; have h1 := ha (1, 0); have h2 := ha (0, 1)
    rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl
    · rfl
    · simp [chiDiag, zmodPhase2_1] at h2; norm_num at h2
    · simp [chiDiag, zmodPhase2_1] at h1; norm_num at h1
    · simp [chiDiag, zmodPhase2_1] at h1; norm_num at h1

lemma real_sqrt_4_cast : (Real.sqrt 4 : ℂ) = 2 := by
  exact_mod_cast (by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
    Real.sqrt 4 = 2)

/-- Full pentagon coherence for `TY(ℤ₂ × ℤ₂, χ_off, ε)` (`Rep(D₈)` / `Rep(Q₈)`). -/
theorem ty_z2x2_chiOff_pentagon (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : SatisfiesTYPentagon chiOff ε :=
  tyFSymbol_pentagon chiOff_isNondegenSymmBicharacter (by rcases hε with rfl | rfl <;> norm_num)

/-- Full pentagon coherence for `TY(ℤ₂ × ℤ₂, χ_diag, ε)` (`Rep(H₈)` for `ε = +1`). -/
theorem ty_z2x2_chiDiag_pentagon (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : SatisfiesTYPentagon chiDiag ε :=
  tyFSymbol_pentagon chiDiag_isNondegenSymmBicharacter (by rcases hε with rfl | rfl <;> norm_num)

theorem repD8_pentagon : SatisfiesTYPentagon chiOff 1 := ty_z2x2_chiOff_pentagon 1 (Or.inl rfl)
theorem repQ8_pentagon : SatisfiesTYPentagon chiOff (-1) := ty_z2x2_chiOff_pentagon (-1) (Or.inr rfl)
theorem repH8_pentagon : SatisfiesTYPentagon chiDiag 1 := ty_z2x2_chiDiag_pentagon 1 (Or.inl rfl)

/-- Frobenius–Schur `F`-symbol of `Rep(D₈)` (`ε = +1`, real/orthogonal 2D irrep): `1 / 2`. -/
theorem repD8_fs_indicator :
    tyFSymbol chiOff 1 none none none none (some 0) (some 0) = 1 / 2 := by
  simp [tyFSymbol, tyFusionCoeff, chiOff, zmodPhase2_0, real_sqrt_4_cast]

/-- Frobenius–Schur `F`-symbol of `Rep(Q₈)` (`ε = -1`, pseudoreal/symplectic 2D irrep): `-1 / 2`. -/
theorem repQ8_fs_indicator :
    tyFSymbol chiOff (-1) none none none none (some 0) (some 0) = -1 / 2 := by
  simp [tyFSymbol, tyFusionCoeff, chiOff, zmodPhase2_0, real_sqrt_4_cast]

/-- Strict separation of `Rep(D₈)` (`ε = +1`) and `Rep(Q₈)` (`ε = -1`) via `1 / 2 ≠ -1 / 2`. -/
theorem repD8_ne_repQ8_fs_indicator :
    tyFSymbol chiOff 1 none none none none (some 0) (some 0) ≠
      tyFSymbol chiOff (-1) none none none none (some 0) (some 0) := by
  rw [repD8_fs_indicator, repQ8_fs_indicator]; norm_num

/-- `Rep(D₈)` is genuinely non-invertible: `d(𝒟) = 2 > 1` and `𝒟` has no inverse. -/
theorem repD8_noninvertible :
    1 < tyDim (none : TYObj (ZMod 2 × ZMod 2)) ∧
      ¬ TYObj.IsInvertible (none : TYObj (ZMod 2 × ZMod 2)) :=
  tyDuality_noninvertible (by decide : 2 ≤ Fintype.card (ZMod 2 × ZMod 2))

/-- **Anomaly-Free vs. Anomalous Non-Invertible Symmetry Separation:**
`Rep(D₈) = TY(ℤ₂ × ℤ₂, χ_off, +1)` has integer quantum dimensions (`d(𝒟) = 2 ∈ ℕ`, realized
by concrete `D₈` representations on `ℝ¹` and `ℝ²`), whereas `TY(ℤ₂)` has `d(𝒟) = √2 ∉ ℕ`
and admits no fiber functor. -/
theorem repD8_vs_tyZ2_anomaly_contrast :
    (∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2 × ZMod 2))) ∧
    (∀ x : TYObj (ZMod 2 × ZMod 2), d8Char x 1 = tyDim x) ∧
    (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2))) :=
  ⟨⟨2, by rw [tyDim_z2x2_none]; norm_num⟩, d8Char_one_eq_tyDim,
   ty_anomaly_and_fs_indicator_separation.1⟩

/-! ### 4. Alternating / Hyperbolic Lagrangian Structure: `χ_off` vs. `χ_diag` -/

/-- A subgroup `L ≤ ℤ₂ × ℤ₂` is isotropic for `χ` if `χ` restricts trivially to `L × L`. -/
def IsIsotropicSubgroup (χ : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ℂ)
    (L : AddSubgroup (ZMod 2 × ZMod 2)) : Prop := ∀ u ∈ L, ∀ v ∈ L, χ u v = 1

/-- A subgroup `L ≤ ℤ₂ × ℤ₂` is Lagrangian for `χ` if it is isotropic and has order `√4 = 2`. -/
def IsLagrangianSubgroup (χ : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ℂ)
    (L : AddSubgroup (ZMod 2 × ZMod 2)) : Prop := IsIsotropicSubgroup χ L ∧ Nat.card L = 2

/-- The left factor subgroup `⟨(1, 0)⟩ = {(0, 0), (1, 0)} ≤ ℤ₂ × ℤ₂`. -/
def leftZ2Subgroup : AddSubgroup (ZMod 2 × ZMod 2) :=
  { carrier := {u | u.2 = 0}, zero_mem' := rfl,
    add_mem' := fun ha hb => by dsimp at ha hb ⊢; rw [ha, hb, add_zero],
    neg_mem' := fun ha => by dsimp at ha ⊢; rw [ha, neg_zero] }

/-- The right factor subgroup `⟨(0, 1)⟩ = {(0, 0), (0, 1)} ≤ ℤ₂ × ℤ₂`. -/
def rightZ2Subgroup : AddSubgroup (ZMod 2 × ZMod 2) :=
  { carrier := {u | u.1 = 0}, zero_mem' := rfl,
    add_mem' := fun ha hb => by dsimp at ha hb ⊢; rw [ha, hb, add_zero],
    neg_mem' := fun ha => by dsimp at ha ⊢; rw [ha, neg_zero] }

/-- The diagonal subgroup `⟨(1, 1)⟩ = {(0, 0), (1, 1)} ≤ ℤ₂ × ℤ₂`. -/
def diagZ2Subgroup : AddSubgroup (ZMod 2 × ZMod 2) :=
  { carrier := {u | u.1 = u.2}, zero_mem' := rfl,
    add_mem' := fun ha hb => by dsimp at ha hb ⊢; rw [ha, hb],
    neg_mem' := fun ha => by dsimp at ha ⊢; rw [ha] }

private lemma card_leftZ2Subgroup : Nat.card leftZ2Subgroup = 2 := by
  rw [Nat.card_congr (Equiv.mk (fun x : leftZ2Subgroup => x.1.1) (fun a => ⟨(a, 0), rfl⟩)
    (fun ⟨⟨_, b⟩, hb⟩ => by have hb' : b = 0 := hb; subst hb'; rfl) (fun _ => rfl)), Nat.card_zmod]

private lemma card_rightZ2Subgroup : Nat.card rightZ2Subgroup = 2 := by
  rw [Nat.card_congr (Equiv.mk (fun x : rightZ2Subgroup => x.1.2) (fun b => ⟨(0, b), rfl⟩)
    (fun ⟨⟨a, _⟩, ha⟩ => by have ha' : a = 0 := ha; subst ha'; rfl) (fun _ => rfl)), Nat.card_zmod]

private lemma card_diagZ2Subgroup : Nat.card diagZ2Subgroup = 2 := by
  rw [Nat.card_congr (Equiv.mk (fun x : diagZ2Subgroup => x.1.1) (fun a => ⟨(a, a), rfl⟩)
    (fun ⟨⟨a, b⟩, hab⟩ => by have hab' : a = b := hab; subst hab'; rfl) (fun _ => rfl)), Nat.card_zmod]

/-- `chiOff` is alternating on `ℤ₂ × ℤ₂`: `χ_off(u, u) = 1` for every `u`. -/
theorem chiOff_alternating (u : ZMod 2 × ZMod 2) : chiOff u u = 1 := by
  rcases u with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [chiOff, zmod2_one_add_one, zmodPhase2_0]

/-- **Hyperbolic Lagrangian Splitting of `χ_off`:** `leftZ2Subgroup = ⟨(1,0)⟩` and
`rightZ2Subgroup = ⟨(0,1)⟩` are complementary Lagrangian subgroups of `(ℤ₂ × ℤ₂, χ_off)`. -/
theorem chiOff_hyperbolic_lagrangians :
    IsLagrangianSubgroup chiOff leftZ2Subgroup ∧ IsLagrangianSubgroup chiOff rightZ2Subgroup ∧
    leftZ2Subgroup ⊓ rightZ2Subgroup = ⊥ ∧ leftZ2Subgroup ⊔ rightZ2Subgroup = ⊤ := by
  refine ⟨⟨fun u hu v hv => ?_, card_leftZ2Subgroup⟩,
    ⟨fun u hu v hv => ?_, card_rightZ2Subgroup⟩, ?_, ?_⟩
  · have hu' : u.2 = 0 := hu; have hv' : v.2 = 0 := hv; simp [chiOff, hu', hv', zmodPhase2_0]
  · have hu' : u.1 = 0 := hu; have hv' : v.1 = 0 := hv; simp [chiOff, hu', hv', zmodPhase2_0]
  · ext ⟨a, b⟩; simp [leftZ2Subgroup, rightZ2Subgroup, Prod.ext_iff, and_comm]
  · ext ⟨a, b⟩; simp only [AddSubgroup.mem_top, iff_true]; rw [show (a, b) = (a, 0) + (0, b) by simp]
    exact AddSubgroup.add_mem_sup (show (a, (0 : ZMod 2)) ∈ leftZ2Subgroup from rfl)
      (show ((0 : ZMod 2), b) ∈ rightZ2Subgroup from rfl)

/-- `chiDiag` is NOT alternating: `χ_diag((1,0), (1,0)) = -1` and `χ_diag((0,1), (0,1)) = -1`. -/
theorem chiDiag_not_alternating :
    chiDiag (1, 0) (1, 0) = -1 ∧ chiDiag (0, 1) (0, 1) = -1 := by simp [chiDiag, zmodPhase2_1]

/-- The diagonal subgroup `⟨(1,1)⟩` is a Lagrangian subgroup for `chiDiag`. -/
theorem chiDiag_diag_lagrangian : IsLagrangianSubgroup chiDiag diagZ2Subgroup := by
  refine ⟨fun u hu v hv => ?_, card_diagZ2Subgroup⟩
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  have hu' : u1 = u2 := hu; have hv' : v1 = v2 := hv; subst hu'; subst hv'
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases v1 with rfl | rfl <;>
    simp [chiDiag, zmod2_one_add_one, zmodPhase2_0]

/-- Every `chiDiag`-isotropic subgroup is contained in the diagonal subgroup `⟨(1,1)⟩`. -/
theorem chiDiag_isotropic_le_diag (L : AddSubgroup (ZMod 2 × ZMod 2))
    (hL : IsIsotropicSubgroup chiDiag L) : L ≤ diagZ2Subgroup := by
  intro ⟨a, b⟩ hab; have hself := hL (a, b) hab (a, b) hab
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · simp [chiDiag, zmodPhase2_1] at hself; norm_num at hself
  · simp [chiDiag, zmodPhase2_1] at hself; norm_num at hself
  · rfl

/-- `chiDiag` admits NO hyperbolic splitting into two complementary isotropic subgroups. -/
theorem chiDiag_no_hyperbolic_splitting :
    ¬ ∃ L₁ L₂ : AddSubgroup (ZMod 2 × ZMod 2),
      IsIsotropicSubgroup chiDiag L₁ ∧ IsIsotropicSubgroup chiDiag L₂ ∧
      L₁ ⊓ L₂ = ⊥ ∧ L₁ ⊔ L₂ = ⊤ := by
  rintro ⟨L₁, L₂, h1, h2, _, htop⟩
  have hle : L₁ ⊔ L₂ ≤ diagZ2Subgroup :=
    sup_le (chiDiag_isotropic_le_diag L₁ h1) (chiDiag_isotropic_le_diag L₂ h2)
  rw [htop] at hle
  exact one_ne_zero (show (1 : ZMod 2) = 0 from hle (AddSubgroup.mem_top (1, 0)))

/-- `chiOff` and `chiDiag` are not equivalent under any group automorphism of `ℤ₂ × ℤ₂`. -/
theorem chiOff_not_equiv_chiDiag :
    ¬ ∃ φ : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2),
      ∀ u v, chiDiag u v = chiOff (φ u) (φ v) := by
  rintro ⟨φ, hφ⟩
  have h1 := hφ (1, 0) (1, 0); rw [chiDiag_not_alternating.1, chiOff_alternating] at h1; norm_num at h1

end EverythingIsALie.GeneralizedSymmetries.RepD8
