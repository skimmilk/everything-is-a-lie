/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.ComplexRootSystemBase

/-!
# 52-Dimensional Unitary Witt Diagonalization of `𝔣₄(ℂ)`

Constructs the explicit unitary `52 × 52` Witt change-of-basis matrix `f4WittU52` on
`ℂ⁵² ≅ (so(8) ⊕ 𝕆₁ ⊕ 𝕆₂ ⊕ 𝕆₃)_ℂ` and proves:
- `f4WittU52ᴴ * f4WittU52 = 1` and `f4WittU52 * f4WittU52ᴴ = 1`;
- `f4StdMat52` is a unitary `CompactF4`-representation on `ℂ⁵²`;
- `f4StdLie52` is a `*-`preserving `F4C`-Lie representation on `ℂ⁵²`;
- `f4StdLie52_ofCartan`, `f4StdLie52_cartanH`, and `f4StdMat52_torusSO8` diagonalize
  `f4OfCartan ψ`, `f4CartanH v`, and `f4TorusSO8 ψ` with exact 52 weights `f4Wt52`.
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- `28 × 28` unitary Witt matrix on `so(8) ≅ UpperPair8` diagonalizing `ad (jMat8 ψ)`. -/
def f4WittU28 : Matrix UpperPair8 UpperPair8 ℂ := Matrix.of fun p q =>
  if p.1.1.1 / 2 = p.1.2.1 / 2 then (if p = q then 1 else 0)
  else if q.1.1.1 / 2 = q.1.2.1 / 2 then 0
  else f4WittU8 p.1.1 q.1.1 * f4WittU8 p.1.2 q.1.2

private lemma f4WittU8_block_zero {a b : Fin 8} (h : a.1 / 2 ≠ b.1 / 2) : f4WittU8 a b = 0 := by simp [f4WittU8, h]

lemma f4WittU28_conjTranspose_mul : f4WittU28ᴴ * f4WittU28 = 1 := by
  ext q₁ q₂; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h1 : q₁.1.1.1 / 2 = q₁.1.2.1 / 2
  · have hterm (p : UpperPair8) : f4WittU28ᴴ q₁ p * f4WittU28 p q₂ = if p = q₁ then (if q₁ = q₂ then 1 else 0) else 0 := by
      simp only [Matrix.conjTranspose_apply, f4WittU28, Matrix.of_apply]
      by_cases hp : p.1.1.1 / 2 = p.1.2.1 / 2
      · by_cases hq : p = q₁
        · subst hq; simp [hp]
        · simp [hp, hq]
      · simp [hp, h1, show p ≠ q₁ from fun h => hp (h ▸ h1)]
    simp_rw [hterm]; simp
  · by_cases h2 : q₂.1.1.1 / 2 = q₂.1.2.1 / 2
    · rw [if_neg fun h => h1 (by rw [h]; exact h2)]; refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Matrix.conjTranspose_apply, f4WittU28, Matrix.of_apply]
      by_cases hp : p.1.1.1 / 2 = p.1.2.1 / 2
      · simp [hp, show p ≠ q₁ from fun h => h1 (by rw [← h]; exact hp)]
      · simp [hp, h1, h2]
    · have hlt1 : q₁.1.1.1 / 2 < q₁.1.2.1 / 2 := Nat.lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt q₁.2)) h1
      have hterm (p : UpperPair8) : f4WittU28ᴴ q₁ p * f4WittU28 p q₂ =
          star (f4WittU8 p.1.1 q₁.1.1) * f4WittU8 p.1.1 q₂.1.1 * (star (f4WittU8 p.1.2 q₁.1.2) * f4WittU8 p.1.2 q₂.1.2) := by
        simp only [Matrix.conjTranspose_apply, f4WittU28, Matrix.of_apply]
        by_cases hp : p.1.1.1 / 2 = p.1.2.1 / 2
        · rw [if_pos hp, if_neg (show p ≠ q₁ from fun h => h1 (h ▸ hp)), star_zero, zero_mul]
          by_cases ha : p.1.1.1 / 2 = q₁.1.1.1 / 2
          · rw [f4WittU8_block_zero (show p.1.2.1 / 2 ≠ q₁.1.2.1 / 2 by omega)]; simp
          · rw [f4WittU8_block_zero ha]; simp
        · simp only [hp, ↓reduceIte, h1, h2, star_mul']; ring
      simp_rw [hterm]
      have hsum : ∑ p : UpperPair8, star (f4WittU8 p.1.1 q₁.1.1) * f4WittU8 p.1.1 q₂.1.1 * (star (f4WittU8 p.1.2 q₁.1.2) * f4WittU8 p.1.2 q₂.1.2) =
          (∑ i : Fin 8, star (f4WittU8 i q₁.1.1) * f4WittU8 i q₂.1.1) * (∑ j : Fin 8, star (f4WittU8 j q₁.1.2) * f4WittU8 j q₂.1.2) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']; symm
        refine Finset.sum_bij_ne_zero (fun x _ hx => ⟨x, by
          by_contra hle; have h1' : x.1.1 / 2 = q₁.1.1.1 / 2 := by by_contra hne; exact hx (by rw [f4WittU8_block_zero hne]; simp)
          have h2' : x.2.1 / 2 = q₁.1.2.1 / 2 := by by_contra hne; exact hx (by rw [f4WittU8_block_zero hne]; simp)
          exact hle (by change x.1.1 < x.2.1; omega)⟩) (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ hp => ⟨p.1, Finset.mem_univ _, hp, Subtype.ext rfl⟩) (fun _ _ _ => rfl)
      rw [hsum]
      have hU1 := congrFun (congrFun f4WittU8_conjTranspose_mul q₁.1.1) q₂.1.1
      have hU2 := congrFun (congrFun f4WittU8_conjTranspose_mul q₁.1.2) q₂.1.2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU1 hU2
      rw [hU1, hU2]; by_cases h : q₁ = q₂
      · subst h; simp
      · have hne : q₁.1.1 ≠ q₂.1.1 ∨ q₁.1.2 ≠ q₂.1.2 := by by_contra! he; exact h (Subtype.ext (Prod.ext he.1 he.2))
        rcases hne with hne | hne <;> simp [h, hne]

lemma f4WittU28_mul_conjTranspose : f4WittU28 * f4WittU28ᴴ = 1 := mul_eq_one_comm.mp f4WittU28_conjTranspose_mul

def blockF4Mat52C (A : Matrix UpperPair8 UpperPair8 ℂ) (B₁ B₂ B₃ : Mat8C) : Mat52C :=
  Matrix.reindex f4Idx52 f4Idx52 (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B₁ 0 0 (Matrix.fromBlocks B₂ 0 0 B₃)))

def f4WittU52 : Mat52C := blockF4Mat52C f4WittU28 f4WittU8 f4WittU8 f4WittU8

private lemma blockF4Mat52C_conjTranspose (A : Matrix UpperPair8 UpperPair8 ℂ) (B₁ B₂ B₃ : Mat8C) :
    (blockF4Mat52C A B₁ B₂ B₃)ᴴ = blockF4Mat52C Aᴴ B₁ᴴ B₂ᴴ B₃ᴴ := by
  ext i j; simp only [blockF4Mat52C, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases f4Idx52.symm j with
  | inl _ => cases f4Idx52.symm i <;> simp
  | inr r => cases r with
    | inl _ => cases f4Idx52.symm i with | inl _ => simp | inr s => cases s <;> simp
    | inr r2 => cases r2 with
      | inl _ => cases f4Idx52.symm i with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp
      | inr _ => cases f4Idx52.symm i with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp

private lemma blockF4Mat52C_mul (A A' : Matrix UpperPair8 UpperPair8 ℂ) (B₁ B₂ B₃ B₁' B₂' B₃' : Mat8C) :
    blockF4Mat52C A B₁ B₂ B₃ * blockF4Mat52C A' B₁' B₂' B₃' = blockF4Mat52C (A * A') (B₁ * B₁') (B₂ * B₂') (B₃ * B₃') := by
  simp only [blockF4Mat52C, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ f4Idx52.symm]; congr 1; simp [Matrix.fromBlocks_multiply]

lemma f4WittU52_conjTranspose_mul : f4WittU52ᴴ * f4WittU52 = 1 := by
  rw [f4WittU52, blockF4Mat52C_conjTranspose, blockF4Mat52C_mul, f4WittU28_conjTranspose_mul, f4WittU8_conjTranspose_mul]
  simp only [blockF4Mat52C, Matrix.fromBlocks_one, Matrix.reindex_apply]; ext i j; simp [Matrix.one_apply]
lemma f4WittU52_mul_conjTranspose : f4WittU52 * f4WittU52ᴴ = 1 := mul_eq_one_comm.mp f4WittU52_conjTranspose_mul

/-- Exact 52 weights of `F4C` in `SO(8)` coordinates (`0` × 4, `±eₐ±e_b` × 24, `±eᵢ` × 8, `(±e₀±e₁±e₂±e₃)/2` × 16). -/
def f4Wt28 (q : UpperPair8) : Fin 4 → ℝ :=
  if q.1.1.1 / 2 = q.1.2.1 / 2 then 0
  else f4Sign8 q.1.1 • Pi.single ⟨q.1.1.1 / 2, by omega⟩ 1 + f4Sign8 q.1.2 • Pi.single ⟨q.1.2.1 / 2, by omega⟩ 1

def f4Wt52 (idx : Fin 52) : Fin 4 → ℝ :=
  match f4Idx52.symm idx with
  | Sum.inl q => f4Wt28 q
  | Sum.inr (Sum.inl i) => f4Sign8 i • Pi.single ⟨i.1 / 2, by omega⟩ 1
  | Sum.inr (Sum.inr (Sum.inl i)) => f4Sign8 i • f4Ang2Weight ⟨i.1 / 2, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr i)) => f4Sign8 i • f4Ang3Weight ⟨i.1 / 2, by omega⟩

def f4StdMat52 (g : CompactF4) : Mat52C := f4WittU52ᴴ * (f4AdO52 g).1.map Complex.ofReal * f4WittU52
def f4StdLie52 (Z : F4C) : Mat52C := f4WittU52ᴴ * f4AdMatC Z * f4WittU52

lemma f4StdMat52_one : f4StdMat52 1 = 1 := by
  rw [f4StdMat52, map_one]
  change f4WittU52ᴴ * (1 : Mat52R).map Complex.ofReal * f4WittU52 = 1
  rw [show (1 : Mat52R).map Complex.ofReal = (1 : Mat52C) from Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h], Matrix.mul_one, f4WittU52_conjTranspose_mul]
lemma f4StdMat52_mul (g h : CompactF4) : f4StdMat52 (g * h) = f4StdMat52 g * f4StdMat52 h := by
  have hm : ((f4AdO52 (g * h)).1).map Complex.ofReal = (f4AdO52 g).1.map Complex.ofReal * (f4AdO52 h).1.map Complex.ofReal := by
    rw [map_mul]; exact Matrix.ext fun i j => Complex.ofRealHom.map_matrix_mul _ _ i j
  calc f4StdMat52 (g * h) = f4WittU52ᴴ * ((f4AdO52 g).1.map Complex.ofReal * 1 * (f4AdO52 h).1.map Complex.ofReal) * f4WittU52 := by rw [f4StdMat52, hm, Matrix.mul_one]
    _ = f4StdMat52 g * f4StdMat52 h := by rw [← f4WittU52_mul_conjTranspose]; simp only [f4StdMat52, Matrix.mul_assoc]
lemma f4StdMat52_conjTranspose_mul (g : CompactF4) : (f4StdMat52 g)ᴴ * f4StdMat52 g = 1 := by
  have hgt : ((f4AdO52 g).1.map Complex.ofReal)ᴴ * (f4AdO52 g).1.map Complex.ofReal = 1 := by
    rw [show ((f4AdO52 g).1.map Complex.ofReal)ᴴ = (f4AdO52 g).1ᵀ.map Complex.ofReal from Matrix.ext fun i j => by simp,
      show (f4AdO52 g).1ᵀ.map Complex.ofReal * (f4AdO52 g).1.map Complex.ofReal = ((f4AdO52 g).1ᵀ * (f4AdO52 g).1).map Complex.ofReal from Matrix.ext fun i j => (Complex.ofRealHom.map_matrix_mul _ _ i j).symm,
      orth_t_mul (f4AdO52 g)]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc (f4StdMat52 g)ᴴ * f4StdMat52 g = f4WittU52ᴴ * ((f4AdO52 g).1.map Complex.ofReal)ᴴ * (f4WittU52 * f4WittU52ᴴ) * (f4AdO52 g).1.map Complex.ofReal * f4WittU52 := by simp only [f4StdMat52, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = f4WittU52ᴴ * (((f4AdO52 g).1.map Complex.ofReal)ᴴ * (f4AdO52 g).1.map Complex.ofReal) * f4WittU52 := by rw [f4WittU52_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hgt, Matrix.mul_one, f4WittU52_conjTranspose_mul]
lemma f4StdLie52_add (Z W : F4C) : f4StdLie52 (Z + W) = f4StdLie52 Z + f4StdLie52 W := by
  simp only [f4StdLie52, f4AdMatC_add, Matrix.mul_add, Matrix.add_mul]
lemma f4StdLie52_smul (c : ℂ) (Z : F4C) : f4StdLie52 (c • Z) = c • f4StdLie52 Z := by
  simp only [f4StdLie52, f4AdMatC_smul, Matrix.mul_smul, Matrix.smul_mul]
lemma f4StdLie52_conjTranspose (Z : F4C) : (f4StdLie52 Z)ᴴ = f4StdLie52 (f4ConjTranspose Z) := by
  simp only [f4StdLie52, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, f4AdMatC_conjTranspose, Matrix.mul_assoc]
lemma f4StdLie52_bracket (Z W : F4C) : f4StdLie52 ⁅Z, W⁆ = f4StdLie52 Z * f4StdLie52 W - f4StdLie52 W * f4StdLie52 Z := by
  have hm (A B : Mat52C) : (f4WittU52ᴴ * A * f4WittU52) * (f4WittU52ᴴ * B * f4WittU52) = f4WittU52ᴴ * (A * B) * f4WittU52 := by
    calc _ = f4WittU52ᴴ * A * (f4WittU52 * f4WittU52ᴴ) * B * f4WittU52 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [f4WittU52_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [f4StdLie52, f4AdMatC_bracket, Matrix.mul_sub, Matrix.sub_mul, ← hm, ← hm]; rfl

private lemma so8AdCartan_witt (ψ : Fin 4 → ℝ) :
    let ad28 : Matrix UpperPair8 UpperPair8 ℂ := Matrix.of fun p q => ((⁅jMat8 ψ, so8ToUpper.symm (Pi.single q 1)⁆.1 p.1.1 p.1.2 : ℝ) : ℂ)
    f4WittU28ᴴ * ad28 * f4WittU28 = Matrix.diagonal fun q : UpperPair8 => ((dotProduct (f4Wt28 q) ψ : ℝ) : ℂ) * Complex.I := by
  intro ad28
  have hmul : ad28 * f4WittU28 = f4WittU28 * Matrix.diagonal fun q : UpperPair8 => ((dotProduct (f4Wt28 q) ψ : ℝ) : ℂ) * Complex.I := by
    have hE (q : UpperPair8) (a b : Fin 8) : (so8ToUpper.symm (Pi.single q 1)).1 a b =
        (if a = q.1.1 ∧ b = q.1.2 then (1 : ℝ) else 0) - (if a = q.1.2 ∧ b = q.1.1 then 1 else 0) := by
      simp only [so8ToUpper]
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hne : ¬(a = q.1.2 ∧ b = q.1.1) := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ q.2)
        have hiff : (⟨(a, b), hab⟩ : UpperPair8) = q ↔ a = q.1.1 ∧ b = q.1.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
        simp [hab, hne, Pi.single_apply, hiff]
      · simp [show ¬(a = q.1.1 ∧ a = q.1.2) from fun ⟨h1, h2⟩ => ne_of_lt q.2 (h1.symm.trans h2),
          show ¬(a = q.1.2 ∧ a = q.1.1) from fun ⟨h1, h2⟩ => ne_of_lt q.2 (h2.symm.trans h1)]
      · have hne : ¬(a = q.1.1 ∧ b = q.1.2) := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ q.2)
        have hiff : (⟨(b, a), hab⟩ : UpperPair8) = q ↔ a = q.1.2 ∧ b = q.1.1 := by rw [Subtype.ext_iff, Prod.ext_iff, and_comm]
        simp [not_lt.mpr (le_of_lt hab), hab, hne, Pi.single_apply, hiff]
    have hJ : ∀ i j : Fin 8, i.1 / 2 ≠ j.1 / 2 → (jMat8 ψ).1 i j = 0 := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [jMat8, jMat8Raw, ofC4, toC4] at hij ⊢
    have hJsym (i j : Fin 8) : (jMat8 ψ).1 j i = -(jMat8 ψ).1 i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp (jMat8 ψ).2) i) j
    have had28_eq (p r : UpperPair8) : ad28 p r =
        ((jMat8 ψ).1 p.1.1 r.1.1 : ℂ) * (if p.1.2 = r.1.2 then 1 else 0) - ((jMat8 ψ).1 p.1.1 r.1.2 : ℂ) * (if p.1.2 = r.1.1 then 1 else 0) +
        ((jMat8 ψ).1 p.1.2 r.1.2 : ℂ) * (if p.1.1 = r.1.1 then 1 else 0) - ((jMat8 ψ).1 p.1.2 r.1.1 : ℂ) * (if p.1.1 = r.1.2 then 1 else 0) := by
      change ((((jMat8 ψ).1 * (so8ToUpper.symm (Pi.single r 1)).1 - (so8ToUpper.symm (Pi.single r 1)).1 * (jMat8 ψ).1) p.1.1 p.1.2 : ℝ) : ℂ) = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, hE, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_sub_distrib]
      have h1 : ∑ x : Fin 8, (if x = r.1.1 ∧ p.1.2 = r.1.2 then (jMat8 ψ).1 p.1.1 x else 0) = if p.1.2 = r.1.2 then (jMat8 ψ).1 p.1.1 r.1.1 else 0 := by
        rw [Finset.sum_eq_single r.1.1 (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      have h2 : ∑ x : Fin 8, (if x = r.1.2 ∧ p.1.2 = r.1.1 then (jMat8 ψ).1 p.1.1 x else 0) = if p.1.2 = r.1.1 then (jMat8 ψ).1 p.1.1 r.1.2 else 0 := by
        rw [Finset.sum_eq_single r.1.2 (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      have h3 : ∑ x : Fin 8, (if p.1.1 = r.1.1 ∧ x = r.1.2 then (jMat8 ψ).1 x p.1.2 else 0) = if p.1.1 = r.1.1 then (jMat8 ψ).1 r.1.2 p.1.2 else 0 := by
        rw [Finset.sum_eq_single r.1.2 (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      have h4 : ∑ x : Fin 8, (if p.1.1 = r.1.2 ∧ x = r.1.1 then (jMat8 ψ).1 x p.1.2 else 0) = if p.1.1 = r.1.2 then (jMat8 ψ).1 r.1.1 p.1.2 else 0 := by
        rw [Finset.sum_eq_single r.1.1 (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      rw [h1, h2, h3, h4, hJsym p.1.2 r.1.2, hJsym p.1.2 r.1.1]; split_ifs <;> push_cast <;> ring
    have hJU : (jMat8 ψ).1.map Complex.ofReal * f4WittU8 = f4WittU8 * Matrix.diagonal fun i : Fin 8 => (f4Sign8 i : ℂ) * (ψ ⟨i.1 / 2, by omega⟩ : ℂ) * Complex.I := by
      calc (jMat8 ψ).1.map Complex.ofReal * f4WittU8 = f4WittU8 * (f4WittU8ᴴ * (jMat8 ψ).1.map Complex.ofReal * f4WittU8) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, f4WittU8_mul_conjTranspose, Matrix.one_mul]
        _ = _ := by rw [f4WittU8_jMat8]
    ext p q; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hq : q.1.1.1 / 2 = q.1.2.1 / 2
    · rw [show f4Wt28 q = 0 by simp [f4Wt28, hq], zero_dotProduct, Complex.ofReal_zero, zero_mul, mul_zero]
      rw [Finset.sum_eq_single q (fun r _ hr => by simp [f4WittU28, hq, hr]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [f4WittU28, Matrix.of_apply, hq, ↓reduceIte, mul_one, had28_eq]
      have hq0 : q.1.1.1 % 2 = 0 ∧ q.1.2.1 = q.1.1.1 + 1 := by have := q.2; change q.1.1.1 < q.1.2.1 at this; omega
      by_cases hp1 : p.1.1.1 / 2 = q.1.1.1 / 2 <;> by_cases hp2 : p.1.2.1 / 2 = q.1.1.1 / 2
      · have hpq : p = q := Subtype.ext <| Prod.ext (Fin.ext (by have := p.2; change p.1.1.1 < p.1.2.1 at this; omega)) (Fin.ext (by have := p.2; change p.1.1.1 < p.1.2.1 at this; omega))
        subst hpq; simp [ne_of_lt p.2, ne_of_gt p.2, show (jMat8 ψ).1 p.1.1 p.1.1 = 0 by linarith [hJsym p.1.1 p.1.1], show (jMat8 ψ).1 p.1.2 p.1.2 = 0 by linarith [hJsym p.1.2 p.1.2]]
      · rw [hJ p.1.2 q.1.2 (by omega), hJ p.1.2 q.1.1 (by omega)]; simp [show p.1.2 ≠ q.1.2 from fun h => hp2 (by rw [h, hq]), show p.1.2 ≠ q.1.1 from fun h => hp2 (by rw [h])]
      · rw [hJ p.1.1 q.1.1 (by omega), hJ p.1.1 q.1.2 (by omega)]; simp [show p.1.1 ≠ q.1.1 from fun h => hp1 (by rw [h]), show p.1.1 ≠ q.1.2 from fun h => hp1 (by rw [h, hq])]
      · rw [hJ p.1.1 q.1.1 (by omega), hJ p.1.1 q.1.2 (by omega), hJ p.1.2 q.1.2 (by omega), hJ p.1.2 q.1.1 (by omega)]; simp
    · have hqlt : q.1.1.1 / 2 < q.1.2.1 / 2 := Nat.lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt q.2)) hq
      by_cases hp : p.1.1.1 / 2 = p.1.2.1 / 2
      · rw [show f4WittU28 p q = 0 by simp [f4WittU28, hp, show p ≠ q from fun h => hq (h ▸ hp)], zero_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : r.1.1.1 / 2 = r.1.2.1 / 2
        · simp [f4WittU28, hr, show r ≠ q from fun h => hq (h ▸ hr)]
        · have hrlt : r.1.1.1 / 2 < r.1.2.1 / 2 := Nat.lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt r.2)) hr
          rw [had28_eq]
          have z1 : ((jMat8 ψ).1 p.1.1 r.1.1 : ℂ) * (if p.1.2 = r.1.2 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.1 r.1.1 (by rw [hp, h]; omega)]; simp; simp
          have z2 : ((jMat8 ψ).1 p.1.1 r.1.2 : ℂ) * (if p.1.2 = r.1.1 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.1 r.1.2 (by rw [hp, h]; omega)]; simp; simp
          have z3 : ((jMat8 ψ).1 p.1.2 r.1.2 : ℂ) * (if p.1.1 = r.1.1 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.2 r.1.2 (by rw [← hp, h]; omega)]; simp; simp
          have z4 : ((jMat8 ψ).1 p.1.2 r.1.1 : ℂ) * (if p.1.1 = r.1.2 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.2 r.1.1 (by rw [← hp, h]; omega)]; simp; simp
          rw [z1, z2, z3, z4]; simp
      · have hplt : p.1.1.1 / 2 < p.1.2.1 / 2 := Nat.lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt p.2)) hp
        have hterm (r : UpperPair8) : ad28 p r * f4WittU28 r q =
            (if r.1.2 = p.1.2 then ((jMat8 ψ).1 p.1.1 r.1.1 : ℂ) * f4WittU8 r.1.1 q.1.1 * f4WittU8 p.1.2 q.1.2 else 0) +
            (if r.1.1 = p.1.1 then ((jMat8 ψ).1 p.1.2 r.1.2 : ℂ) * f4WittU8 p.1.1 q.1.1 * f4WittU8 r.1.2 q.1.2 else 0) := by
          by_cases hr : r.1.1.1 / 2 = r.1.2.1 / 2
          · simp only [f4WittU28, Matrix.of_apply, hr, show r ≠ q from fun h => hq (h ▸ hr), ↓reduceIte, mul_zero]
            by_cases h1 : r.1.2 = p.1.2 <;> by_cases h2 : r.1.1 = p.1.1
            · exfalso; rw [h2, h1] at hr; exact hp hr
            · rw [if_pos h1, if_neg h2, hJ p.1.1 r.1.1 (by rw [hr, h1]; exact hp)]; simp
            · rw [if_neg h1, if_pos h2, hJ p.1.2 r.1.2 (by rw [← hr, h2]; exact Ne.symm hp)]; simp
            · simp [h1, h2]
          · simp only [f4WittU28, Matrix.of_apply, hr, hq, ↓reduceIte, had28_eq]
            have hlt : r.1.1.1 / 2 < r.1.2.1 / 2 := Nat.lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt r.2)) hr
            have z2 : ((jMat8 ψ).1 p.1.1 r.1.2 : ℂ) * (if p.1.2 = r.1.1 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.1 r.1.2 (by omega)]; simp; simp
            have z4 : ((jMat8 ψ).1 p.1.2 r.1.1 : ℂ) * (if p.1.1 = r.1.2 then 1 else 0) = 0 := by split_ifs with h; rw [hJ p.1.2 r.1.1 (by omega)]; simp; simp
            rw [z2, z4]
            by_cases h1 : r.1.2 = p.1.2 <;> by_cases h2 : r.1.1 = p.1.1
            · rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm, h1, h2]; ring
            · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2), h1]; ring
            · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm, h2]; ring
            · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : ∑ r : UpperPair8, (if r.1.2 = p.1.2 then ((jMat8 ψ).1 p.1.1 r.1.1 : ℂ) * f4WittU8 r.1.1 q.1.1 * f4WittU8 p.1.2 q.1.2 else 0) =
            ((jMat8 ψ).1.map Complex.ofReal * f4WittU8) p.1.1 q.1.1 * f4WittU8 p.1.2 q.1.2 := by
          rw [Matrix.mul_apply, Finset.sum_mul]; symm
          refine Finset.sum_bij_ne_zero (fun x _ hx => ⟨(x, p.1.2), by
            have hx1 : x.1 / 2 = p.1.1.1 / 2 := by by_contra hne; exact hx (by rw [Matrix.map_apply, hJ p.1.1 x (Ne.symm hne)]; simp)
            change x.1 < p.1.2.1; omega⟩) (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => congrArg (fun u : UpperPair8 => u.1.1) h)
            (fun r _ hr => by
              have hEq : r.1.2 = p.1.2 := by by_contra hne; simp [hne] at hr
              refine ⟨r.1.1, Finset.mem_univ _, ?_, Subtype.ext (Prod.ext rfl hEq.symm)⟩
              rwa [if_pos hEq] at hr) (fun x _ _ => by simp)
        have hs2 : ∑ r : UpperPair8, (if r.1.1 = p.1.1 then ((jMat8 ψ).1 p.1.2 r.1.2 : ℂ) * f4WittU8 p.1.1 q.1.1 * f4WittU8 r.1.2 q.1.2 else 0) =
            f4WittU8 p.1.1 q.1.1 * ((jMat8 ψ).1.map Complex.ofReal * f4WittU8) p.1.2 q.1.2 := by
          rw [Matrix.mul_apply, Finset.mul_sum]; symm
          refine Finset.sum_bij_ne_zero (fun y _ hy => ⟨(p.1.1, y), by
            have hy1 : y.1 / 2 = p.1.2.1 / 2 := by by_contra hne; exact hy (by rw [Matrix.map_apply, hJ p.1.2 y (Ne.symm hne)]; simp)
            change p.1.1.1 < y.1; omega⟩) (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => congrArg (fun u : UpperPair8 => u.1.2) h)
            (fun r _ hr => by
              have hEq : r.1.1 = p.1.1 := by by_contra hne; simp [hne] at hr
              refine ⟨r.1.2, Finset.mem_univ _, ?_, Subtype.ext (Prod.ext hEq.symm rfl)⟩
              rw [if_pos hEq] at hr; intro h0; apply hr; rw [Matrix.map_apply] at h0; linear_combination h0)
            (fun y _ _ => by simp [Matrix.map_apply]; ring)
        rw [hs1, hs2, hJU]; simp only [Matrix.mul_diagonal, f4WittU28, Matrix.of_apply, hp, hq, ↓reduceIte, f4Wt28, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
        ring
  calc f4WittU28ᴴ * ad28 * f4WittU28 = f4WittU28ᴴ * (ad28 * f4WittU28) := Matrix.mul_assoc _ _ _
    _ = (f4WittU28ᴴ * f4WittU28) * Matrix.diagonal _ := by rw [hmul, Matrix.mul_assoc]
    _ = _ := by rw [f4WittU28_conjTranspose_mul, Matrix.one_mul]

/-- Exact diagonalization of `f4OfCartan ψ`, `f4CartanH v`, and `f4TorusSO8 ψ` on `ℂ⁵²`. -/
theorem f4StdLie52_ofCartan (ψ : Fin 4 → ℝ) :
    f4StdLie52 (f4OfReal (f4OfCartan ψ)) = Matrix.diagonal fun idx : Fin 52 => ((dotProduct (f4Wt52 idx) ψ : ℝ) : ℂ) * Complex.I := by
  let ad28R : Matrix UpperPair8 UpperPair8 ℝ := Matrix.of fun p q => ⁅jMat8 ψ, so8ToUpper.symm (Pi.single q 1)⁆.1 p.1.1 p.1.2
  have hblk : f4AdMat (f4OfCartan ψ) = Matrix.reindex f4Idx52 f4Idx52
      (Matrix.fromBlocks ad28R 0 0 (Matrix.fromBlocks (jMat8 ψ).1 0 0 (Matrix.fromBlocks (jMat8 (f4Ang2SO8 ψ)).1 0 0 (jMat8 (f4Ang3SO8 ψ)).1))) := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    ext i j; simp only [f4AdMat, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, f4Bracket52, LinearEquiv.symm_apply_apply]
    have hsym (s : UpperPair8 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) :
        f4Bracket (f4OfCartan ψ) (f4ToVec52.symm (Pi.single (f4Idx52 s) 1)) = match s with
          | Sum.inl q => f4D0 ⁅jMat8 ψ, so8ToUpper.symm (Pi.single q 1)⁆
          | Sum.inr (Sum.inl a) => f4D1 ((Real.sqrt 2)⁻¹ • ((jMat8 ψ).1 *ᵥ Pi.single a 1))
          | Sum.inr (Sum.inr (Sum.inl a)) => f4D2 ((Real.sqrt 2)⁻¹ • ((jMat8 (f4Ang2SO8 ψ)).1 *ᵥ Pi.single a 1))
          | Sum.inr (Sum.inr (Sum.inr a)) => f4D3 ((Real.sqrt 2)⁻¹ • ((jMat8 (f4Ang3SO8 ψ)).1 *ᵥ Pi.single a 1)) := by
      rcases s with q | a | a | a
      · have hq : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inl q)) 1) = f4ParamMap (so8ToUpper.symm (Pi.single q 1), 0, 0, 0) := by
          change f4ParamMap (f4ParamToVec52.symm _) = _; congr 1
          exact Prod.ext (congrArg so8ToUpper.symm (funext fun r => by simp [Pi.single_apply, eq_comm]))
            (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun _ => by simp [f4ParamToVec52])))
        rw [hq, f4Bracket_cartan, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, f4ParamMap_d0]
      · have ha : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inl a))) 1) = f4ParamMap (0, (Real.sqrt 2)⁻¹ • Pi.single a 1, 0, 0) := by
          change f4ParamMap (f4ParamToVec52.symm _) = _; congr 1
          exact Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inl a))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun _ => by simp, map_zero])
            (Prod.ext (funext fun b => by simp [f4ParamToVec52, Pi.single_apply, eq_comm]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun _ => by simp [f4ParamToVec52])))
        rw [ha, f4Bracket_cartan, lie_zero, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_zero, f4ParamMap_d1]
      · have ha : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl a)))) 1) = f4ParamMap (0, 0, (Real.sqrt 2)⁻¹ • Pi.single a 1, 0) := by
          change f4ParamMap (f4ParamToVec52.symm _) = _; congr 1
          exact Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl a)))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun _ => by simp, map_zero])
            (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun b => by simp [f4ParamToVec52, Pi.single_apply, eq_comm]) (funext fun _ => by simp [f4ParamToVec52])))
        rw [ha, f4Bracket_cartan, lie_zero, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_zero, f4ParamMap_d2]
      · have ha : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr a)))) 1) = f4ParamMap (0, 0, 0, (Real.sqrt 2)⁻¹ • Pi.single a 1) := by
          change f4ParamMap (f4ParamToVec52.symm _) = _; congr 1
          exact Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr a)))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun _ => by simp, map_zero])
            (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun b => by simp [f4ParamToVec52, Pi.single_apply, eq_comm])))
        rw [ha, f4Bracket_cartan, lie_zero, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_zero, f4ParamMap_d3]
    have hjs := hsym (f4Idx52.symm j); rw [f4Idx52.apply_symm_apply] at hjs; rw [hjs]
    cases hj : f4Idx52.symm j with
    | inl q => dsimp only; rw [← f4ParamMap_d0, f4ToVec52_param]; cases hi : f4Idx52.symm i with | inl _ => simp [f4ParamToVec52, hi, ad28R] | inr s => rcases s with _ | _ | _ <;> simp [f4ParamToVec52, hi]
    | inr r => cases r with
      | inl a => dsimp only; rw [← f4ParamMap_d1, f4ToVec52_param]; cases hi : f4Idx52.symm i with | inl _ => simp [f4ParamToVec52, hi] | inr s => cases s with | inl b => simp [f4ParamToVec52, hi, h2] | inr s2 => cases s2 <;> simp [f4ParamToVec52, hi]
      | inr r2 => cases r2 with
        | inl a => dsimp only; rw [← f4ParamMap_d2, f4ToVec52_param]; cases hi : f4Idx52.symm i with | inl _ => simp [f4ParamToVec52, hi] | inr s => cases s with | inl _ => simp [f4ParamToVec52, hi] | inr s2 => cases s2 with | inl b => simp [f4ParamToVec52, hi, h2] | inr _ => simp [f4ParamToVec52, hi]
        | inr a => dsimp only; rw [← f4ParamMap_d3, f4ToVec52_param]; cases hi : f4Idx52.symm i with | inl _ => simp [f4ParamToVec52, hi] | inr s => cases s with | inl _ => simp [f4ParamToVec52, hi] | inr s2 => cases s2 with | inl _ => simp [f4ParamToVec52, hi] | inr b => simp [f4ParamToVec52, hi, h2]
  have hmap : f4AdMatC (f4OfReal (f4OfCartan ψ)) = (f4AdMat (f4OfCartan ψ)).map Complex.ofReal := by
    rw [f4AdMatC, f4Re_ofReal, f4Im_ofReal, show f4AdMat 0 = 0 by simpa using f4AdMat_smul 0 0,
      show (0 : Mat52R).map Complex.ofReal = 0 from Matrix.ext fun _ _ => by simp, smul_zero, add_zero]
  have hmapblk : (f4AdMat (f4OfCartan ψ)).map Complex.ofReal = blockF4Mat52C (ad28R.map Complex.ofReal) ((jMat8 ψ).1.map Complex.ofReal) ((jMat8 (f4Ang2SO8 ψ)).1.map Complex.ofReal) ((jMat8 (f4Ang3SO8 ψ)).1.map Complex.ofReal) := by
    rw [hblk]; ext i j; simp only [blockF4Mat52C, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases f4Idx52.symm i with
    | inl _ => cases f4Idx52.symm j <;> simp
    | inr r => cases r with
      | inl _ => cases f4Idx52.symm j with | inl _ => simp | inr s => cases s <;> simp
      | inr r2 => cases r2 with
        | inl _ => cases f4Idx52.symm j with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp
        | inr _ => cases f4Idx52.symm j with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp
  rw [f4StdLie52, hmap, hmapblk, f4WittU52, blockF4Mat52C_conjTranspose, blockF4Mat52C_mul, blockF4Mat52C_mul,
    show f4WittU28ᴴ * ad28R.map Complex.ofReal * f4WittU28 = Matrix.diagonal fun q : UpperPair8 => ((dotProduct (f4Wt28 q) ψ : ℝ) : ℂ) * Complex.I from so8AdCartan_witt ψ,
    f4WittU8_jMat8, f4WittU8_jMat8, f4WittU8_jMat8]
  ext i j; simp only [blockF4Mat52C, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  have hij : f4Idx52.symm i = f4Idx52.symm j ↔ i = j := f4Idx52.symm.injective.eq_iff
  cases hi : f4Idx52.symm i with
  | inl q => cases hj : f4Idx52.symm j with
    | inl q' => simp [← hij, hi, hj, f4Wt52, Matrix.diagonal_apply]
    | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
  | inr r => cases r with
    | inl a => cases hj : f4Idx52.symm j with
      | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
      | inr s => cases s with | inl b => simp [← hij, hi, hj, f4Wt52, Matrix.diagonal_apply, smul_dotProduct, single_dotProduct] | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
    | inr r2 => cases r2 with
      | inl a => cases hj : f4Idx52.symm j with
        | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
        | inr s => cases s with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr s2 => cases s2 with | inl b => simp [← hij, hi, hj, f4Wt52, Matrix.diagonal_apply, f4Ang2SO8_eq_dot, smul_dotProduct] | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
      | inr a => cases hj : f4Idx52.symm j with
        | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
        | inr s => cases s with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr s2 => cases s2 with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr b => simp [← hij, hi, hj, f4Wt52, Matrix.diagonal_apply, f4Ang3SO8_eq_dot, smul_dotProduct]

theorem f4StdLie52_cartanH (v : Fin 4 → ℂ) :
    f4StdLie52 (f4CartanH v) = Matrix.diagonal fun idx : Fin 52 => dotProduct (fun k => (f4Wt52 idx k : ℂ)) v := by
  have hlin : f4StdLie52 (f4CartanH v) = (-Complex.I) • (f4StdLie52 (f4OfReal (f4OfCartan fun k => (v k).re)) + Complex.I • f4StdLie52 (f4OfReal (f4OfCartan fun k => (v k).im))) := by
    simp only [f4StdLie52, f4CartanH, f4OfCartanC, f4AdMatC_smul, f4AdMatC_add]; simp [Matrix.mul_add, Matrix.add_mul]
  rw [hlin, f4StdLie52_ofCartan, f4StdLie52_ofCartan]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp
  · simp [h]

theorem f4StdMat52_torusSO8 (ψ : Fin 4 → ℝ) :
    f4StdMat52 (f4TorusSO8 ψ) = Matrix.diagonal fun idx : Fin 52 => Complex.exp (((dotProduct (f4Wt52 idx) ψ : ℝ) : ℂ) * Complex.I) := by
  let A : Vec52R →L[ℝ] Vec52R := adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right (f4ToVec52 (f4OfCartan ψ))
  have hAd (t : ℝ) (v : Vec52R) : (f4AdO52 (f4TorusSO8 (t • ψ))).1 *ᵥ v = NormedSpace.exp (t • A) v := by
    rw [← f4Exp_ofCartan ψ t]; simpa [A, LinearEquiv.symm_apply_apply] using f4AdO52_f4Exp_eq (f4ToVec52 (f4OfCartan ψ)) t v
  have hderiv (i j : Fin 52) (s : ℝ) : HasDerivAt (fun t : ℝ => (f4AdO52 (f4TorusSO8 (t • ψ))).1 i j) ((f4AdMat (f4OfCartan ψ) * (f4AdO52 (f4TorusSO8 (s • ψ))).1) i j) s := by
    have heq : (fun t : ℝ => (f4AdO52 (f4TorusSO8 (t • ψ))).1 i j) = fun t => NormedSpace.exp (t • A) (Pi.single j 1) i :=
      funext fun t => by rw [← hAd t (Pi.single j 1), Matrix.mulVec_single_one]; rfl
    rw [heq]
    refine (hasDerivAt_pi.mp ((ContinuousLinearMap.apply ℝ Vec52R (Pi.single j 1)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)) i).congr_deriv ?_
    change (A (NormedSpace.exp (s • A) (Pi.single j 1))) i = _
    rw [show ∀ v, A v = f4AdMat (f4OfCartan ψ) *ᵥ v from fun v => (f4AdMat_mulVec _ v).symm, ← hAd s (Pi.single j 1), Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  let F (t : ℝ) : Mat52C := f4StdMat52 (f4TorusSO8 (t • ψ))
  let D : Fin 52 → ℂ := fun idx => ((dotProduct (f4Wt52 idx) ψ : ℝ) : ℂ) * Complex.I
  have hFd (i j : Fin 52) (s : ℝ) : HasDerivAt (fun t : ℝ => F t i j) (D i * F s i j) s := by
    have hval (t : ℝ) : F t i j = ∑ l : Fin 52, ∑ k : Fin 52, f4WittU52ᴴ i k * ((f4AdO52 (f4TorusSO8 (t • ψ))).1 k l : ℂ) * f4WittU52 l j := by
      simp only [F, f4StdMat52, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    simp_rw [hval]
    refine (HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ => ((by simpa using (hderiv k l s).ofReal_comp : HasDerivAt (fun t : ℝ => ((f4AdO52 (f4TorusSO8 (t • ψ))).1 k l : ℂ)) _ s).const_mul (f4WittU52ᴴ i k)).mul_const (f4WittU52 l j)).congr_deriv ?_
    have hmat : f4WittU52ᴴ * (f4AdMat (f4OfCartan ψ) * (f4AdO52 (f4TorusSO8 (s • ψ))).1).map Complex.ofReal * f4WittU52 = Matrix.diagonal D * F s := by
      have hm : (f4AdMat (f4OfCartan ψ) * (f4AdO52 (f4TorusSO8 (s • ψ))).1).map Complex.ofReal = (f4AdMat (f4OfCartan ψ)).map Complex.ofReal * (f4AdO52 (f4TorusSO8 (s • ψ))).1.map Complex.ofReal :=
        Matrix.ext fun a b => Complex.ofRealHom.map_matrix_mul _ _ a b
      have hdiag : f4WittU52ᴴ * (f4AdMat (f4OfCartan ψ)).map Complex.ofReal * f4WittU52 = Matrix.diagonal D := by
        simpa [f4StdLie52, f4AdMatC, show f4AdMat 0 = 0 by simpa using f4AdMat_smul 0 0] using f4StdLie52_ofCartan ψ
      rw [hm, ← hdiag]; simp only [F, f4StdMat52, Matrix.mul_assoc]
      rw [show f4WittU52 * (f4WittU52ᴴ * ((f4AdO52 (f4TorusSO8 (s • ψ))).1.map Complex.ofReal * f4WittU52)) = (f4AdO52 (f4TorusSO8 (s • ψ))).1.map Complex.ofReal * f4WittU52 by rw [← Matrix.mul_assoc, f4WittU52_mul_conjTranspose, Matrix.one_mul]]
    have hij := congrFun (congrFun hmat i) j; rw [Matrix.diagonal_mul, hval s] at hij
    simpa only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul] using hij
  ext i j
  let g (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * D i) * F t i j
  have hgd (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * D i)) (-D i * Complex.exp (-(s : ℂ) * D i)) s := by
      have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) * D i) (-D i) s := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).fun_neg).mul_const (D i)
      simpa [mul_comm] using h1.cexp
    exact (he.mul (hFd i j s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) 1 0
  have hF0 : F 0 i j = if i = j then 1 else 0 := by simp [F, zero_smul, f4TorusSO8_zero, f4StdMat52_one, Matrix.one_apply]
  simp only [g, Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul, hF0] at hconst
  have hres := congrArg (Complex.exp (D i) * ·) hconst
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hres
  simpa [F, D, Matrix.diagonal_apply] using hres

end
end EverythingIsALie.CompactLie.F4Haar
