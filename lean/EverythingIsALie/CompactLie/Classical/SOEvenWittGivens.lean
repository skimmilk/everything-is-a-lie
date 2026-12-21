/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Algebras.SOEvenComplexRootSystem
import EverythingIsALie.CompactLie.Classical.SUNExteriorGivens
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# All-Rank `CompactSO (2 * k)` Witt-Basis Unitary Embedding and Real Givens Generation

Establishes uniformly for every `k : ℕ` (and `n ≥ 2`):
1. Unitary Witt-basis matrix `soEvenWittMat k` and embeddings
   `soEvenToUnitary k : CompactSO (2 * k) →* Matrix.unitaryGroup (Fin (2 * k)) ℂ`,
   `soEvenToSU k : CompactSO (2 * k) →* CompactSU (2 * k)`, and
   `soEvenToSL k : SOEvenC k →ₗ⁅ℂ⁆ SL (2 * k)`, diagonalizing `soEvenTorus k θ` to
   `diag(e^{iθ_0}, …, e^{iθ_{k-1}}, e^{-iθ_0}, …, e^{-iθ_{k-1}})`.
2. Equivalence `soEvenSkewToC` / `soEven_conj_skew` identifying complex skew-symmetric
   `2k × 2k` matrices with `SOEvenC k` via Witt conjugation `A ↦ Pᴴ A P`.
3. `SOEvenC k`-module and `CompactSO (2 * k)` group actions on `TensorSpace (2 * k) ks`,
   real 2D Givens rotations `soEvenRot`, their identity derivative `hasDerivAt_soEvenToSU_rot`,
   and all-dimension real Givens generation `soEven_generated_by_oneParam` (`n ≥ 2`).
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule EverythingIsALie.Lie.SUNRepBridge

noncomputable section

private abbrev Mat2kC (k : ℕ) := Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ

/-! ### 1. Unitary Witt-Basis Embedding and Torus Diagonalization -/

/-- Canonical index equivalence `Fin k ⊕ Fin k ≃ Fin (2 * k)` (`inl i ↦ i`, `inr i ↦ k + i`). -/
def soEvenIdxEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨k + i.1, by omega⟩
  invFun x := if h : x.1 < k then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - k, by omega⟩
  left_inv x := by rcases x with i | i <;> [ simp [i.isLt]; (simp only [show ¬(k + i.1 < k) by omega, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)) ]
  right_inv x := by by_cases h : x.1 < k <;> simp [h]; exact Fin.ext (by dsimp; omega)

private abbrev soEvenInvSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
private lemma soEvenInvSqrt2_sq : soEvenInvSqrt2 * soEvenInvSqrt2 = (2 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Complex.ofReal_mul, h, Complex.ofReal_inv, Complex.ofReal_ofNat]
private lemma soEvenInvSqrt2_star : star soEvenInvSqrt2 = soEvenInvSqrt2 := Complex.conj_ofReal _

/-- Unitary Witt-basis matrix `P` sending standard real coordinates on `ℂ^{2k}` to Witt coordinates. -/
def soEvenWittMat (k : ℕ) : Mat2kC k :=
  Matrix.of fun r c =>
    if c.1 < k then
      if r.1 = 2 * c.1 then soEvenInvSqrt2 else if r.1 = 2 * c.1 + 1 then -Complex.I * soEvenInvSqrt2 else 0
    else
      if r.1 = 2 * (c.1 - k) then soEvenInvSqrt2 else if r.1 = 2 * (c.1 - k) + 1 then Complex.I * soEvenInvSqrt2 else 0

private lemma soEvenWittMat_sum2 {k : ℕ} (j : Fin k) (f : Fin (2 * k) → ℂ) (hf : ∀ r : Fin (2 * k), r.1 ≠ 2 * j.1 → r.1 ≠ 2 * j.1 + 1 → f r = 0) :
    ∑ r : Fin (2 * k), f r = f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩ := by
  have hne : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩} : Finset (Fin (2 * k)))) (fun r _ hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hf r (fun h => hr.1 (Fin.ext h)) (fun h => hr.2 (Fin.ext h))), Finset.sum_pair hne]

lemma soEvenWittMat_conjTranspose_mul (k : ℕ) : (soEvenWittMat k)ᴴ * soEvenWittMat k = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  let j : Fin k := if h : a.1 < k then ⟨a.1, h⟩ else ⟨a.1 - k, by omega⟩
  have hcol : ∀ r : Fin (2 * k), r.1 ≠ 2 * j.1 → r.1 ≠ 2 * j.1 + 1 → (soEvenWittMat k)ᴴ a r * soEvenWittMat k r b = 0 := fun r h1 h2 => by
    have ha : soEvenWittMat k r a = 0 := by unfold soEvenWittMat; dsimp only [j] at h1 h2; split_ifs at h1 h2 ⊢ <;> simp_all
    simp [Matrix.conjTranspose_apply, ha]
  rw [soEvenWittMat_sum2 j _ hcol]; simp only [Matrix.conjTranspose_apply, soEvenWittMat, Matrix.of_apply]
  have hsq := soEvenInvSqrt2_sq; have hst := soEvenInvSqrt2_star; have hI2 := Complex.I_sq
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · have hj : j.1 = a.1 := by simp [j, ha]
    by_cases hab : a = b
    · subst hab; simp only [ha, hj, ↓reduceIte, show 2 * a.1 + 1 ≠ 2 * a.1 by omega, star_mul', star_neg, Complex.star_def, Complex.conj_I, hst]; linear_combination 2 * hsq - soEvenInvSqrt2 ^ 2 * hI2
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); simp [ha, hb, hab, hj, show 2 * a.1 ≠ 2 * b.1 by omega, show 2 * a.1 ≠ 2 * b.1 + 1 by omega, show 2 * a.1 + 1 ≠ 2 * b.1 by omega]
  · have hj : j.1 = a.1 := by simp [j, ha]
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    by_cases heq : a.1 = b.1 - k
    · simp only [ha, hb, hab, hj, ← heq, ↓reduceIte, show 2 * a.1 + 1 ≠ 2 * a.1 by omega, star_mul', star_neg, Complex.star_def, Complex.conj_I, hst]; linear_combination soEvenInvSqrt2 ^ 2 * hI2
    · simp [ha, hb, hab, hj, show 2 * a.1 ≠ 2 * (b.1 - k) by omega, show 2 * a.1 ≠ 2 * (b.1 - k) + 1 by omega, show 2 * a.1 + 1 ≠ 2 * (b.1 - k) by omega]
  · have hj : j.1 = a.1 - k := by simp [j, ha]
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    by_cases heq : a.1 - k = b.1
    · simp only [ha, hb, hab, hj, heq, ↓reduceIte, show 2 * b.1 + 1 ≠ 2 * b.1 by omega, star_mul', Complex.star_def, Complex.conj_I, hst]; linear_combination soEvenInvSqrt2 ^ 2 * hI2
    · simp [ha, hb, hab, hj, show 2 * (a.1 - k) ≠ 2 * b.1 by omega, show 2 * (a.1 - k) ≠ 2 * b.1 + 1 by omega, show 2 * (a.1 - k) + 1 ≠ 2 * b.1 by omega]
  · have hj : j.1 = a.1 - k := by simp [j, ha]
    by_cases hab : a = b
    · subst hab; simp only [ha, hj, ↓reduceIte, show 2 * (a.1 - k) + 1 ≠ 2 * (a.1 - k) by omega, star_mul', Complex.star_def, Complex.conj_I, hst]; linear_combination 2 * hsq - soEvenInvSqrt2 ^ 2 * hI2
    · have hne : a.1 - k ≠ b.1 - k := fun h => hab (Fin.ext (by omega)); simp [ha, hb, hab, hj, show 2 * (a.1 - k) ≠ 2 * (b.1 - k) by omega, show 2 * (a.1 - k) ≠ 2 * (b.1 - k) + 1 by omega, show 2 * (a.1 - k) + 1 ≠ 2 * (b.1 - k) by omega]

lemma soEvenWittMat_mul_conjTranspose (k : ℕ) : soEvenWittMat k * (soEvenWittMat k)ᴴ = 1 := by
  ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
  let j : Fin k := ⟨r.1 / 2, by omega⟩
  have hne : (⟨j.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + j.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨j.1, by omega⟩, ⟨k + j.1, by omega⟩} : Finset (Fin (2 * k)))) (fun b _ hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have h0 : soEvenWittMat k r b = 0 := by
      unfold soEvenWittMat; simp only [Matrix.of_apply]; split_ifs
      all_goals first | rfl | exact absurd (Fin.ext (by dsimp [j]; omega)) hb.1 | exact absurd (Fin.ext (by dsimp [j]; omega)) hb.2
    simp [h0]), Finset.sum_pair hne]
  simp only [Matrix.conjTranspose_apply, soEvenWittMat, Matrix.of_apply, j.isLt, ↓reduceIte, show ¬(k + j.1 < k) by omega, show k + j.1 - k = j.1 by omega]
  have hsq := soEvenInvSqrt2_sq; have hst := soEvenInvSqrt2_star; have hI2 := Complex.I_sq
  have hr2 : r.1 = 2 * j.1 ∨ r.1 = 2 * j.1 + 1 := by dsimp [j]; omega
  by_cases hc : c.1 / 2 = j.1
  · have hc2 : c.1 = 2 * j.1 ∨ c.1 = 2 * j.1 + 1 := by omega
    rcases hr2 with hr2 | hr2 <;> rcases hc2 with hc2 | hc2
    · have hrc : r = c := Fin.ext (by omega); simp only [hc2, hrc, ↓reduceIte, hst]; linear_combination 2 * hsq
    · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp only [hr2, hc2, hrc, ↓reduceIte, show 2 * j.1 + 1 ≠ 2 * j.1 by omega, star_mul', star_neg, Complex.star_def, Complex.conj_I, hst]; ring
    · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp only [hr2, hc2, hrc, ↓reduceIte, show 2 * j.1 + 1 ≠ 2 * j.1 by omega, hst]; ring
    · have hrc : r = c := Fin.ext (by omega); simp only [hc2, hrc, ↓reduceIte, show 2 * j.1 + 1 ≠ 2 * j.1 by omega, star_mul', star_neg, Complex.star_def, Complex.conj_I, hst]; linear_combination 2 * hsq - 2 * soEvenInvSqrt2 ^ 2 * hI2
  · have hrc : r ≠ c := fun h => hc (by rw [← h]); simp [hrc, show c.1 ≠ 2 * j.1 by omega, show c.1 ≠ 2 * j.1 + 1 by omega]

lemma soEvenWittMat_transpose_mul (k : ℕ) :
    (soEvenWittMat k)ᵀ * soEvenWittMat k = (Orthogonal.JD (Fin k) ℂ).reindex (soEvenIdxEquiv k) (soEvenIdxEquiv k) := by
  ext a b; rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  let j : Fin k := if h : a.1 < k then ⟨a.1, h⟩ else ⟨a.1 - k, by omega⟩
  have hcol : ∀ r : Fin (2 * k), r.1 ≠ 2 * j.1 → r.1 ≠ 2 * j.1 + 1 → (soEvenWittMat k)ᵀ a r * soEvenWittMat k r b = 0 := fun r h1 h2 => by
    have ha : soEvenWittMat k r a = 0 := by unfold soEvenWittMat; dsimp only [j] at h1 h2; split_ifs at h1 h2 ⊢ <;> simp_all
    simp [Matrix.transpose_apply, ha]
  rw [soEvenWittMat_sum2 j _ hcol]; simp only [Matrix.transpose_apply, soEvenWittMat, Matrix.of_apply, soEvenIdxEquiv, Equiv.coe_fn_symm_mk]
  have hsq := soEvenInvSqrt2_sq; have hI2 := Complex.I_sq
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · have hj : j.1 = a.1 := (by simp [j, ha]); simp only [ha, hb, hj, ↓reduceDIte, ↓reduceIte, Orthogonal.JD, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    by_cases hab : a.1 = b.1
    · simp only [hab, ↓reduceIte, show 2 * b.1 + 1 ≠ 2 * b.1 by omega]; linear_combination soEvenInvSqrt2 ^ 2 * hI2
    · simp [show 2 * a.1 ≠ 2 * b.1 by omega, show 2 * a.1 ≠ 2 * b.1 + 1 by omega, show 2 * a.1 + 1 ≠ 2 * b.1 by omega]
  · have hj : j.1 = a.1 := (by simp [j, ha]); simp only [ha, hb, hj, ↓reduceDIte, ↓reduceIte, Orthogonal.JD, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Fin.ext_iff]
    by_cases heq : a.1 = b.1 - k
    · simp only [heq, ↓reduceIte, show 2 * (b.1 - k) + 1 ≠ 2 * (b.1 - k) by omega]; linear_combination 2 * hsq - soEvenInvSqrt2 ^ 2 * hI2
    · simp [heq, show 2 * a.1 ≠ 2 * (b.1 - k) by omega, show 2 * a.1 ≠ 2 * (b.1 - k) + 1 by omega, show 2 * a.1 + 1 ≠ 2 * (b.1 - k) by omega]
  · have hj : j.1 = a.1 - k := (by simp [j, ha]); simp only [ha, hb, hj, ↓reduceDIte, ↓reduceIte, Orthogonal.JD, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Fin.ext_iff]
    by_cases heq : a.1 - k = b.1
    · simp only [heq, ↓reduceIte, show 2 * b.1 + 1 ≠ 2 * b.1 by omega]; linear_combination 2 * hsq - soEvenInvSqrt2 ^ 2 * hI2
    · simp [heq, show 2 * (a.1 - k) ≠ 2 * b.1 by omega, show 2 * (a.1 - k) ≠ 2 * b.1 + 1 by omega, show 2 * (a.1 - k) + 1 ≠ 2 * b.1 by omega]
  · have hj : j.1 = a.1 - k := (by simp [j, ha]); simp only [ha, hb, hj, ↓reduceDIte, ↓reduceIte, Orthogonal.JD, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    by_cases heq : a.1 - k = b.1 - k
    · simp only [heq, ↓reduceIte, show 2 * (b.1 - k) + 1 ≠ 2 * (b.1 - k) by omega]; linear_combination soEvenInvSqrt2 ^ 2 * hI2
    · simp [show 2 * (a.1 - k) ≠ 2 * (b.1 - k) by omega, show 2 * (a.1 - k) ≠ 2 * (b.1 - k) + 1 by omega, show 2 * (a.1 - k) + 1 ≠ 2 * (b.1 - k) by omega]

private lemma soEven_map_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
private lemma soEven_map_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Unitary Witt-basis embedding `CompactSO (2 * k) →* Matrix.unitaryGroup (Fin (2 * k)) ℂ`. -/
def soEvenToUnitary (k : ℕ) : CompactSO (2 * k) →* Matrix.unitaryGroup (Fin (2 * k)) ℂ where
  toFun O := ⟨(soEvenWittMat k)ᴴ * O.1.1.map Complex.ofReal * soEvenWittMat k, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let P := soEvenWittMat k; let U := O.1.1.map Complex.ofReal
    have hP : P * Pᴴ = 1 := soEvenWittMat_mul_conjTranspose k
    have hP' : Pᴴ * P = 1 := soEvenWittMat_conjTranspose_mul k
    have hO : U * Uᴴ = 1 := by
      have h1 : O.1.1 * O.1.1ᵀ = 1 := by have h := O.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
      have hH : Uᴴ = O.1.1ᵀ.map Complex.ofReal := by ext i j; simp [U, Matrix.conjTranspose_apply]
      rw [hH, ← soEven_map_mul, h1, soEven_map_one]
    change Pᴴ * U * P * (Pᴴ * (Uᴴ * P)) = 1
    rw [Matrix.mul_assoc (Pᴴ * U), ← Matrix.mul_assoc P Pᴴ, hP, Matrix.one_mul,
      ← Matrix.mul_assoc (Pᴴ * U), Matrix.mul_assoc Pᴴ U Uᴴ, hO, Matrix.mul_one, hP']⟩
  map_one' := Subtype.ext <| by
    change (soEvenWittMat k)ᴴ * (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ).map Complex.ofReal * soEvenWittMat k = 1
    rw [soEven_map_one, Matrix.mul_one, soEvenWittMat_conjTranspose_mul]
  map_mul' O₁ O₂ := Subtype.ext <| by
    let P := soEvenWittMat k; let U₁ := O₁.1.1.map Complex.ofReal; let U₂ := O₂.1.1.map Complex.ofReal
    have hP : P * Pᴴ = 1 := soEvenWittMat_mul_conjTranspose k
    change Pᴴ * (O₁.1.1 * O₂.1.1).map Complex.ofReal * P = (Pᴴ * U₁ * P) * (Pᴴ * U₂ * P)
    rw [soEven_map_mul, Matrix.mul_assoc (Pᴴ * U₁), Matrix.mul_assoc Pᴴ U₂, ← Matrix.mul_assoc P Pᴴ, hP, Matrix.one_mul,
      ← Matrix.mul_assoc (Pᴴ * U₁), Matrix.mul_assoc Pᴴ U₁ U₂]

/-- Special-unitary lift `CompactSO (2 * k) →* CompactSU (2 * k)` agreeing with `soEvenToUnitary`. -/
def soEvenToSU (k : ℕ) : CompactSO (2 * k) →* CompactSU (2 * k) where
  toFun O := ⟨(soEvenToUnitary k O).1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(soEvenToUnitary k O).2, by
    change ((soEvenWittMat k)ᴴ * O.1.1.map Complex.ofReal * soEvenWittMat k).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, soEvenWittMat_conjTranspose_mul, Matrix.det_one, one_mul]
    exact (RingHom.map_det Complex.ofRealHom O.1.1).symm.trans (by rw [O.2, map_one])⟩⟩
  map_one' := Subtype.ext <| show (soEvenToUnitary k 1).1 = 1 from congrArg Subtype.val (soEvenToUnitary k).map_one
  map_mul' O₁ O₂ := Subtype.ext <| show (soEvenToUnitary k (O₁ * O₂)).1 = (soEvenToUnitary k O₁).1 * (soEvenToUnitary k O₂).1 from congrArg Subtype.val ((soEvenToUnitary k).map_mul O₁ O₂)

private lemma soEvenTorus_entry : ∀ (k : ℕ) (θ : Fin k → ℝ) (r c : Fin (2 * k)),
    (soEvenTorus k θ).1.1 r c =
      if h : r.1 / 2 = c.1 / 2 then
        if r.1 % 2 = c.1 % 2 then Real.cos (θ ⟨r.1 / 2, by omega⟩)
        else if r.1 % 2 = 0 then -Real.sin (θ ⟨r.1 / 2, by omega⟩) else Real.sin (θ ⟨r.1 / 2, by omega⟩)
      else 0
  | 0, _, r, _ => Fin.elim0 r
  | k + 1, θ, r, c => by
    change (Matrix.fromBlocks (soEvenTorus k (Fin.init θ)).1.1 0 0 (rot2SO (θ (Fin.last k))).1.1) (finSumFinEquiv.symm r) (finSumFinEquiv.symm c) = _
    have hlt {x : Fin (2 * k + 2)} (hx : x.1 < 2 * k) : finSumFinEquiv.symm x = Sum.inl ⟨x.1, hx⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [finSumFinEquiv_apply_left])
    have hge {x : Fin (2 * k + 2)} (hx : ¬x.1 < 2 * k) : (finSumFinEquiv (m := 2 * k) (n := 2)).symm x = Sum.inr (⟨x.1 - 2 * k, by omega⟩ : Fin 2) := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega)
    by_cases hr : r.1 < 2 * k <;> by_cases hc : c.1 < 2 * k
    · rw [hlt hr, hlt hc]; change (soEvenTorus k (Fin.init θ)).1.1 ⟨r.1, hr⟩ ⟨c.1, hc⟩ = _
      rw [soEvenTorus_entry k (Fin.init θ) ⟨r.1, hr⟩ ⟨c.1, hc⟩]; simp [Fin.init]
    · rw [hlt hr, hge hc]; change (0 : ℝ) = _; rw [dif_neg (by omega)]
    · rw [hge hr, hlt hc]; change (0 : ℝ) = _; rw [dif_neg (by omega)]
    · rw [hge hr, hge hc]; change (rot2SO (θ (Fin.last k))).1.1 ⟨r.1 - 2 * k, by omega⟩ ⟨c.1 - 2 * k, by omega⟩ = _
      rw [dif_pos (by omega), show (⟨r.1 / 2, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by dsimp [Fin.last]; omega)]
      have hr2 : r.1 = 2 * k ∨ r.1 = 2 * k + 1 := by omega
      have hc2 : c.1 = 2 * k ∨ c.1 = 2 * k + 1 := by omega
      rcases hr2 with hr2 | hr2 <;> rcases hc2 with hc2 | hc2 <;> simp [rot2SO, hr2, hc2]

/-- `soEvenToUnitary k` sends `soEvenTorus k θ` to `diag(e^{iθ_0}, …, e^{iθ_{k-1}}, e^{-iθ_0}, …, e^{-iθ_{k-1}})`. -/
theorem soEvenToUnitary_torus (k : ℕ) (θ : Fin k → ℝ) :
    (soEvenToUnitary k (soEvenTorus k θ)).1 = Matrix.diagonal (fun c : Fin (2 * k) =>
      if h : c.1 < k then Complex.exp ((θ ⟨c.1, h⟩ : ℂ) * Complex.I) else Complex.exp (-((θ ⟨c.1 - k, by omega⟩ : ℂ) * Complex.I))) := by
  let d : Fin (2 * k) → ℂ := fun c => if h : c.1 < k then Complex.exp ((θ ⟨c.1, h⟩ : ℂ) * Complex.I) else Complex.exp (-((θ ⟨c.1 - k, by omega⟩ : ℂ) * Complex.I))
  have heig : (soEvenTorus k θ).1.1.map Complex.ofReal * soEvenWittMat k = soEvenWittMat k * Matrix.diagonal d := by
    ext r c; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    let j : Fin k := if h : c.1 < k then ⟨c.1, h⟩ else ⟨c.1 - k, by omega⟩
    have hcol : ∀ t : Fin (2 * k), t.1 ≠ 2 * j.1 → t.1 ≠ 2 * j.1 + 1 → (soEvenTorus k θ).1.1.map Complex.ofReal r t * soEvenWittMat k t c = 0 := fun t h1 h2 => by
      have hc : soEvenWittMat k t c = 0 := by unfold soEvenWittMat; dsimp only [j] at h1 h2; split_ifs at h1 h2 ⊢ <;> simp_all
      simp [hc]
    rw [soEvenWittMat_sum2 j _ hcol]; simp only [Matrix.map_apply, soEvenTorus_entry, soEvenWittMat, Matrix.of_apply]
    have hI2 := Complex.I_sq
    by_cases hr : r.1 / 2 = j.1
    · have hr2 : r.1 = 2 * j.1 ∨ r.1 = 2 * j.1 + 1 := by omega
      by_cases hc : c.1 < k
      · have hj : j = ⟨c.1, hc⟩ := by simp [j, hc]
        have hexp : Complex.exp ((θ ⟨c.1, hc⟩ : ℂ) * Complex.I) = Real.cos (θ ⟨c.1, hc⟩) + Real.sin (θ ⟨c.1, hc⟩) * Complex.I := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rcases hr2 with hr2 | hr2
        · simp only [hr2, hc, hj, d, ↓reduceDIte, ↓reduceIte, show (2 * c.1) / 2 = c.1 by omega, show (2 * c.1 + 1) / 2 = c.1 by omega, show (2 * c.1) % 2 = 0 by omega, show (2 * c.1 + 1) % 2 = 1 by omega, show 2 * c.1 + 1 ≠ 2 * c.1 by omega, show (0 : ℕ) ≠ 1 by omega, Complex.ofReal_neg, hexp]; ring
        · simp only [hr2, hc, hj, d, ↓reduceDIte, ↓reduceIte, show (2 * c.1) / 2 = c.1 by omega, show (2 * c.1 + 1) / 2 = c.1 by omega, show (2 * c.1) % 2 = 0 by omega, show (2 * c.1 + 1) % 2 = 1 by omega, show 2 * c.1 + 1 ≠ 2 * c.1 by omega, show (1 : ℕ) ≠ 0 by omega, hexp]; linear_combination soEvenInvSqrt2 * (Real.sin (θ ⟨c.1, hc⟩) : ℂ) * hI2
      · have hj : j = ⟨c.1 - k, by omega⟩ := by simp [j, hc]
        have hexp : Complex.exp (-((θ ⟨c.1 - k, by omega⟩ : ℂ) * Complex.I)) = Real.cos (θ ⟨c.1 - k, by omega⟩) - Real.sin (θ ⟨c.1 - k, by omega⟩) * Complex.I := by
          rw [show -((θ ⟨c.1 - k, by omega⟩ : ℂ) * Complex.I) = (-(θ ⟨c.1 - k, by omega⟩ : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
        rcases hr2 with hr2 | hr2
        · simp only [hr2, hc, hj, d, ↓reduceDIte, ↓reduceIte, show (2 * (c.1 - k)) / 2 = c.1 - k by omega, show (2 * (c.1 - k) + 1) / 2 = c.1 - k by omega, show (2 * (c.1 - k)) % 2 = 0 by omega, show (2 * (c.1 - k) + 1) % 2 = 1 by omega, show 2 * (c.1 - k) + 1 ≠ 2 * (c.1 - k) by omega, show (0 : ℕ) ≠ 1 by omega, Complex.ofReal_neg, hexp]; ring
        · simp only [hr2, hc, hj, d, ↓reduceDIte, ↓reduceIte, show (2 * (c.1 - k)) / 2 = c.1 - k by omega, show (2 * (c.1 - k) + 1) / 2 = c.1 - k by omega, show (2 * (c.1 - k)) % 2 = 0 by omega, show (2 * (c.1 - k) + 1) % 2 = 1 by omega, show 2 * (c.1 - k) + 1 ≠ 2 * (c.1 - k) by omega, show (1 : ℕ) ≠ 0 by omega, hexp]; linear_combination soEvenInvSqrt2 * (Real.sin (θ ⟨c.1 - k, by omega⟩) : ℂ) * hI2
    · rw [dif_neg (by omega), dif_neg (by omega)]; by_cases hc : c.1 < k
      · have hj : j.1 = c.1 := by simp [j, hc]
        simp [hc, show r.1 ≠ 2 * c.1 by omega, show r.1 ≠ 2 * c.1 + 1 by omega]
      · have hj : j.1 = c.1 - k := by simp [j, hc]
        simp [hc, show r.1 ≠ 2 * (c.1 - k) by omega, show r.1 ≠ 2 * (c.1 - k) + 1 by omega]
  change (soEvenWittMat k)ᴴ * (soEvenTorus k θ).1.1.map Complex.ofReal * soEvenWittMat k = Matrix.diagonal d
  rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, soEvenWittMat_conjTranspose_mul, Matrix.one_mul]

/-- Lie-algebra embedding `SOEvenC k →ₗ⁅ℂ⁆ SL (2 * k)` via `soEvenIdxEquiv k`. -/
def soEvenToSL (k : ℕ) : SOEvenC k →ₗ⁅ℂ⁆ SL (2 * k) where
  toFun X := ⟨X.val.reindex (soEvenIdxEquiv k) (soEvenIdxEquiv k), LinearMap.mem_ker.mpr <| by
    change (X.val.reindex (soEvenIdxEquiv k) (soEvenIdxEquiv k)).trace = 0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (soEvenIdxEquiv k)]; simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    obtain ⟨hDD, _, _⟩ := soEven_entry_relations X; simp [hDD]⟩
  map_add' _ _ := Subtype.ext <| by ext a b; rfl
  map_smul' _ _ := Subtype.ext <| by ext a b; rfl
  map_lie' {X Y} := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℂ ℂ (soEvenIdxEquiv k) (X.val * Y.val - Y.val * X.val) = _
    rw [map_sub, map_mul, map_mul]; rfl

/-- Complex skew-symmetric matrices map into `SOEvenC k` via `A ↦ Pᴴ A P`. -/
def soEvenSkewToC {k : ℕ} (A : Mat2kC k) (hA : Aᵀ = -A) : SOEvenC k :=
  ⟨((soEvenWittMat k)ᴴ * A * soEvenWittMat k).reindex (soEvenIdxEquiv k).symm (soEvenIdxEquiv k).symm, (soEven_mem_iff _).mpr <| by
    let e := Matrix.reindexAlgEquiv ℂ ℂ (soEvenIdxEquiv k)
    apply e.injective; rw [map_add e, map_mul e, map_mul e, map_zero e]
    have hre (M : Mat2kC k) : e (M.reindex (soEvenIdxEquiv k).symm (soEvenIdxEquiv k).symm) = M := by ext a b; simp [e]
    have hreT (M : Mat2kC k) : e (M.reindex (soEvenIdxEquiv k).symm (soEvenIdxEquiv k).symm)ᵀ = Mᵀ := by ext a b; simp [e]
    have hJD : e (Orthogonal.JD (Fin k) ℂ) = (soEvenWittMat k)ᵀ * soEvenWittMat k := (soEvenWittMat_transpose_mul k).symm
    rw [hre, hreT, hJD, Matrix.transpose_mul, Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
    have hPH : ((soEvenWittMat k)ᴴ)ᵀ * (soEvenWittMat k)ᵀ = 1 := by rw [← Matrix.transpose_mul, soEvenWittMat_mul_conjTranspose, Matrix.transpose_one]
    calc -((soEvenWittMat k)ᵀ * (A * ((soEvenWittMat k)ᴴ)ᵀ) * ((soEvenWittMat k)ᵀ * soEvenWittMat k)) +
          (soEvenWittMat k)ᵀ * soEvenWittMat k * ((soEvenWittMat k)ᴴ * A * soEvenWittMat k)
        = -((soEvenWittMat k)ᵀ * A * (((soEvenWittMat k)ᴴ)ᵀ * (soEvenWittMat k)ᵀ) * soEvenWittMat k) +
          (soEvenWittMat k)ᵀ * (soEvenWittMat k * (soEvenWittMat k)ᴴ) * A * soEvenWittMat k := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPH, soEvenWittMat_mul_conjTranspose, Matrix.mul_one, Matrix.mul_one, neg_add_cancel]⟩

lemma soEvenToSL_skewToC {k : ℕ} (A : Mat2kC k) (hA : Aᵀ = -A) :
    (soEvenToSL k (soEvenSkewToC A hA)).1 = (soEvenWittMat k)ᴴ * A * soEvenWittMat k := by
  ext a b; simp [soEvenToSL, soEvenSkewToC]

lemma soEven_conj_skew {k : ℕ} (X : SOEvenC k) :
    (soEvenWittMat k * (soEvenToSL k X).1 * (soEvenWittMat k)ᴴ)ᵀ = -(soEvenWittMat k * (soEvenToSL k X).1 * (soEvenWittMat k)ᴴ) := by
  let P := soEvenWittMat k; let M := (soEvenToSL k X).1
  have hJD : Pᵀ * P = (Orthogonal.JD (Fin k) ℂ).reindex (soEvenIdxEquiv k) (soEvenIdxEquiv k) := soEvenWittMat_transpose_mul k
  have hM : Mᵀ * (Pᵀ * P) + (Pᵀ * P) * M = 0 := by
    let e := Matrix.reindexAlgEquiv ℂ ℂ (soEvenIdxEquiv k)
    have h0 := congrArg e ((soEven_mem_iff X.val).mp X.2)
    rw [map_add e, map_mul e, map_mul e, map_zero e] at h0
    have heX : e X.val = M := rfl; have heXT : e X.valᵀ = Mᵀ := by ext a b; rfl
    have hJD' : e (Orthogonal.JD (Fin k) ℂ) = Pᵀ * P := hJD.symm
    rw [heX, heXT, hJD'] at h0; exact h0
  have hPT : Pᵀ = (Pᵀ * P) * Pᴴ := by rw [Matrix.mul_assoc, soEvenWittMat_mul_conjTranspose, Matrix.mul_one]
  have hPHT : (Pᴴ)ᵀ * (Pᵀ * P) = P := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, soEvenWittMat_mul_conjTranspose, Matrix.transpose_one, Matrix.one_mul]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc (Pᴴ)ᵀ * (Mᵀ * Pᵀ) = (Pᴴ)ᵀ * (Mᵀ * (Pᵀ * P) * Pᴴ) := by conv_lhs => rw [hPT]; rw [← Matrix.mul_assoc Mᵀ]
    _ = (Pᴴ)ᵀ * (-(Pᵀ * P * M) * Pᴴ) := by rw [eq_neg_of_add_eq_zero_left hM]
    _ = -(((Pᴴ)ᵀ * (Pᵀ * P)) * (M * Pᴴ)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(P * M * Pᴴ) := by rw [hPHT, Matrix.mul_assoc]

/-! ### 2. `SOEvenC k` Tensor Action, Real Givens Rotations, and All-Dimension Generation -/

instance instLieRingModuleSOEvenTensor (k : ℕ) (ks : List ℕ) : LieRingModule (SOEvenC k) (TensorSpace (2 * k) ks) where
  bracket X v := ⁅soEvenToSL k X, v⁆
  add_lie X Y v := by rw [map_add, add_lie]
  lie_add X u v := lie_add (soEvenToSL k X) u v
  leibniz_lie X Y v := by rw [LieHom.map_lie]; exact leibniz_lie (soEvenToSL k X) (soEvenToSL k Y) v

instance instLieModuleSOEvenTensor (k : ℕ) (ks : List ℕ) : LieModule ℂ (SOEvenC k) (TensorSpace (2 * k) ks) where
  smul_lie c X v := by change ⁅soEvenToSL k (c • X), v⁆ = c • ⁅soEvenToSL k X, v⁆; rw [map_smul, smul_lie]
  lie_smul c X v := lie_smul c (soEvenToSL k X) v

/-- Group action of `CompactSO (2 * k)` on `TensorSpace (2 * k) ks` via `soEvenToSU k`. -/
def soEvenTensorGroupAct {k : ℕ} (ks : List ℕ) (O : CompactSO (2 * k)) : Module.End ℂ (TensorSpace (2 * k) ks) :=
  tensorGroupAct ks (soEvenToSU k O)
lemma soEvenTensorGroupAct_one {k : ℕ} (ks : List ℕ) : soEvenTensorGroupAct (k := k) ks 1 = 1 := by
  simp [soEvenTensorGroupAct, map_one, tensorGroupAct_one]
lemma soEvenTensorGroupAct_mul {k : ℕ} (ks : List ℕ) (O₁ O₂ : CompactSO (2 * k)) :
    soEvenTensorGroupAct ks (O₁ * O₂) = soEvenTensorGroupAct ks O₁ * soEvenTensorGroupAct ks O₂ := by
  simp [soEvenTensorGroupAct, map_mul, tensorGroupAct_mul]

/-- Real `2 × 2` rotation `soEvenRot i j hij t ∈ CompactSO n` in the `(i, j)` coordinate plane. -/
def soEvenRot {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) : CompactSO n :=
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
    if r = i ∧ c = i then Real.cos t else if r = i ∧ c = j then -Real.sin t
    else if r = j ∧ c = i then Real.sin t else if r = j ∧ c = j then Real.cos t else if r = c then 1 else 0
  have hsum : ∀ (f : Fin n → ℝ), (∀ x, x ≠ i → x ≠ j → f x = 0) → ∑ x : Fin n, f x = f i + f j := fun f hf => by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun x _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2), Finset.sum_pair hij]
  ⟨⟨M, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext r c; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hri : r = i
    · subst hri; rw [hsum _ fun x h1 h2 => by simp [M, h1, h2, Ne.symm h1]]
      by_cases hcr : c = r; · subst hcr; simp only [M, Matrix.of_apply, hij.symm, and_self, and_false, ↓reduceIte]; linear_combination Real.cos_sq_add_sin_sq t
      · by_cases hcj : c = j; · subst hcj; simp only [M, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]; ring
        · simp [M, hcr, hcj, Ne.symm hcr, hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj; rw [hsum _ fun x h1 h2 => by simp [M, hri, h1, h2, Ne.symm h2]]
        by_cases hci : c = i; · subst hci; simp only [M, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]; ring
        · by_cases hcr : c = r; · subst hcr; simp only [M, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]; linear_combination Real.cos_sq_add_sin_sq t
          · simp [M, hci, hcr, Ne.symm hcr, hij, hij.symm]
      · rw [Finset.sum_eq_single r (fun x _ hxr => by simp [M, hri, hrj, Ne.symm hxr]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hrc : r = c <;> [ (subst hrc; simp [M, hri, hrj]); simp [M, hri, hrj, hrc, Ne.symm hrc] ]⟩,
   by rw [Matrix.det_apply]
      have hsw_ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i j := fun h => hij (by simpa using congrArg (fun σ : Equiv.Perm (Fin n) => σ i) h)
      rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap i j} : Finset (Equiv.Perm (Fin n))))]
      · rw [Finset.sum_pair hsw_ne, map_one, Equiv.Perm.sign_swap hij]
        have hpr (f : Fin n → ℝ) (hf : ∀ r, r ≠ i → r ≠ j → f r = 1) : ∏ r : Fin n, f r = f i * f j := by
          rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun r _ hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hf r hr.1 hr.2), Finset.prod_pair hij]
        have hp1 : ∏ r : Fin n, M r r = Real.cos t * Real.cos t := (hpr _ fun r h1 h2 => by simp [M, h1, h2]).trans (by simp [M, hij.symm])
        have hp2 : ∏ r : Fin n, M (Equiv.swap i j r) r = -(Real.sin t * Real.sin t) := (hpr _ fun r h1 h2 => by simp [M, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]).trans (by simp [M, hij, hij.symm])
        simp only [Equiv.Perm.one_apply, Units.smul_def, Units.val_one, one_zsmul, Units.val_neg, neg_zsmul, hp1, hp2]; linear_combination Real.cos_sq_add_sin_sq t
      · intro σ _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hmv : ∃ r : Fin n, r ≠ i ∧ r ≠ j ∧ σ r ≠ r := by
          by_contra! hfix; have hσi : σ i = i ∨ σ i = j := by by_contra! hne; exact hne.1 (σ.injective (hfix (σ i) hne.1 hne.2))
          rcases hσi with hi1 | hi2
          · have hj1 : σ j = j := by by_contra hne; exact hne (σ.injective (hfix (σ j) (fun h0 => hij (σ.injective (hi1.trans h0.symm))) hne))
            exact hnot.1 (Equiv.ext fun r => by by_cases h1 : r = i; { subst h1; exact hi1 }; by_cases h2 : r = j; { subst h2; exact hj1 }; exact hfix r h1 h2)
          · have hj2 : σ j = i := by by_contra hne; have hjj : σ j ≠ j := fun h0 => hij (σ.injective (hi2.trans h0.symm)); exact hjj (σ.injective (hfix (σ j) hne hjj))
            exact hnot.2 (Equiv.ext fun r => by by_cases h1 : r = i; { subst h1; simp [hi2] }; by_cases h2 : r = j; { subst h2; simp [hj2] }; simp [hfix r h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2])
        obtain ⟨r, hri, hrj, hσr⟩ := hmv; rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [M, hri, hrj, hσr]), smul_zero]⟩

lemma soEvenRot_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : soEvenRot i j hij 0 = 1 :=
  Subtype.ext <| Subtype.ext <| Matrix.ext fun r c => by
    change (soEvenRot i j hij 0).1.1 r c = (1 : Matrix (Fin n) (Fin n) ℝ) r c
    simp only [soEvenRot, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : r = i <;> by_cases h2 : c = i <;> by_cases h3 : r = j <;> by_cases h4 : c = j <;> simp_all [hij.symm]

lemma soEvenRot_add {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s t : ℝ) :
    soEvenRot i j hij (s + t) = soEvenRot i j hij s * soEvenRot i j hij t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext fun r c => by
    change (soEvenRot i j hij (s + t)).1.1 r c = ((soEvenRot i j hij s).1.1 * (soEvenRot i j hij t).1.1) r c; rw [Matrix.mul_apply]
    have hsum (f : Fin n → ℝ) (hf : ∀ x, x ≠ i → x ≠ j → f x = 0) : ∑ x : Fin n, f x = f i + f j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun x _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2), Finset.sum_pair hij]
    by_cases hri : r = i
    · subst hri; rw [hsum _ fun x h1 h2 => by simp [soEvenRot, h1, h2, Ne.symm h1]]
      by_cases hcr : c = r; · subst hcr; simp only [soEvenRot, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, Real.cos_add]; ring
      · by_cases hcj : c = j; · subst hcj; simp only [soEvenRot, Matrix.of_apply, hij.symm, and_self, and_false, false_and, ↓reduceIte, Real.sin_add]; ring
        · simp [soEvenRot, hcr, hcj, Ne.symm hcr, Ne.symm hcj, hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj; rw [hsum _ fun x h1 h2 => by simp [soEvenRot, hri, h1, h2, Ne.symm h2]]
        by_cases hci : c = i; · subst hci; simp only [soEvenRot, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, Real.sin_add]
        · by_cases hcr : c = r; · subst hcr; simp only [soEvenRot, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, Real.cos_add]; ring
          · simp [soEvenRot, hci, hcr, Ne.symm hci, Ne.symm hcr, hij, hij.symm]
      · rw [Finset.sum_eq_single r (fun x _ hxr => by simp [soEvenRot, hri, hrj, Ne.symm hxr]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hrc : r = c <;> [ (subst hrc; simp [soEvenRot, hri, hrj]); simp [soEvenRot, hri, hrj, hrc] ]

lemma hasDerivAt_soEvenRot {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r c : Fin n) :
    HasDerivAt (fun t : ℝ => ((soEvenRot i j hij t).1.1 r c : ℂ))
      (Matrix.single j i (1 : ℂ) r c - Matrix.single i j (1 : ℂ) r c) 0 := by
  simp only [soEvenRot, Matrix.of_apply, Matrix.single]
  by_cases hri : r = i <;> by_cases hci : c = i
  · subst hri; subst hci; simpa [hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
  · subst hri; by_cases hcj : c = j
    · subst hcj; simpa [hci, hij, hij.symm] using (Real.hasDerivAt_sin 0).neg.ofReal_comp
    · simp [hci, hcj, hij, hij.symm, Ne.symm hcj]; exact hasDerivAt_const (0 : ℝ) _
  · subst hci; by_cases hrj : r = j
    · subst hrj; simpa [hri, hij, hij.symm] using (Real.hasDerivAt_sin 0).ofReal_comp
    · simp [hri, hrj, hij, hij.symm, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _
  · by_cases hrj : r = j <;> by_cases hcj : c = j
    · subst hrj; subst hcj; simpa [hri, hci, hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
    · subst hrj; simp [hri, hci, hcj, hij, Ne.symm hci]; exact hasDerivAt_const (0 : ℝ) _
    · subst hcj; simp [hri, hrj, hci, hij, Ne.symm hri]; exact hasDerivAt_const (0 : ℝ) _
    · simp [hri, hrj, hci, hcj, Ne.symm hri, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _

/-- Derivative of `soEvenToSU k (soEvenRot a b hab t)` at `t = 0` equals `soEvenToSL k X` for skew `E_{ba} - E_{ab}`. -/
lemma hasDerivAt_soEvenToSU_rot {k : ℕ} (a b : Fin (2 * k)) (hab : a ≠ b) (r c : Fin (2 * k)) :
    HasDerivAt (fun t : ℝ => (soEvenToSU k (soEvenRot a b hab t)).1 r c)
      ((soEvenToSL k (soEvenSkewToC (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ))
        (by ext x y; simp [Matrix.single, and_comm]))).1 r c) 0 := by
  rw [soEvenToSL_skewToC]
  have hfun (t : ℝ) : (soEvenToSU k (soEvenRot a b hab t)).1 r c =
      ∑ p : Fin (2 * k), ∑ q : Fin (2 * k), (soEvenWittMat k)ᴴ r p * ((soEvenRot a b hab t).1.1 p q : ℂ) * soEvenWittMat k q c := by
    change ((soEvenWittMat k)ᴴ * (soEvenRot a b hab t).1.1.map Complex.ofReal * soEvenWittMat k) r c = _
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hrhs : ((soEvenWittMat k)ᴴ * (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ)) * soEvenWittMat k) r c =
      ∑ p : Fin (2 * k), ∑ q : Fin (2 * k), (soEvenWittMat k)ᴴ r p * (Matrix.single b a (1 : ℂ) p q - Matrix.single a b (1 : ℂ) p q) * soEvenWittMat k q c := by
    simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [funext hfun, hrhs]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ((hasDerivAt_soEvenRot a b hab p q).const_mul _).mul_const _

private lemma soEvenRot_two_pi {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    soEvenRot a b hab (Real.pi + Real.pi) = 1 := by
  apply Subtype.ext; apply Subtype.ext; ext r c
  change (soEvenRot a b hab (Real.pi + Real.pi)).1.1 r c = (1 : Matrix (Fin n) (Fin n) ℝ) r c
  simp only [soEvenRot, show Real.pi + Real.pi = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi, neg_zero, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; by_cases h1 : r = a <;> by_cases h2 : r = b <;> simp [h1, h2, hab.symm]
  · by_cases h1 : r = a <;> by_cases h2 : c = a <;> by_cases h3 : r = b <;> by_cases h4 : c = b <;> simp_all

/-- **Real Givens Generation of `CompactSO n`:** every element is a product of 2D plane rotations `soEvenRot`. -/
theorem soEven_generated_by_oneParam (n : ℕ) :
    Subgroup.closure {g : CompactSO n | ∃ (i j : Fin n) (hij : i ≠ j) (t : ℝ), g = soEvenRot i j hij t} = ⊤ := by
  let G := Subgroup.closure {g : CompactSO n | ∃ (i j : Fin n) (hij : i ≠ j) (t : ℝ), g = soEvenRot i j hij t}
  rw [eq_top_iff]; intro O _
  have hmem (i j : Fin n) (hij : i ≠ j) (t : ℝ) : soEvenRot i j hij t ∈ G := Subgroup.subset_closure ⟨i, j, hij, t, rfl⟩
  have hind : ∀ k : ℕ, k ≤ n → ∃ g ∈ G, ∀ a b : Fin n, a ≠ b → (a.1 < k ∨ b.1 < k) → (g * O).1.1 a b = 0 := fun k => by
    induction k with
    | zero => intro _; exact ⟨1, G.one_mem, fun _ _ _ h => by omega⟩
    | succ k ih =>
      intro hkn; obtain ⟨g₀, hg₀, hM₀⟩ := ih (by omega); let M₀ : CompactSO n := g₀ * O; let fk : Fin n := ⟨k, by omega⟩
      have hcol : ∀ m : ℕ, k + 1 ≤ m → m ≤ n → ∃ g₁ ∈ G,
          (∀ a b : Fin n, a ≠ b → (a.1 < k ∨ b.1 < k) → (g₁ * M₀).1.1 a b = 0) ∧ (∀ i : Fin n, k < i.1 → i.1 < m → (g₁ * M₀).1.1 i fk = 0) := fun m => by
        induction m with
        | zero => omega
        | succ m ihm =>
          intro hkm hmn; by_cases hbase : m = k
          · subst hbase; exact ⟨1, G.one_mem, fun a b hab hlt => by simpa [M₀] using hM₀ a b hab hlt, fun i h1 h2 => by omega⟩
          · obtain ⟨g₁, hg₁, hprev, hzero⟩ := ihm (by omega) (by omega); let M : CompactSO n := g₁ * M₀; let fm : Fin n := ⟨m, by omega⟩
            have hkm_ne : fk ≠ fm := fun h => by have := congrArg Fin.val h; dsimp [fk, fm] at this; omega
            let x : ℝ := M.1.1 fk fk; let y : ℝ := M.1.1 fm fk; let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
            obtain ⟨t, hy0⟩ : ∃ t : ℝ, Real.sin t * x + Real.cos t * y = 0 := by
              by_cases hr : r = 0
              · have hsq : x ^ 2 + y ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
                have hx0 : x = 0 := by nlinarith
                have hy0' : y = 0 := by nlinarith
                exact ⟨0, by simp [hx0, hy0']⟩
              · let c0 : ℝ := x / r; let s0 : ℝ := -(y / r)
                have hcs : c0 ^ 2 + s0 ^ 2 = 1 := by
                  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
                  dsimp only [c0, s0]; field_simp [hr]; linarith
                let t0 : ℝ := if 0 ≤ s0 then Real.arccos c0 else -Real.arccos c0
                have hcos : Real.cos t0 = c0 := by
                  have hc1 : -1 ≤ c0 := by nlinarith
                  have hc2 : c0 ≤ 1 := by nlinarith
                  dsimp only [t0]; split_ifs <;> simp [Real.cos_arccos hc1 hc2]
                have hsin : Real.sin t0 = s0 := by
                  dsimp only [t0]; split_ifs with hs
                  · rw [Real.sin_arccos, show 1 - c0 ^ 2 = s0 ^ 2 by linarith, Real.sqrt_sq hs]
                  · rw [Real.sin_neg, Real.sin_arccos, show 1 - c0 ^ 2 = s0 ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs), neg_neg]
                refine ⟨t0, ?_⟩; rw [hcos, hsin]; dsimp only [c0, s0]; field_simp [hr]; ring
            let B : CompactSO n := soEvenRot fk fm hkm_ne t
            have hBM (row col : Fin n) : (B * M).1.1 row col = if row = fk then Real.cos t * M.1.1 fk col - Real.sin t * M.1.1 fm col else if row = fm then Real.sin t * M.1.1 fk col + Real.cos t * M.1.1 fm col else M.1.1 row col := by
              change (B.1.1 * M.1.1) row col = _; rw [Matrix.mul_apply]
              by_cases hrfk : row = fk
              · subst hrfk; rw [if_pos rfl, ← Finset.sum_subset (Finset.subset_univ ({fk, fm} : Finset (Fin n))) (fun u _ hu => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [B, soEvenRot, hu.1, hu.2, Ne.symm hu.1]), Finset.sum_pair hkm_ne]; simp [B, soEvenRot, hkm_ne.symm]; ring
              · by_cases hrfm : row = fm
                · subst hrfm; rw [if_neg hrfk, if_pos rfl, ← Finset.sum_subset (Finset.subset_univ ({fk, fm} : Finset (Fin n))) (fun u _ hu => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [B, soEvenRot, hrfk, hu.1, hu.2, Ne.symm hu.2]), Finset.sum_pair hkm_ne]; simp [B, soEvenRot, hkm_ne, hkm_ne.symm]
                · rw [if_neg hrfk, if_neg hrfm, Finset.sum_eq_single row (fun u _ hur => by simp [B, soEvenRot, hrfk, hrfm, Ne.symm hur]) (fun h => absurd (Finset.mem_univ _) h)]; simp [B, soEvenRot, hrfk, hrfm]
            refine ⟨B * g₁, G.mul_mem (hmem fk fm hkm_ne t) hg₁, ?_, ?_⟩
            · intro row col hrc hlt; rw [mul_assoc]; change (B * M).1.1 row col = 0; rw [hBM]
              by_cases hrfk : row = fk
              · have hcolk : col.1 < k := by rcases hlt with h1 | h2; { rw [hrfk] at h1; dsimp [fk] at h1; omega }; exact h2
                rw [if_pos hrfk, hprev fk col (by intro h; rw [← h] at hcolk; dsimp [fk] at hcolk; omega) (Or.inr hcolk), hprev fm col (by intro h; rw [← h] at hcolk; dsimp [fm] at hcolk; omega) (Or.inr hcolk)]; ring
              · by_cases hrfm : row = fm
                · have hcolk : col.1 < k := by rcases hlt with h1 | h2; { rw [hrfm] at h1; dsimp [fm] at h1; omega }; exact h2
                  rw [if_neg hrfk, if_pos hrfm, hprev fk col (by intro h; rw [← h] at hcolk; dsimp [fk] at hcolk; omega) (Or.inr hcolk), hprev fm col (by intro h; rw [← h] at hcolk; dsimp [fm] at hcolk; omega) (Or.inr hcolk)]; ring
                · rw [if_neg hrfk, if_neg hrfm]; exact hprev row col hrc hlt
            · intro row h1 h2; rw [mul_assoc]; change (B * M).1.1 row fk = 0; rw [hBM]
              have hrfk : row ≠ fk := fun h => by rw [h] at h1; dsimp [fk] at h1; omega
              rw [if_neg hrfk]; by_cases hrfm : row = fm; · rw [if_pos hrfm]; exact hy0
              · rw [if_neg hrfm]; exact hzero row h1 (by have : row.1 ≠ m := fun h => hrfm (Fin.ext h); omega)
      obtain ⟨g₁, hg₁, hprev, hzero⟩ := hcol n (by omega) le_rfl; let M₁ : CompactSO n := g₁ * M₀
      have hcolk : ∀ i : Fin n, i ≠ fk → M₁.1.1 i fk = 0 := fun i hi => by
        by_cases hlt : i.1 < k <;> [ exact hprev i fk hi (Or.inl hlt); exact hzero i (by have : i.1 ≠ k := fun h => hi (Fin.ext h); omega) i.isLt ]
      have hsq1 : M₁.1.1 fk fk ^ 2 = 1 := by
        have horth : M₁.1.1ᵀ * M₁.1.1 = 1 := by have h := M₁.1.2; rw [Matrix.mem_orthogonalGroup_iff'] at h; exact h
        have h1 := congrFun (congrFun horth fk) fk
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single fk (fun i _ hif => by rw [hcolk i hif, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1; linarith
      have hrowk : ∀ j : Fin n, j ≠ fk → M₁.1.1 fk j = 0 := fun j hj => by
        have horth : M₁.1.1 * M₁.1.1ᵀ = 1 := by have h := M₁.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
        have h1 := congrFun (congrFun horth fk) fk
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fk), show M₁.1.1 fk fk * M₁.1.1 fk fk = 1 by nlinarith] at h1
        have h0 : ∑ c ∈ Finset.univ.erase fk, M₁.1.1 fk c * M₁.1.1 fk c = 0 := by linarith
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).mp h0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      refine ⟨g₁ * g₀, G.mul_mem hg₁ hg₀, fun a b hab hlt => ?_⟩; rw [mul_assoc]; change M₁.1.1 a b = 0
      rcases hlt with ha | hb
      · by_cases ha' : a.1 < k; · exact hprev a b hab (Or.inl ha')
        · have hafk : a = fk := Fin.ext (by dsimp [fk]; omega); subst hafk; exact hrowk b hab.symm
      · by_cases hb' : b.1 < k; · exact hprev a b hab (Or.inr hb')
        · have hbfk : b = fk := Fin.ext (by dsimp [fk]; omega); subst hbfk; exact hcolk a hab
  obtain ⟨g, hg, hdiag⟩ := hind n le_rfl
  have hdiag_mem : ∀ m : ℕ, ∀ D : CompactSO n, (∀ a b : Fin n, a ≠ b → D.1.1 a b = 0) →
      (Finset.univ.filter fun i : Fin n => D.1.1 i i = -1).card = 2 * m → D ∈ G := fun m => by
    induction m with
    | zero =>
      intro D hD hcard
      have hpm (i : Fin n) : D.1.1 i i = 1 ∨ D.1.1 i i = -1 := by
        have horth : D.1.1 * D.1.1ᵀ = 1 := by have h := D.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
        have h1 := congrFun (congrFun horth i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single i (fun r _ hr => by rw [hD i r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at h1
        exact mul_self_eq_one_iff.mp h1
      have hD1 : D = 1 := by
        apply Subtype.ext; apply Subtype.ext; ext a b
        change D.1.1 a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b
        by_cases hab : a = b
        · subst hab; simp only [Matrix.one_apply_eq]
          exact (hpm a).resolve_right fun hneg => by have := Finset.card_eq_zero.mp hcard; exact Finset.notMem_empty a (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hneg⟩)
        · simp [hD a b hab, Matrix.one_apply_ne hab]
      rw [hD1]; exact G.one_mem
    | succ m ih =>
      intro D hD hcard
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i : Fin n => D.1.1 i i = -1).card)
      have ha1 : D.1.1 a a = -1 := (Finset.mem_filter.mp ha).2; have hb1 : D.1.1 b b = -1 := (Finset.mem_filter.mp hb).2
      let D' : CompactSO n := soEvenRot a b hab Real.pi * D
      have hD'_val (r c : Fin n) : D'.1.1 r c = if r = c then (if r = a ∨ r = b then -D.1.1 r r else D.1.1 r r) else 0 := by
        change ((soEvenRot a b hab Real.pi).1.1 * D.1.1) r c = _; rw [Matrix.mul_apply]
        by_cases hrc : r = c
        · subst hrc; rw [if_pos rfl, Finset.sum_eq_single r (fun u _ hur => by rw [hD u r hur, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          by_cases hra : r = a; · subst hra; simp [soEvenRot, Real.cos_pi]
          · by_cases hrb : r = b; · subst hrb; simp [soEvenRot, Real.cos_pi, hra]
            · simp [soEvenRot, hra, hrb]
        · rw [if_neg hrc]; exact Finset.sum_eq_zero fun u _ => by
            by_cases hur : u = c
            · subst hur; by_cases h1 : r = a
              · subst h1; simp [soEvenRot, Real.sin_pi, hrc, Ne.symm hrc, hab]
              · by_cases h2 : r = b; · subst h2; simp [soEvenRot, Real.sin_pi, hrc, Ne.symm hrc, h1]
                · simp [soEvenRot, h1, h2, hrc]
            · rw [hD u c hur, mul_zero]
      have hset : Finset.univ.filter (fun i : Fin n => D'.1.1 i i = -1) = ((Finset.univ.filter fun i : Fin n => D.1.1 i i = -1).erase b).erase a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hD'_val, ↓reduceIte]
        by_cases hia : i = a; · subst hia; simp [ha1]; norm_num
        · by_cases hib : i = b; · subst hib; simp [hb1]; norm_num
          · simp [hia, hib]
      have hD'm : D' ∈ G := ih D' (fun r c hrc => by simp [hD'_val, hrc])
        (by rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, ha⟩), Finset.card_erase_of_mem hb]; omega)
      have hpi2 : soEvenRot a b hab Real.pi * D' = D := by rw [← mul_assoc, ← soEvenRot_add, soEvenRot_two_pi, one_mul]
      rw [← hpi2]; exact G.mul_mem (hmem a b hab Real.pi) hD'm
  have hD := fun a b hab => hdiag a b hab (Or.inl a.isLt)
  have hpm (i : Fin n) : (g * O).1.1 i i = 1 ∨ (g * O).1.1 i i = -1 := by
    have horth : (g * O).1.1 * (g * O).1.1ᵀ = 1 := by have h := (g * O).1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
    have h1 := congrFun (congrFun horth i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i (fun r _ hr => by rw [hD i r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at h1
    exact mul_self_eq_one_iff.mp h1
  have heven : Even (Finset.univ.filter fun i : Fin n => (g * O).1.1 i i = -1).card := by
    have hdet : ∏ i : Fin n, (g * O).1.1 i i = 1 := by
      have hd := (g * O).2
      rw [show (g * O).1.1 = Matrix.diagonal (fun i => (g * O).1.1 i i) from Matrix.ext fun a b => by by_cases h : a = b <;> [ (subst h; simp); simp [h, hD a b h] ], Matrix.det_diagonal] at hd; exact hd
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => (g * O).1.1 i i = -1),
      (Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2 : (∏ i ∈ _, _) = ∏ _ ∈ _, (-1 : ℝ)), Finset.prod_const,
      Finset.prod_eq_one fun i hi => (hpm i).resolve_right (Finset.mem_filter.mp hi).2, mul_one] at hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hdet
  obtain ⟨m, hm⟩ := heven; have hgu : g * O ∈ G := hdiag_mem m (g * O) hD (by omega)
  simpa using G.mul_mem (G.inv_mem hg) hgu

end
end EverythingIsALie.CompactLie