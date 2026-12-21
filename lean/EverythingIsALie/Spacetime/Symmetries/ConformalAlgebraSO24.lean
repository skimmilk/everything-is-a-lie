/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.PoincarePauliLubanski
import Mathlib.Algebra.Lie.Killing
import Mathlib.Tactic

/-!
# 4D Conformal Lie Algebra `so(2, 4)` and the Penrose Twistor Isomorphism `su(2, 2) ≃ₗ⁅ℝ⁆ so(2, 4)`

1. **Concrete 15-generator 4D conformal Lie algebra `ConformalAlg = so(2, 4)`:** Real `6 × 6`
   matrices skew-adjoint for `eta24 = diag(+1, -1, -1, -1, -1, +1)` (`finrank = 15`), physical
   generators (`confM`, `confD`, `confP`, `confK`), and all 4D conformal commutation relations.
2. **Poincaré embedding & semisimple structure:** Injective embedding `poincareToConformal` of
   the Poincaré algebra of 4D spacetime (10 generators), exact Killing form `4 * Tr(X * Y)`,
   `[LieAlgebra.IsKilling ℝ ConformalAlg]` (vs. `¬ IsSemisimple ℝ PoincareAlg`), trivial center,
   and perfectness.
3. **Penrose twistor isomorphism `su(2, 2) ≃ₗ⁅ℝ⁆ so(2, 4)`:** Real 15-dimensional Lie algebra
   `SU22Alg` preserving `H22 = diag(1, 1, -1, -1)` and its explicit exterior-square `Λ²(ℂ⁴)`
   isomorphism `su22IsoConformal` via the Pfaffian form `J₆` and reality involution `Λ²(H22) J₆`.
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Spacetime.Wigner
open Complex Matrix LieAlgebra
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### Section 1: Concrete 15-Generator 4D Conformal Lie Algebra `so(2, 4)` -/

/-- Signature-`(2, 4)` metric `eta24 = diag(+1, -1, -1, -1, -1, +1)` and 4D index inclusion `i4`. -/
def eta24Diag : Fin 6 → ℝ := ![1, -1, -1, -1, -1, 1]
def eta24 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal eta24Diag
def i4 (μ : Fin 4) : Fin 6 := ⟨μ.1, by omega⟩
lemma eta24Diag_sq (a : Fin 6) : eta24Diag a * eta24Diag a = 1 := by fin_cases a <;> norm_num [eta24Diag]
lemma eta24_symm (a b : Fin 6) : eta24 a b = eta24 b a := by fin_cases a <;> fin_cases b <;> rfl
lemma eta24_mul_self : eta24 * eta24 = 1 := by ext a b; simp only [eta24, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply, eta24Diag_sq]
lemma eta24_i4 (μ ν : Fin 4) : eta24 (i4 μ) (i4 ν) = eta μ ν := by fin_cases μ <;> fin_cases ν <;> simp [eta24, eta24Diag, i4, eta, etaDiag]
private lemma i4_ne_4 (μ : Fin 4) : i4 μ ≠ 4 := fun h => by have := congr_arg Fin.val h; dsimp [i4] at this; omega
private lemma i4_ne_5 (μ : Fin 4) : i4 μ ≠ 5 := fun h => by have := congr_arg Fin.val h; dsimp [i4] at this; omega

private lemma eta24_comm_skew {X Y : Matrix (Fin 6) (Fin 6) ℝ} (hX : Xᵀ * eta24 + eta24 * X = 0) (hY : Yᵀ * eta24 + eta24 * Y = 0) :
    (X * Y - Y * X)ᵀ * eta24 + eta24 * (X * Y - Y * X) = 0 := by
  have hX' := eq_neg_of_add_eq_zero_left hX; have hY' := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc, hX', hY', Matrix.mul_neg]
  rw [← Matrix.mul_assoc Yᵀ eta24 X, hY', Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ eta24 Y, hX', Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- The 15-dimensional real 4D conformal Lie algebra `so(2, 4) = {X ∈ M₆(ℝ) | Xᵀ η₂,₄ + η₂,₄ X = 0}`. -/
def ConformalAlg : LieSubalgebra ℝ (Matrix (Fin 6) (Fin 6) ℝ) where
  carrier := { X | Xᵀ * eta24 + eta24 * X = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * eta24 + eta24 * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, show (Xᵀ * eta24 + Yᵀ * eta24) + (eta24 * X + eta24 * Y) = (Xᵀ * eta24 + eta24 * X) + (Yᵀ * eta24 + eta24 * Y) by abel, hX, hY, add_zero]
  smul_mem' c {X} hX := by change (c • X)ᵀ * eta24 + eta24 * (c • X) = 0; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  lie_mem' hX hY := eta24_comm_skew hX hY

private lemma conformal_entry_skew (X : ConformalAlg) (a b : Fin 6) : X.1 b a * eta24Diag b + eta24Diag a * X.1 a b = 0 := by
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta24, Matrix.diagonal_apply] using congr_fun (congr_fun X.2 a) b
private lemma conformal_diag_zero (X : ConformalAlg) (a : Fin 6) : X.1 a a = 0 := by
  exact (mul_eq_zero.mp (show (2 * eta24Diag a) * X.1 a a = 0 by linarith [conformal_entry_skew X a a])).resolve_left
    (mul_ne_zero two_ne_zero fun hz => by have := eta24Diag_sq a; rw [hz, zero_mul] at this; norm_num at this)
private lemma conformal_entry_flip (X : ConformalAlg) (a b : Fin 6) : X.1 b a = -(eta24Diag a * eta24Diag b) * X.1 a b := by
  have h1 : X.1 b a * (eta24Diag b * eta24Diag b) = -(eta24Diag a * eta24Diag b) * X.1 a b := by linear_combination eta24Diag b * conformal_entry_skew X a b
  rwa [eta24Diag_sq, mul_one] at h1

/-- Standard `so(2, 4)` basis matrices `(J_{ab})^α_ρ = δ^α_a η_{bρ} - δ^α_b η_{aρ}`. -/
def confGenMat (a b : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun α ρ => (if α = a then eta24 b ρ else 0) - (if α = b then eta24 a ρ else 0)
lemma confGenMat_skew (a b : Fin 6) : (confGenMat a b)ᵀ * eta24 + eta24 * confGenMat a b = 0 := by
  ext α β; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, confGenMat, eta24,
    Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> subst_vars <;> first | contradiction | ring
lemma confGenMat_antisymm (a b : Fin 6) : confGenMat b a = -confGenMat a b := by ext α ρ; simp [confGenMat]
lemma confGenMat_comm (a b c d : Fin 6) :
    confGenMat a b * confGenMat c d - confGenMat c d * confGenMat a b =
      eta24 b c • confGenMat a d - eta24 a c • confGenMat b d - eta24 b d • confGenMat a c + eta24 a d • confGenMat b c := by
  ext α τ
  have hL (p q r s : Fin 6) : (confGenMat p q * confGenMat r s) α τ =
      (if α = p then eta24 q r * eta24 s τ - eta24 q s * eta24 r τ else 0) - (if α = q then eta24 p r * eta24 s τ - eta24 p s * eta24 r τ else 0) := by
    change ∑ k : Fin 6, ((if α = p then eta24 q k else 0) - (if α = q then eta24 p k else 0)) * ((if k = r then eta24 s τ else 0) - (if k = s then eta24 r τ else 0)) = _
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hL, confGenMat, eta24_symm c b, eta24_symm c a, eta24_symm d b, eta24_symm d a]; split_ifs <;> ring

/-- Canonical `so(2, 4)` generators `J_{ab} ∈ ConformalAlg` and 15 upper-triangular pairs `pair15`. -/
def confGen (a b : Fin 6) : ConformalAlg := ⟨confGenMat a b, confGenMat_skew a b⟩
lemma confGen_self (a : Fin 6) : confGen a a = 0 := Subtype.ext (by ext α ρ; simp [confGen, confGenMat])
lemma confGen_antisymm (a b : Fin 6) : confGen b a = -confGen a b := Subtype.ext (confGenMat_antisymm a b)
lemma confGen_bracket (a b c d : Fin 6) :
    ⁅confGen a b, confGen c d⁆ = eta24 b c • confGen a d - eta24 a c • confGen b d - eta24 b d • confGen a c + eta24 a d • confGen b c :=
  Subtype.ext (confGenMat_comm a b c d)
def pair15 : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5) | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4)
  | 8 => (1, 5) | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)
private lemma pair15_lt (k : Fin 15) : (pair15 k).1 < (pair15 k).2 := by fin_cases k <;> decide
private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ k : Fin 15, f k = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

/-- Explicit `ℝ`-linear equivalence `so(2, 4) ≃ₗ[ℝ] ℝ¹⁵`. -/
def conformalEquivFin15 : ConformalAlg ≃ₗ[ℝ] (Fin 15 → ℝ) where
  toFun X k := eta24Diag (pair15 k).2 * X.1 (pair15 k).1 (pair15 k).2
  invFun v := ∑ k : Fin 15, v k • confGen (pair15 k).1 (pair15 k).2
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; simp; ring
  left_inv X := Subtype.ext (by
    ext i j; have hdiag := conformal_diag_zero X; have hflip := conformal_entry_flip X j i
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, sum_fin15]
    fin_cases i <;> fin_cases j <;> (simp [confGen, confGenMat, pair15, eta24, eta24Diag, hdiag]; try (simp [eta24Diag] at hflip; linarith)))
  right_inv v := by
    ext k; change eta24Diag (pair15 k).2 * (∑ m : Fin 15, v m • confGen (pair15 m).1 (pair15 m).2).1 (pair15 k).1 (pair15 k).2 = v k
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, sum_fin15]; fin_cases k <;> simp [confGen, confGenMat, pair15, eta24, eta24Diag]

/-- Exact real dimension `dim_ℝ so(2, 4) = 15`. -/
theorem finrank_conformalAlg : Module.finrank ℝ ConformalAlg = 15 := by rw [conformalEquivFin15.finrank_eq, Module.finrank_fin_fun]
instance : FiniteDimensional ℝ ConformalAlg := conformalEquivFin15.symm.finiteDimensional

/-- Standard 15 physical 4D conformal generators inside `so(2, 4)`. -/
def confM (μ ν : Fin 4) : ConformalAlg := confGen (i4 μ) (i4 ν)
def confD : ConformalAlg := confGen 4 5
def confP (μ : Fin 4) : ConformalAlg := confGen (i4 μ) 4 + confGen (i4 μ) 5
def confK (μ : Fin 4) : ConformalAlg := confGen (i4 μ) 5 - confGen (i4 μ) 4
lemma confD_val : confD.1 = Matrix.of fun i j => if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then (1 : ℝ) else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [confD, confGen, confGenMat, eta24, eta24Diag]
lemma confM_antisymm (μ ν : Fin 4) : confM ν μ = -confM μ ν := confGen_antisymm (i4 μ) (i4 ν)

theorem conf_bracket_MM (μ ν ρ σ : Fin 4) :
    ⁅confM μ ν, confM ρ σ⁆ = eta ν ρ • confM μ σ - eta μ ρ • confM ν σ - eta ν σ • confM μ ρ + eta μ σ • confM ν ρ := by simp only [confM, confGen_bracket, eta24_i4]
theorem conf_bracket_DM (μ ν : Fin 4) : ⁅confD, confM μ ν⁆ = 0 := by simp [confD, confM, confGen_bracket, eta24, (i4_ne_4 _).symm, (i4_ne_5 _).symm]
private lemma conf_bracket_D_45 (μ : Fin 4) : ⁅confD, confGen (i4 μ) 4⁆ = confGen (i4 μ) 5 ∧ ⁅confD, confGen (i4 μ) 5⁆ = confGen (i4 μ) 4 :=
  ⟨by rw [confD, confGen_bracket]; simp [eta24, eta24Diag, (i4_ne_4 _).symm, (i4_ne_5 _).symm, confGen_antisymm (i4 μ) 5],
   by rw [confD, confGen_bracket]; simp [eta24, eta24Diag, (i4_ne_4 _).symm, (i4_ne_5 _).symm, confGen_antisymm (i4 μ) 4]⟩
theorem conf_bracket_DP (μ : Fin 4) : ⁅confD, confP μ⁆ = confP μ := by simp only [confP, lie_add, (conf_bracket_D_45 μ).1, (conf_bracket_D_45 μ).2, add_comm]
theorem conf_bracket_DK (μ : Fin 4) : ⁅confD, confK μ⁆ = -confK μ := by simp only [confK, lie_sub, (conf_bracket_D_45 μ).1, (conf_bracket_D_45 μ).2]; abel
theorem conf_bracket_MP (μ ν ρ : Fin 4) : ⁅confM μ ν, confP ρ⁆ = eta ν ρ • confP μ - eta μ ρ • confP ν := by
  simp only [confM, confP, lie_add, confGen_bracket, eta24_i4]; simp [eta24, i4_ne_4, i4_ne_5, smul_add]; abel
theorem conf_bracket_MK (μ ν ρ : Fin 4) : ⁅confM μ ν, confK ρ⁆ = eta ν ρ • confK μ - eta μ ρ • confK ν := by
  simp only [confM, confK, lie_sub, confGen_bracket, eta24_i4]; simp [eta24, i4_ne_4, i4_ne_5, smul_sub]; abel
private lemma conf_bracket_45_aux (μ ν : Fin 4) :
    ⁅confGen (i4 μ) 4, confGen (i4 ν) 4⁆ = confM μ ν ∧ ⁅confGen (i4 μ) 5, confGen (i4 ν) 5⁆ = -confM μ ν ∧
    ⁅confGen (i4 μ) 4, confGen (i4 ν) 5⁆ = -eta μ ν • confD ∧ ⁅confGen (i4 μ) 5, confGen (i4 ν) 4⁆ = eta μ ν • confD := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [confGen_bracket, eta24_i4]; simp [confM, confD, confGen_self, eta24, eta24Diag, i4_ne_4, i4_ne_5, (i4_ne_4 _).symm, (i4_ne_5 _).symm, confGen_antisymm 4 5])
theorem conf_bracket_PP (μ ν : Fin 4) : ⁅confP μ, confP ν⁆ = 0 := by
  obtain ⟨h44, h55, h45, h54⟩ := conf_bracket_45_aux μ ν; simp only [confP, add_lie, lie_add, h44, h55, h45, h54, neg_smul]; module
theorem conf_bracket_KK (μ ν : Fin 4) : ⁅confK μ, confK ν⁆ = 0 := by
  obtain ⟨h44, h55, h45, h54⟩ := conf_bracket_45_aux μ ν; simp only [confK, sub_lie, lie_sub, h44, h55, h45, h54, neg_smul]; module
theorem conf_bracket_KP (μ ν : Fin 4) : ⁅confK μ, confP ν⁆ = (2 : ℝ) • (eta μ ν • confD - confM μ ν) := by
  obtain ⟨h44, h55, h45, h54⟩ := conf_bracket_45_aux μ ν; simp only [confK, confP, sub_lie, lie_add, h44, h55, h45, h54, smul_sub, neg_smul]; module

/-! ### Section 2: Injective Poincaré Embedding, Killing Form, and Semisimplicity -/

/-- Block embedding of `(L, a) ∈ so(1, 3) ⋉ ℝ^{1,3}` into `so(2, 4)` via light-cone rows/columns `4, 5`. -/
def embedPoincareMat (L : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if hi : i.1 < 4 then (if hj : j.1 < 4 then L ⟨i.1, hi⟩ ⟨j.1, hj⟩ else if j = 4 then -a ⟨i.1, hi⟩ else a ⟨i.1, hi⟩)
    else if hj : j.1 < 4 then -(etaDiag ⟨j.1, hj⟩ * a ⟨j.1, hj⟩) else 0
private lemma fin6_ge4 (i : Fin 6) (hi : ¬ i.1 < 4) : i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
private lemma eta24Diag_lt4 (i : Fin 6) (hi : i.1 < 4) : eta24Diag i = etaDiag ⟨i.1, hi⟩ := by fin_cases i <;> (dsimp at hi; first | omega | rfl)
private lemma sum_fin6_split (f : Fin 6 → ℝ) : ∑ k : Fin 6, f k = (∑ k : Fin 4, f (i4 k)) + f 4 + f 5 := by simp [Fin.sum_univ_six, Fin.sum_univ_four, i4]

private lemma embedPoincareMat_skew {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lᵀ * eta + eta * L = 0) (a : Fin 4 → ℝ) :
    (embedPoincareMat L a)ᵀ * eta24 + eta24 * embedPoincareMat L a = 0 := by
  have hLij (i j : Fin 4) : L j i * etaDiag j + etaDiag i * L i j = 0 := by
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta, Matrix.diagonal_apply] using congr_fun (congr_fun hL i) j
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, eta24,
    Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · rw [eta24Diag_lt4 i hi, eta24Diag_lt4 j hj]; simpa [embedPoincareMat, hi, hj] using hLij ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · rw [eta24Diag_lt4 i hi]; rcases fin6_ge4 j hj with rfl | rfl <;> (simp [embedPoincareMat, hi, eta24Diag]; try ring)
  · rw [eta24Diag_lt4 j hj]; rcases fin6_ge4 i hi with rfl | rfl <;> (simp [embedPoincareMat, hj, eta24Diag]; try ring)
  · simp [embedPoincareMat, hi, hj]

private lemma embedPoincareMat_comm {L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hL₁ : L₁ᵀ * eta + eta * L₁ = 0) (hL₂ : L₂ᵀ * eta + eta * L₂ = 0) (a₁ a₂ : Fin 4 → ℝ) :
    embedPoincareMat L₁ a₁ * embedPoincareMat L₂ a₂ - embedPoincareMat L₂ a₂ * embedPoincareMat L₁ a₁ =
      embedPoincareMat (L₁ * L₂ - L₂ * L₁) (L₁ *ᵥ a₂ - L₂ *ᵥ a₁) := by
  have hskew (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lᵀ * eta + eta * L = 0) (u : Fin 4 → ℝ) (j : Fin 4) :
      ∑ k : Fin 4, -(etaDiag k * u k) * L k j = etaDiag j * (L *ᵥ u) j := by
    have hk (k : Fin 4) : -(etaDiag k * L k j) = L j k * etaDiag j := by
      have h := congr_fun (congr_fun hL k) j
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, eta, Matrix.diagonal_apply,
        mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h; linarith
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by linear_combination u k * hk k
  have h4 : ¬(4 : Fin 6).1 < 4 := by omega
  have h5 : ¬(5 : Fin 6).1 < 4 := by omega
  have h54 : (5 : Fin 6) ≠ 4 := by decide
  ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, sum_fin6_split]
  by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · simp only [embedPoincareMat, hi, hj, i4, Fin.is_lt, ↓reduceDIte, h4, h5, ite_true, h54, ite_false, Matrix.sub_apply, Matrix.mul_apply]; ring
  · rcases fin6_ge4 j hj with rfl | rfl <;> (simp [embedPoincareMat, hi, i4, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]; try ring)
  · rcases fin6_ge4 i hi with rfl | rfl <;> (simp only [embedPoincareMat, hj, i4, Fin.is_lt, ↓reduceDIte, h4, h5, hskew L₂ hL₂ a₁, hskew L₁ hL₁ a₂, Pi.sub_apply]; ring)
  · rcases fin6_ge4 i hi with rfl | rfl <;> rcases fin6_ge4 j hj with rfl | rfl <;>
      (simp only [embedPoincareMat, i4, Fin.is_lt, ↓reduceDIte, h4, h5, mul_zero, add_zero, ite_true, h54, ite_false]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun k _ => by ring)

/-- Exact injective Lie-algebra embedding `iso(1, 3) →ₗ⁅ℝ⁆ so(2, 4)`. -/
def poincareToConformal : PoincareAlg →ₗ⁅ℝ⁆ ConformalAlg where
  toFun X := ⟨embedPoincareMat (block4Of5 X.1) (transOf5 X.1), embedPoincareMat_skew X.2.1 (transOf5 X.1)⟩
  map_add' X Y := Subtype.ext (by ext i j; by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4 <;> by_cases h4 : j = 4 <;> (simp [embedPoincareMat, hi, hj, h4, block4Of5, transOf5]; try ring))
  map_smul' c X := Subtype.ext (by ext i j; by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4 <;> by_cases h4 : j = 4 <;> (simp [embedPoincareMat, hi, hj, h4, block4Of5, transOf5]; try ring))
  map_lie' {X Y} := Subtype.ext (by
    have hB : block4Of5 ⁅X, Y⁆.1 = block4Of5 X.1 * block4Of5 Y.1 - block4Of5 Y.1 * block4Of5 X.1 := by
      change block4Of5 (X.1 * Y.1 - Y.1 * X.1) = _; ext i j; simp [block4Of5, Matrix.mul_apply, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, X.2.2, Y.2.2]
    have hT : transOf5 ⁅X, Y⁆.1 = block4Of5 X.1 *ᵥ transOf5 Y.1 - block4Of5 Y.1 *ᵥ transOf5 X.1 := by
      change transOf5 (X.1 * Y.1 - Y.1 * X.1) = _; ext i; simp [transOf5, block4Of5, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, X.2.2, Y.2.2]
    change embedPoincareMat (block4Of5 ⁅X, Y⁆.1) (transOf5 ⁅X, Y⁆.1) =
      embedPoincareMat (block4Of5 X.1) (transOf5 X.1) * embedPoincareMat (block4Of5 Y.1) (transOf5 Y.1) -
      embedPoincareMat (block4Of5 Y.1) (transOf5 Y.1) * embedPoincareMat (block4Of5 X.1) (transOf5 X.1)
    rw [hB, hT, embedPoincareMat_comm X.2.1 Y.2.1])

theorem poincareToConformal_M (μ ν : Fin 4) : poincareToConformal (poincareM μ ν) = confM μ ν := by
  apply Subtype.ext; ext i j
  have hB : block4Of5 (poincareM μ ν).1 = lorentzGenMat μ ν := by ext α β; simp [poincareM, poincareEquivProd, block4Of5, mkAffine5, lorentzGen, α.2, β.2]
  have hT : transOf5 (poincareM μ ν).1 = 0 := by ext α; simp [poincareM, poincareEquivProd, transOf5, mkAffine5, α.2]
  change embedPoincareMat (block4Of5 (poincareM μ ν).1) (transOf5 (poincareM μ ν).1) i j = confGenMat (i4 μ) (i4 ν) i j
  rw [hB, hT]; by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · simp only [embedPoincareMat, hi, hj, ↓reduceDIte]; conv_rhs => rw [show i = i4 ⟨i.1, hi⟩ from Fin.ext rfl, show j = i4 ⟨j.1, hj⟩ from Fin.ext rfl]
    simp only [confGenMat, lorentzGenMat, eta24_i4]; simp [i4, Fin.ext_iff]
  · rcases fin6_ge4 j hj with rfl | rfl <;> simp [embedPoincareMat, confGenMat, hi, eta24, i4_ne_4, i4_ne_5]
  · rcases fin6_ge4 i hi with rfl | rfl <;> simp [embedPoincareMat, confGenMat, hj, (i4_ne_4 _).symm, (i4_ne_5 _).symm]
  · rcases fin6_ge4 i hi with rfl | rfl <;> simp [embedPoincareMat, confGenMat, hj, (i4_ne_4 _).symm, (i4_ne_5 _).symm]

theorem poincareToConformal_P (μ : Fin 4) : poincareToConformal (poincareP μ) = confP μ := by
  apply Subtype.ext; ext i j
  have hB : block4Of5 (poincareP μ).1 = 0 := by ext α β; simp [poincareP, poincareEquivProd, block4Of5, mkAffine5, α.2, β.2]
  have hT : transOf5 (poincareP μ).1 = Pi.single μ 1 := by ext α; simp [poincareP, poincareEquivProd, transOf5, mkAffine5, α.2]
  change embedPoincareMat (block4Of5 (poincareP μ).1) (transOf5 (poincareP μ).1) i j = (confGenMat (i4 μ) 4 + confGenMat (i4 μ) 5) i j
  rw [hB, hT]; by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · simp only [embedPoincareMat, hi, hj, ↓reduceDIte]; conv_rhs => rw [show i = i4 ⟨i.1, hi⟩ from Fin.ext rfl, show j = i4 ⟨j.1, hj⟩ from Fin.ext rfl]
    simp [confGenMat, eta24, i4_ne_4, i4_ne_5, (i4_ne_4 _).symm, (i4_ne_5 _).symm]
  · simp only [embedPoincareMat, hi, hj, ↓reduceDIte]; conv_rhs => rw [show i = i4 ⟨i.1, hi⟩ from Fin.ext rfl]
    rcases fin6_ge4 j hj with rfl | rfl
    · simp [confGenMat, eta24, eta24Diag, Pi.single_apply, i4_ne_4, i4_ne_5]; simp [i4, Fin.ext_iff]; split_ifs <;> norm_num
    · simp [confGenMat, eta24, eta24Diag, Pi.single_apply, i4_ne_4, i4_ne_5]; simp [i4, Fin.ext_iff]
  · simp only [embedPoincareMat, hi, hj, ↓reduceDIte]; conv_rhs => rw [show j = i4 ⟨j.1, hj⟩ from Fin.ext rfl]
    rcases fin6_ge4 i hi with rfl | rfl <;>
      (simp only [Matrix.add_apply, confGenMat, (i4_ne_4 _).symm, (i4_ne_5 _).symm, ite_true, ite_false, eta24, Matrix.diagonal_apply,
        show (4 : Fin 6) ≠ 5 by decide, show (5 : Fin 6) ≠ 4 by decide, Pi.single_apply, eta24Diag_lt4 (i4 μ) μ.2]
       split_ifs <;> simp_all [i4, Fin.ext_iff])
  · rcases fin6_ge4 i hi with rfl | rfl <;> rcases fin6_ge4 j hj with rfl | rfl <;> simp [embedPoincareMat, confGenMat, eta24, (i4_ne_4 _).symm, (i4_ne_5 _).symm, i4_ne_4, i4_ne_5]

theorem poincareToConformal_injective : Function.Injective poincareToConformal := fun X Y hXY => by
  have hmat := congr_arg Subtype.val hXY
  have hB : block4Of5 X.1 = block4Of5 Y.1 := by ext α β; simpa [poincareToConformal, embedPoincareMat, i4, α.2, β.2] using congr_fun (congr_fun hmat (i4 α)) (i4 β)
  have hT : transOf5 X.1 = transOf5 Y.1 := by ext α; simpa [poincareToConformal, embedPoincareMat, i4, α.2] using congr_fun (congr_fun hmat (i4 α)) 5
  exact poincareEquivProd.injective (Prod.ext (Subtype.ext hB) hT)

private lemma conformal_double_ad_entry (X Y : ConformalAlg) {a b : Fin 6} (hab : a ≠ b) :
    eta24Diag b * (⁅X, ⁅Y, confGen a b⁆⁆).1 a b = (X.1 * Y.1) a a + (X.1 * Y.1) b b - X.1 a b * Y.1 b a - X.1 b a * Y.1 a b := by
  set E := confGenMat a b
  have hXY : (X.1 * Y.1 * E) a b = (X.1 * Y.1) a a * eta24Diag b := by simp [E, confGenMat, Matrix.mul_apply, eta24, hab]
  have hYX : (E * (Y.1 * X.1)) a b = eta24Diag b * (Y.1 * X.1) b b := by simp [E, confGenMat, Matrix.mul_apply, eta24, Matrix.diagonal_apply, hab]
  have hXEY : (X.1 * E * Y.1) a b = -X.1 a b * eta24Diag a * Y.1 a b := by
    have hXE (r : Fin 6) : (X.1 * E) a r = -X.1 a b * eta24 a r := by simp [E, confGenMat, Matrix.mul_apply, conformal_diag_zero X a, mul_sub]
    simp [Matrix.mul_apply, hXE, eta24, Matrix.diagonal_apply]
  have hYEX : (Y.1 * E * X.1) a b = -Y.1 a b * eta24Diag a * X.1 a b := by
    have hYE (r : Fin 6) : (Y.1 * E) a r = -Y.1 a b * eta24 a r := by simp [E, confGenMat, Matrix.mul_apply, conformal_diag_zero Y a, mul_sub]
    simp [Matrix.mul_apply, hYE, eta24, Matrix.diagonal_apply]
  have hdiagYX : (Y.1 * X.1) b b = (X.1 * Y.1) b b := by
    simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_; rw [conformal_entry_flip Y r b, conformal_entry_flip X b r]
    calc -(eta24Diag r * eta24Diag b) * Y.1 r b * (-(eta24Diag b * eta24Diag r) * X.1 b r)
        = (eta24Diag b * eta24Diag b) * (eta24Diag r * eta24Diag r) * (X.1 b r * Y.1 r b) := by ring
      _ = X.1 b r * Y.1 r b := by rw [eta24Diag_sq, eta24Diag_sq, one_mul, one_mul]
  have hval : (⁅X, ⁅Y, confGen a b⁆⁆).1 a b = (X.1 * Y.1 * E) a b - (X.1 * E * Y.1) a b - (Y.1 * E * X.1) a b + (E * (Y.1 * X.1)) a b :=
    congr_fun (congr_fun (show X.1 * (Y.1 * E - E * Y.1) - (Y.1 * E - E * Y.1) * X.1 = X.1 * Y.1 * E - X.1 * E * Y.1 - Y.1 * E * X.1 + E * (Y.1 * X.1) by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel) a) b
  rw [hval, hXY, hYX, hXEY, hYEX, hdiagYX]
  linear_combination ((X.1 * Y.1) a a + (X.1 * Y.1) b b) * eta24Diag_sq b + X.1 a b * conformal_entry_flip Y a b + Y.1 a b * conformal_entry_flip X a b

/-- **Exact Killing Form of `so(2, 4)`:** `B(X, Y) = (6 - 2) Tr(X Y) = 4 Tr(X Y)`. -/
theorem conformalAlg_killingForm (X Y : ConformalAlg) : killingForm ℝ ConformalAlg X Y = 4 * Matrix.trace (X.1 * Y.1) := by
  let b := (Pi.basisFun ℝ (Fin 15)).map conformalEquivFin15.symm
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  have hdiag (k : Fin 15) : Matrix.diag (LinearMap.toMatrix b b (LieAlgebra.ad ℝ _ X ∘ₗ LieAlgebra.ad ℝ _ Y)) k =
      eta24Diag (pair15 k).2 * (⁅X, ⁅Y, confGen (pair15 k).1 (pair15 k).2⁆⁆).1 (pair15 k).1 (pair15 k).2 := by
    simp [b, LinearMap.toMatrix_apply, conformalEquivFin15]
  simp_rw [hdiag, fun k => conformal_double_ad_entry X Y (ne_of_lt (pair15_lt k))]
  rw [sum_fin15]; simp only [pair15, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_six, conformal_diag_zero X]; ring

/-- `so(2, 4)` has nondegenerate Killing form (`[LieAlgebra.IsKilling ℝ ConformalAlg]`). -/
instance conformalAlg_isKilling : LieAlgebra.IsKilling ℝ ConformalAlg := by
  constructor; ext X; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hX => ?_, fun h0 Y => by rw [h0, map_zero]⟩
  have hXt_mem : X.1ᵀ ∈ ConformalAlg := by
    change (X.1ᵀ)ᵀ * eta24 + eta24 * X.1ᵀ = 0
    have h2 : X.1 * eta24 = -eta24 * X.1ᵀ := by
      calc X.1 * eta24 = eta24 * (eta24 * X.1) * eta24 := by rw [← Matrix.mul_assoc, eta24_mul_self, Matrix.one_mul]
        _ = eta24 * (-X.1ᵀ * eta24) * eta24 := by rw [eq_neg_of_add_eq_zero_right X.2, Matrix.neg_mul]
        _ = -eta24 * X.1ᵀ := by simp [Matrix.mul_assoc, eta24_mul_self]
    rw [Matrix.transpose_transpose, h2, Matrix.neg_mul, neg_add_cancel]
  have h0 := hX ⟨X.1ᵀ, hXt_mem⟩; rw [conformalAlg_killingForm] at h0
  have hsum : ∑ i : Fin 6, ∑ j : Fin 6, X.1 j i * X.1 j i = 0 := by
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply] using (mul_eq_zero.mp h0).resolve_left (by norm_num : (4 : ℝ) ≠ 0)
  apply Subtype.ext; ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (X.1 b a)).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (X.1 b j)).mp hj i (Finset.mem_univ i))

theorem conformalAlg_isSemisimple : LieAlgebra.IsSemisimple ℝ ConformalAlg := inferInstance

/-- `so(2, 4)` has trivial center and is perfect (`[ConformalAlg, ConformalAlg] = ConformalAlg`). -/
theorem conformalAlg_center_eq_bot : LieAlgebra.center ℝ ConformalAlg = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
  have hker : X ∈ (⊤ : LieIdeal ℝ ConformalAlg).killingCompl := by
    rw [LieIdeal.mem_killingCompl]; intro Y _; rw [killingForm_apply_apply]
    have had : LieAlgebra.ad ℝ ConformalAlg X = 0 := LinearMap.ext fun Z => by change ⁅X, Z⁆ = 0; rw [← lie_skew, hX Z, neg_zero]
    rw [had, LinearMap.comp_zero, map_zero]
  rwa [LieAlgebra.IsKilling.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hker

theorem conformalAlg_derivedSeries_one_eq_top : LieAlgebra.derivedSeries ℝ ConformalAlg 1 = ⊤ := by
  set D := LieAlgebra.derivedSeries ℝ ConformalAlg 1
  have hgen (a b : Fin 6) (hab : a ≠ b) : confGen a b ∈ D := by
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 6, c ≠ a ∧ c ≠ b := by
      by_contra! h; have hcard := Finset.card_le_card (show (Finset.univ : Finset (Fin 6)) ⊆ {a, b} from fun c _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_iff_not_imp_left]; exact h c)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard; exact absurd (le_trans hcard Finset.card_le_two) (by norm_num)
    have hbr : ⁅confGen a c, confGen c b⁆ = eta24Diag c • confGen a b := by rw [confGen_bracket]; simp [eta24, hcb, hca.symm, hab]
    have hsm := D.smul_mem (eta24Diag c) (hbr ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
    rwa [smul_smul, eta24Diag_sq, one_smul] at hsm
  rw [eq_top_iff]; intro X _; rw [← conformalEquivFin15.left_inv X]
  change ∑ k : Fin 15, conformalEquivFin15 X k • confGen (pair15 k).1 (pair15 k).2 ∈ D
  exact D.sum_mem fun k _ => D.smul_mem _ (hgen _ _ (ne_of_lt (pair15_lt k)))

/-! ### Section 3: Penrose Twistor Lie Algebra `su(2, 2)` and Isomorphism `su(2, 2) ≃ₗ⁅ℝ⁆ so(2, 4)` -/

/-- Signature-`(2, 2)` Hermitian form `H22 = diag(1, 1, -1, -1)` on twistor space `ℂ⁴`. -/
def h22Diag : Fin 4 → ℂ := ![1, 1, -1, -1]
def H22 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal h22Diag
private lemma h22Diag_sq (i : Fin 4) : h22Diag i * h22Diag i = 1 := by fin_cases i <;> norm_num [h22Diag]
private lemma h22_comm_skew {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : Aᴴ * H22 + H22 * A = 0) (hB : Bᴴ * H22 + H22 * B = 0) :
    (A * B - B * A)ᴴ * H22 + H22 * (A * B - B * A) = 0 := by
  have hA' := eq_neg_of_add_eq_zero_left hA; have hB' := eq_neg_of_add_eq_zero_left hB
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc, hA', hB', Matrix.mul_neg]
  rw [← Matrix.mul_assoc Bᴴ H22 A, hB', Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ H22 B, hA', Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- The 15-dimensional real Lie algebra `su(2, 2) = {A ∈ M₄(ℂ) | Aᴴ H₂,₂ + H₂,₂ A = 0 ∧ Tr(A) = 0}`. -/
def SU22Alg : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := { A | Aᴴ * H22 + H22 * A = 0 ∧ Matrix.trace A = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := ⟨by
    change (A + B)ᴴ * H22 + H22 * (A + B) = 0
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, show (Aᴴ * H22 + Bᴴ * H22) + (H22 * A + H22 * B) = (Aᴴ * H22 + H22 * A) + (Bᴴ * H22 + H22 * B) by abel, hA.1, hB.1, add_zero],
    by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := ⟨by
    change ((c : ℝ) • A)ᴴ * H22 + H22 * ((c : ℝ) • A) = 0
    rw [show ((c : ℝ) • A)ᴴ = (c : ℝ) • Aᴴ by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul], Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA.1, smul_zero],
    by rw [Matrix.trace_smul, hA.2, smul_zero]⟩
  lie_mem' {A B} hA hB := ⟨h22_comm_skew hA.1 hB.1, by change Matrix.trace (A * B - B * A) = 0; rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

private lemma h22_conj_entry {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : Aᴴ * H22 + H22 * A = 0) (i j : Fin 4) :
    (starRingEnd ℂ) (A j i) = -(h22Diag i * h22Diag j) * A i j := by
  have h := congr_fun (congr_fun hA i) j
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, H22,
    Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  have h1 : (starRingEnd ℂ) (A j i) * (h22Diag j * h22Diag j) = -(h22Diag i * h22Diag j) * A i j := by linear_combination h22Diag j * h
  rwa [h22Diag_sq, mul_one] at h1

private def mkSU22 (v : Fin 15 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![⟨0, v 0⟩, ⟨v 3, v 4⟩, ⟨v 5, v 6⟩, ⟨v 7, v 8⟩; ⟨-v 3, v 4⟩, ⟨0, v 1⟩, ⟨v 9, v 10⟩, ⟨v 11, v 12⟩;
     ⟨v 5, -v 6⟩, ⟨v 9, -v 10⟩, ⟨0, v 2⟩, ⟨v 13, v 14⟩; ⟨v 7, -v 8⟩, ⟨v 11, -v 12⟩, ⟨-v 13, v 14⟩, ⟨0, -(v 0 + v 1 + v 2)⟩]

/-- Explicit `ℝ`-linear equivalence `su(2, 2) ≃ₗ[ℝ] ℝ¹⁵`. -/
def su22EquivFin15 : SU22Alg ≃ₗ[ℝ] (Fin 15 → ℝ) where
  toFun A := ![(A.1 0 0).im, (A.1 1 1).im, (A.1 2 2).im, (A.1 0 1).re, (A.1 0 1).im, (A.1 0 2).re, (A.1 0 2).im,
    (A.1 0 3).re, (A.1 0 3).im, (A.1 1 2).re, (A.1 1 2).im, (A.1 1 3).re, (A.1 1 3).im, (A.1 2 3).re, (A.1 2 3).im]
  invFun v := ⟨mkSU22 v, ⟨by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> (simp [mkSU22, H22, h22Diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]; try ring),
    by apply Complex.ext <;> (simp [mkSU22, Matrix.trace, Fin.sum_univ_four]; try ring)⟩⟩
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> simp [Complex.real_smul]
  left_inv A := Subtype.ext (by
    have hdiag (i : Fin 4) : (A.1 i i).re = 0 := by have h := congr_arg Complex.re (h22_conj_entry A.2.1 i i); rw [h22Diag_sq] at h; simp at h; linarith
    have hlt (i j : Fin 4) : A.1 j i = -(h22Diag i * h22Diag j) * (starRingEnd ℂ) (A.1 i j) := by
      have hsr (k : Fin 4) : (starRingEnd ℂ) (h22Diag k) = h22Diag k := by fin_cases k <;> simp [h22Diag]
      simpa [hsr] using congr_arg (starRingEnd ℂ) (h22_conj_entry A.2.1 i j)
    have hTrIm : (A.1 0 0).im + (A.1 1 1).im + (A.1 2 2).im + (A.1 3 3).im = 0 := by simpa [Matrix.trace, Fin.sum_univ_four] using congr_arg Complex.im A.2.2
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> (simp [mkSU22, hdiag, hlt 0 1, hlt 0 2, hlt 0 3, hlt 1 2, hlt 1 3, hlt 2 3, h22Diag]; try linarith))
  right_inv v := by ext k; fin_cases k <;> rfl

/-- Exact real dimension `dim_ℝ su(2, 2) = 15`. -/
theorem finrank_su22Alg : Module.finrank ℝ SU22Alg = 15 := by rw [su22EquivFin15.finrank_eq, Module.finrank_fin_fun]
instance : FiniteDimensional ℝ SU22Alg := su22EquivFin15.symm.finiteDimensional

/-- Basis pairs of `Λ²(ℂ⁴)` and complex exterior-square derivation action `wedge2MatC`. -/
def twistorPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
def wedge2MatC (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun p q => let (i, j) := twistorPair p; let (a, b) := twistorPair q
    (if j = b then A i a else 0) - (if j = a then A i b else 0) + (if i = a then A j b else 0) - (if i = b then A j a else 0)
private def wedge2VecC (u v : Fin 4 → ℂ) : Fin 6 → ℂ := fun p => let (i, j) := twistorPair p; u i * v j - u j * v i
private lemma wedge2MatC_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    wedge2MatC A *ᵥ wedge2VecC u v = wedge2VecC (A *ᵥ u) v + wedge2VecC u (A *ᵥ v) := by
  funext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four, wedge2MatC, wedge2VecC, twistorPair] <;> ring
private lemma wedge2VecC_single (q : Fin 6) : wedge2VecC (Pi.single (twistorPair q).1 (1 : ℂ)) (Pi.single (twistorPair q).2 (1 : ℂ)) = Pi.single q 1 := by
  funext p; fin_cases q <;> fin_cases p <;> simp [wedge2VecC, twistorPair]
lemma wedge2MatC_add (A B : Matrix (Fin 4) (Fin 4) ℂ) : wedge2MatC (A + B) = wedge2MatC A + wedge2MatC B := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [wedge2MatC, twistorPair] <;> ring
lemma wedge2MatC_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) : wedge2MatC (c • A) = c • wedge2MatC A := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [wedge2MatC, twistorPair, Complex.real_smul]
lemma wedge2MatC_bracket (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    wedge2MatC (A * B - B * A) = wedge2MatC A * wedge2MatC B - wedge2MatC B * wedge2MatC A := by
  ext p q
  have hsubL (u₁ u₂ v : Fin 4 → ℂ) : wedge2VecC (u₁ - u₂) v = wedge2VecC u₁ v - wedge2VecC u₂ v := by funext r; simp [wedge2VecC]; ring
  have hsubR (u v₁ v₂ : Fin 4 → ℂ) : wedge2VecC u (v₁ - v₂) = wedge2VecC u v₁ - wedge2VecC u v₂ := by funext r; simp [wedge2VecC]; ring
  have hq : (wedge2MatC (A * B - B * A) *ᵥ Pi.single q (1 : ℂ)) p = ((wedge2MatC A * wedge2MatC B - wedge2MatC B * wedge2MatC A) *ᵥ Pi.single q (1 : ℂ)) p := by
    rw [← wedge2VecC_single q]; refine congr_fun ?_ p
    rw [wedge2MatC_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hsubL, hsubR, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, wedge2MatC_mulVec B, wedge2MatC_mulVec A,
      Matrix.mulVec_add, Matrix.mulVec_add, wedge2MatC_mulVec A, wedge2MatC_mulVec A, wedge2MatC_mulVec B, wedge2MatC_mulVec B]; abel
  simpa [Matrix.mulVec_single_one] using hq

/-- Pfaffian form `J₆`, induced Hermitian form `Λ²(H22)`, reality involution `S = Λ²(H22) J₆`, and real basis `U`. -/
def pfaffJ6C : Matrix (Fin 6) (Fin 6) ℂ := !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]
def hWedge22 : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal ![1, -1, -1, -1, -1, 1]
def realityS : Matrix (Fin 6) (Fin 6) ℂ := !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0; 0, 0, 0, -1, 0, 0; 0, 0, -1, 0, 0, 0; 0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]
def twistorU : Matrix (Fin 6) (Fin 6) ℂ := !![1, 0, 0, 0, 0, I; 0, 1, I, 0, 0, 0; 0, 0, 0, 1, I, 0; 0, 0, 0, -1, I, 0; 0, 1, -I, 0, 0, 0; 1, 0, 0, 0, 0, -I]
def twistorUInv : Matrix (Fin 6) (Fin 6) ℂ := ((2 : ℂ)⁻¹) • twistorUᴴ

private lemma mat_map_conj_mul (M N : Matrix (Fin 6) (Fin 6) ℂ) : (M * N).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * N.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
private lemma twistorU_inv_lr : twistorUInv * twistorU = 1 ∧ twistorU * twistorUInv = 1 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twistorU, twistorUInv, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num,
   by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twistorU, twistorUInv, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num⟩
private lemma twistorU_pfaff : twistorUᵀ * pfaffJ6C * twistorU = (2 : ℂ) • eta24.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twistorU, pfaffJ6C, eta24, eta24Diag, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
private lemma twistorU_reality : realityS * twistorU.map (starRingEnd ℂ) = twistorU ∧ twistorUInv.map (starRingEnd ℂ) = twistorUInv * realityS :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twistorU, realityS, Matrix.mul_apply, Fin.sum_univ_six],
   by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twistorU, twistorUInv, realityS, Matrix.mul_apply, Fin.sum_univ_six]⟩
private lemma twistor_forms_alg : pfaffJ6C * pfaffJ6C = 1 ∧ hWedge22 * hWedge22 = 1 ∧ hWedge22 * pfaffJ6C = realityS ∧ realityS * realityS = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pfaffJ6C, hWedge22, realityS, Matrix.mul_apply, Fin.sum_univ_six])
private lemma pfaffJ6C_skew_apply (M : Matrix (Fin 6) (Fin 6) ℂ) (p q : Fin 6) :
    (Mᵀ * pfaffJ6C + pfaffJ6C * M) p q = ∑ k : Fin 6, M k p * pfaffJ6C k q + ∑ k : Fin 6, pfaffJ6C p k * M k q := rfl
private lemma wedge2MatC_preserves_pfaffJ6C {A : Matrix (Fin 4) (Fin 4) ℂ} (hTr : Matrix.trace A = 0) :
    (wedge2MatC A)ᵀ * pfaffJ6C + pfaffJ6C * wedge2MatC A = 0 := by
  have hA33 : A 3 3 = -(A 0 0 + A 1 1 + A 2 2) := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_four] using hTr)
  ext p q; rw [pfaffJ6C_skew_apply]; fin_cases p <;> fin_cases q <;> simp [wedge2MatC, twistorPair, pfaffJ6C, Fin.sum_univ_six, hA33] <;> ring
private lemma wedge2MatC_preserves_hWedge22 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : Aᴴ * H22 + H22 * A = 0) :
    (wedge2MatC A)ᴴ * hWedge22 + hWedge22 * wedge2MatC A = 0 := by
  have hS := h22_conj_entry hA; ext p q; fin_cases p <;> fin_cases q <;> simp [wedge2MatC, twistorPair, hWedge22, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six, hS, h22Diag] <;> ring

/-- Complex-conjugated `Λ²(ℂ⁴)` image `U⁻¹ · wedge2MatC(A) · U` in the real twistor basis. -/
def su22ToConformalMatC (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ := twistorUInv * wedge2MatC A * twistorU

private lemma su22ToConformalMatC_conj_eq (A : SU22Alg) : (su22ToConformalMatC A.1).map (starRingEnd ℂ) = su22ToConformalMatC A.1 := by
  obtain ⟨hSU, hUinvS⟩ := twistorU_reality; obtain ⟨hJ2, hH2, hHJ, hS2⟩ := twistor_forms_alg; set M := wedge2MatC A.1
  have hMt : Mᵀ = -pfaffJ6C * M * pfaffJ6C := by
    calc Mᵀ = (Mᵀ * pfaffJ6C) * pfaffJ6C := by rw [Matrix.mul_assoc, hJ2, Matrix.mul_one]
      _ = -(pfaffJ6C * M) * pfaffJ6C := by rw [eq_neg_of_add_eq_zero_left (wedge2MatC_preserves_pfaffJ6C A.2.2)]
      _ = -pfaffJ6C * M * pfaffJ6C := by simp
  have hMh : Mᴴ = -hWedge22 * M * hWedge22 := by
    calc Mᴴ = (Mᴴ * hWedge22) * hWedge22 := by rw [Matrix.mul_assoc, hH2, Matrix.mul_one]
      _ = -(hWedge22 * M) * hWedge22 := by rw [eq_neg_of_add_eq_zero_left (wedge2MatC_preserves_hWedge22 A.2.1)]
      _ = -hWedge22 * M * hWedge22 := by simp
  have hMconj : M.map (starRingEnd ℂ) = realityS * M * realityS := by
    have hHt : hWedge22ᵀ = hWedge22 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hJH : pfaffJ6C * hWedge22 = realityS := by rw [← show realitySᵀ = realityS by ext i j; fin_cases i <;> fin_cases j <;> rfl, ← hHJ, Matrix.transpose_mul, hHt, show pfaffJ6Cᵀ = pfaffJ6C by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    rw [show M.map (starRingEnd ℂ) = (Mᴴ)ᵀ from by ext i j; rfl, hMh, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, hHt, hMt]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hJH]; rw [← Matrix.mul_assoc hWedge22 pfaffJ6C, hHJ]
  calc (twistorUInv * M * twistorU).map (starRingEnd ℂ)
      = (twistorUInv * realityS) * (realityS * M * realityS) * twistorU.map (starRingEnd ℂ) := by rw [mat_map_conj_mul, mat_map_conj_mul, hUinvS, hMconj]
    _ = twistorUInv * (realityS * realityS) * M * (realityS * twistorU.map (starRingEnd ℂ)) := by simp [Matrix.mul_assoc]
    _ = twistorUInv * M * twistorU := by rw [hS2, Matrix.mul_one, hSU]

private lemma su22ToConformalMatC_ofReal_re (A : SU22Alg) : ((su22ToConformalMatC A.1).map Complex.re).map Complex.ofReal = su22ToConformalMatC A.1 := by
  ext i j; have him : -(su22ToConformalMatC A.1 i j).im = (su22ToConformalMatC A.1 i j).im := congr_arg Complex.im (congr_fun (congr_fun (su22ToConformalMatC_conj_eq A) i) j)
  exact Complex.ext rfl (by simp; linarith)

private lemma su22ToConformalMat_skew (A : SU22Alg) :
    ((su22ToConformalMatC A.1).map Complex.re)ᵀ * eta24 + eta24 * ((su22ToConformalMatC A.1).map Complex.re) = 0 := by
  have hUUinv := twistorU_inv_lr.2; set R := (su22ToConformalMatC A.1).map Complex.re
  have h2C : (R.map Complex.ofReal)ᵀ * ((2 : ℂ) • eta24.map Complex.ofReal) + ((2 : ℂ) • eta24.map Complex.ofReal) * (R.map Complex.ofReal) = 0 := by
    rw [su22ToConformalMatC_ofReal_re A, ← twistorU_pfaff]; simp only [su22ToConformalMatC]
    have hUt : twistorUInvᵀ * twistorUᵀ = 1 := by rw [← Matrix.transpose_mul, hUUinv, Matrix.transpose_one]
    calc (twistorUInv * wedge2MatC A.1 * twistorU)ᵀ * (twistorUᵀ * pfaffJ6C * twistorU) + (twistorUᵀ * pfaffJ6C * twistorU) * (twistorUInv * wedge2MatC A.1 * twistorU)
        = twistorUᵀ * (wedge2MatC A.1)ᵀ * (twistorUInvᵀ * twistorUᵀ) * pfaffJ6C * twistorU + twistorUᵀ * pfaffJ6C * (twistorU * twistorUInv) * wedge2MatC A.1 * twistorU := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = twistorUᵀ * ((wedge2MatC A.1)ᵀ * pfaffJ6C + pfaffJ6C * wedge2MatC A.1) * twistorU := by rw [hUt, hUUinv]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [wedge2MatC_preserves_pfaffJ6C A.2.2, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  have hre : (2 : ℝ) * ((Rᵀ * eta24 + eta24 * R) i j) = 0 := by
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Complex.ofReal_re, Finset.mul_sum, mul_add, mul_assoc, mul_left_comm] using congr_arg Complex.re (congr_fun (congr_fun h2C i) j)
  exact (mul_eq_zero.mp hre).resolve_left two_ne_zero

/-- Explicit real Lie-algebra homomorphism `su(2, 2) →ₗ⁅ℝ⁆ so(2, 4)` via `Λ²(ℂ⁴)`. -/
def su22ToConformal : SU22Alg →ₗ⁅ℝ⁆ ConformalAlg where
  toFun A := ⟨(su22ToConformalMatC A.1).map Complex.re, su22ToConformalMat_skew A⟩
  map_add' A B := Subtype.ext (by ext i j; simp [su22ToConformalMatC, wedge2MatC_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' c A := Subtype.ext (by ext i j; simp [su22ToConformalMatC, wedge2MatC_smul, Complex.real_smul])
  map_lie' {A B} := Subtype.ext (by
    have hUUinv := twistorU_inv_lr.2
    have hC : su22ToConformalMatC (A.1 * B.1 - B.1 * A.1) = su22ToConformalMatC A.1 * su22ToConformalMatC B.1 - su22ToConformalMatC B.1 * su22ToConformalMatC A.1 := by
      simp only [su22ToConformalMatC, wedge2MatC_bracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hmid (X Y : Matrix (Fin 6) (Fin 6) ℂ) : twistorUInv * (X * (twistorU * (twistorUInv * (Y * twistorU)))) = twistorUInv * (X * (Y * twistorU)) := by rw [← Matrix.mul_assoc twistorU twistorUInv, hUUinv, Matrix.one_mul]
      rw [hmid, hmid]
    have hmul (X Y : SU22Alg) : (((su22ToConformalMatC X.1).map Complex.re * (su22ToConformalMatC Y.1).map Complex.re).map Complex.ofReal) =
        su22ToConformalMatC X.1 * su22ToConformalMatC Y.1 := by rw [← su22ToConformalMatC_ofReal_re X, ← su22ToConformalMatC_ofReal_re Y]; ext i j; simp [Matrix.mul_apply]
    have hEq : ((su22ToConformalMatC ⁅A, B⁆.1).map Complex.re).map Complex.ofReal =
        ((su22ToConformalMatC A.1).map Complex.re * (su22ToConformalMatC B.1).map Complex.re - (su22ToConformalMatC B.1).map Complex.re * (su22ToConformalMatC A.1).map Complex.re).map Complex.ofReal := by
      rw [su22ToConformalMatC_ofReal_re ⁅A, B⁆]; change su22ToConformalMatC (A.1 * B.1 - B.1 * A.1) = _; rw [hC, ← hmul A B, ← hmul B A]; ext r s; simp
    ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun hEq i) j))

private def invWedge2MatC (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(M 0 0 + M 1 1 - M 3 3) / 2, M 1 3, M 2 5, -M 0 4; M 3 1, (M 0 0 - M 1 1 + M 3 3) / 2, M 0 1, M 0 2;
     M 5 2, M 1 0, (-M 0 0 + M 1 1 + M 3 3) / 2, M 1 2; -M 4 0, M 2 0, M 2 1, -(M 0 0 + M 1 1 + M 3 3) / 2]
private lemma invWedge2MatC_wedge2MatC {A : Matrix (Fin 4) (Fin 4) ℂ} (hTr : Matrix.trace A = 0) : invWedge2MatC (wedge2MatC A) = A := by
  have hA33 : A 3 3 = -(A 0 0 + A 1 1 + A 2 2) := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_four] using hTr)
  ext i j; fin_cases i <;> fin_cases j <;> simp [invWedge2MatC, wedge2MatC, twistorPair, hA33] <;> ring

theorem su22ToConformal_injective : Function.Injective su22ToConformal := by
  have hUUinv := twistorU_inv_lr.2; intro A B hAB
  have hC : su22ToConformalMatC A.1 = su22ToConformalMatC B.1 := by
    rw [← su22ToConformalMatC_ofReal_re A, ← su22ToConformalMatC_ofReal_re B, show (su22ToConformalMatC A.1).map Complex.re = (su22ToConformalMatC B.1).map Complex.re from congr_arg Subtype.val hAB]
  have hW : wedge2MatC A.1 = wedge2MatC B.1 := by
    simpa [su22ToConformalMatC, Matrix.mul_assoc, hUUinv, ← Matrix.mul_assoc twistorU twistorUInv] using congr_arg (fun X => twistorU * X * twistorUInv) hC
  apply Subtype.ext; rw [← invWedge2MatC_wedge2MatC A.2.2, ← invWedge2MatC_wedge2MatC B.2.2, hW]

/-- **Penrose Twistor Isomorphism:** `su(2, 2) ≃ₗ⁅ℝ⁆ so(2, 4)` as 15-dimensional real Lie algebras. -/
def su22IsoConformal : SU22Alg ≃ₗ⁅ℝ⁆ ConformalAlg :=
  LieEquiv.ofBijective su22ToConformal ⟨su22ToConformal_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (su22ToConformal : SU22Alg →ₗ[ℝ] ConformalAlg)) (by rw [finrank_su22Alg, finrank_conformalAlg])).mp su22ToConformal_injective⟩

/-! ### Section 4: Master Summary Theorem -/

/-- **Master Summary Theorem (`so(2, 4)` Conformal Algebra & Penrose Twistor Isomorphism):**
Unifies `dim_ℝ so(2, 4) = dim_ℝ su(2, 2) = 15`, all 4D conformal brackets, the injective embedding
of the Poincaré algebra of 4D spacetime (10 generators), exact Killing form `4 Tr(X Y)`,
semisimplicity/centerlessness/perfectness, and the Penrose twistor isomorphism `su(2, 2) ≅ so(2, 4)`. -/
theorem conformal_so24_twistor_master :
    Module.finrank ℝ ConformalAlg = 15 ∧ Module.finrank ℝ SU22Alg = 15 ∧
    (∀ μ ν, ⁅confP μ, confP ν⁆ = 0 ∧ ⁅confK μ, confK ν⁆ = 0 ∧ ⁅confD, confM μ ν⁆ = 0 ∧ ⁅confK μ, confP ν⁆ = (2 : ℝ) • (eta μ ν • confD - confM μ ν)) ∧
    (∀ μ, ⁅confD, confP μ⁆ = confP μ ∧ ⁅confD, confK μ⁆ = -confK μ) ∧
    (∀ μ ν ρ, ⁅confM μ ν, confP ρ⁆ = eta ν ρ • confP μ - eta μ ρ • confP ν ∧ ⁅confM μ ν, confK ρ⁆ = eta ν ρ • confK μ - eta μ ρ • confK ν) ∧
    (∀ μ ν ρ σ, ⁅confM μ ν, confM ρ σ⁆ = eta ν ρ • confM μ σ - eta μ ρ • confM ν σ - eta ν σ • confM μ ρ + eta μ σ • confM ν ρ) ∧
    (Function.Injective poincareToConformal ∧ (∀ μ ν, poincareToConformal (poincareM μ ν) = confM μ ν) ∧ (∀ μ, poincareToConformal (poincareP μ) = confP μ)) ∧
    (∀ X Y : ConformalAlg, killingForm ℝ ConformalAlg X Y = 4 * Matrix.trace (X.1 * Y.1)) ∧
    LieAlgebra.IsKilling ℝ ConformalAlg ∧ LieAlgebra.IsSemisimple ℝ ConformalAlg ∧ ¬ LieAlgebra.IsSemisimple ℝ PoincareAlg ∧
    LieAlgebra.center ℝ ConformalAlg = ⊥ ∧ LieAlgebra.derivedSeries ℝ ConformalAlg 1 = ⊤ ∧ Nonempty (SU22Alg ≃ₗ⁅ℝ⁆ ConformalAlg) :=
  ⟨finrank_conformalAlg, finrank_su22Alg,
   fun μ ν => ⟨conf_bracket_PP μ ν, conf_bracket_KK μ ν, conf_bracket_DM μ ν, conf_bracket_KP μ ν⟩,
   fun μ => ⟨conf_bracket_DP μ, conf_bracket_DK μ⟩,
   fun μ ν ρ => ⟨conf_bracket_MP μ ν ρ, conf_bracket_MK μ ν ρ⟩, conf_bracket_MM,
   ⟨poincareToConformal_injective, poincareToConformal_M, poincareToConformal_P⟩,
   conformalAlg_killingForm, conformalAlg_isKilling, conformalAlg_isSemisimple,
   poincareAlg_not_semisimple, conformalAlg_center_eq_bot, conformalAlg_derivedSeries_one_eq_top, ⟨su22IsoConformal⟩⟩

end
end EverythingIsALie.Spacetime.Symmetries