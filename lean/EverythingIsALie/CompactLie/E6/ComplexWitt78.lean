/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.ComplexRootSystemBase

/-!
# Unitary Diagonalization of `𝔢₆(ℂ)` on `27`, `27̄`, and `78` (`e6WittU78`)

Builds on `E6ComplexRootSystemBase` to construct:
1. Diagonalized fundamental `27` (`e6StdMat27`, `e6StdLie27`) and antifundamental `27̄`
   (`e6DualMat27`, `e6DualLie27`, with Lie action `-Xᵀ`) representations on `ℂ²⁷`, simultaneously
   diagonalizing `e6CartanC` and `e6TorusAngle θ` with exact weights `±e6Wt27`.
2. Explicit unitary `78 × 78` Witt change-of-basis matrix `e6WittU78` (`I₆ ⊕ 36 · U₂`) on `ℂ⁷⁸`,
   unitary adjoint group action `e6StdMat78`, `*-`preserving Lie action `e6StdLie78`, and exact
   diagonalization of `e6OfCartan`, `e6CartanH`, and `e6TorusAngle` with 78 weights `e6Wt78`
   (`6` Cartan zeros + `72` roots).
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Diagonalized `27` (`e6StdMat27`, `e6StdLie27`) and `27̄` (`e6DualMat27`, `e6DualLie27`) -/

def e6StdMat27 (g : CompactE6) : Mat27C := e6TriU27ᴴ * g.1.1 * e6TriU27
def e6StdLie27 (Z : E6C) : Mat27C := e6TriU27ᴴ * Z.1 * e6TriU27
def e6DualMat27 (g : CompactE6) : Mat27C := (e6StdMat27 g).map star
def e6DualLie27 (Z : E6C) : Mat27C := -(e6StdLie27 Z)ᵀ

private lemma conjU_mul {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (A B : Matrix n n ℂ) :
    (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  calc _ = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma conjU_unitary {n : Type*} [Fintype n] [DecidableEq n] {U A : Matrix n n ℂ}
    (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (hA : Aᴴ * A = 1) : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = 1 := by
  have hc : (Uᴴ * A * U)ᴴ = Uᴴ * Aᴴ * U := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hc, conjU_mul h2, hA, Matrix.mul_one, h1]

lemma e6StdMat27_one : e6StdMat27 1 = 1 := by
  change e6TriU27ᴴ * (1 : Mat27C) * e6TriU27 = 1; rw [Matrix.mul_one, e6TriU27_conjTranspose_mul]
lemma e6StdMat27_mul (g h : CompactE6) : e6StdMat27 (g * h) = e6StdMat27 g * e6StdMat27 h :=
  (conjU_mul e6TriU27_mul_conjTranspose g.1.1 h.1.1).symm
lemma e6StdMat27_conjTranspose_mul (g : CompactE6) : (e6StdMat27 g)ᴴ * e6StdMat27 g = 1 :=
  conjU_unitary e6TriU27_conjTranspose_mul e6TriU27_mul_conjTranspose (unit_h_mul g.1)
lemma e6StdLie27_add (Z W : E6C) : e6StdLie27 (Z + W) = e6StdLie27 Z + e6StdLie27 W := by
  change e6TriU27ᴴ * (Z.1 + W.1) * e6TriU27 = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl
lemma e6StdLie27_smul (c : ℂ) (Z : E6C) : e6StdLie27 (c • Z) = c • e6StdLie27 Z := by
  change e6TriU27ᴴ * (c • Z.1) * e6TriU27 = _; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
lemma e6StdLie27_conjTranspose (Z : E6C) : (e6StdLie27 Z)ᴴ = e6StdLie27 (e6ConjTranspose Z) := by
  simp only [e6StdLie27, e6ConjTranspose_val, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma e6StdLie27_bracket (Z W : E6C) : e6StdLie27 ⁅Z, W⁆ = e6StdLie27 Z * e6StdLie27 W - e6StdLie27 W * e6StdLie27 Z := by
  change e6TriU27ᴴ * (Z.1 * W.1 - W.1 * Z.1) * e6TriU27 = _
  rw [Matrix.mul_sub, Matrix.sub_mul, ← conjU_mul e6TriU27_mul_conjTranspose, ← conjU_mul e6TriU27_mul_conjTranspose]; rfl

lemma e6DualMat27_one : e6DualMat27 1 = 1 := by
  rw [e6DualMat27, e6StdMat27_one]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma e6DualMat27_mul (g h : CompactE6) : e6DualMat27 (g * h) = e6DualMat27 g * e6DualMat27 h := by
  rw [e6DualMat27, e6StdMat27_mul]; ext i j; simp [e6DualMat27, Matrix.mul_apply]
lemma e6DualMat27_conjTranspose_mul (g : CompactE6) : (e6DualMat27 g)ᴴ * e6DualMat27 g = 1 := by
  ext i j; have h := congrArg star (congrFun (congrFun (e6StdMat27_conjTranspose_mul g) i) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.one_apply] at h ⊢
  rw [show star (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 by split_ifs <;> simp] at h
  simpa [e6DualMat27, mul_comm] using h
lemma e6DualLie27_add (Z W : E6C) : e6DualLie27 (Z + W) = e6DualLie27 Z + e6DualLie27 W := by
  simp [e6DualLie27, e6StdLie27_add, Matrix.transpose_add]; abel
lemma e6DualLie27_smul (c : ℂ) (Z : E6C) : e6DualLie27 (c • Z) = c • e6DualLie27 Z := by
  simp [e6DualLie27, e6StdLie27_smul, Matrix.transpose_smul, smul_neg]
lemma e6DualLie27_conjTranspose (Z : E6C) : (e6DualLie27 Z)ᴴ = e6DualLie27 (e6ConjTranspose Z) := by
  ext i j; have h := congrFun (congrFun (e6StdLie27_conjTranspose Z) j) i
  simp only [e6DualLie27, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.transpose_apply] at h ⊢
  rw [← h]; simp
lemma e6DualLie27_bracket (Z W : E6C) : e6DualLie27 ⁅Z, W⁆ = e6DualLie27 Z * e6DualLie27 W - e6DualLie27 W * e6DualLie27 Z := by
  simp only [e6DualLie27, e6StdLie27_bracket, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
lemma e6DualLie27_ofReal (X : E6LieAlg) : e6DualLie27 (e6OfReal X) = (e6StdLie27 (e6OfReal X)).map star := by
  have hsk : (e6StdLie27 (e6OfReal X))ᴴ = -e6StdLie27 (e6OfReal X) := by
    rw [e6StdLie27_conjTranspose]; ext i j; simp [e6StdLie27, e6ConjTranspose, X.2.1]
  ext i j; have h := congrFun (congrFun hsk j) i
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
  simp only [e6DualLie27, Matrix.neg_apply, Matrix.transpose_apply, Matrix.map_apply]; linear_combination -h

private lemma diag_mulVec_single {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) (idx : n) :
    Matrix.diagonal d *ᵥ Pi.single idx (1 : ℂ) = d idx • Pi.single idx 1 := by
  funext k; rw [Matrix.mulVec_diagonal]; by_cases h : k = idx <;> simp [h]

theorem e6StdLie27_ofCartan (φ : Fin 6 → ℝ) :
    e6StdLie27 (e6OfReal (e6OfCartan φ)) = Matrix.diagonal fun idx : Fin 27 => ((dotProduct (e6Wt27 idx) φ : ℝ) : ℂ) * Complex.I := by
  have hmul : (e6OfCartan φ).1 * e6TriU27 = e6TriU27 * Matrix.diagonal fun idx : Fin 27 => ((dotProduct (e6Wt27 idx) φ : ℝ) : ℂ) * Complex.I := by
    refine Matrix.ext_of_mulVec_single fun idx => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, diag_mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    change (e6OfCartan φ).1 *ᵥ triToAlbert (e6TriBasis (e6TriEquiv.symm idx)) = _
    rw [show e6TriU27.col idx = triToAlbert (e6TriBasis (e6TriEquiv.symm idx)) from rfl]
    apply Function.LeftInverse.injective triToAlbert_albertToTri
    rw [albertToTri_smul]
    simp only [e6OfCartan, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
      albertToTri_triToAlbert, e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Pi.zero_apply,
      star_zero, mul_zero, zero_mul, Finset.sum_const_zero, su3DiagLie, e6Wt27_dot_eq_triPhase,
      show (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 from Matrix.ext fun _ _ => rfl, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, add_zero]
    rcases hp : e6TriEquiv.symm idx with ⟨b, a, c⟩
    fin_cases b <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r s; simp only [e6TriBasis, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single,
        Matrix.of_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd];
       by_cases hr : a = r
       · subst hr; by_cases hs : c = s
         · subst hs; simp; try ring
         · simp [hs]
       · simp [hr])
  rw [e6StdLie27, e6OfReal_val, Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, e6TriU27_conjTranspose_mul, Matrix.one_mul]

theorem e6StdLie27_cartanH (v : Fin 6 → ℂ) :
    e6StdLie27 (e6CartanH v) = Matrix.diagonal fun idx : Fin 27 => dotProduct (e6LatVec (e6Wt27Int idx)) v := by
  have hlin : e6StdLie27 (e6CartanH v) = (-Complex.I) • (e6StdLie27 (e6OfReal (e6OfCartan fun k => (v k).re)) +
      Complex.I • e6StdLie27 (e6OfReal (e6OfCartan fun k => (v k).im))) := by
    rw [e6CartanH, e6OfCartanC, e6StdLie27_smul, e6StdLie27_add, e6StdLie27_smul]
  rw [hlin, e6StdLie27_ofCartan, e6StdLie27_ofCartan]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct,
      e6Wt27, e6LatVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp
  · simp [h]

theorem e6DualLie27_cartanH (v : Fin 6 → ℂ) :
    e6DualLie27 (e6CartanH v) = Matrix.diagonal fun idx : Fin 27 => dotProduct (fun k => -(e6LatVec (e6Wt27Int idx) k)) v := by
  rw [e6DualLie27, e6StdLie27_cartanH, Matrix.diagonal_transpose]
  ext i j; by_cases h : i = j
  · subst h; simp [dotProduct, neg_mul, Finset.sum_neg_distrib]
  · simp [h]

theorem e6StdMat27_torusAngle (θ : Fin 6 → ℝ) :
    e6StdMat27 (e6TorusAngle θ) = Matrix.diagonal fun idx : Fin 27 =>
      Complex.exp (((dotProduct (e6Wt27 idx) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
  have hmul : (e6TorusAngle θ).1.1 * e6TriU27 = e6TriU27 * Matrix.diagonal fun idx : Fin 27 =>
      Complex.exp (((dotProduct (e6Wt27 idx) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
    refine Matrix.ext_of_mulVec_single fun idx => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, diag_mulVec_single,
      Matrix.mulVec_smul, Matrix.mulVec_single_one, e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed]
    change triEndMat (su3CubedTri _ _ _) *ᵥ triToAlbert (e6TriBasis (e6TriEquiv.symm idx)) = _
    rw [show e6TriU27.col idx = triToAlbert (e6TriBasis (e6TriEquiv.symm idx)) from rfl]
    apply (show Function.Injective albertToTri from Function.LeftInverse.injective triToAlbert_albertToTri)
    rw [albertToTri_smul, triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      albertToTri_triToAlbert, albertToTri_triToAlbert, e6Wt27_dot_eq_triPhase, e6AngleToCartan, e6CartanToV_e6VToCartan]
    have hph (x y : ℝ) : phaseC x * (starRingEnd ℂ) (phaseC y) = Complex.exp (((x : ℂ) - (y : ℂ)) * Complex.I) := by
      rw [← Complex.star_def, ← phaseC_neg, ← phaseC_add]; simp [phaseC, sub_eq_add_neg]
    rcases hp : e6TriEquiv.symm idx with ⟨b, a, c⟩
    fin_cases b <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r s; simp only [e6TriBasis, su3CubedTri, su3Diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.single, Matrix.of_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
        Prod.smul_fst, Prod.smul_snd, Pi.star_apply, Matrix.mul_zero, Matrix.zero_mul];
       by_cases hr : a = r
       · subst hr; by_cases hs : c = s
         · subst hs; simp [hph]
         · simp [hs]
       · simp [hr])
  rw [e6StdMat27, Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, e6TriU27_conjTranspose_mul, Matrix.one_mul]

theorem e6DualMat27_torusAngle (θ : Fin 6 → ℝ) :
    e6DualMat27 (e6TorusAngle θ) = Matrix.diagonal fun idx : Fin 27 =>
      Complex.exp (((dotProduct (-e6Wt27 idx) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
  rw [e6DualMat27, e6StdMat27_torusAngle]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, neg_dotProduct, Complex.ofReal_neg, neg_mul]
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  · simp [h]

/-! ### 2. Unitary `78 × 78` Witt Matrix `e6WittU78` and Diagonalized Adjoint `78` -/

def e6S2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
def e6R2 : ℂ := e6S2⁻¹
lemma e6R2_mul_e6R2 : e6R2 * e6R2 = (2 : ℂ)⁻¹ := by
  have hs : e6S2 * e6S2 = 2 := by rw [e6S2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [e6R2, ← mul_inv, hs]
lemma e6R2_sq : e6R2 ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, e6R2_mul_e6R2]
lemma star_e6R2 : star e6R2 = e6R2 := by simp [e6R2, e6S2, ← Complex.ofReal_inv]

/-- `78 × 78` unitary Witt change-of-basis matrix (`I₆ ⊕ 36 · U₂`) diagonalizing `ad (e6OfCartan φ)`. -/
def e6WittU78 : Mat78C := Matrix.of fun i j =>
  if i.1 < 6 then (if i = j then 1 else 0)
  else if j.1 < 6 then 0
  else if i.1 / 2 = j.1 / 2 then
    if i.1 % 2 = 0 then e6R2 else if j.1 % 2 = 0 then -Complex.I * e6R2 else Complex.I * e6R2
  else 0

lemma e6WittU78_conjTranspose_mul : e6WittU78ᴴ * e6WittU78 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi6 : i.1 < 6
  · rw [Finset.sum_eq_single i (fun k _ hk => by simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hk])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [Matrix.conjTranspose_apply, e6WittU78, hi6]
  · by_cases hj6 : j.1 < 6
    · rw [if_neg (by intro h; subst h; exact hi6 hj6)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk6 : k.1 < 6
      · simp [Matrix.conjTranspose_apply, e6WittU78, hk6, show k ≠ i from fun h => hi6 (h ▸ hk6)]
      · simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hj6, hk6]
    · by_cases hdiv : i.1 / 2 = j.1 / 2
      · let p0 : Fin 78 := ⟨2 * (i.1 / 2), by omega⟩; let p1 : Fin 78 := ⟨2 * (i.1 / 2) + 1, by omega⟩
        have hsub : ∑ k : Fin 78, e6WittU78ᴴ i k * e6WittU78 k j = e6WittU78ᴴ i p0 * e6WittU78 p0 j + e6WittU78ᴴ i p1 * e6WittU78 p1 j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin 78))) (fun k _ hk => by
            by_cases hk6 : k.1 < 6
            · simp [Matrix.conjTranspose_apply, e6WittU78, hk6, show k ≠ i from fun h => hi6 (h ▸ hk6)]
            · have hk' : k.1 / 2 ≠ i.1 / 2 := fun heq => hk (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hm : k.1 % 2 = 0
                · exact Or.inl (Fin.ext (by dsimp [p0]; omega))
                · exact Or.inr (Fin.ext (by dsimp [p1]; omega)))
              simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hk6, hk']),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [p0, p1] at this)]
        rw [hsub]
        have hp0 : ¬p0.1 < 6 ∧ p0.1 / 2 = i.1 / 2 ∧ p0.1 % 2 = 0 := ⟨by dsimp [p0]; omega, by dsimp [p0]; omega, by dsimp [p0]; omega⟩
        have hp1 : ¬p1.1 < 6 ∧ p1.1 / 2 = i.1 / 2 ∧ p1.1 % 2 = 1 := ⟨by dsimp [p1]; omega, by dsimp [p1]; omega, by dsimp [p1]; omega⟩
        by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0
        · have hij : i = j := Fin.ext (by omega); subst hij
          simp [Matrix.conjTranspose_apply, e6WittU78, hj6, hp0, hp1, hj0, star_e6R2]; ring_nf; simp [e6R2_sq, Complex.I_sq]; norm_num
        · have hij : i ≠ j := fun h => by subst h; exact hj0 hi0
          simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hj6, hp0, hp1, hdiv, hi0, hj0, hij, star_e6R2]; ring_nf; simp [e6R2_sq, Complex.I_sq]
        · have hij : i ≠ j := fun h => by subst h; exact hi0 hj0
          simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hj6, hp0, hp1, hdiv, hi0, hj0, hij, star_e6R2]; ring_nf; simp [e6R2_sq, Complex.I_sq]
        · have hij : i = j := Fin.ext (by omega); subst hij
          simp [Matrix.conjTranspose_apply, e6WittU78, hj6, hp0, hp1, hj0, star_e6R2]; ring_nf; simp [e6R2_sq, Complex.I_sq]; norm_num
      · rw [if_neg (fun h => hdiv (by rw [h]))]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk6 : k.1 < 6
        · simp [Matrix.conjTranspose_apply, e6WittU78, hk6, show k ≠ i from fun h => hi6 (h ▸ hk6)]
        · by_cases hki : k.1 / 2 = i.1 / 2
          · simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hj6, hk6, hki, hdiv]
          · simp [Matrix.conjTranspose_apply, e6WittU78, hi6, hk6, hki]

lemma e6WittU78_mul_conjTranspose : e6WittU78 * e6WittU78ᴴ = 1 := mul_eq_one_comm.mp e6WittU78_conjTranspose_mul

/-- Unitary `CompactE6` and `*-`preserving `E6C` adjoint representations in the `e6WittU78` basis. -/
def e6StdMat78 (g : CompactE6) : Mat78C := e6WittU78ᴴ * (e6AdO78 g).1.map Complex.ofReal * e6WittU78
def e6StdLie78 (Z : E6C) : Mat78C := e6WittU78ᴴ * e6AdMatC Z * e6WittU78

lemma e6StdMat78_one : e6StdMat78 1 = 1 := by
  rw [e6StdMat78, map_one]; change e6WittU78ᴴ * (1 : Mat78R).map Complex.ofReal * e6WittU78 = 1
  rw [show (1 : Mat78R).map Complex.ofReal = (1 : Mat78C) from Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    Matrix.mul_one, e6WittU78_conjTranspose_mul]
lemma e6StdMat78_mul (g h : CompactE6) : e6StdMat78 (g * h) = e6StdMat78 g * e6StdMat78 h := by
  have hm : ((e6AdO78 (g * h)).1).map Complex.ofReal = (e6AdO78 g).1.map Complex.ofReal * (e6AdO78 h).1.map Complex.ofReal := by
    rw [map_mul]; exact Matrix.ext fun i j => Complex.ofRealHom.map_matrix_mul _ _ i j
  rw [e6StdMat78, hm, ← conjU_mul e6WittU78_mul_conjTranspose]; rfl
lemma e6StdMat78_conjTranspose_mul (g : CompactE6) : (e6StdMat78 g)ᴴ * e6StdMat78 g = 1 := by
  have hgt : ((e6AdO78 g).1.map Complex.ofReal)ᴴ * (e6AdO78 g).1.map Complex.ofReal = 1 := by
    have horth : (e6AdO78 g).1ᵀ * (e6AdO78 g).1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using (e6AdO78 g).2.1
    rw [show ((e6AdO78 g).1.map Complex.ofReal)ᴴ = (e6AdO78 g).1ᵀ.map Complex.ofReal from Matrix.ext fun i j => by simp,
      show (e6AdO78 g).1ᵀ.map Complex.ofReal * (e6AdO78 g).1.map Complex.ofReal = ((e6AdO78 g).1ᵀ * (e6AdO78 g).1).map Complex.ofReal from
        Matrix.ext fun i j => (Complex.ofRealHom.map_matrix_mul _ _ i j).symm, horth]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  exact conjU_unitary e6WittU78_conjTranspose_mul e6WittU78_mul_conjTranspose hgt
lemma e6StdLie78_add (Z W : E6C) : e6StdLie78 (Z + W) = e6StdLie78 Z + e6StdLie78 W := by
  simp only [e6StdLie78, e6AdMatC_add, Matrix.mul_add, Matrix.add_mul]
lemma e6StdLie78_smul (c : ℂ) (Z : E6C) : e6StdLie78 (c • Z) = c • e6StdLie78 Z := by
  simp only [e6StdLie78, e6AdMatC_smul, Matrix.mul_smul, Matrix.smul_mul]
lemma e6StdLie78_conjTranspose (Z : E6C) : (e6StdLie78 Z)ᴴ = e6StdLie78 (e6ConjTranspose Z) := by
  simp only [e6StdLie78, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, e6AdMatC_conjTranspose, Matrix.mul_assoc]
lemma e6StdLie78_bracket (Z W : E6C) : e6StdLie78 ⁅Z, W⁆ = e6StdLie78 Z * e6StdLie78 W - e6StdLie78 W * e6StdLie78 Z := by
  rw [e6StdLie78, e6AdMatC_bracket, Matrix.mul_sub, Matrix.sub_mul, ← conjU_mul e6WittU78_mul_conjTranspose,
    ← conjU_mul e6WittU78_mul_conjTranspose]; rfl

/-! ### 3. Exact 78 Adjoint Weights (`6` Zeros + `72` Roots) and Diagonalization on `ℂ⁷⁸` -/

def e6PairDiff6 (M : Fin 3 → Fin 6 → ℤ) (k : Fin 6) (m : Fin 6) : ℤ :=
  let s : ℤ := if k.1 % 2 = 0 then 1 else -1
  match k.1 / 2 with
  | 0 => s * (M 0 m - M 1 m)
  | 1 => s * (M 0 m - M 2 m)
  | _ => s * (M 1 m - M 2 m)

def e6RootDiff6 (idx : Fin 78) (m : Fin 6) : ℤ :=
  match e6Idx78.symm idx with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl k) => e6PairDiff6 e6TriA6 k m
  | Sum.inr (Sum.inr (Sum.inl k)) => e6PairDiff6 e6TriB6 k m
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => e6PairDiff6 e6TriC6 k m
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, p)))) =>
    (if p = 0 then (1 : ℤ) else -1) * (e6TriA6 j m + e6TriB6 k m + e6TriC6 l m)

def e6Wt78Int (idx : Fin 78) : Fin 6 → ℤ := e6ToC fun m => e6RootDiff6 idx m / 3
def e6Wt78 (idx : Fin 78) : Fin 6 → ℝ := e6LatVecR (e6Wt78Int idx)

private lemma e6RootDiff6_toU (idx : Fin 78) (m : Fin 6) :
    3 * e6ToU (e6Wt78Int idx) m = e6RootDiff6 idx m := by
  have h1 : ∀ k : Fin 6, ∀ r : Fin 6, 3 * e6ToU (e6ToC fun n => e6PairDiff6 e6TriA6 k n / 3) r = e6PairDiff6 e6TriA6 k r := by decide
  have h2 : ∀ k : Fin 6, ∀ r : Fin 6, 3 * e6ToU (e6ToC fun n => e6PairDiff6 e6TriB6 k n / 3) r = e6PairDiff6 e6TriB6 k r := by decide
  have h3 : ∀ k : Fin 6, ∀ r : Fin 6, 3 * e6ToU (e6ToC fun n => e6PairDiff6 e6TriC6 k n / 3) r = e6PairDiff6 e6TriC6 k r := by decide
  have h4 : ∀ j k l : Fin 3, ∀ p : Fin 2, ∀ r : Fin 6,
      3 * e6ToU (e6ToC fun n => ((if p = 0 then (1 : ℤ) else -1) * (e6TriA6 j n + e6TriB6 k n + e6TriC6 l n)) / 3) r =
        (if p = 0 then (1 : ℤ) else -1) * (e6TriA6 j r + e6TriB6 k r + e6TriC6 l r) := by decide
  unfold e6Wt78Int e6RootDiff6
  cases e6Idx78.symm idx with
  | inl _ => dsimp only; fin_cases m <;> decide
  | inr s => cases s with
    | inl k => exact h1 k m
    | inr s2 => cases s2 with
      | inl k => exact h2 k m
      | inr s3 => cases s3 with
        | inl k => exact h3 k m
        | inr p => rcases p with ⟨j, k, l, q⟩; exact h4 j k l q m

private lemma e6Wt78_dot_eq (idx : Fin 78) (φ : Fin 6 → ℝ) :
    dotProduct (e6Wt78 idx) φ =
      let v := e6CartanToV φ
      match e6Idx78.symm idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl k) => (if k.1 % 2 = 0 then (1 : ℝ) else -1) *
          (match k.1 / 2 with | 0 => e6TriA v 0 - e6TriA v 1 | 1 => e6TriA v 0 - e6TriA v 2 | _ => e6TriA v 1 - e6TriA v 2)
      | Sum.inr (Sum.inr (Sum.inl k)) => (if k.1 % 2 = 0 then (1 : ℝ) else -1) *
          (match k.1 / 2 with | 0 => e6TriB v 0 - e6TriB v 1 | 1 => e6TriB v 0 - e6TriB v 2 | _ => e6TriB v 1 - e6TriB v 2)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => (if k.1 % 2 = 0 then (1 : ℝ) else -1) *
          (match k.1 / 2 with | 0 => e6TriC v 0 - e6TriC v 1 | 1 => e6TriC v 0 - e6TriC v 2 | _ => e6TriC v 1 - e6TriC v 2)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, p)))) =>
          (if p = 0 then (1 : ℝ) else -1) * (e6TriA v j + e6TriB v k + e6TriC v l) := by
  rw [e6Wt78, dotProduct_e6LatVecR_eq_half_u]
  have hu (m : Fin 6) : (e6ToU (e6Wt78Int idx) m : ℝ) = (e6RootDiff6 idx m : ℝ) / 3 := by
    have hR : (3 : ℝ) * (e6ToU (e6Wt78Int idx) m : ℝ) = (e6RootDiff6 idx m : ℝ) := by exact_mod_cast e6RootDiff6_toU idx m
    linarith
  simp_rw [hu]; unfold e6RootDiff6
  cases e6Idx78.symm idx with
  | inl _ => simp
  | inr s => cases s with
    | inl k => fin_cases k <;> (simp [e6PairDiff6, e6TriA_eq_sum6, Fin.sum_univ_six]; ring)
    | inr s2 => cases s2 with
      | inl k => fin_cases k <;> (simp [e6PairDiff6, e6TriB_eq_sum6, Fin.sum_univ_six]; ring)
      | inr s3 => cases s3 with
        | inl k => fin_cases k <;> (simp [e6PairDiff6, e6TriC_eq_sum6, Fin.sum_univ_six]; ring)
        | inr p => rcases p with ⟨j, k, l, q⟩; fin_cases q <;> (simp [e6TriA_eq_sum6, e6TriB_eq_sum6, e6TriC_eq_sum6, Fin.sum_univ_six]; ring)

private lemma e6Idx78_parity (p : Fin 3 × Fin 3 × Fin 3 × Fin 2) :
    (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))).1 =
      24 + 18 * p.1.1 + 6 * p.2.1.1 + 2 * p.2.2.1.1 + p.2.2.2.1 := by
  rcases p with ⟨j, k, l, m⟩; revert j k l m; decide

private lemma rot6_entry (d : Fin 3 → ℝ) (base : ℕ) (hb : base = 6 ∨ base = 12 ∨ base = 18)
    (i j : Fin 78) (ki : Fin 6) (hi_eq : i.1 = base + ki.1) :
    (![-(d 0 - d 1) * (if j.1 = base + (1 : Fin 6).1 then (1 : ℝ) else 0), (d 0 - d 1) * (if j.1 = base + (0 : Fin 6).1 then 1 else 0),
       -(d 0 - d 2) * (if j.1 = base + (3 : Fin 6).1 then 1 else 0), (d 0 - d 2) * (if j.1 = base + (2 : Fin 6).1 then 1 else 0),
       -(d 1 - d 2) * (if j.1 = base + (5 : Fin 6).1 then 1 else 0), (d 1 - d 2) * (if j.1 = base + (4 : Fin 6).1 then 1 else 0)] : Fin 6 → ℝ) ki =
      if i.1 < 6 ∨ j.1 < 6 then 0
      else if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -((if ki.1 % 2 = 0 then (1 : ℝ) else -1) *
          (match ki.1 / 2 with | 0 => d 0 - d 1 | 1 => d 0 - d 2 | _ => d 1 - d 2))
        else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then
          (if (j.1 - base) % 2 = 0 then (1 : ℝ) else -1) *
            (match (j.1 - base) / 2 with | 0 => d 0 - d 1 | 1 => d 0 - d 2 | _ => d 1 - d 2)
        else 0
      else 0 := by
  rcases hb with rfl | rfl | rfl <;> fin_cases ki <;> simp [hi_eq] <;> split_ifs <;> first | omega | simp_all

private lemma e6AdOpMat_ofCartan_apply (φ : Fin 6 → ℝ) (i j : Fin 78) :
    e6AdOpMat (e6OfCartan φ) i j =
      if i.1 < 6 ∨ j.1 < 6 then 0
      else if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -dotProduct (e6Wt78 i) φ
        else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then dotProduct (e6Wt78 j) φ
        else 0
      else 0 := by
  rw [e6AdOpMat, Matrix.of_apply, e6Bracket78_ofCartan, e6Wt78_dot_eq i φ, e6Wt78_dot_eq j φ]
  have hval (a : Fin 78) : (e6Idx78 (e6Idx78.symm a)).1 = a.1 := congrArg Fin.val (e6Idx78.apply_symm_apply a)
  unfold e6CartanAdVec
  cases hi : e6Idx78.symm i with
  | inl k => simp [show i.1 < 6 by rw [← hval i, hi]; exact k.2]
  | inr si => cases si with
    | inl ki =>
      have hi_eq : i.1 = 6 + ki.1 := by rw [← hval i, hi]; rfl
      have hc (m : Fin 6) : (Pi.single j (1 : ℝ) : Vec78R) (e6Idx78 (Sum.inr (Sum.inl m))) = if j.1 = 6 + m.1 then 1 else 0 := by simp only [Pi.single_apply, Fin.ext_iff, eq_comm]; rfl
      simp only [e6CoordU1, hc] at *; rw [rot6_entry _ 6 (Or.inl rfl) i j ki hi_eq]; split_ifs <;> try rfl
      all_goals (rw [show e6Idx78.symm j = Sum.inr (Sum.inl ⟨j.1 - 6, by omega⟩) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 6 + (j.1 - 6); omega))]; simp_all)
    | inr si2 => cases si2 with
      | inl ki =>
        have hi_eq : i.1 = 12 + ki.1 := by rw [← hval i, hi]; rfl
        have hc (m : Fin 6) : (Pi.single j (1 : ℝ) : Vec78R) (e6Idx78 (Sum.inr (Sum.inr (Sum.inl m)))) = if j.1 = 12 + m.1 then 1 else 0 := by simp only [Pi.single_apply, Fin.ext_iff, eq_comm]; rfl
        simp only [e6CoordU2, hc] at *; rw [rot6_entry _ 12 (Or.inr (Or.inl rfl)) i j ki hi_eq]; split_ifs <;> try rfl
        all_goals (rw [show e6Idx78.symm j = Sum.inr (Sum.inr (Sum.inl ⟨j.1 - 12, by omega⟩)) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 12 + (j.1 - 12); omega))]; simp_all)
      | inr si3 => cases si3 with
        | inl ki =>
          have hi_eq : i.1 = 18 + ki.1 := by rw [← hval i, hi]; rfl
          have hc (m : Fin 6) : (Pi.single j (1 : ℝ) : Vec78R) (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))) = if j.1 = 18 + m.1 then 1 else 0 := by simp only [Pi.single_apply, Fin.ext_iff, eq_comm]; rfl
          simp only [e6CoordU3, hc] at *; rw [rot6_entry _ 18 (Or.inr (Or.inr rfl)) i j ki hi_eq]; split_ifs <;> try rfl
          all_goals (rw [show e6Idx78.symm j = Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j.1 - 18, by omega⟩))) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 18 + (j.1 - 18); omega))]; simp_all)
        | inr pi =>
          rcases pi with ⟨a, b, c, m⟩
          have hi_eq : i.1 = 24 + 18 * a.1 + 6 * b.1 + 2 * c.1 + m.1 := by rw [← hval i, hi, e6Idx78_parity]
          have hi6 : ¬i.1 < 6 := by omega
          by_cases hj24 : j.1 < 24
          · have hne : ∀ q, e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, q))))) ≠ j := fun q h => by
              have := congrArg Fin.val h; rw [e6Idx78_parity] at this; dsimp only at this; omega
            by_cases hj6 : j.1 < 6 <;> fin_cases m <;> simp [hi6, hj6, show i.1 / 2 ≠ j.1 / 2 by omega, hne]
          · have hj6 : ¬j.1 < 6 := by omega
            cases hj : e6Idx78.symm j with
            | inl kj => exfalso; exact hj24 (by rw [← hval j, hj]; exact lt_trans kj.2 (by norm_num))
            | inr sj => cases sj with
              | inl kj => exfalso; exact hj24 (by rw [← hval j, hj]; change 6 + kj.1 < 24; omega)
              | inr sj2 => cases sj2 with
                | inl kj => exfalso; exact hj24 (by rw [← hval j, hj]; change 12 + kj.1 < 24; omega)
                | inr sj3 => cases sj3 with
                  | inl kj => exfalso; exact hj24 (by rw [← hval j, hj]; change 18 + kj.1 < 24; omega)
                  | inr pj =>
                    rcases pj with ⟨a', b', c', m'⟩
                    have hj_eq : j.1 = 24 + 18 * a'.1 + 6 * b'.1 + 2 * c'.1 + m'.1 := by rw [← hval j, hj, e6Idx78_parity]
                    by_cases hdiv : i.1 / 2 = j.1 / 2
                    · obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' := ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
                      have heq_fn (q : Fin 2) : (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, q))))) = j) ↔ q = m' := by
                        rw [← e6Idx78.symm.injective.eq_iff, Equiv.symm_apply_apply, hj]; simp
                      have him : i.1 % 2 = m.1 := by omega
                      have hjm : j.1 % 2 = m'.1 := by omega
                      fin_cases m <;> fin_cases m' <;> simp [hi6, hj6, hdiv, him, hjm, Pi.single_apply, heq_fn]
                    · have hne : ∀ q, e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, q))))) ≠ j := fun q h => hdiv (by
                        have := congrArg Fin.val h; rw [e6Idx78_parity] at this; dsimp only at this; omega)
                      fin_cases m <;> simp [hi6, hj6, hdiv, hne]

private lemma e6Wt78_pair_neg (i j : Fin 78) (hi6 : ¬i.1 < 6) (hdiv : i.1 / 2 = j.1 / 2) (hi0 : i.1 % 2 = 0) (hj1 : j.1 % 2 = 1) (φ : Fin 6 → ℝ) :
    dotProduct (e6Wt78 j) φ = -dotProduct (e6Wt78 i) φ := by
  have hj_eq : j.1 = i.1 + 1 := by omega
  rw [e6Wt78_dot_eq j φ, e6Wt78_dot_eq i φ]
  have hval (a : Fin 78) : (e6Idx78 (e6Idx78.symm a)).1 = a.1 := congrArg Fin.val (e6Idx78.apply_symm_apply a)
  cases hi : e6Idx78.symm i with
  | inl k => exfalso; exact hi6 (by rw [← hval i, hi]; exact k.2)
  | inr si => cases si with
    | inl ki =>
      have hi_eq : i.1 = 6 + ki.1 := by rw [← hval i, hi]; rfl
      rw [show e6Idx78.symm j = Sum.inr (Sum.inl ⟨ki.1 + 1, by omega⟩) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 6 + (ki.1 + 1); omega))]
      fin_cases ki <;> simp at hi_eq hi0 ⊢ <;> omega
    | inr si2 => cases si2 with
      | inl ki =>
        have hi_eq : i.1 = 12 + ki.1 := by rw [← hval i, hi]; rfl
        rw [show e6Idx78.symm j = Sum.inr (Sum.inr (Sum.inl ⟨ki.1 + 1, by omega⟩)) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 12 + (ki.1 + 1); omega))]
        fin_cases ki <;> simp at hi_eq hi0 ⊢ <;> omega
      | inr si3 => cases si3 with
        | inl ki =>
          have hi_eq : i.1 = 18 + ki.1 := by rw [← hval i, hi]; rfl
          rw [show e6Idx78.symm j = Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨ki.1 + 1, by omega⟩))) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by change j.1 = 18 + (ki.1 + 1); omega))]
          fin_cases ki <;> simp at hi_eq hi0 ⊢ <;> omega
        | inr pi =>
          rcases pi with ⟨a, b, c, m⟩
          have hi_eq : i.1 = 24 + 18 * a.1 + 6 * b.1 + 2 * c.1 + m.1 := by rw [← hval i, hi, e6Idx78_parity]
          obtain rfl : m = 0 := Fin.ext (by omega)
          rw [show e6Idx78.symm j = Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1)))) from e6Idx78.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by rw [e6Idx78_parity]; dsimp only; omega))]; simp

/-- Exact diagonalization of `e6OfCartan`, `e6CartanH`, and `e6TorusAngle` on `ℂ⁷⁸`. -/
theorem e6StdLie78_ofCartan (φ : Fin 6 → ℝ) :
    e6StdLie78 (e6OfReal (e6OfCartan φ)) = Matrix.diagonal fun idx : Fin 78 => ((dotProduct (e6Wt78 idx) φ : ℝ) : ℂ) * Complex.I := by
  have hmap : e6AdMatC (e6OfReal (e6OfCartan φ)) = (e6AdOpMat (e6OfCartan φ)).map Complex.ofReal := by
    rw [e6AdMatC, e6Re_ofReal, e6Im_ofReal, show e6AdOpMat 0 = 0 by simpa using e6AdOpMat_smul 0 0,
      show (0 : Mat78R).map Complex.ofReal = 0 from Matrix.ext fun _ _ => by simp, smul_zero, add_zero]
  have hmul : (e6AdOpMat (e6OfCartan φ)).map Complex.ofReal * e6WittU78 =
      e6WittU78 * Matrix.diagonal fun idx : Fin 78 => ((dotProduct (e6Wt78 idx) φ : ℝ) : ℂ) * Complex.I := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hi6 : i.1 < 6
    · have h0L : ∑ k : Fin 78, ((e6AdOpMat (e6OfCartan φ)).map Complex.ofReal) i k * e6WittU78 k j = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [e6AdOpMat_ofCartan_apply, hi6]
      rw [h0L]; by_cases hij : i = j
      · subst hij; have hw0 : dotProduct (e6Wt78 i) φ = 0 := by
          rw [e6Wt78_dot_eq]; have hs : e6Idx78.symm i = Sum.inl ⟨i.1, hi6⟩ := by apply e6Idx78.injective; rw [Equiv.apply_symm_apply]; rfl
          rw [hs]
        simp [hw0]
      · simp [e6WittU78, hi6, hij]
    · by_cases hj6 : j.1 < 6
      · rw [show e6WittU78 i j = 0 by simp [e6WittU78, hi6, hj6], zero_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk6 : k.1 < 6 <;> simp [e6AdOpMat_ofCartan_apply, e6WittU78, hi6, hj6, hk6]
      · by_cases hdiv : i.1 / 2 = j.1 / 2
        · let p0 : Fin 78 := ⟨2 * (i.1 / 2), by omega⟩; let p1 : Fin 78 := ⟨2 * (i.1 / 2) + 1, by omega⟩
          have hsub : ∑ k : Fin 78, ((e6AdOpMat (e6OfCartan φ)).map Complex.ofReal) i k * e6WittU78 k j =
              (e6AdOpMat (e6OfCartan φ) i p0 : ℂ) * e6WittU78 p0 j + (e6AdOpMat (e6OfCartan φ) i p1 : ℂ) * e6WittU78 p1 j := by
            rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin 78))) (fun k _ hk => by
              have hk' : k.1 / 2 ≠ i.1 / 2 := fun heq => hk (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hm : k.1 % 2 = 0
                · exact Or.inl (Fin.ext (by dsimp [p0]; omega))
                · exact Or.inr (Fin.ext (by dsimp [p1]; omega)))
              simp [e6AdOpMat_ofCartan_apply, hi6, Ne.symm hk']),
              Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [p0, p1] at this)]; rfl
          rw [hsub]
          have hp0 : ¬p0.1 < 6 ∧ p0.1 / 2 = i.1 / 2 ∧ p0.1 % 2 = 0 := ⟨by dsimp [p0]; omega, by dsimp [p0]; omega, by dsimp [p0]; omega⟩
          have hp1 : ¬p1.1 < 6 ∧ p1.1 / 2 = i.1 / 2 ∧ p1.1 % 2 = 1 := ⟨by dsimp [p1]; omega, by dsimp [p1]; omega, by dsimp [p1]; omega⟩
          by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0
          · have hij : i = j := Fin.ext (by omega); subst hij
            simp [e6AdOpMat_ofCartan_apply, e6WittU78, hi6, hp0, hp1, hi0]; ring
          · have hj1 : j.1 % 2 = 1 := by omega
            have hneg := e6Wt78_pair_neg i j hi6 hdiv hi0 hj1 φ
            simp [e6AdOpMat_ofCartan_apply, e6WittU78, hi6, hj6, hp0, hp1, hdiv, hi0, hj0, hneg]; ring
          · have hi1 : i.1 % 2 = 1 := by omega
            have hp0j : p0 = j := Fin.ext (by dsimp [p0]; omega)
            simp [e6AdOpMat_ofCartan_apply, e6WittU78, hi6, hj6, hp1, hdiv, hj0, hi1, hp0j]; ring_nf; simp [Complex.I_sq]
          · have hi1 : i.1 % 2 = 1 := by omega
            have hj1 : j.1 % 2 = 1 := by omega
            have hneg := e6Wt78_pair_neg p0 j hp0.1 (hp0.2.1.trans hdiv) hp0.2.2 hj1 φ
            simp [e6AdOpMat_ofCartan_apply, e6WittU78, hi6, hj6, hp0, hp1, hdiv, hj0, hi1, hneg]; ring_nf; simp [Complex.I_sq]
        · rw [show e6WittU78 i j = 0 by simp [e6WittU78, hi6, hj6, hdiv], zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : i.1 / 2 = k.1 / 2
          · have hk6 : ¬k.1 < 6 := by omega
            rw [show e6WittU78 k j = 0 by simp [e6WittU78, hk6, hj6, show k.1 / 2 ≠ j.1 / 2 by omega], mul_zero]
          · simp [e6AdOpMat_ofCartan_apply, hi6, hk]
  rw [e6StdLie78, hmap, Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, e6WittU78_conjTranspose_mul, Matrix.one_mul]

theorem e6StdLie78_cartanH (v : Fin 6 → ℂ) :
    e6StdLie78 (e6CartanH v) = Matrix.diagonal fun idx : Fin 78 => dotProduct (e6LatVec (e6Wt78Int idx)) v := by
  rw [e6CartanH, e6OfCartanC, e6StdLie78_smul, e6StdLie78_add, e6StdLie78_smul, e6StdLie78_ofCartan, e6StdLie78_ofCartan]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct,
      e6Wt78, e6LatVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by apply Complex.ext <;> simp
  · simp [h]

/-- Entrywise time derivative of `e6StdMat78 (e6Exp X t)` via a single finite-dimensional CLM. -/
theorem hasDerivAt_e6StdMat78_exp (X : E6LieAlg) (i j : Fin 78) (s : ℝ) :
    HasDerivAt (fun t : ℝ => e6StdMat78 (e6Exp X t) i j)
      ((e6StdLie78 (e6OfReal X) * e6StdMat78 (e6Exp X s)) i j) s := by
  let A : Vec78R →L[ℝ] Vec78R := adCLMOf e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right (e6CoordEquiv X)
  let L : (Vec78R →L[ℝ] Vec78R) →ₗ[ℝ] ℂ :=
    { toFun := fun T => ∑ l : Fin 78, ∑ k : Fin 78, e6WittU78ᴴ i k * ((T (Pi.single l 1) k : ℝ) : ℂ) * e6WittU78 l j
      map_add' := fun T₁ T₂ => by
        simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r T => by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring }
  have hLval (t : ℝ) : e6StdMat78 (e6Exp X t) i j = L (NormedSpace.exp (t • A)) := by
    have hAd (l k : Fin 78) : (NormedSpace.exp (t • A) (Pi.single l 1)) k = (e6AdO78 (e6Exp X t)).1 k l := by
      rw [← e6AdO78_e6Exp_eq_exp_ad X t (Pi.single l 1), Matrix.mulVec_single_one]; rfl
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hAd, e6StdMat78, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  simp_rw [hLval]
  refine (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)).congr_deriv ?_
  have hcomp (l k : Fin 78) : ((A * NormedSpace.exp (s • A)) (Pi.single l 1)) k =
      (e6AdOpMat X * (e6AdO78 (e6Exp X s)).1) k l := by
    change (A (NormedSpace.exp (s • A) (Pi.single l 1))) k = _
    rw [show ∀ v, A v = e6AdOpMat X *ᵥ v from fun v => (e6AdOpMat_mulVec X v).symm,
      ← e6AdO78_e6Exp_eq_exp_ad X s (Pi.single l 1), Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  have hmap : e6AdMatC (e6OfReal X) = (e6AdOpMat X).map Complex.ofReal := by
    rw [e6AdMatC, e6Re_ofReal, e6Im_ofReal, show e6AdOpMat 0 = 0 by simpa using e6AdOpMat_smul 0 0,
      show (0 : Mat78R).map Complex.ofReal = 0 from Matrix.ext fun _ _ => by simp, smul_zero, add_zero]
  have hmat : e6WittU78ᴴ * (e6AdOpMat X * (e6AdO78 (e6Exp X s)).1).map Complex.ofReal * e6WittU78 =
      e6StdLie78 (e6OfReal X) * e6StdMat78 (e6Exp X s) := by
    rw [show (e6AdOpMat X * (e6AdO78 (e6Exp X s)).1).map Complex.ofReal =
        (e6AdOpMat X).map Complex.ofReal * (e6AdO78 (e6Exp X s)).1.map Complex.ofReal from
      Matrix.ext fun a b => Complex.ofRealHom.map_matrix_mul _ _ a b]
    simp only [e6StdLie78, e6StdMat78, hmap, Matrix.mul_assoc]
    rw [show e6WittU78 * (e6WittU78ᴴ * ((e6AdO78 (e6Exp X s)).1.map Complex.ofReal * e6WittU78)) =
        (e6AdO78 (e6Exp X s)).1.map Complex.ofReal * e6WittU78 by
      rw [← Matrix.mul_assoc, e6WittU78_mul_conjTranspose, Matrix.one_mul]]
  have hij := congrFun (congrFun hmat i) j
  simpa only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk,
    hcomp, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul] using hij

theorem e6StdMat78_torusAngle (θ : Fin 6 → ℝ) :
    e6StdMat78 (e6TorusAngle θ) = Matrix.diagonal fun idx : Fin 78 =>
      Complex.exp (((dotProduct (e6Wt78 idx) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
  let φ : Fin 6 → ℝ := e6AngleToCartan θ
  let F (t : ℝ) : Mat78C := e6StdMat78 (e6Exp (e6OfCartan φ) t)
  let D : Fin 78 → ℂ := fun idx => ((dotProduct (e6Wt78 idx) φ : ℝ) : ℂ) * Complex.I
  have h1 : F 1 = Matrix.diagonal fun idx => Complex.exp (D idx) := by
    ext i j
    let g (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * D i) * F t i j
    have hgd (s : ℝ) : HasDerivAt g 0 s := by
      have he : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * D i)) (-D i * Complex.exp (-(s : ℂ) * D i)) s := by
        simpa [mul_comm] using (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).fun_neg).mul_const (D i) :
          HasDerivAt (fun t : ℝ => -(t : ℂ) * D i) (-D i) s).cexp
      have hFd : HasDerivAt (fun t : ℝ => F t i j) (D i * F s i j) s := by
        simpa only [F, e6StdLie78_ofCartan, Matrix.diagonal_mul, D] using hasDerivAt_e6StdMat78_exp (e6OfCartan φ) i j s
      exact (he.mul hFd).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) 1 0
    have hF0 : F 0 i j = if i = j then 1 else 0 := by simp [F, e6Exp_zero, e6StdMat78_one, Matrix.one_apply]
    simp only [g, Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul, hF0] at hconst
    have hres := congrArg (Complex.exp (D i) * ·) hconst
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hres
    simpa [Matrix.diagonal_apply] using hres
  have ht : e6Exp (e6OfCartan φ) 1 = e6TorusAngle θ := by
    rw [e6Exp_ofCartan_one_eq_torusAngle]; simp [φ, e6CartanToAngle_e6AngleToCartan]
  simpa [F, D, ht] using h1

end
end EverythingIsALie.CompactLie.E6Haar
