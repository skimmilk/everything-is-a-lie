/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.ComplexRootSystemBase
import EverythingIsALie.CompactLie.E8.WeylDenom

/-!
# 248-Dimensional Unitary Witt Diagonalization of `𝔢₈(ℂ)` and `CompactE8`

Constructs the explicit unitary `248 × 248` Witt change-of-basis matrix `e8WittU248`
(`I₈ ⊕ 120 · U₂`) on `ℂ²⁴⁸` via `e8IdxEquiv248 : Fin 8 ⊕ (E8PosRoot ⊕ E8PosRoot) ≃ Fin 248`,
and proves:
1. Unitarity `e8WittU248ᴴ * e8WittU248 = 1` and `e8WittU248 * e8WittU248ᴴ = 1`.
2. Unitary group representation `e8StdMat248` of `CompactE8` and `*-`preserving complex Lie
   representation `e8StdLie248` of `E8C` on `ℂ²⁴⁸`.
3. Simultaneous exact diagonalization of `e8OfCartan φ`, `e8CartanH v`, `e8TorusRaw φ`, and
   `e8Torus θ` with the exact 248 adjoint weights `e8Wt248` / `e8Wt248Int` (`0` × 8 plus all
   `240` `E₈` roots).
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.CompactLie.E8Group hiding E8C
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Explicit Unitary Witt Matrix `e8WittU248` (`I₈ ⊕ 120 · U₂`) -/

def e8S2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
def e8R2 : ℂ := e8S2⁻¹

private lemma sqrt2_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma e8R2_mul_e8R2 : e8R2 * e8R2 = (2 : ℂ)⁻¹ := by
  have hs : e8S2 * e8S2 = 2 := by rw [e8S2, ← Complex.ofReal_mul, sqrt2_mul_self]; norm_num
  rw [e8R2, ← mul_inv, hs]
lemma star_e8R2 : star e8R2 = e8R2 := by simp [e8R2, e8S2, ← Complex.ofReal_inv]

/-- Explicit `248 × 248` unitary Witt change-of-basis matrix (`I₈ ⊕ 120 · U₂`). -/
def e8WittU248 : Mat248C := Matrix.of fun i j =>
  match e8IdxEquiv248.symm i, e8IdxEquiv248.symm j with
  | Sum.inl a, Sum.inl b => if a = b then 1 else 0
  | Sum.inr (Sum.inl r), Sum.inr (Sum.inl s) => if r = s then e8R2 else 0
  | Sum.inr (Sum.inl r), Sum.inr (Sum.inr s) => if r = s then e8R2 else 0
  | Sum.inr (Sum.inr r), Sum.inr (Sum.inl s) => if r = s then -Complex.I * e8R2 else 0
  | Sum.inr (Sum.inr r), Sum.inr (Sum.inr s) => if r = s then Complex.I * e8R2 else 0
  | _, _ => 0

private lemma e8WittU248_apply_inl (a : Fin 8) (j : Fin 248) :
    e8WittU248 (e8IdxEquiv248 (Sum.inl a)) j =
      match e8IdxEquiv248.symm j with | Sum.inl b => if a = b then 1 else 0 | _ => 0 := by
  simp only [e8WittU248, Matrix.of_apply, Equiv.symm_apply_apply]
  cases e8IdxEquiv248.symm j with | inl _ => rfl | inr q => cases q <;> rfl

private lemma e8WittU248_apply_U (r : E8PosRoot) (j : Fin 248) :
    e8WittU248 (e8IdxEquiv248 (Sum.inr (Sum.inl r))) j =
      match e8IdxEquiv248.symm j with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl s) => if r = s then e8R2 else 0
      | Sum.inr (Sum.inr s) => if r = s then e8R2 else 0 := by
  simp only [e8WittU248, Matrix.of_apply, Equiv.symm_apply_apply]
  cases e8IdxEquiv248.symm j with | inl _ => rfl | inr q => cases q <;> rfl

private lemma e8WittU248_apply_V (r : E8PosRoot) (j : Fin 248) :
    e8WittU248 (e8IdxEquiv248 (Sum.inr (Sum.inr r))) j =
      match e8IdxEquiv248.symm j with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl s) => if r = s then -Complex.I * e8R2 else 0
      | Sum.inr (Sum.inr s) => if r = s then Complex.I * e8R2 else 0 := by
  simp only [e8WittU248, Matrix.of_apply, Equiv.symm_apply_apply]
  cases e8IdxEquiv248.symm j with | inl _ => rfl | inr q => cases q <;> rfl

theorem e8WittU248_conjTranspose_mul : e8WittU248ᴴ * e8WittU248 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e8IdxEquiv248]
  simp only [Fintype.sum_sum_type, Matrix.conjTranspose_apply, e8WittU248_apply_inl,
    e8WittU248_apply_U, e8WittU248_apply_V]
  have hij : e8IdxEquiv248.symm i = e8IdxEquiv248.symm j ↔ i = j := e8IdxEquiv248.symm.injective.eq_iff
  have h1 : e8R2 * e8R2 + Complex.I * e8R2 * (-(Complex.I * e8R2)) = 1 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc e8R2 * e8R2 + Complex.I * e8R2 * (-(Complex.I * e8R2))
        = (e8R2 * e8R2) * (1 - (Complex.I * Complex.I)) := by ring
      _ = (2 : ℂ)⁻¹ * (1 - (-1)) := by rw [e8R2_mul_e8R2, hI]
      _ = 1 := by norm_num
  have h2 : e8R2 * e8R2 + Complex.I * e8R2 * (Complex.I * e8R2) = 0 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc e8R2 * e8R2 + Complex.I * e8R2 * (Complex.I * e8R2)
        = (e8R2 * e8R2) * (1 + (Complex.I * Complex.I)) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + (-1)) := by rw [e8R2_mul_e8R2, hI]
      _ = 0 := by norm_num
  cases hi : e8IdxEquiv248.symm i with
  | inl a => cases hj : e8IdxEquiv248.symm j with
    | inl b =>
      simp only [← hij, hi, hj, Sum.inl.injEq, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    | inr s => cases s <;> simp [← hij, hi, hj]
  | inr r => cases r with
    | inl r => cases hj : e8IdxEquiv248.symm j with
      | inl b => simp [← hij, hi, hj]
      | inr s => cases s with
        | inl s =>
          simp only [← hij, hi, hj, Sum.inr.injEq, Sum.inl.injEq, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
          by_cases hrs : r = s
          · subst hrs; simp [star_e8R2]; linear_combination h1
          · simp [hrs]
        | inr s =>
          simp only [← hij, hi, hj, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
          by_cases hrs : r = s
          · subst hrs; simp [star_e8R2, h2]
          · simp [hrs]
    | inr r => cases hj : e8IdxEquiv248.symm j with
      | inl b => simp [← hij, hi, hj]
      | inr s => cases s with
        | inl s =>
          simp only [← hij, hi, hj, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
          by_cases hrs : r = s
          · subst hrs; simp [star_e8R2]; linear_combination h2
          · simp [hrs]
        | inr s =>
          simp only [← hij, hi, hj, Sum.inr.injEq, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single r (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
          by_cases hrs : r = s
          · subst hrs; simp [star_e8R2]; linear_combination h1
          · simp [hrs]

theorem e8WittU248_mul_conjTranspose : e8WittU248 * e8WittU248ᴴ = 1 :=
  mul_eq_one_comm.mp e8WittU248_conjTranspose_mul

/-! ### 2. Exact 248 Adjoint Weights, Group/Lie Representations, and Diagonalization -/

/-- Exact 248 adjoint weights in Euclidean Cartan coordinates (`0` × 8 plus `±α_r` for 120 positive roots). -/
def e8Wt248 (idx : Fin 248) : Fin 8 → ℝ :=
  match e8IdxEquiv248.symm idx with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl r) => halfVec ℝ r.1.1
  | Sum.inr (Sum.inr r) => -halfVec ℝ r.1.1

/-- Exact 248 adjoint weights in Bourbaki fundamental-weight lattice coordinates `P(E₈) ≅ ℤ⁸`. -/
def e8Wt248Int (idx : Fin 248) : Fin 8 → ℤ :=
  match e8IdxEquiv248.symm idx with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl r) => CompactE8.e8Cartan *ᵥ e8CoordsZ r.1.1
  | Sum.inr (Sum.inr r) => -(CompactE8.e8Cartan *ᵥ e8CoordsZ r.1.1)

/-- Unitary `248 × 248` representation of `CompactE8` and `*-`preserving representation of `E8C`. -/
def e8StdMat248 (g : CompactE8) : Mat248C := e8WittU248ᴴ * g.1.1.map Complex.ofReal * e8WittU248
def e8StdLie248 (Z : E8C) : Mat248C := e8WittU248ᴴ * Z.1 * e8WittU248

lemma e8StdMat248_one : e8StdMat248 1 = 1 := by
  change e8WittU248ᴴ * (1 : Mat248R).map Complex.ofReal * e8WittU248 = 1
  rw [show (1 : Mat248R).map Complex.ofReal = (1 : Mat248C) from Matrix.ext fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h], Matrix.mul_one, e8WittU248_conjTranspose_mul]

lemma e8StdMat248_mul (g h : CompactE8) : e8StdMat248 (g * h) = e8StdMat248 g * e8StdMat248 h := by
  have hm : (g.1.1 * h.1.1).map Complex.ofReal = g.1.1.map Complex.ofReal * h.1.1.map Complex.ofReal :=
    Matrix.ext fun i j => Complex.ofRealHom.map_matrix_mul _ _ i j
  calc e8StdMat248 (g * h)
      = e8WittU248ᴴ * (g.1.1.map Complex.ofReal * 1 * h.1.1.map Complex.ofReal) * e8WittU248 := by
          change e8WittU248ᴴ * (g.1.1 * h.1.1).map Complex.ofReal * e8WittU248 = _; rw [hm, Matrix.mul_one]
    _ = e8StdMat248 g * e8StdMat248 h := by rw [← e8WittU248_mul_conjTranspose]; simp only [e8StdMat248, Matrix.mul_assoc]

lemma e8StdMat248_conjTranspose_mul (g : CompactE8) : (e8StdMat248 g)ᴴ * e8StdMat248 g = 1 := by
  have hgt : (g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal = 1 := by
    rw [show (g.1.1.map Complex.ofReal)ᴴ = g.1.1ᵀ.map Complex.ofReal from Matrix.ext fun i j => by simp,
      show g.1.1ᵀ.map Complex.ofReal * g.1.1.map Complex.ofReal = (g.1.1ᵀ * g.1.1).map Complex.ofReal from
        Matrix.ext fun i j => (Complex.ofRealHom.map_matrix_mul _ _ i j).symm, orth_t_mul g.1]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc (e8StdMat248 g)ᴴ * e8StdMat248 g
      = e8WittU248ᴴ * (g.1.1.map Complex.ofReal)ᴴ * (e8WittU248 * e8WittU248ᴴ) * g.1.1.map Complex.ofReal * e8WittU248 := by
          simp only [e8StdMat248, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = e8WittU248ᴴ * ((g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal) * e8WittU248 := by
          rw [e8WittU248_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hgt, Matrix.mul_one, e8WittU248_conjTranspose_mul]

lemma e8StdLie248_add (Z W : E8C) : e8StdLie248 (Z + W) = e8StdLie248 Z + e8StdLie248 W := by
  change e8WittU248ᴴ * (Z.1 + W.1) * e8WittU248 = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl

lemma e8StdLie248_smul (c : ℂ) (Z : E8C) : e8StdLie248 (c • Z) = c • e8StdLie248 Z := by
  change e8WittU248ᴴ * (c • Z.1) * e8WittU248 = _; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma e8StdLie248_conjTranspose (Z : E8C) : (e8StdLie248 Z)ᴴ = e8StdLie248 (e8ConjTranspose Z) := by
  simp only [e8StdLie248, e8ConjTranspose_val, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma e8StdLie248_bracket (Z W : E8C) : e8StdLie248 ⁅Z, W⁆ = e8StdLie248 Z * e8StdLie248 W - e8StdLie248 W * e8StdLie248 Z := by
  have hm (A B : Mat248C) : (e8WittU248ᴴ * A * e8WittU248) * (e8WittU248ᴴ * B * e8WittU248) = e8WittU248ᴴ * (A * B) * e8WittU248 := by
    calc _ = e8WittU248ᴴ * A * (e8WittU248 * e8WittU248ᴴ) * B * e8WittU248 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e8WittU248_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  change e8WittU248ᴴ * (Z.1 * W.1 - W.1 * Z.1) * e8WittU248 = _
  rw [Matrix.mul_sub, Matrix.sub_mul, ← hm, ← hm]; rfl

private lemma e8AdMat_ofCartan_apply (φ : Fin 8 → ℝ) (i k : Fin 248) :
    e8AdMat (e8OfCartan φ) i k =
      match e8IdxEquiv248.symm i, e8IdxEquiv248.symm k with
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inr s) => if r = s then -(dotProduct (halfVec ℝ r.1.1) φ) else 0
      | Sum.inr (Sum.inr r), Sum.inr (Sum.inl s) => if r = s then dotProduct (halfVec ℝ r.1.1) φ else 0
      | _, _ => 0 := by
  change e8Bracket (e8OfCartan φ) (Pi.single k 1) i = _
  rw [e8Bracket_ofCartan]
  simp only [e8MkVec, e8UPart, e8VPart, Pi.zero_apply]
  cases hi : e8IdxEquiv248.symm i with
  | inl a => cases e8IdxEquiv248.symm k <;> rfl
  | inr p => cases p with
    | inl r =>
      dsimp only
      have hk : (Pi.single k (1 : ℝ) : Vec248R) (e8IdxEquiv248 (Sum.inr (Sum.inr r))) =
          match e8IdxEquiv248.symm k with | Sum.inr (Sum.inr s) => if r = s then 1 else 0 | _ => 0 := by
        simp only [Pi.single_apply, (e8IdxEquiv248.eq_symm_apply).symm]
        cases e8IdxEquiv248.symm k with
        | inl _ => simp
        | inr q => cases q <;> simp
      rw [hk]; cases e8IdxEquiv248.symm k with
      | inl _ => simp
      | inr q => cases q with | inl _ => simp | inr s => by_cases h : r = s <;> simp [h]
    | inr r =>
      dsimp only
      have hk : (Pi.single k (1 : ℝ) : Vec248R) (e8IdxEquiv248 (Sum.inr (Sum.inl r))) =
          match e8IdxEquiv248.symm k with | Sum.inr (Sum.inl s) => if r = s then 1 else 0 | _ => 0 := by
        simp only [Pi.single_apply, (e8IdxEquiv248.eq_symm_apply).symm]
        cases e8IdxEquiv248.symm k with
        | inl _ => simp
        | inr q => cases q <;> simp
      rw [hk]; cases e8IdxEquiv248.symm k with
      | inl _ => simp
      | inr q => cases q with | inl s => by_cases h : r = s <;> simp [h] | inr _ => simp

/-- Exact diagonalization of `e8OfReal (e8OfCartan φ)` on `ℂ²⁴⁸` in the unitary Witt basis. -/
theorem e8StdLie248_ofCartan (φ : Fin 8 → ℝ) :
    e8StdLie248 (e8OfReal (e8OfCartan φ)) =
      Matrix.diagonal fun idx : Fin 248 => ((dotProduct (e8Wt248 idx) φ : ℝ) : ℂ) * Complex.I := by
  have hmul : (e8AdMat (e8OfCartan φ)).map Complex.ofReal * e8WittU248 =
      e8WittU248 * Matrix.diagonal fun idx : Fin 248 => ((dotProduct (e8Wt248 idx) φ : ℝ) : ℂ) * Complex.I := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal, ← Equiv.sum_comp e8IdxEquiv248]
    simp only [Fintype.sum_sum_type, Matrix.map_apply, e8AdMat_ofCartan_apply,
      Equiv.symm_apply_apply, e8WittU248_apply_inl, e8WittU248_apply_U, e8WittU248_apply_V]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    cases hi : e8IdxEquiv248.symm i with
    | inl a =>
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
      cases hj : e8IdxEquiv248.symm j with
      | inl b => simp [e8WittU248, e8Wt248, hi, hj]
      | inr q => cases q <;> simp [e8WittU248, hi, hj]
    | inr p => cases p with
      | inl r =>
        simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim)]
        cases hj : e8IdxEquiv248.symm j with
        | inl b => simp [e8WittU248, hi, hj]
        | inr q => cases q with
          | inl s => by_cases h : r = s <;> (simp [e8WittU248, e8Wt248, hi, hj, h]; try ring)
          | inr s => by_cases h : r = s <;> (simp [e8WittU248, e8Wt248, hi, hj, h]; try ring)
      | inr r =>
        simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim)]
        cases hj : e8IdxEquiv248.symm j with
        | inl b => simp [e8WittU248, hi, hj]
        | inr q => cases q with
          | inl s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248]
              linear_combination ((dotProduct (halfVec ℝ r.1.1) φ : ℝ) : ℂ) * e8R2 * hI
            · simp [e8WittU248, hi, hj, h]
          | inr s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248, neg_dotProduct, Complex.ofReal_neg]
              linear_combination ((dotProduct (halfVec ℝ r.1.1) φ : ℝ) : ℂ) * e8R2 * hI
            · simp [e8WittU248, hi, hj, h]
  calc e8StdLie248 (e8OfReal (e8OfCartan φ))
      = e8WittU248ᴴ * ((e8AdMat (e8OfCartan φ)).map Complex.ofReal * e8WittU248) := Matrix.mul_assoc _ _ _
    _ = (e8WittU248ᴴ * e8WittU248) * Matrix.diagonal _ := by rw [hmul, Matrix.mul_assoc]
    _ = _ := by rw [e8WittU248_conjTranspose_mul, Matrix.one_mul]

/-- Exact diagonalization of `e8CartanH v` on `ℂ²⁴⁸` with real eigenvalues `e8Wt248 idx ⬝ᵥ v`. -/
theorem e8StdLie248_cartanH (v : Fin 8 → ℂ) :
    e8StdLie248 (e8CartanH v) = Matrix.diagonal fun idx : Fin 248 => dotProduct (fun k => (e8Wt248 idx k : ℂ)) v := by
  have hlin : e8StdLie248 (e8CartanH v) =
      (-Complex.I) • (e8StdLie248 (e8OfReal (e8OfCartan fun k => (v k).re)) +
        Complex.I • e8StdLie248 (e8OfReal (e8OfCartan fun k => (v k).im))) := by
    rw [e8CartanH, e8OfCartanC, e8StdLie248_smul, e8StdLie248_add, e8StdLie248_smul]
  rw [hlin, e8StdLie248_ofCartan, e8StdLie248_ofCartan]
  ext i j; by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp
  · simp [h]

private lemma e8TorusRawMat_apply (φ : Fin 8 → ℝ) (i k : Fin 248) :
    e8TorusRawMat φ i k =
      match e8IdxEquiv248.symm i, e8IdxEquiv248.symm k with
      | Sum.inl a, Sum.inl b => if a = b then 1 else 0
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inl s) => if r = s then Real.cos (dotProduct (halfVec ℝ r.1.1) φ) else 0
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inr s) => if r = s then -Real.sin (dotProduct (halfVec ℝ r.1.1) φ) else 0
      | Sum.inr (Sum.inr r), Sum.inr (Sum.inl s) => if r = s then Real.sin (dotProduct (halfVec ℝ r.1.1) φ) else 0
      | Sum.inr (Sum.inr r), Sum.inr (Sum.inr s) => if r = s then Real.cos (dotProduct (halfVec ℝ r.1.1) φ) else 0
      | _, _ => 0 := by
  change e8TorusAct φ (Pi.single k 1) i = _
  simp only [e8TorusAct, e8MkVec, e8CartanPart, e8UPart, e8VPart]
  have hsing (x : Fin 8 ⊕ (E8PosRoot ⊕ E8PosRoot)) :
      (Pi.single k (1 : ℝ) : Vec248R) (e8IdxEquiv248 x) = if x = e8IdxEquiv248.symm k then 1 else 0 := by
    simp only [Pi.single_apply, (e8IdxEquiv248.eq_symm_apply).symm]
  cases hi : e8IdxEquiv248.symm i with
  | inl a =>
    dsimp only; rw [hsing]; cases e8IdxEquiv248.symm k with | inl b => simp | inr q => cases q <;> simp
  | inr p => cases p with
    | inl r =>
      dsimp only; rw [hsing, hsing]; cases e8IdxEquiv248.symm k with
      | inl _ => simp
      | inr q => cases q with | inl s => by_cases h : r = s <;> simp [h] | inr s => by_cases h : r = s <;> simp [h]
    | inr r =>
      dsimp only; rw [hsing, hsing]; cases e8IdxEquiv248.symm k with
      | inl _ => simp
      | inr q => cases q with | inl s => by_cases h : r = s <;> simp [h] | inr s => by_cases h : r = s <;> simp [h]

/-- Exact unitary diagonalization of `e8TorusRaw φ` on `ℂ²⁴⁸`. -/
theorem e8StdMat248_torusRaw (φ : Fin 8 → ℝ) :
    e8StdMat248 (e8TorusRaw φ) =
      Matrix.diagonal fun idx : Fin 248 => Complex.exp (((dotProduct (e8Wt248 idx) φ : ℝ) : ℂ) * Complex.I) := by
  have he (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hem (t : ℝ) : Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hmul : (e8TorusRawMat φ).map Complex.ofReal * e8WittU248 =
      e8WittU248 * Matrix.diagonal fun idx : Fin 248 => Complex.exp (((dotProduct (e8Wt248 idx) φ : ℝ) : ℂ) * Complex.I) := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal, ← Equiv.sum_comp e8IdxEquiv248]
    simp only [Fintype.sum_sum_type, Matrix.map_apply, e8TorusRawMat_apply,
      Equiv.symm_apply_apply, e8WittU248_apply_inl, e8WittU248_apply_U, e8WittU248_apply_V]
    cases hi : e8IdxEquiv248.symm i with
    | inl a =>
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => (h (Finset.mem_univ _)).elim)]
      cases hj : e8IdxEquiv248.symm j with
      | inl b => by_cases h : a = b <;> simp [e8WittU248, e8Wt248, hi, hj, h]
      | inr q => cases q <;> simp [e8WittU248, hi, hj]
    | inr p => cases p with
      | inl r =>
        simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim)]
        cases hj : e8IdxEquiv248.symm j with
        | inl b => simp [e8WittU248, hi, hj]
        | inr q => cases q with
          | inl s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248, he, Complex.ofReal_neg]; ring
            · simp [e8WittU248, hi, hj, h]
          | inr s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248, neg_dotProduct, hem]; simp only [Complex.ofReal_neg]; ring
            · simp [e8WittU248, hi, hj, h]
      | inr r =>
        simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (Finset.mem_univ _)).elim)]
        cases hj : e8IdxEquiv248.symm j with
        | inl b => simp [e8WittU248, hi, hj]
        | inr q => cases q with
          | inl s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248, he]
              linear_combination (Real.sin (dotProduct (halfVec ℝ r.1.1) φ) : ℂ) * e8R2 * hI
            · simp [e8WittU248, hi, hj, h]
          | inr s =>
            by_cases h : r = s
            · subst h; simp only [↓reduceIte, e8WittU248, Matrix.of_apply, hi, hj, e8Wt248, neg_dotProduct, hem]
              linear_combination (Real.sin (dotProduct (halfVec ℝ r.1.1) φ) : ℂ) * e8R2 * hI
            · simp [e8WittU248, hi, hj, h]
  calc e8StdMat248 (e8TorusRaw φ)
      = e8WittU248ᴴ * ((e8TorusRawMat φ).map Complex.ofReal * e8WittU248) := Matrix.mul_assoc _ _ _
    _ = (e8WittU248ᴴ * e8WittU248) * Matrix.diagonal _ := by rw [hmul, Matrix.mul_assoc]
    _ = _ := by rw [e8WittU248_conjTranspose_mul, Matrix.one_mul]

/-- Exact unitary diagonalization of `e8Torus θ` on `ℂ²⁴⁸` in Bourbaki torus characters `torusChar 8`. -/
theorem e8StdMat248_torus (θ : Fin 8 → ℝ) :
    e8StdMat248 (e8Torus θ) = Matrix.diagonal fun idx : Fin 248 => torusChar 8 (e8Wt248Int idx) θ := by
  rw [e8Torus, e8StdMat248_torusRaw]; congr 1; funext idx
  have htc (c : Fin 8 → ℤ) : torusChar 8 c θ = Complex.exp ((((∑ j : Fin 8, (c j : ℝ) * θ j : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
  have hdot (α : E8Root) : dotProduct (halfVec ℝ α.1) (e8AngleFromCartan θ) =
      ∑ j : Fin 8, ((CompactE8.e8Cartan *ᵥ e8CoordsZ α.1) j : ℝ) * θ j := by
    rw [e8Root_dot_eq_sum_simple, e8SimpleRootPair_angleFromCartan]
    simp only [e8CartanR, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hsym : CompactE8.e8Cartan j k = CompactE8.e8Cartan k j := by fin_cases j <;> fin_cases k <;> decide
    rw [hsym]; ring
  rw [htc]; congr 2; congr 1; simp only [e8Wt248, e8Wt248Int]
  cases e8IdxEquiv248.symm idx with
  | inl _ => simp
  | inr p => cases p with
    | inl r => exact hdot r.1
    | inr r => rw [neg_dotProduct, hdot r.1, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp

/-! ### 3. Weight Functionals and Unimodular Lattice Embedding `e8LatWt` -/

/-- Weight functional `H(v) ↦ w ⬝ᵥ v` and unimodular `E₈` lattice embedding `e8LatWt`. -/
def e8WtFun (w : Fin 8 → ℂ) : Module.Dual ℂ e8CartanC where
  toFun H := dotProduct w (e8CartanEquiv.symm H)
  map_add' _ _ := by rw [map_add, dotProduct_add]
  map_smul' _ _ := by simp [dotProduct_smul]

def e8LatVec (c : Fin 8 → ℤ) : Fin 8 → ℂ :=
  fun i => ∑ k : Fin 8, ((e8Gram *ᵥ c) k : ℂ) * halfVec ℂ (e8SimpleVec k) i

def e8LatWt (c : Fin 8 → ℤ) : Module.Dual ℂ e8CartanC := e8WtFun (e8LatVec c)

@[simp] lemma e8CartanEquiv_eq_H' (v : Fin 8 → ℂ) : e8CartanEquiv v = e8CartanH' v := rfl
@[simp] lemma e8WtFun_cartanH' (w v : Fin 8 → ℂ) : e8WtFun w (e8CartanH' v) = dotProduct w v := by
  change dotProduct w (e8CartanEquiv.symm (e8CartanEquiv v)) = _; rw [LinearEquiv.symm_apply_apply]
@[simp] lemma e8LatVec_zero : e8LatVec 0 = 0 := funext fun i => by simp [e8LatVec]
@[simp] lemma e8LatWt_zero : e8LatWt 0 = 0 := LinearMap.ext fun H => by simp [e8LatWt, e8WtFun]
lemma e8WtFun_add (w₁ w₂ : Fin 8 → ℂ) : e8WtFun (w₁ + w₂) = e8WtFun w₁ + e8WtFun w₂ :=
  LinearMap.ext fun H => by simp [e8WtFun, add_dotProduct]
lemma e8WtFun_smul (a : ℂ) (w : Fin 8 → ℂ) : e8WtFun (a • w) = a • e8WtFun w :=
  LinearMap.ext fun H => by simp [e8WtFun, smul_dotProduct]
lemma e8WtFun_injective : Function.Injective e8WtFun := fun w₁ w₂ h => funext fun k => by
  have hk := LinearMap.congr_fun h (e8CartanH' (Pi.single k 1)); simpa [dotProduct_single] using hk

lemma e8LatVec_add (a b : Fin 8 → ℤ) : e8LatVec (a + b) = e8LatVec a + e8LatVec b := funext fun i => by
  simp only [e8LatVec, Matrix.mulVec_add, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
lemma e8LatVec_neg (a : Fin 8 → ℤ) : e8LatVec (-a) = -e8LatVec a := funext fun i => by
  simp only [e8LatVec, Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
lemma e8LatVec_zsmul (k : ℤ) (a : Fin 8 → ℤ) : e8LatVec (k • a) = (k : ℂ) • e8LatVec a := funext fun i => by
  simp only [e8LatVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma e8LatWt_add (a b : Fin 8 → ℤ) : e8LatWt (a + b) = e8LatWt a + e8LatWt b := by
  rw [e8LatWt, e8LatVec_add, e8WtFun_add]; rfl
lemma e8LatWt_neg (a : Fin 8 → ℤ) : e8LatWt (-a) = -e8LatWt a := LinearMap.ext fun H => by
  simp only [e8LatWt, e8LatVec_neg, e8WtFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, neg_dotProduct]
lemma e8LatWt_zsmul (k : ℤ) (a : Fin 8 → ℤ) : e8LatWt (k • a) = (k : ℂ) • e8LatWt a := by
  rw [e8LatWt, e8LatVec_zsmul, e8WtFun_smul]; rfl
lemma e8LatWt_smul (n : ℕ) (a : Fin 8 → ℤ) : e8LatWt ((n : ℤ) • a) = n • e8LatWt a := by
  rw [e8LatWt_zsmul]; simp [Nat.cast_smul_eq_nsmul]

private lemma halfVecC_simple_dot (j m : Fin 8) :
    dotProduct (halfVec ℂ (e8SimpleVec j)) (halfVec ℂ (e8SimpleVec m)) = (e8Cartan j m : ℂ) := by
  have h := dot_halfVec_eq_int ℂ (e8SimpleVec_isE8Vec j) (e8SimpleVec_isE8Vec m)
  have h4 : dotZ (e8SimpleVec j) (e8SimpleVec m) / 4 = e8Cartan j m := by fin_cases j <;> fin_cases m <;> decide
  simpa [dotProduct, h4] using h

/-- Exact inner-product isometry: `e8LatVec x ⬝ᵥ e8LatVec y = (e8Inner x y : ℂ)`. -/
theorem e8LatVec_dot (x y : Fin 8 → ℤ) : dotProduct (e8LatVec x) (e8LatVec y) = (e8Inner x y : ℂ) := by
  have h1 : dotProduct (e8LatVec x) (e8LatVec y) =
      ∑ j : Fin 8, ∑ m : Fin 8, ((e8Gram *ᵥ x) j : ℂ) * ((e8Gram *ᵥ y) m : ℂ) * (e8Cartan j m : ℂ) := by
    calc dotProduct (e8LatVec x) (e8LatVec y)
        = ∑ t : Fin 8, ∑ j : Fin 8, ∑ m : Fin 8,
            ((e8Gram *ᵥ x) j : ℂ) * ((e8Gram *ᵥ y) m : ℂ) * (halfVec ℂ (e8SimpleVec j) t * halfVec ℂ (e8SimpleVec m) t) := by
            simp only [e8LatVec, dotProduct]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ j : Fin 8, ∑ t : Fin 8, ∑ m : Fin 8,
            ((e8Gram *ᵥ x) j : ℂ) * ((e8Gram *ᵥ y) m : ℂ) * (halfVec ℂ (e8SimpleVec j) t * halfVec ℂ (e8SimpleVec m) t) := Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ m : Fin 8, ∑ t : Fin 8,
            ((e8Gram *ᵥ x) j : ℂ) * ((e8Gram *ᵥ y) m : ℂ) * (halfVec ℂ (e8SimpleVec j) t * halfVec ℂ (e8SimpleVec m) t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ m : Fin 8, ((e8Gram *ᵥ x) j : ℂ) * ((e8Gram *ᵥ y) m : ℂ) * (e8Cartan j m : ℂ) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by
              rw [← Finset.mul_sum, ← dotProduct, halfVecC_simple_dot j m]
  rw [h1]
  have hz : (∑ j : Fin 8, ∑ m : Fin 8, (e8Gram *ᵥ x) j * (e8Gram *ᵥ y) m * e8Cartan j m) = e8Inner x y := by
    have hcm : e8Cartan *ᵥ (e8Gram *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, e8Cartan_mul_e8Gram, Matrix.one_mulVec]
    have h2 : ∑ j : Fin 8, ∑ m : Fin 8, (e8Gram *ᵥ x) j * (e8Gram *ᵥ y) m * e8Cartan j m =
        (e8Gram *ᵥ x) ⬝ᵥ (e8Cartan *ᵥ (e8Gram *ᵥ y)) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ m : Fin 8, (e8Gram *ᵥ x) j * (e8Gram *ᵥ y) m * e8Cartan j m =
        (e8Gram *ᵥ x) j * ∑ m : Fin 8, e8Cartan j m * (e8Gram *ᵥ y) m
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hcm, dotProduct_comm]; exact e8Inner_comm y x
  exact_mod_cast hz

lemma e8LatVec_simpleRoot (i : Fin 8) : e8LatVec (e8SimpleRoot i) = halfVec ℂ (e8SimpleVec i) := funext fun t => by
  simp [e8LatVec, e8Gram_mulVec_simpleRoot, Pi.single_apply]

lemma e8LatWt_injective : Function.Injective e8LatWt := fun a b h => funext fun i => by
  have hi := LinearMap.congr_fun h (e8CartanH' (e8LatVec (e8SimpleRoot i)))
  simp only [e8LatWt, e8WtFun_cartanH', e8LatVec_dot] at hi
  have h1 : e8Inner a (e8SimpleRoot i) = a i := by rw [e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one]
  have h2 : e8Inner b (e8SimpleRoot i) = b i := by rw [e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one]
  rw [h1, h2] at hi; exact Int.cast_injective hi

lemma e8CartanH'_expand (v : Fin 8 → ℂ) :
    e8CartanH' v = ∑ i : Fin 8, e8CoordsK ℂ v i • e8CartanH' (e8LatVec (e8SimpleRoot i)) := by
  have hv : v = ∑ i : Fin 8, e8CoordsK ℂ v i • e8LatVec (e8SimpleRoot i) := by
    simpa [e8LatVec_simpleRoot] using e8_linear_decomp_K ℂ v
  change e8CartanEquiv v = ∑ i : Fin 8, e8CoordsK ℂ v i • e8CartanEquiv (e8LatVec (e8SimpleRoot i))
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul e8CartanEquiv _ _

lemma e8Dual_eq_sum_latWt (μ : Module.Dual ℂ e8CartanC) :
    μ = ∑ i : Fin 8, μ (e8CartanH' (e8LatVec (e8SimpleRoot i))) • e8LatWt (e8FundWeight i) := LinearMap.ext fun H => by
  obtain ⟨v, rfl⟩ := e8CartanEquiv.surjective H; rw [e8CartanEquiv_eq_H']
  have hcoord (j : Fin 8) : dotProduct (e8LatVec (e8FundWeight j)) v = e8CoordsK ℂ v j := by
    have hv : v = ∑ i : Fin 8, e8CoordsK ℂ v i • e8LatVec (e8SimpleRoot i) := by
      simpa [e8LatVec_simpleRoot] using e8_linear_decomp_K ℂ v
    conv_lhs => rw [hv]
    rw [dotProduct_sum]; simp_rw [dotProduct_smul, smul_eq_mul, e8LatVec_dot]
    have hp (i : Fin 8) : e8Inner (e8FundWeight j) (e8SimpleRoot i) = if i = j then 1 else 0 := by
      rw [e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one, e8FundWeight, Pi.single_apply]
    simp [hp]
  conv_lhs => rw [e8CartanH'_expand v, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_smul, e8LatWt, e8WtFun_cartanH', hcoord]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end EverythingIsALie.CompactLie.E8Haar
