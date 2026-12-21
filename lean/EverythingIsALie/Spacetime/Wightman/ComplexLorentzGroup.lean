/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.DiscreteLorentzAndDiracCPT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# Complex Lorentz Group `SO(1, 3; ℂ)`, Double Cover `SL(2, ℂ) × SL(2, ℂ)`, and Holomorphic `PT` Path

1. **Complex Minkowski Metric & Group `SO(1, 3; ℂ)`:** Complex metric `complexEta`, bilinear form
   `minkowskiBilinC`, group structure on `ComplexLorentzGroup`, and canonical real embedding
   `ofRealLorentz : SO⁺(1, 3) →* SO(1, 3; ℂ)`.
2. **Complex Pauli–Matrix Isomorphism:** `ℂ`-linear equivalence
   `complexMatEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` extending `hermMat`, with
   `det (complexMat z) = minkowskiBilinC z z`.
3. **Spinorial Double Cover `SL(2, ℂ) × SL(2, ℂ) →* SO(1, 3; ℂ)`:** Explicit homomorphism
   `sl2cPairToComplexLorentz` via `complexMat (Λ(A, B) z) = A * complexMat z * Bᵀ`, with
   exact real restriction `(A, A.conj) ↦ ofRealLorentz (sl2cToLorentz A)` and exact `ℤ₂`
   kernel `{(1, 1), (-1, -1)}`.
4. **Connectedness of `I₄` and `PT = -I₄` in `SO₀(1, 3; ℂ)`:** Total inversion `-I₄` is
   realized as `sl2cPairToComplexLorentz (-1, 1)`, joined to `1` by the entire one-parameter
   subgroup `ptComplexPathC w = sl2cPairToComplexLorentz (diag(e^{iw}, e^{-iw}), 1)` at `w = π`,
   together with explicit complex `(0, 1)` and `(0, 3)` boosts in the image of `SL(2, ℂ)²`.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix
open _root_.Complex hiding eta
open scoped Matrix
noncomputable section

/-! ### Section 1: Complex Minkowski Metric and `SO(1, 3; ℂ)` -/

/-- Complex 4D Minkowski metric `η_ℂ`, bilinear form `z · w`, and quadratic form `z²`. -/
def complexEta : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun μ => (etaDiag μ : ℂ))
def minkowskiBilinC (z w : Fin 4 → ℂ) : ℂ := z 0 * w 0 - z 1 * w 1 - z 2 * w 2 - z 3 * w 3
def minkowskiQuadC (z : Fin 4 → ℂ) : ℂ := minkowskiBilinC z z

lemma complexEta_eq_map_ofReal : complexEta = eta.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexEta, eta, etaDiag]
lemma complexEta_transpose : complexEtaᵀ = complexEta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexEta, etaDiag]
lemma complexEta_mul_complexEta : complexEta * complexEta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexEta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]
lemma complexEta_det : complexEta.det = -1 := by
  simp [complexEta, etaDiag, Matrix.det_diagonal, Fin.prod_univ_four]
lemma dotProduct_complexEta_mulVec (z w : Fin 4 → ℂ) : dotProduct z (complexEta *ᵥ w) = minkowskiBilinC z w := by
  simp [complexEta, etaDiag, minkowskiBilinC, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
lemma minkowskiBilinC_symm (z w : Fin 4 → ℂ) : minkowskiBilinC z w = minkowskiBilinC w z := by
  simp [minkowskiBilinC]; ring
lemma minkowskiBilinC_ofReal (x y : Fin 4 → ℝ) :
    minkowskiBilinC (fun μ => (x μ : ℂ)) (fun μ => (y μ : ℂ)) = (minkDot x y : ℂ) := by
  simp [minkowskiBilinC, minkDot]
lemma minkowskiQuadC_ofReal (x : Fin 4 → ℝ) :
    minkowskiQuadC (fun μ => (x μ : ℂ)) = (minkowskiQuad x : ℂ) := by
  simp [minkowskiQuadC, minkowskiBilinC, minkowskiQuad]; ring

private lemma complexLorentz_right_inv {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : Mᵀ * complexEta * M = complexEta) :
    M * (complexEta * Mᵀ * complexEta) = 1 := by
  have hL : (complexEta * Mᵀ * complexEta) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, complexEta_mul_complexEta]
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hL, Matrix.det_one]))
  have hinv : complexEta * Mᵀ * complexEta = M⁻¹ := by
    calc complexEta * Mᵀ * complexEta = ((complexEta * Mᵀ * complexEta) * M) * M⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
      _ = M⁻¹ := by rw [hL, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv M hdet]

/-- The proper complex Lorentz group `SO(1, 3; ℂ) = { Λ ∈ Mat₄(ℂ) | Λᵀ η Λ = η ∧ det Λ = 1 }`. -/
@[ext] structure ComplexLorentzGroup where
  val : Matrix (Fin 4) (Fin 4) ℂ
  lorentz : valᵀ * complexEta * val = complexEta
  det_eq_one : val.det = 1

instance : TopologicalSpace ComplexLorentzGroup :=
  TopologicalSpace.induced ComplexLorentzGroup.val inferInstance

instance : Group ComplexLorentzGroup where
  one := ⟨1, by simp, Matrix.det_one⟩
  mul Λ₁ Λ₂ := ⟨Λ₁.val * Λ₂.val, by
    calc (Λ₁.val * Λ₂.val)ᵀ * complexEta * (Λ₁.val * Λ₂.val)
        = Λ₂.valᵀ * (Λ₁.valᵀ * complexEta * Λ₁.val) * Λ₂.val := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = complexEta := by rw [Λ₁.lorentz, Λ₂.lorentz],
    by rw [Matrix.det_mul, Λ₁.det_eq_one, Λ₂.det_eq_one, mul_one]⟩
  inv Λ := ⟨complexEta * Λ.valᵀ * complexEta, by
    calc (complexEta * Λ.valᵀ * complexEta)ᵀ * complexEta * (complexEta * Λ.valᵀ * complexEta)
        = complexEta * (Λ.val * (complexEta * Λ.valᵀ * complexEta)) := by
            simp [Matrix.transpose_mul, complexEta_transpose, Matrix.mul_assoc, complexEta_mul_complexEta]
      _ = complexEta := by rw [complexLorentz_right_inv Λ.lorentz, Matrix.mul_one],
    by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Λ.det_eq_one, complexEta_det]; ring⟩
  mul_assoc _ _ _ := ComplexLorentzGroup.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := ComplexLorentzGroup.ext (Matrix.one_mul _)
  mul_one _ := ComplexLorentzGroup.ext (Matrix.mul_one _)
  inv_mul_cancel Λ := ComplexLorentzGroup.ext (by
    change (complexEta * Λ.valᵀ * complexEta) * Λ.val = 1
    calc (complexEta * Λ.valᵀ * complexEta) * Λ.val = complexEta * (Λ.valᵀ * complexEta * Λ.val) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Λ.lorentz, complexEta_mul_complexEta])

theorem complexLorentz_preserves_bilin (Λ : ComplexLorentzGroup) (z w : Fin 4 → ℂ) :
    minkowskiBilinC (Λ.val *ᵥ z) (Λ.val *ᵥ w) = minkowskiBilinC z w := by
  rw [← dotProduct_complexEta_mulVec, ← dotProduct_complexEta_mulVec]
  calc dotProduct (Λ.val *ᵥ z) (complexEta *ᵥ (Λ.val *ᵥ w))
      = dotProduct (complexEta *ᵥ (Λ.val *ᵥ w)) (Λ.val *ᵥ z) := dotProduct_comm _ _
    _ = dotProduct ((complexEta *ᵥ (Λ.val *ᵥ w)) ᵥ* Λ.val) z := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct z (Λ.valᵀ *ᵥ (complexEta *ᵥ (Λ.val *ᵥ w))) := by
          rw [dotProduct_comm, Matrix.mulVec_transpose]
    _ = dotProduct z ((Λ.valᵀ * complexEta * Λ.val) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct z (complexEta *ᵥ w) := by rw [Λ.lorentz]

theorem complexLorentz_preserves_quad (Λ : ComplexLorentzGroup) (z : Fin 4 → ℂ) :
    minkowskiQuadC (Λ.val *ᵥ z) = minkowskiQuadC z :=
  complexLorentz_preserves_bilin Λ z z

private lemma map_ofReal_mul (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Canonical inclusion `SO⁺(1, 3) →* SO(1, 3; ℂ)`. -/
def ofRealLorentz : RestrictedLorentzGroup →* ComplexLorentzGroup where
  toFun Λ := ⟨Λ.val.map Complex.ofReal, by
    rw [← Matrix.transpose_map, complexEta_eq_map_ofReal, ← map_ofReal_mul, ← map_ofReal_mul, Λ.lorentz],
    by change (Complex.ofRealHom.mapMatrix Λ.val).det = 1
       rw [← RingHom.map_det, Λ.det_eq_one, map_one]⟩
  map_one' := ComplexLorentzGroup.ext (by
    change (1 : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal = (1 : Matrix (Fin 4) (Fin 4) ℂ)
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' Λ₁ Λ₂ := ComplexLorentzGroup.ext (map_ofReal_mul Λ₁.val Λ₂.val)

/-- Total spacetime inversion `PT = -I₄` viewed inside `SO(1, 3; ℂ)`. -/
def ptComplex : ComplexLorentzGroup :=
  ⟨-1, by simp, by simp [Matrix.det_neg]; norm_num⟩

lemma ptComplex_val : ptComplex.val = -1 := rfl
lemma ptComplex_val_eq_map_ptMat : ptComplex.val = ptMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ptComplex, ptMat]

/-! ### Section 2: Complex Pauli–Matrix Isomorphism `ℂ⁴ ≃ₗ[ℂ] Mat₂(ℂ)` -/

/-- `ℂ`-linear Pauli map `complexMat` extending `hermMat`, and explicit inverse `uncomplexMat`. -/
def complexMat (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0 + z 3, z 1 - I * z 2; z 1 + I * z 2, z 0 - z 3]
def uncomplexMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, I * (M 0 1 - M 1 0) / 2, (M 0 0 - M 1 1) / 2]

theorem complexMat_ofReal_eq_hermMat (x : Fin 4 → ℝ) :
    complexMat (fun μ => (x μ : ℂ)) = hermMat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat, hermMat]
theorem complexMat_eq_sum_pauliSigma (z : Fin 4 → ℂ) :
    complexMat z = ∑ μ : Fin 4, z μ • pauliSigma μ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat, pauliSigma, Fin.sum_univ_four] <;> ring
lemma complexMat_single (μ : Fin 4) : complexMat (Pi.single μ 1) = pauliSigma μ := by
  rw [complexMat_eq_sum_pauliSigma]; fin_cases μ <;> simp [Pi.single_apply]
theorem det_complexMat (z : Fin 4 → ℂ) : (complexMat z).det = minkowskiBilinC z z := by
  rw [complexMat, Matrix.det_fin_two, minkowskiBilinC]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination z 2 ^ 2 * Complex.I_sq
theorem uncomplexMat_complexMat (z : Fin 4 → ℂ) : uncomplexMat (complexMat z) = z := by
  ext i; fin_cases i <;> simp [uncomplexMat, complexMat]; ring_nf; simp [Complex.I_sq]
theorem complexMat_uncomplexMat (M : Matrix (Fin 2) (Fin 2) ℂ) : complexMat (uncomplexMat M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [complexMat, uncomplexMat]; ring_nf) <;>
    (simp [Complex.I_sq]; ring)

lemma complexMat_add (z w : Fin 4 → ℂ) : complexMat (z + w) = complexMat z + complexMat w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat] <;> ring
lemma complexMat_smul (c : ℂ) (z : Fin 4 → ℂ) : complexMat (c • z) = c • complexMat z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat] <;> ring
lemma uncomplexMat_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    uncomplexMat (M + N) = uncomplexMat M + uncomplexMat N := by
  ext i; fin_cases i <;> simp [uncomplexMat] <;> ring
lemma uncomplexMat_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uncomplexMat (c • M) = c • uncomplexMat M := by
  ext i; fin_cases i <;> simp [uncomplexMat] <;> ring
lemma complexMat_injective : Function.Injective complexMat := fun z w h => by
  rw [← uncomplexMat_complexMat z, ← uncomplexMat_complexMat w, h]

/-- `ℂ`-linear isomorphism `ℂ⁴ ≃ₗ[ℂ] Mat₂(ℂ)` identifying Minkowski squared norm with `det`. -/
def complexMatEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := complexMat
  invFun := uncomplexMat
  map_add' := complexMat_add
  map_smul' := complexMat_smul
  left_inv := uncomplexMat_complexMat
  right_inv := complexMat_uncomplexMat

/-! ### Section 3: Spinorial Double Cover `SL(2, ℂ) × SL(2, ℂ) →* SO(1, 3; ℂ)` -/

/-- Entrywise complex conjugation automorphism of `SL(2, ℂ)`. -/
def sl2cConj : SL2C →* SL2C where
  toFun A := ⟨A.1.map (starRingEnd ℂ), by
    change ((starRingEnd ℂ).mapMatrix A.1).det = 1
    rw [← RingHom.map_det, A.2, map_one]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' A B := Subtype.ext (by
    change (A.1 * B.1).map (starRingEnd ℂ) = A.1.map (starRingEnd ℂ) * B.1.map (starRingEnd ℂ)
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two])

lemma sl2cConj_transpose_eq_conjTranspose (A : SL2C) : (sl2cConj A).1ᵀ = A.1ᴴ := by
  ext i j; change (starRingEnd ℂ) (A.1 j i) = _; simp [conjTranspose_apply]

/-- Complex `4 × 4` Lorentz matrix induced by `(A, B) ∈ SL(2, ℂ) × SL(2, ℂ)` via
`complexMat (Λ(A, B) z) = A * complexMat z * Bᵀ`. -/
def complexLorentzMat (A B : SL2C) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ν => uncomplexMat (A.1 * pauliSigma ν * B.1ᵀ) μ

theorem complexLorentzMat_mulVec (A B : SL2C) (z : Fin 4 → ℂ) :
    complexLorentzMat A B *ᵥ z = uncomplexMat (A.1 * complexMat z * B.1ᵀ) := by
  have hsum : A.1 * complexMat z * B.1ᵀ = ∑ ν : Fin 4, z ν • (A.1 * pauliSigma ν * B.1ᵀ) := by
    rw [complexMat_eq_sum_pauliSigma, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun ν _ => by simp
  rw [hsum, Fin.sum_univ_four, uncomplexMat_add, uncomplexMat_add, uncomplexMat_add,
    uncomplexMat_smul, uncomplexMat_smul, uncomplexMat_smul, uncomplexMat_smul]
  ext μ; simp [Matrix.mulVec, dotProduct, complexLorentzMat, Fin.sum_univ_four, mul_comm]

theorem complexMat_complexLorentzMat_mulVec (A B : SL2C) (z : Fin 4 → ℂ) :
    complexMat (complexLorentzMat A B *ᵥ z) = A.1 * complexMat z * B.1ᵀ := by
  rw [complexLorentzMat_mulVec, complexMat_uncomplexMat]

theorem complexLorentzMat_one : complexLorentzMat 1 1 = 1 := by
  ext μ ν
  have h : (complexLorentzMat 1 1 *ᵥ Pi.single ν 1) μ = (Pi.single ν 1 : Fin 4 → ℂ) μ := by
    rw [complexLorentzMat_mulVec]; simp [uncomplexMat_complexMat]
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using h

theorem complexLorentzMat_mul (A₁ B₁ A₂ B₂ : SL2C) :
    complexLorentzMat (A₁ * A₂) (B₁ * B₂) = complexLorentzMat A₁ B₁ * complexLorentzMat A₂ B₂ := by
  ext μ ν
  have hv : complexLorentzMat (A₁ * A₂) (B₁ * B₂) *ᵥ Pi.single ν 1 =
      (complexLorentzMat A₁ B₁ * complexLorentzMat A₂ B₂) *ᵥ Pi.single ν 1 := by
    apply complexMat_injective
    rw [← Matrix.mulVec_mulVec, complexMat_complexLorentzMat_mulVec,
      complexMat_complexLorentzMat_mulVec, complexMat_complexLorentzMat_mulVec]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simpa [Matrix.mulVec_single] using congr_fun hv μ

theorem complexLorentzMat_preserves_minkowski (A B : SL2C) :
    (complexLorentzMat A B)ᵀ * complexEta * complexLorentzMat A B = complexEta := by
  set M := (complexLorentzMat A B)ᵀ * complexEta * complexLorentzMat A B
  have hsym : Mᵀ = M := by simp [M, Matrix.transpose_mul, complexEta_transpose, Matrix.mul_assoc]
  have hquad (z : Fin 4 → ℂ) : dotProduct z (M *ᵥ z) = dotProduct z (complexEta *ᵥ z) := by
    have h1 : dotProduct z (M *ᵥ z) = minkowskiBilinC (complexLorentzMat A B *ᵥ z) (complexLorentzMat A B *ᵥ z) := by
      rw [← dotProduct_complexEta_mulVec]
      simp only [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, dotProduct_complexEta_mulVec, ← det_complexMat, complexMat_complexLorentzMat_mulVec,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, A.2, B.2, det_complexMat]
    ring
  have hbilin (z w : Fin 4 → ℂ) : dotProduct z (M *ᵥ w) = dotProduct z (complexEta *ᵥ w) := by
    have hzw := hquad (z + w); have hz := hquad z; have hw := hquad w
    have hM : dotProduct w (M *ᵥ z) = dotProduct z (M *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    have hE : dotProduct w (complexEta *ᵥ z) = dotProduct z (complexEta *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, complexEta_transpose, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hzw
    have h2 : 2 * dotProduct z (M *ᵥ w) = 2 * dotProduct z (complexEta *ᵥ w) := by
      linear_combination hzw - hz - hw - hM + hE
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  ext i j
  simpa [Matrix.mulVec_single, dotProduct_single] using hbilin (Pi.single i 1) (Pi.single j 1)

private def flattenColMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1; 0, 1, I, 0; 0, 1, -I, 0; 1, 0, 0, -1]
private def flattenRowMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1; 0, 1, -I, 0; 0, 1, I, 0; 1, 0, 0, -1]

private lemma det_fin_four_c (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  have hs0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have hs1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
  have hs2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
  have hs3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
  have hsu : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hsu,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]; ring

private lemma block4_diag_det_c (A D : Matrix (Fin 2) (Fin 2) ℂ) : (block4 A 0 0 D).det = A.det * D.det := by
  rw [det_fin_four_c, Matrix.det_fin_two, Matrix.det_fin_two]; simp [block4]; ring

private lemma flattenColMat_mulVec (z : Fin 4 → ℂ) :
    flattenColMat *ᵥ z = ![(complexMat z) 0 0, (complexMat z) 1 0, (complexMat z) 0 1, (complexMat z) 1 1] := by
  ext i; fin_cases i <;> simp [flattenColMat, complexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
private lemma flattenRowMat_mulVec (z : Fin 4 → ℂ) :
    flattenRowMat *ᵥ z = ![(complexMat z) 0 0, (complexMat z) 0 1, (complexMat z) 1 0, (complexMat z) 1 1] := by
  ext i; fin_cases i <;> simp [flattenRowMat, complexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
private lemma flattenColMat_det_ne_zero : flattenColMat.det ≠ 0 := by
  rw [det_fin_four_c]; simp [flattenColMat]; intro h; have := congr_arg Complex.im h; norm_num at this
private lemma flattenRowMat_det_ne_zero : flattenRowMat.det ≠ 0 := by
  rw [det_fin_four_c]; simp [flattenRowMat]; intro h; have := congr_arg Complex.im h; norm_num at this

private lemma complexLorentzMat_left_det (A : SL2C) : (complexLorentzMat A 1).det = 1 := by
  have hconj : flattenColMat * complexLorentzMat A 1 = block4 A.1 0 0 A.1 * flattenColMat := by
    ext i j
    have hv : (flattenColMat * complexLorentzMat A 1) *ᵥ Pi.single j 1 =
        (block4 A.1 0 0 A.1 * flattenColMat) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, flattenColMat_mulVec, flattenColMat_mulVec,
        complexMat_complexLorentzMat_mulVec]
      ext k; fin_cases k <;>
        simp [block4, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    simpa [Matrix.mulVec_single] using congr_fun hv i
  have hdet := congr_arg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, block4_diag_det_c, A.2, mul_one, one_mul] at hdet
  exact mul_left_cancel₀ flattenColMat_det_ne_zero (by rw [hdet, mul_one])

private lemma complexLorentzMat_right_det (B : SL2C) : (complexLorentzMat 1 B).det = 1 := by
  have hconj : flattenRowMat * complexLorentzMat 1 B = block4 B.1 0 0 B.1 * flattenRowMat := by
    ext i j
    have hv : (flattenRowMat * complexLorentzMat 1 B) *ᵥ Pi.single j 1 =
        (block4 B.1 0 0 B.1 * flattenRowMat) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, flattenRowMat_mulVec, flattenRowMat_mulVec,
        complexMat_complexLorentzMat_mulVec]
      ext k; fin_cases k <;>
        simp [block4, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, mul_comm]
    simpa [Matrix.mulVec_single] using congr_fun hv i
  have hdet := congr_arg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, block4_diag_det_c, B.2, mul_one, one_mul] at hdet
  exact mul_left_cancel₀ flattenRowMat_det_ne_zero (by rw [hdet, mul_one])

/-- Properness: every `(A, B) ∈ SL(2, ℂ) × SL(2, ℂ)` maps to a complex Lorentz matrix of determinant `1`. -/
theorem complexLorentzMat_det (A B : SL2C) : (complexLorentzMat A B).det = 1 := by
  have hsplit : complexLorentzMat A B = complexLorentzMat A 1 * complexLorentzMat 1 B := by
    simpa using complexLorentzMat_mul A 1 1 B
  rw [hsplit, Matrix.det_mul, complexLorentzMat_left_det, complexLorentzMat_right_det, mul_one]

/-- The spinorial double-cover homomorphism `SL(2, ℂ) × SL(2, ℂ) →* SO(1, 3; ℂ)`. -/
def sl2cPairToComplexLorentz : SL2C × SL2C →* ComplexLorentzGroup where
  toFun p := ⟨complexLorentzMat p.1 p.2,
    complexLorentzMat_preserves_minkowski p.1 p.2, complexLorentzMat_det p.1 p.2⟩
  map_one' := ComplexLorentzGroup.ext complexLorentzMat_one
  map_mul' p q := ComplexLorentzGroup.ext (complexLorentzMat_mul p.1 p.2 q.1 q.2)

/-- Exact real restriction: `(A, A.conj) ↦ ofRealLorentz (sl2cToLorentz A)`. -/
theorem sl2cPairToComplexLorentz_real (A : SL2C) :
    sl2cPairToComplexLorentz (A, sl2cConj A) = ofRealLorentz (sl2cToLorentz A) := by
  apply ComplexLorentzGroup.ext
  change complexLorentzMat A (sl2cConj A) = (lorentzMat A).map Complex.ofReal
  ext μ ν
  let eν : Fin 4 → ℝ := Pi.single ν 1
  have hv : complexLorentzMat A (sl2cConj A) *ᵥ (fun k => (eν k : ℂ)) =
      (lorentzMat A).map Complex.ofReal *ᵥ (fun k => (eν k : ℂ)) := by
    apply complexMat_injective
    rw [complexMat_complexLorentzMat_mulVec, sl2cConj_transpose_eq_conjTranspose,
      complexMat_ofReal_eq_hermMat]
    have hreal : (lorentzMat A).map Complex.ofReal *ᵥ (fun k => (eν k : ℂ)) =
        fun k => (((lorentzMat A *ᵥ eν) k : ℝ) : ℂ) := by
      ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hreal, complexMat_ofReal_eq_hermMat, hermMat_lorentzMat_mulVec]
  have hsingle : (fun k => (eν k : ℂ)) = Pi.single ν (1 : ℂ) := by
    ext k; by_cases hk : k = ν <;> simp [eν, hk]
  rw [hsingle] at hv
  simpa [Matrix.mulVec_single] using congr_fun hv μ

/-- Exact `ℤ₂` kernel of `SL(2, ℂ) × SL(2, ℂ) →* SO(1, 3; ℂ)`: precisely `{(1, 1), (-1, -1)}`. -/
theorem sl2cPairToComplexLorentz_ker_iff (p : SL2C × SL2C) :
    sl2cPairToComplexLorentz p = 1 ↔ p = (1, 1) ∨ p = (-1, -1) := by
  rcases p with ⟨A, B⟩
  constructor
  · intro h
    have hmat : complexLorentzMat A B = 1 := congr_arg ComplexLorentzGroup.val h
    have hact (M : Matrix (Fin 2) (Fin 2) ℂ) : A.1 * M * B.1ᵀ = M := by
      have hz := complexMat_complexLorentzMat_mulVec A B (uncomplexMat M)
      rw [hmat, Matrix.one_mulVec, complexMat_uncomplexMat] at hz
      exact hz.symm
    have hAB : A.1 * B.1ᵀ = 1 := by simpa using hact 1
    have hBinv : B.1ᵀ = (A⁻¹).1 := by
      have h1 := congr_arg ((A⁻¹).1 * ·) hAB
      rw [← Matrix.mul_assoc, show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A),
        Matrix.one_mul, Matrix.mul_one] at h1
      exact h1
    have hcomm (M : Matrix (Fin 2) (Fin 2) ℂ) : A.1 * M = M * A.1 := by
      have h1 := congr_arg (· * A.1) (hact M)
      rw [hBinv, Matrix.mul_assoc, Matrix.mul_assoc,
        show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A), Matrix.mul_one] at h1
      exact h1
    have hE00 := hcomm !![1, 0; 0, 0]; have hE01 := hcomm !![0, 1; 0, 0]
    have h01 : A.1 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congr_fun (congr_fun hE00 0) 1).symm
    have h10 : A.1 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hE00 1) 0
    have h00_11 : A.1 0 0 = A.1 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hE01 0) 1
    have hsq : A.1 0 0 ^ 2 = 1 := by
      have hd := A.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11] at hd; linear_combination hd
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left
      have hA : A = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h00_11, h1])
      have hB : B = 1 := Subtype.ext (by
        have ht : B.1ᵀ = 1 := by rw [hBinv, hA, inv_one]; rfl
        rw [← Matrix.transpose_transpose B.1, ht, Matrix.transpose_one]; rfl)
      exact Prod.ext hA hB
    · right
      have hA : A = -1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h00_11, hm1])
      have hB : B = -1 := Subtype.ext (by
        have ht : B.1ᵀ = -1 := by
          rw [hBinv, hA]; have hinv : ((-1 : SL2C)⁻¹) = -1 := by simp
          rw [hinv]; rfl
        rw [← Matrix.transpose_transpose B.1, ht, Matrix.transpose_neg, Matrix.transpose_one]; rfl)
      exact Prod.ext hA hB
  · rintro (h | h)
    · rw [h]; exact sl2cPairToComplexLorentz.map_one
    · rw [h]; apply ComplexLorentzGroup.ext; change complexLorentzMat (-1) (-1) = 1
      ext μ ν
      have hv : complexLorentzMat (-1) (-1) *ᵥ Pi.single ν 1 = Pi.single ν 1 :=
        complexMat_injective (by rw [complexMat_complexLorentzMat_mulVec]; simp)
      simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using congr_fun hv μ

/-! ### Section 4: `PT = -I₄` in `SO₀(1, 3; ℂ)`, Holomorphic Path, and Complex Boosts -/

/-- Total spacetime inversion `PT = -I₄` lies in the image of `SL(2, ℂ) × SL(2, ℂ)` at `(-1, 1)`. -/
theorem sl2cPairToComplexLorentz_neg_one_one :
    sl2cPairToComplexLorentz (-1, 1) = ptComplex := by
  apply ComplexLorentzGroup.ext
  change complexLorentzMat (-1) 1 = -1
  ext μ ν
  have hv : complexLorentzMat (-1) 1 *ᵥ Pi.single ν 1 = (-1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ Pi.single ν 1 :=
    complexMat_injective (by
      rw [complexMat_complexLorentzMat_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
      ext i j; fin_cases i <;> fin_cases j <;> simp [complexMat] <;> ring)
  simpa [Matrix.mulVec_single] using congr_fun hv μ

/-- Diagonal one-parameter subgroup `w ↦ diag(e^w, e^{-w})` in `SL(2, ℂ)`. -/
def sl2cDiagExp (w : ℂ) : SL2C :=
  ⟨!![Complex.exp w, 0; 0, Complex.exp (-w)], by
    rw [Matrix.det_fin_two]; simp [← Complex.exp_add]⟩

lemma sl2cDiagExp_zero : sl2cDiagExp 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagExp]
lemma sl2cDiagExp_add (w₁ w₂ : ℂ) : sl2cDiagExp (w₁ + w₂) = sl2cDiagExp w₁ * sl2cDiagExp w₂ := by
  apply Subtype.ext; change (sl2cDiagExp (w₁ + w₂)).1 = (sl2cDiagExp w₁).1 * (sl2cDiagExp w₂).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagExp, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]
  ring
lemma sl2cDiagExp_I_pi : sl2cDiagExp (I * Real.pi) = -1 := by
  apply Subtype.ext
  have h1 : Complex.exp (I * Real.pi) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2 : Complex.exp (-(I * Real.pi)) = -1 := by rw [Complex.exp_neg, h1, inv_neg, inv_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagExp, h1, h2]

/-- Entire holomorphic one-parameter subgroup `w ↦ Λ(diag(e^{iw}, e^{-iw}), I₂)` in `SO(1, 3; ℂ)`
connecting `1` at `w = 0` to `PT = -I₄` at `w = π`, and its real restriction `ptComplexPath`. -/
def ptComplexPathC (w : ℂ) : ComplexLorentzGroup :=
  sl2cPairToComplexLorentz (sl2cDiagExp (I * w), 1)
def ptComplexPath (θ : ℝ) : ComplexLorentzGroup := ptComplexPathC (θ : ℂ)

theorem ptComplexPathC_zero : ptComplexPathC 0 = 1 := by
  simp only [ptComplexPathC, mul_zero, sl2cDiagExp_zero]; exact sl2cPairToComplexLorentz.map_one
theorem ptComplexPathC_pi : ptComplexPathC (Real.pi : ℂ) = ptComplex := by
  rw [ptComplexPathC, sl2cDiagExp_I_pi, sl2cPairToComplexLorentz_neg_one_one]
theorem ptComplexPathC_add (w₁ w₂ : ℂ) :
    ptComplexPathC (w₁ + w₂) = ptComplexPathC w₁ * ptComplexPathC w₂ := by
  simp only [ptComplexPathC, mul_add, sl2cDiagExp_add, ← map_mul, Prod.mk_mul_mk, mul_one]
theorem ptComplexPath_zero : ptComplexPath 0 = 1 := by simpa [ptComplexPath] using ptComplexPathC_zero
theorem ptComplexPath_pi : ptComplexPath Real.pi = ptComplex := ptComplexPathC_pi

/-- Explicit matrix entries of `ptComplexPathC w`: a simultaneous complex `(0, 3)` boost and `(1, 2)` rotation. -/
theorem ptComplexPathC_val (w : ℂ) :
    (ptComplexPathC w).val =
      !![Complex.cos w, 0, 0, I * Complex.sin w;
         0, Complex.cos w, Complex.sin w, 0;
         0, -Complex.sin w, Complex.cos w, 0;
         I * Complex.sin w, 0, 0, Complex.cos w] := by
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![Complex.cos w, 0, 0, I * Complex.sin w; 0, Complex.cos w, Complex.sin w, 0;
       0, -Complex.sin w, Complex.cos w, 0; I * Complex.sin w, 0, 0, Complex.cos w]
  have hp : Complex.exp (I * w) = Complex.cos w + Complex.sin w * I := by rw [mul_comm]; exact Complex.exp_mul_I w
  have hm : Complex.exp (-(I * w)) = Complex.cos w - Complex.sin w * I := by
    rw [show -(I * w) = (-w) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  ext i j
  have hv : (ptComplexPathC w).val *ᵥ Pi.single j 1 = M *ᵥ Pi.single j 1 := by
    apply complexMat_injective
    change complexMat (complexLorentzMat (sl2cDiagExp (I * w)) 1 *ᵥ Pi.single j 1) = _
    rw [complexMat_complexLorentzMat_mulVec]
    set z : Fin 4 → ℂ := Pi.single j 1
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [sl2cDiagExp, complexMat, M, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_four, hp, hm]
    · ring
    · linear_combination -(Complex.sin w * z 2) * Complex.I_sq
    · linear_combination -(Complex.sin w * z 2) * Complex.I_sq
    · ring
  simpa [Matrix.mulVec_single] using congr_fun hv i

/-- Every entry of `ptComplexPathC` is entire holomorphic on `ℂ`, and `ptComplexPath` is continuous. -/
theorem ptComplexPathC_differentiable (i j : Fin 4) :
    Differentiable ℂ (fun w : ℂ => (ptComplexPathC w).val i j) := by
  have hfun : (fun w : ℂ => (ptComplexPathC w).val i j) =
      fun w => (!![Complex.cos w, 0, 0, I * Complex.sin w; 0, Complex.cos w, Complex.sin w, 0;
                   0, -Complex.sin w, Complex.cos w, 0; I * Complex.sin w, 0, 0, Complex.cos w] :
        Matrix (Fin 4) (Fin 4) ℂ) i j := by ext w; rw [ptComplexPathC_val]
  rw [hfun]; fin_cases i <;> fin_cases j <;> simp

theorem ptComplexPath_continuous : Continuous ptComplexPath := by
  rw [continuous_induced_rng]
  exact continuous_matrix fun i j =>
    (ptComplexPathC_differentiable i j).continuous.comp Complex.continuous_ofReal

/-- Pure complex `(0, 3)` and `(0, 1)` boosts in `SL(2, ℂ)`. -/
def complexBoost03SL2C (w : ℂ) : SL2C := sl2cDiagExp (I * w / 2)
def complexBoost01SL2C (w : ℂ) : SL2C :=
  ⟨!![Complex.cos (w / 2), I * Complex.sin (w / 2); I * Complex.sin (w / 2), Complex.cos (w / 2)], by
    rw [Matrix.det_fin_two]; simp
    linear_combination Complex.cos_sq_add_sin_sq (w / 2) - Complex.sin (w / 2) ^ 2 * Complex.I_sq⟩

/-- Action of the `θ = π / 2` complex `(0, 3)` boost: `(z₀, z₁, z₂, z₃) ↦ (i z₃, z₁, z₂, i z₀)`. -/
theorem complexBoost03_pi_div_two_mulVec (z : Fin 4 → ℂ) :
    (sl2cPairToComplexLorentz (complexBoost03SL2C (Real.pi / 2),
      complexBoost03SL2C (Real.pi / 2))).val *ᵥ z = ![I * z 3, z 1, z 2, I * z 0] := by
  apply complexMat_injective
  change complexMat (complexLorentzMat (complexBoost03SL2C (Real.pi / 2))
    (complexBoost03SL2C (Real.pi / 2)) *ᵥ z) = _
  rw [complexMat_complexLorentzMat_mulVec]
  set e : ℂ := Complex.exp (I * ((Real.pi : ℂ) / 2) / 2)
  have he2 : e * e = I := by
    simp only [e, ← Complex.exp_add]
    rw [show I * ((Real.pi : ℂ) / 2) / 2 + I * ((Real.pi : ℂ) / 2) / 2 = (Real.pi : ℂ) / 2 * I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have hen2 : Complex.exp (-(I * ((Real.pi : ℂ) / 2) / 2)) * Complex.exp (-(I * ((Real.pi : ℂ) / 2) / 2)) = -I := by
    rw [← Complex.exp_add, show -(I * ((Real.pi : ℂ) / 2) / 2) + -(I * ((Real.pi : ℂ) / 2) / 2) =
      -((Real.pi : ℂ) / 2 * I) by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have heinv : e * Complex.exp (-(I * ((Real.pi : ℂ) / 2) / 2)) = 1 := by
    simp only [e, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexBoost03SL2C, sl2cDiagExp, complexMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (z 0 + z 3) * he2
  · linear_combination (z 1 - I * z 2) * heinv
  · linear_combination (z 1 + I * z 2) * heinv
  · linear_combination (z 0 - z 3) * hen2

/-- Action of the `θ = π / 2` complex `(0, 1)` boost: `(z₀, z₁, z₂, z₃) ↦ (i z₁, i z₀, z₂, z₃)`. -/
theorem complexBoost01_pi_div_two_mulVec (z : Fin 4 → ℂ) :
    (sl2cPairToComplexLorentz (complexBoost01SL2C (Real.pi / 2),
      complexBoost01SL2C (Real.pi / 2))).val *ᵥ z = ![I * z 1, I * z 0, z 2, z 3] := by
  apply complexMat_injective
  change complexMat (complexLorentzMat (complexBoost01SL2C (Real.pi / 2))
    (complexBoost01SL2C (Real.pi / 2)) *ᵥ z) = _
  rw [complexMat_complexLorentzMat_mulVec]
  have hcs_add : Complex.cos ((Real.pi : ℂ) / 2 / 2) ^ 2 + Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  have hcs_sub : Complex.cos ((Real.pi : ℂ) / 2 / 2) ^ 2 - Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 = 0 := by
    have h2 := Complex.cos_two_mul ((Real.pi : ℂ) / 2 / 2)
    rw [show 2 * ((Real.pi : ℂ) / 2 / 2) = (Real.pi : ℂ) / 2 by ring, Complex.cos_pi_div_two] at h2
    linear_combination -h2 - hcs_add
  have h2cs : 2 * Complex.sin ((Real.pi : ℂ) / 2 / 2) * Complex.cos ((Real.pi : ℂ) / 2 / 2) = 1 := by
    have h2 := Complex.sin_two_mul ((Real.pi : ℂ) / 2 / 2)
    rw [show 2 * ((Real.pi : ℂ) / 2 / 2) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two] at h2
    exact h2.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexBoost01SL2C, complexMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination z 0 * hcs_sub + z 3 * hcs_add + I * z 1 * h2cs +
      (Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 * (z 0 - z 3)) * Complex.I_sq
  · linear_combination z 1 * hcs_sub - I * z 2 * hcs_add + I * z 0 * h2cs +
      (Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 * (z 1 + I * z 2)) * Complex.I_sq
  · linear_combination z 1 * hcs_sub + I * z 2 * hcs_add + I * z 0 * h2cs +
      (Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 * (z 1 - I * z 2)) * Complex.I_sq
  · linear_combination z 0 * hcs_sub - z 3 * hcs_add + I * z 1 * h2cs +
      (Complex.sin ((Real.pi : ℂ) / 2 / 2) ^ 2 * (z 0 + z 3)) * Complex.I_sq

/-! ### Section 5: Sanity Checks and Master Summary -/

/-- Sanity check: `PT = -I₄` is NOT in the real restricted Lorentz group `SO⁺(1, 3)`
(its `(0, 0)` entry is `-1 < 0`), yet IS continuously and holomorphically connected to `1`
inside `SO(1, 3; ℂ)` via `ptComplexPath`. -/
theorem ptMat_not_restricted : ¬ ∃ Λ : RestrictedLorentzGroup, Λ.val = ptMat := by
  rintro ⟨Λ, hΛ⟩
  have h00 := congr_fun (congr_fun hΛ 0) 0
  simp [ptMat] at h00
  linarith [Λ.orthochronous]

/-- Master summary of the complex Lorentz group `SO(1, 3; ℂ)`, its `SL(2, ℂ) × SL(2, ℂ)` double
cover, real restriction, `ℤ₂` kernel, and holomorphic connection from `1` to `PT = -I₄`. -/
theorem complex_lorentz_group_master :
    (∀ z : Fin 4 → ℂ, (complexMat z).det = minkowskiBilinC z z) ∧
    (∀ (Λ : ComplexLorentzGroup) (z w : Fin 4 → ℂ),
      minkowskiBilinC (Λ.val *ᵥ z) (Λ.val *ᵥ w) = minkowskiBilinC z w) ∧
    (∀ A : SL2C, sl2cPairToComplexLorentz (A, sl2cConj A) = ofRealLorentz (sl2cToLorentz A)) ∧
    (∀ p : SL2C × SL2C, sl2cPairToComplexLorentz p = 1 ↔ p = (1, 1) ∨ p = (-1, -1)) ∧
    (sl2cPairToComplexLorentz (-1, 1) = ptComplex) ∧
    (ptComplexPath 0 = 1 ∧ ptComplexPath Real.pi = ptComplex ∧ Continuous ptComplexPath ∧
      ∀ i j, Differentiable ℂ (fun w => (ptComplexPathC w).val i j)) ∧
    (¬ ∃ Λ : RestrictedLorentzGroup, Λ.val = ptMat) :=
  ⟨det_complexMat, complexLorentz_preserves_bilin, sl2cPairToComplexLorentz_real,
   sl2cPairToComplexLorentz_ker_iff, sl2cPairToComplexLorentz_neg_one_one,
   ⟨ptComplexPath_zero, ptComplexPath_pi, ptComplexPath_continuous, ptComplexPathC_differentiable⟩,
   ptMat_not_restricted⟩

end
end EverythingIsALie.Spacetime.WightmanTube