/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.G2.OctonionGroup
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Exceptional Lie Algebra `𝔤₂(ℂ)` in the Witt Basis: Killing Form, Cartan, Roots, and `W(G₂)`

Constructs `G2C : LieSubalgebra ℂ (Matrix (Fin 7) (Fin 7) ℂ)` in the unitary Witt basis `g2WittU`
where `g2Torus θ₁ θ₂` is diagonal with weights `(1,1), (1,0), (0,1), (0,0), (0,-1), (-1,0), (-1,-1)`:
1. Unitary Witt change-of-basis `g2WittU`, `g2StdMat (g : CompactG2)`, exact diagonalization on `g2Torus`.
2. `G2C ≃ₗ⁅ℂ⁆ G2OctonionRepBridge.g2Lie`, `finrank ℂ G2C = 14`, `[LieAlgebra.IsKilling ℂ G2C]`, and
   conjugate-transpose closure `g2ConjTranspose : G2C → G2C`.
3. Explicit 14-element Chevalley basis (diagonal Cartan `g2CartanLie` + 6 strictly upper-triangular
   positive root vectors + 6 negative root vectors), all 12 roots and coroots via `IsSl2Triple`.
4. Positive base `g2PosBase = {α₁ = (0,1), α₂ = (1,-1)}`, `weylRho g2PosBase = g2WtFun 3 2`, and
   exact Weyl group identification `g2WeylGroup_equiv_exists : ∃ e : WeylG2 ≃ weylGroup, ...`.
-/

namespace EverythingIsALie.CompactLie.G2Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat7C := Matrix (Fin 7) (Fin 7) ℂ
abbrev Vec7C := Fin 7 → ℂ
private def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
private def r2 : ℂ := s2⁻¹
private lemma s2_re : s2.re = Real.sqrt 2 := rfl
private lemma s2_im : s2.im = 0 := rfl
private lemma r2_re : r2.re = (Real.sqrt 2)⁻¹ := by simp [r2, s2, ← Complex.ofReal_inv]
private lemma r2_im : r2.im = 0 := by simp [r2, s2, ← Complex.ofReal_inv]
private lemma sqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
private lemma inv_sqrt2_eq : (Real.sqrt 2)⁻¹ = 2⁻¹ * Real.sqrt 2 := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]; linarith [sqrt2_mul]
private lemma s2_sq : s2 * s2 = 2 := by rw [s2, ← Complex.ofReal_mul, sqrt2_mul]; norm_num
private lemma s2_conj : (starRingEnd ℂ) s2 = s2 := Complex.conj_ofReal _

/-! ### 1. Unitary Witt Basis `g2WittU`, Standard Matrix `g2StdMat`, and `G2C` -/

/-- Unitary Witt change-of-basis matrix with columns `(v₂, u₀, u₁, e₀, v₁, v₀, u₂)`. -/
def g2WittU : Mat7C := Matrix.of ![
  ![0, 0, 0, 1, 0, 0, 0], ![0, r2, 0, 0, 0, r2, 0], ![0, -Complex.I * r2, 0, 0, 0, Complex.I * r2, 0],
  ![0, 0, r2, 0, r2, 0, 0], ![0, 0, -Complex.I * r2, 0, Complex.I * r2, 0, 0],
  ![r2, 0, 0, 0, 0, 0, r2], ![Complex.I * r2, 0, 0, 0, 0, 0, -Complex.I * r2]]
lemma g2WittU_conjTranspose_mul : g2WittUᴴ * g2WittU = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU] <;> (apply Complex.ext <;> (simp [r2_re, r2_im, inv_sqrt2_eq]; try nlinarith [sqrt2_mul]))
lemma g2WittU_mul_conjTranspose : g2WittU * g2WittUᴴ = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU] <;> (apply Complex.ext <;> (simp [r2_re, r2_im, inv_sqrt2_eq]; try nlinarith [sqrt2_mul]))

/-- Complexified `7 × 7` matrix of `g : CompactG2` in the unitary Witt basis `g2WittU`. -/
def g2StdMat (g : CompactG2) : Mat7C := g2WittUᴴ * g.1.1.map Complex.ofReal * g2WittU
private lemma map_ofReal_mul (A B : Mat7R) : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := Matrix.ext fun i j => Complex.ofRealHom.map_matrix_mul A B i j
private lemma map_ofReal_one : (1 : Mat7R).map Complex.ofReal = (1 : Mat7C) := Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma g2StdMat_one : g2StdMat 1 = 1 := by change g2WittUᴴ * (1 : Mat7R).map Complex.ofReal * g2WittU = 1; rw [map_ofReal_one, Matrix.mul_one, g2WittU_conjTranspose_mul]
lemma g2StdMat_mul (g h : CompactG2) : g2StdMat (g * h) = g2StdMat g * g2StdMat h := by
  calc g2StdMat (g * h) = g2WittUᴴ * (g.1.1.map Complex.ofReal * (1 : Mat7C) * h.1.1.map Complex.ofReal) * g2WittU := by change g2WittUᴴ * (g.1.1 * h.1.1).map Complex.ofReal * g2WittU = _; rw [map_ofReal_mul, Matrix.mul_one]
    _ = (g2WittUᴴ * g.1.1.map Complex.ofReal * g2WittU) * (g2WittUᴴ * h.1.1.map Complex.ofReal * g2WittU) := by rw [← g2WittU_mul_conjTranspose]; simp only [Matrix.mul_assoc]
lemma g2StdMat_conjTranspose_mul (g : CompactG2) : (g2StdMat g)ᴴ * g2StdMat g = 1 := by
  have hmap : (g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal = 1 := by
    have hgt : g.1.1ᵀ * g.1.1 = 1 := by have h := g.1.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
    rw [show (g.1.1.map Complex.ofReal)ᴴ = g.1.1ᵀ.map Complex.ofReal from Matrix.ext fun i j => by simp, ← map_ofReal_mul, hgt, map_ofReal_one]
  calc (g2StdMat g)ᴴ * g2StdMat g = g2WittUᴴ * (g.1.1.map Complex.ofReal)ᴴ * (g2WittU * g2WittUᴴ) * g.1.1.map Complex.ofReal * g2WittU := by simp only [g2StdMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = g2WittUᴴ * ((g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal) * g2WittU := by rw [g2WittU_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hmap, Matrix.mul_one, g2WittU_conjTranspose_mul]

/-- Torus eigenvalues in the Witt basis `(v₂, u₀, u₁, e₀, v₁, v₀, u₂)`. -/
def g2TorusDiag7 (θ₁ θ₂ : ℝ) : Fin 7 → ℂ :=
  ![Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I), Complex.exp ((θ₁ : ℂ) * Complex.I),
    Complex.exp ((θ₂ : ℂ) * Complex.I), 1, Complex.exp (-((θ₂ : ℂ) * Complex.I)),
    Complex.exp (-((θ₁ : ℂ) * Complex.I)), Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))]
private lemma witt_conj_eq (M N : Mat7C) (h : M * g2WittU = g2WittU * N) : g2WittUᴴ * M * g2WittU = N := by
  calc g2WittUᴴ * M * g2WittU = g2WittUᴴ * (M * g2WittU) := Matrix.mul_assoc _ _ _
    _ = (g2WittUᴴ * g2WittU) * N := by rw [h, Matrix.mul_assoc]
    _ = N := by rw [g2WittU_conjTranspose_mul, Matrix.one_mul]
private lemma g2Torus_ofReal_eq (θ₁ θ₂ : ℝ) :
    (g2Torus θ₁ θ₂).1.1.map Complex.ofReal =
      Matrix.of ![![(1 : ℂ), 0, 0, 0, 0, 0, 0], ![0, (Real.cos θ₁ : ℂ), -(Real.sin θ₁ : ℂ), 0, 0, 0, 0], ![0, (Real.sin θ₁ : ℂ), (Real.cos θ₁ : ℂ), 0, 0, 0, 0],
        ![0, 0, 0, (Real.cos θ₂ : ℂ), -(Real.sin θ₂ : ℂ), 0, 0], ![0, 0, 0, (Real.sin θ₂ : ℂ), (Real.cos θ₂ : ℂ), 0, 0],
        ![0, 0, 0, 0, 0, (Real.cos (θ₁ + θ₂) : ℂ), (Real.sin (θ₁ + θ₂) : ℂ)], ![0, 0, 0, 0, 0, -(Real.sin (θ₁ + θ₂) : ℂ), (Real.cos (θ₁ + θ₂) : ℂ)]] := by
  have hre (t : ℝ) : (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have him (t : ℝ) : (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  have hre3 : (Complex.exp (-(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I))).re = Real.cos (θ₁ + θ₂) := by rw [show -(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I by push_cast; ring, hre, Real.cos_neg]
  have him3 : (Complex.exp (-(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I))).im = -Real.sin (θ₁ + θ₂) := by rw [show -(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I by push_cast; ring, him, Real.sin_neg]
  ext i j; change ((su3ToG2Mat (su3Torus θ₁ θ₂).1 i j : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;> simp [su3ToG2Mat, su3Torus, su3TorusDiag, ofRC3, toRC3, basis7, Matrix.mulVec_diagonal, hre, him, hre3, him3]
/-- On the maximal torus `g2Torus`, `g2StdMat` is literally diagonal with weights `g2TorusDiag7`. -/
theorem g2StdMat_torus (θ₁ θ₂ : ℝ) : g2StdMat (g2Torus θ₁ θ₂) = Matrix.diagonal (g2TorusDiag7 θ₁ θ₂) := by
  apply witt_conj_eq; rw [g2Torus_ofReal_eq]
  have he (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hem (t : ℝ) : Complex.exp (-((t : ℂ) * Complex.I)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have he3 : Complex.exp (((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I) = (Real.cos (θ₁ + θ₂) : ℂ) + (Real.sin (θ₁ + θ₂) : ℂ) * Complex.I := by rw [← Complex.ofReal_add]; exact he (θ₁ + θ₂)
  have hem3 : Complex.exp (-(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I)) = (Real.cos (θ₁ + θ₂) : ℂ) - (Real.sin (θ₁ + θ₂) : ℂ) * Complex.I := by rw [← Complex.ofReal_add]; exact hem (θ₁ + θ₂)
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU, g2TorusDiag7, he, hem, he3, hem3] <;> (apply Complex.ext <;> simp [r2_re, r2_im] <;> ring)

/-- Unitary bridge matrix `g2BridgeU` sending Witt coordinates to `G2OctonionRepBridge` coordinates. -/
def g2BridgeU : Mat7C := g2WittU.submatrix fanoPerm id
lemma g2BridgeU_conjTranspose_mul : g2BridgeUᴴ * g2BridgeU = 1 := by
  ext j k; simp only [g2BridgeU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  rw [Equiv.sum_comp fanoPerm (fun m => star (g2WittU m j) * g2WittU m k)]; exact congrFun (congrFun g2WittU_conjTranspose_mul j) k
lemma g2BridgeU_mul_conjTranspose : g2BridgeU * g2BridgeUᴴ = 1 := by
  ext i l; simp only [g2BridgeU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun g2WittU_mul_conjTranspose (fanoPerm i)) (fanoPerm l)
private abbrev G2Bridge := G2OctonionRepBridge.g2Lie
private lemma g2BridgeU_conj_left (M : Mat7C) : g2BridgeU * (g2BridgeUᴴ * M * g2BridgeU) * g2BridgeUᴴ = M := by
  calc g2BridgeU * (g2BridgeUᴴ * M * g2BridgeU) * g2BridgeUᴴ = (g2BridgeU * g2BridgeUᴴ) * M * (g2BridgeU * g2BridgeUᴴ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [g2BridgeU_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
private lemma g2BridgeU_conj_right (M : Mat7C) : g2BridgeUᴴ * (g2BridgeU * M * g2BridgeUᴴ) * g2BridgeU = M := by
  calc g2BridgeUᴴ * (g2BridgeU * M * g2BridgeUᴴ) * g2BridgeU = (g2BridgeUᴴ * g2BridgeU) * M * (g2BridgeUᴴ * g2BridgeU) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [g2BridgeU_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]

/-- Complex exceptional Lie algebra `G2C = 𝔤₂(ℂ)` in the unitary Witt basis `g2WittU`. -/
def G2C : LieSubalgebra ℂ Mat7C where
  carrier := {X : Mat7C | g2BridgeU * X * g2BridgeUᴴ ∈ G2Bridge}
  zero_mem' := by simp [G2Bridge]
  add_mem' {X Y} hX hY := by change g2BridgeU * (X + Y) * g2BridgeUᴴ ∈ G2Bridge; rw [Matrix.mul_add, Matrix.add_mul]; exact G2Bridge.add_mem hX hY
  smul_mem' c {X} hX := by change g2BridgeU * (c • X) * g2BridgeUᴴ ∈ G2Bridge; rw [Matrix.mul_smul, Matrix.smul_mul]; exact G2Bridge.smul_mem c hX
  lie_mem' {X Y} hX hY := by
    change g2BridgeU * (X * Y - Y * X) * g2BridgeUᴴ ∈ G2Bridge
    have hbr : g2BridgeU * (X * Y - Y * X) * g2BridgeUᴴ = (g2BridgeU * X * g2BridgeUᴴ) * (g2BridgeU * Y * g2BridgeUᴴ) - (g2BridgeU * Y * g2BridgeUᴴ) * (g2BridgeU * X * g2BridgeUᴴ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [show g2BridgeUᴴ * (g2BridgeU * (Y * g2BridgeUᴴ)) = Y * g2BridgeUᴴ by rw [← Matrix.mul_assoc, g2BridgeU_conjTranspose_mul, Matrix.one_mul],
        show g2BridgeUᴴ * (g2BridgeU * (X * g2BridgeUᴴ)) = X * g2BridgeUᴴ by rw [← Matrix.mul_assoc, g2BridgeU_conjTranspose_mul, Matrix.one_mul]]
    rw [hbr]; exact G2Bridge.lie_mem hX hY

/-- Explicit Lie algebra isomorphism `G2OctonionRepBridge.g2Lie ≃ₗ⁅ℂ⁆ G2C`. -/
def g2LieEquiv : G2Bridge ≃ₗ⁅ℂ⁆ G2C where
  toFun Y := ⟨g2BridgeUᴴ * Y.1 * g2BridgeU, by change g2BridgeU * (g2BridgeUᴴ * Y.1 * g2BridgeU) * g2BridgeUᴴ ∈ G2Bridge; rw [g2BridgeU_conj_left]; exact Y.2⟩
  invFun X := ⟨g2BridgeU * X.1 * g2BridgeUᴴ, X.2⟩
  left_inv Y := Subtype.ext (g2BridgeU_conj_left Y.1)
  right_inv X := Subtype.ext (g2BridgeU_conj_right X.1)
  map_add' X Y := Subtype.ext <| by change g2BridgeUᴴ * (X.1 + Y.1) * g2BridgeU = g2BridgeUᴴ * X.1 * g2BridgeU + g2BridgeUᴴ * Y.1 * g2BridgeU; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := Subtype.ext <| by change g2BridgeUᴴ * (c • X.1) * g2BridgeU = c • (g2BridgeUᴴ * X.1 * g2BridgeU); rw [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {X Y} := Subtype.ext <| by
    change g2BridgeUᴴ * (X.1 * Y.1 - Y.1 * X.1) * g2BridgeU = (g2BridgeUᴴ * X.1 * g2BridgeU) * (g2BridgeUᴴ * Y.1 * g2BridgeU) - (g2BridgeUᴴ * Y.1 * g2BridgeU) * (g2BridgeUᴴ * X.1 * g2BridgeU)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [show g2BridgeU * (g2BridgeUᴴ * (Y.1 * g2BridgeU)) = Y.1 * g2BridgeU by rw [← Matrix.mul_assoc, g2BridgeU_mul_conjTranspose, Matrix.one_mul],
      show g2BridgeU * (g2BridgeUᴴ * (X.1 * g2BridgeU)) = X.1 * g2BridgeU by rw [← Matrix.mul_assoc, g2BridgeU_mul_conjTranspose, Matrix.one_mul]]
theorem finrank_G2C : Module.finrank ℂ G2C = 14 := by rw [← g2LieEquiv.toLinearEquiv.finrank_eq]; exact G2OctonionRepBridge.finrank_g2Lie

/-- `G2C` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ G2C]`, transferred from `G2OctonionRepBridge.g2Lie_isKilling`. -/
instance g2C_isKilling : LieAlgebra.IsKilling ℂ G2C := by
  have hkf (X Y : G2Bridge) : killingForm ℂ G2C (g2LieEquiv X) (g2LieEquiv Y) = killingForm ℂ G2Bridge X Y := by
    rw [killingForm_apply_apply, killingForm_apply_apply]
    have had : LieAlgebra.ad ℂ G2C (g2LieEquiv X) ∘ₗ LieAlgebra.ad ℂ G2C (g2LieEquiv Y) = g2LieEquiv.toLinearEquiv.conj (LieAlgebra.ad ℂ G2Bridge X ∘ₗ LieAlgebra.ad ℂ G2Bridge Y) :=
      LinearMap.ext fun v => by simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.conj_apply]; change ⁅g2LieEquiv X, ⁅g2LieEquiv Y, v⁆⁆ = g2LieEquiv ⁅X, ⁅Y, g2LieEquiv.symm v⁆⁆; rw [g2LieEquiv.map_lie, g2LieEquiv.map_lie, g2LieEquiv.apply_symm_apply]
    rw [had, LinearMap.trace_conj']
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have hB0 : g2LieEquiv.symm A ∈ (⊤ : LieIdeal ℂ G2Bridge).killingCompl := fun B _ => by have h := hA (g2LieEquiv B); rw [← g2LieEquiv.apply_symm_apply A] at h; rwa [hkf] at h
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot (R := ℂ) (L := G2Bridge)] at hB0
  have h0 : g2LieEquiv.symm A = 0 := hB0; rw [← g2LieEquiv.apply_symm_apply A, h0, map_zero]

/-- Conjugate transpose preserves `G2C`. -/
def g2ConjTranspose (X : G2C) : G2C :=
  ⟨X.1ᴴ, by
    change g2BridgeU * X.1ᴴ * g2BridgeUᴴ ∈ G2Bridge
    rw [show g2BridgeU * X.1ᴴ * g2BridgeUᴴ = (g2BridgeU * X.1 * g2BridgeUᴴ)ᴴ by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]]
    set Y := g2BridgeU * X.1 * g2BridgeUᴴ; have hY : Y ∈ G2Bridge := X.2
    have hct : Yᴴ = -(Y.map star) := by ext i j; rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply, show Y j i = Yᵀ i j from rfl, G2OctonionRepBridge.g2Lie_skew hY, Matrix.neg_apply, star_neg]
    rw [hct]; apply G2Bridge.neg_mem; change G2OctonionRepBridge.IsOctCrossDeriv (Y.map star); rw [G2OctonionRepBridge.isOctCrossDeriv_iff_tensor]
    intro i j k; have hs := congrArg star ((G2OctonionRepBridge.isOctCrossDeriv_iff_tensor Y).mp hY i j k)
    simp only [star_sum, star_sub, star_mul', star_zero, G2OctonionRepBridge.fanoEps, star_intCast] at hs; simpa only [Matrix.map_apply, G2OctonionRepBridge.fanoEps] using hs⟩
@[simp] lemma g2ConjTranspose_val (X : G2C) : (g2ConjTranspose X).1 = X.1ᴴ := rfl
lemma g2ConjTranspose_lie (X Y : G2C) : g2ConjTranspose ⁅X, Y⁆ = ⁅g2ConjTranspose Y, g2ConjTranspose X⁆ := Subtype.ext <| by
  change (X.1 * Y.1 - Y.1 * X.1)ᴴ = Y.1ᴴ * X.1ᴴ - X.1ᴴ * Y.1ᴴ; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
/-! ### 2. Explicit 14-Element Chevalley Basis and Diagonal Cartan Subalgebra -/
def g2MatA01Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,-1,0,0,0,0,0],![0,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def g2MatB01Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,0,0,0,0,0,0],![0,0,0,0,-1,0,0],![0,0,0,1,0,0,0],![0,0,-1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def g2MatA12Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,-1,0,0,0],![0,0,0,0,-1,0,0]]
private def g2MatB12Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,-1],![0,0,0,0,0,1,0],![0,0,0,0,-1,0,0],![0,0,0,1,0,0,0]]
private def g2MatJ1Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,-1,0]]
def g2MatRZ : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![![0,-1,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0]]
private lemma g2C_mem_of_intMat (M : Matrix (Fin 7) (Fin 7) ℤ)
    (hM : ∀ i j k : Fin 7, ∑ m : Fin 7, (M (fanoPerm k) (fanoPerm m) * G2OctonionRepBridge.fanoEpsZ i j m - M (fanoPerm m) (fanoPerm i) * G2OctonionRepBridge.fanoEpsZ m j k - M (fanoPerm m) (fanoPerm j) * G2OctonionRepBridge.fanoEpsZ i m k) = 0) :
    g2WittUᴴ * M.map Int.cast * g2WittU ∈ G2C := by
  change g2BridgeU * (g2WittUᴴ * M.map Int.cast * g2WittU) * g2BridgeUᴴ ∈ G2Bridge
  have heq : g2BridgeU * (g2WittUᴴ * M.map Int.cast * g2WittU) * g2BridgeUᴴ = (M.map Int.cast).submatrix fanoPerm fanoPerm := by
    have hL : g2BridgeU * g2WittUᴴ = (1 : Mat7C).submatrix fanoPerm id := by ext i j; simp only [g2BridgeU, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g2WittU_mul_conjTranspose (fanoPerm i)) j
    have hR : g2WittU * g2BridgeUᴴ = (1 : Mat7C).submatrix id fanoPerm := by ext i j; simp only [g2BridgeU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun g2WittU_mul_conjTranspose i) (fanoPerm j)
    calc g2BridgeU * (g2WittUᴴ * M.map Int.cast * g2WittU) * g2BridgeUᴴ = (g2BridgeU * g2WittUᴴ) * M.map Int.cast * (g2WittU * g2BridgeUᴴ) := by simp only [Matrix.mul_assoc]
      _ = (M.map Int.cast).submatrix fanoPerm fanoPerm := by rw [hL, hR]; ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]
  rw [heq]; change G2OctonionRepBridge.IsOctCrossDeriv _; rw [G2OctonionRepBridge.isOctCrossDeriv_iff_tensor]; intro i j k
  have hc := congrArg (Int.cast (R := ℂ)) (hM i j k); push_cast at hc; simpa [G2OctonionRepBridge.fanoEps] using hc
private lemma g2IntGens_mem :
    g2WittUᴴ * g2MatA01Z.map Int.cast * g2WittU ∈ G2C ∧ g2WittUᴴ * g2MatB01Z.map Int.cast * g2WittU ∈ G2C ∧
    g2WittUᴴ * g2MatA12Z.map Int.cast * g2WittU ∈ G2C ∧ g2WittUᴴ * g2MatB12Z.map Int.cast * g2WittU ∈ G2C ∧
    g2WittUᴴ * g2MatJ1Z.map Int.cast * g2WittU ∈ G2C ∧ g2WittUᴴ * g2MatRZ.map Int.cast * g2WittU ∈ G2C :=
  ⟨g2C_mem_of_intMat g2MatA01Z (by decide), g2C_mem_of_intMat g2MatB01Z (by decide), g2C_mem_of_intMat g2MatA12Z (by decide),
   g2C_mem_of_intMat g2MatB12Z (by decide), g2C_mem_of_intMat g2MatJ1Z (by decide), g2C_mem_of_intMat g2MatRZ (by decide)⟩

private def matEa2 : Mat7C := Matrix.of ![![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def matEl12 : Mat7C := Matrix.of ![![0,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def matEl21 : Mat7C := Matrix.of ![![0,0,0,0,0,-1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def matEs10 : Mat7C := Matrix.of ![![0,0,-Complex.I,0,0,0,0],![0,0,0,s2,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-s2,0],![0,0,0,0,0,0,Complex.I],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def matEa1 : Mat7C := Matrix.of ![![0,Complex.I,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,s2,0,0,0],![0,0,0,0,-s2,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,-Complex.I],![0,0,0,0,0,0,0]]
private def matEs11 : Mat7C := Matrix.of ![![0,0,0,s2,0,0,0],![0,0,0,0,-Complex.I,0,0],![0,0,0,0,0,Complex.I,0],![0,0,0,0,0,0,-s2],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
private def matH0 : Mat7C := Matrix.diagonal ![1, 1, 0, 0, 0, -1, -1]
private def matH1 : Mat7C := Matrix.diagonal ![1, 0, 1, 0, -1, 0, -1]

private lemma matEa2_mem : matEa2 ∈ G2C := by
  have hcomb : (1 / 2 : ℂ) • (g2WittUᴴ * g2MatA01Z.map Int.cast * g2WittU - Complex.I • (g2WittUᴴ * g2MatB01Z.map Int.cast * g2WittU)) = matEa2 := by
    rw [show g2WittUᴴ * g2MatA01Z.map Int.cast * g2WittU - Complex.I • (g2WittUᴴ * g2MatB01Z.map Int.cast * g2WittU) = g2WittUᴴ * (g2MatA01Z.map Int.cast - Complex.I • g2MatB01Z.map Int.cast) * g2WittU by simp [Matrix.mul_sub, Matrix.sub_mul], ← Matrix.smul_mul, ← Matrix.mul_smul]
    apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatA01Z, g2MatB01Z, matEa2] <;> (apply Complex.ext <;> simp [r2_re, r2_im] <;> ring)
  rw [← hcomb]; exact G2C.smul_mem _ (G2C.sub_mem g2IntGens_mem.1 (G2C.smul_mem _ g2IntGens_mem.2.1))
private lemma matEl12_mem : matEl12 ∈ G2C := by
  have hcomb : (1 / 2 : ℂ) • (g2WittUᴴ * g2MatA12Z.map Int.cast * g2WittU - Complex.I • (g2WittUᴴ * g2MatB12Z.map Int.cast * g2WittU)) = matEl12 := by
    rw [show g2WittUᴴ * g2MatA12Z.map Int.cast * g2WittU - Complex.I • (g2WittUᴴ * g2MatB12Z.map Int.cast * g2WittU) = g2WittUᴴ * (g2MatA12Z.map Int.cast - Complex.I • g2MatB12Z.map Int.cast) * g2WittU by simp [Matrix.mul_sub, Matrix.sub_mul], ← Matrix.smul_mul, ← Matrix.mul_smul]
    apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatA12Z, g2MatB12Z, matEl12] <;> (apply Complex.ext <;> simp [r2_re, r2_im] <;> ring)
  rw [← hcomb]; exact G2C.smul_mem _ (G2C.sub_mem g2IntGens_mem.2.2.1 (G2C.smul_mem _ g2IntGens_mem.2.2.2.1))
private lemma matH0_mem : matH0 ∈ G2C := by
  have hcomb : (-Complex.I) • (g2WittUᴴ * g2MatJ1Z.map Int.cast * g2WittU) = matH0 := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]; apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatJ1Z, matH0] <;> (apply Complex.ext <;> simp [r2_re, r2_im])
  rw [← hcomb]; exact G2C.smul_mem _ g2IntGens_mem.2.2.2.2.1
private def matRw : Mat7C := Matrix.of ![
  ![0,0,-Complex.I/2,0,Complex.I/2,0,0], ![0,0,0,r2,0,0,0], ![-Complex.I/2,0,0,0,0,0,-Complex.I/2], ![0,-r2,0,0,0,-r2,0],
  ![Complex.I/2,0,0,0,0,0,Complex.I/2], ![0,0,0,r2,0,0,0], ![0,0,-Complex.I/2,0,Complex.I/2,0,0]]
private lemma g2MatRZ_witt_matRw : g2WittUᴴ * g2MatRZ.map Int.cast * g2WittU = matRw := by
  apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatRZ, matRw] <;> (apply Complex.ext <;> (simp [r2_re, r2_im, inv_sqrt2_eq]; try nlinarith [sqrt2_mul]))
private lemma matRw_eq : matRw = (1 / 2 : ℂ) • (matEs10 - matEs10ᴴ) - (Complex.I / 2 : ℂ) • (matEl12 + matEl12ᴴ) := by
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [matRw, matEs10, matEl12, s2_conj] <;> (apply Complex.ext <;> (simp [s2_re, s2_im, r2_re, r2_im, inv_sqrt2_eq]; try ring))
private lemma matEs10_mem : matEs10 ∈ G2C := by
  let S : Mat7C := g2WittUᴴ * g2MatRZ.map Int.cast * g2WittU + (Complex.I / 2 : ℂ) • (matEl12 + matEl12ᴴ)
  have hS_mem : S ∈ G2C := G2C.add_mem g2IntGens_mem.2.2.2.2.2 (G2C.smul_mem _ (G2C.add_mem matEl12_mem (g2ConjTranspose ⟨matEl12, matEl12_mem⟩).2))
  have hS_eq : S = (1 / 2 : ℂ) • (matEs10 - matEs10ᴴ) := by dsimp only [S]; rw [g2MatRZ_witt_matRw, matRw_eq]; abel
  have hcomb : S + (matH0 * S - S * matH0) = matEs10 := by
    rw [hS_eq]; ext i j; simp only [matH0, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [matEs10, s2_conj] <;> ring
  rw [← hcomb]; exact G2C.add_mem hS_mem (G2C.lie_mem matH0_mem hS_mem)
private lemma matEl21_eq : matEa2 * matEl12 - matEl12 * matEa2 = matEl21 := by ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEa2, matEl12, matEl21]
private lemma matEl21_mem : matEl21 ∈ G2C := matEl21_eq ▸ G2C.lie_mem matEa2_mem matEl12_mem
private lemma matEa1_eq : matEa2ᴴ * matEs10 - matEs10 * matEa2ᴴ = matEa1 := by ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEa2, matEs10, matEa1]
private lemma matEa1_mem : matEa1 ∈ G2C := matEa1_eq ▸ G2C.lie_mem (g2ConjTranspose ⟨matEa2, matEa2_mem⟩).2 matEs10_mem
private lemma matEs11_eq : (-(1 / 2 : ℂ) * Complex.I) • (matEa1 * matEs10 - matEs10 * matEa1) = matEs11 := by
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [matEa1, matEs10, matEs11] <;> (apply Complex.ext <;> simp [s2_re, s2_im] <;> nlinarith [sqrt2_mul])
private lemma matEs11_mem : matEs11 ∈ G2C := matEs11_eq ▸ G2C.smul_mem _ (G2C.lie_mem matEa1_mem matEs10_mem)
private lemma matH1_mem : matH1 ∈ G2C := (show matEl12 * matEl12ᴴ - matEl12ᴴ * matEl12 = matH1 by ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEl12, matH1]) ▸ G2C.lie_mem matEl12_mem (g2ConjTranspose ⟨matEl12, matEl12_mem⟩).2
/-- Explicit 14 Chevalley basis elements of `G2C`. -/
def g2H : Fin 2 → G2C | 0 => ⟨matH0, matH0_mem⟩ | 1 => ⟨matH1, matH1_mem⟩
def g2Ea1 : G2C := ⟨matEa1, matEa1_mem⟩
def g2Fa1 : G2C := g2ConjTranspose g2Ea1
def g2Ea2 : G2C := ⟨matEa2, matEa2_mem⟩
def g2Fa2 : G2C := g2ConjTranspose g2Ea2
def g2Es10 : G2C := ⟨matEs10, matEs10_mem⟩
def g2Fs10 : G2C := g2ConjTranspose g2Es10
def g2Es11 : G2C := ⟨matEs11, matEs11_mem⟩
def g2Fs11 : G2C := g2ConjTranspose g2Es11
def g2El12 : G2C := ⟨matEl12, matEl12_mem⟩
def g2Fl12 : G2C := g2ConjTranspose g2El12
def g2El21 : G2C := ⟨matEl21, matEl21_mem⟩
def g2Fl21 : G2C := g2ConjTranspose g2El21
lemma g2_lie_Ea2_El12 : ⁅g2Ea2, g2El12⁆ = g2El21 := Subtype.ext matEl21_eq
lemma g2_lie_Fa2_Es10 : ⁅g2Fa2, g2Es10⁆ = g2Ea1 := Subtype.ext matEa1_eq
lemma g2_lie_Ea1_Es10 : (-(1 / 2 : ℂ) * Complex.I) • ⁅g2Ea1, g2Es10⁆ = g2Es11 := Subtype.ext matEs11_eq
lemma g2Witt_matA01 : g2WittUᴴ * g2MatA01Z.map Int.cast * g2WittU = (g2Ea2 - g2Fa2).1 := by
  apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatA01Z, g2Ea2, g2Fa2, matEa2]
lemma g2Witt_matA12 : g2WittUᴴ * g2MatA12Z.map Int.cast * g2WittU = (g2El12 - g2Fl12).1 := by
  apply witt_conj_eq; ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [g2WittU, g2MatA12Z, g2El12, g2Fl12, matEl12]
lemma g2Witt_matR : g2WittUᴴ * g2MatRZ.map Int.cast * g2WittU = ((1 / 2 : ℂ) • (g2Es10 - g2Fs10) - (Complex.I / 2 : ℂ) • (g2El12 + g2Fl12)).1 := g2MatRZ_witt_matRw.trans matRw_eq
lemma g2Ea1_col0 (i : Fin 7) : g2Ea1.1 i 0 = 0 := by fin_cases i <;> simp [g2Ea1, matEa1]
lemma g2Ea1_col1 (i : Fin 7) (hi : i ≠ 0) : g2Ea1.1 i 1 = 0 := by fin_cases i <;> first | exact absurd rfl hi | simp [g2Ea1, matEa1]
lemma g2Ea2_col01 (i : Fin 7) : g2Ea2.1 i 0 = 0 ∧ g2Ea2.1 i 1 = 0 := by fin_cases i <;> simp [g2Ea2, matEa2]

/-- Diagonal Cartan subalgebra `g2CartanLie = span {g2H 0, g2H 1} ⊂ G2C`. -/
def g2CartanLie : LieSubalgebra ℂ G2C where
  carrier := {H : G2C | ∃ c₀ c₁ : ℂ, H = c₀ • g2H 0 + c₁ • g2H 1}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩; exact ⟨a₀ + b₀, a₁ + b₁, by module⟩
  smul_mem' := by rintro c _ ⟨a₀, a₁, rfl⟩; exact ⟨c * a₀, c * a₁, by module⟩
  lie_mem' := by
    rintro _ _ ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
    have h01 : ⁅g2H 0, g2H 1⁆ = 0 := Subtype.ext <| by change matH0 * matH1 - matH1 * matH0 = 0; rw [matH0, matH1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]; congr 1; ext i; ring
    have h10 : ⁅g2H 1, g2H 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
    exact ⟨0, 0, by simp [lie_add, add_lie, smul_lie, lie_smul, h01, h10]⟩
def g2CartanH : Fin 2 → g2CartanLie | 0 => ⟨g2H 0, 1, 0, by simp⟩ | 1 => ⟨g2H 1, 0, 1, by simp⟩
@[simp] lemma g2CartanH_coe (i : Fin 2) : (g2CartanH i : G2C) = g2H i := by fin_cases i <;> rfl
@[simp] lemma g2H0_11 : (g2H 0).1 1 1 = 1 := rfl
@[simp] lemma g2H0_22 : (g2H 0).1 2 2 = 0 := rfl
@[simp] lemma g2H1_11 : (g2H 1).1 1 1 = 0 := rfl
@[simp] lemma g2H1_22 : (g2H 1).1 2 2 = 1 := rfl
lemma g2Cartan_decomp (H : g2CartanLie) : (H : G2C) = H.1.1 1 1 • g2H 0 + H.1.1 2 2 • g2H 1 := by
  rcases H.2 with ⟨c₀, c₁, h⟩; rw [show H.1.1 1 1 = c₀ by rw [h]; simp [g2H, matH0, matH1], show H.1.1 2 2 = c₁ by rw [h]; simp [g2H, matH0, matH1], h]
lemma g2Cartan_val_eq_diagonal (H : g2CartanLie) :
    H.1.1 = Matrix.diagonal ![H.1.1 1 1 + H.1.1 2 2, H.1.1 1 1, H.1.1 2 2, 0, -H.1.1 2 2, -H.1.1 1 1, -(H.1.1 1 1 + H.1.1 2 2)] := by
  rw [congrArg Subtype.val (g2Cartan_decomp H)]; ext i j; fin_cases i <;> fin_cases j <;> (simp [g2H, matH0, matH1]; try ring)
instance g2CartanLie_isLieAbelian : IsLieAbelian g2CartanLie :=
  ⟨fun x y => Subtype.ext <| Subtype.ext <| by change x.1.1 * y.1.1 - y.1.1 * x.1.1 = 0; rw [g2Cartan_val_eq_diagonal x, g2Cartan_val_eq_diagonal y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]; congr 1; ext i; ring⟩
/-- Weight functional `H ↦ c₁ * H_{1,1} + c₂ * H_{2,2}` on `g2CartanLie`. -/
def g2WtFun (c₁ c₂ : ℂ) : Module.Dual ℂ g2CartanLie where
  toFun H := c₁ * H.1.1 1 1 + c₂ * H.1.1 2 2
  map_add' _ _ := by change c₁ * (_ + _) + c₂ * (_ + _) = _; ring
  map_smul' _ _ := by simp only [RingHom.id_apply]; change c₁ * (_ * _) + c₂ * (_ * _) = _ * _; ring
@[simp] lemma g2WtFun_H0 (c₁ c₂ : ℂ) : g2WtFun c₁ c₂ (g2CartanH 0) = c₁ := by simp [g2WtFun]
@[simp] lemma g2WtFun_H1 (c₁ c₂ : ℂ) : g2WtFun c₁ c₂ (g2CartanH 1) = c₂ := by simp [g2WtFun]

private lemma g2_cartan_bracket_aux (H : g2CartanLie) (X : G2C) (c₁ c₂ : ℂ)
    (h : ∀ i j : Fin 7, (![H.1.1 1 1 + H.1.1 2 2, H.1.1 1 1, H.1.1 2 2, 0, -H.1.1 2 2, -H.1.1 1 1, -(H.1.1 1 1 + H.1.1 2 2)] i -
      ![H.1.1 1 1 + H.1.1 2 2, H.1.1 1 1, H.1.1 2 2, 0, -H.1.1 2 2, -H.1.1 1 1, -(H.1.1 1 1 + H.1.1 2 2)] j) * X.1 i j = (c₁ * H.1.1 1 1 + c₂ * H.1.1 2 2) * X.1 i j) :
    ⁅(H : G2C), X⁆ = g2WtFun c₁ c₂ H • X := by
  apply Subtype.ext; ext i j; change (H.1.1 * X.1 - X.1 * H.1.1) i j = (c₁ * H.1.1 1 1 + c₂ * H.1.1 2 2) * X.1 i j
  conv_lhs => rw [g2Cartan_val_eq_diagonal H]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; linear_combination h i j
private lemma g2_cartan_bracket_neg {X : G2C} {c₁ c₂ : ℂ} (h1 : star c₁ = c₁) (h2 : star c₂ = c₂)
    (hbr : ∀ H : g2CartanLie, ⁅(H : G2C), X⁆ = g2WtFun c₁ c₂ H • X) (H : g2CartanLie) :
    ⁅(H : G2C), g2ConjTranspose X⁆ = g2WtFun (-c₁) (-c₂) H • g2ConjTranspose X := by
  let H' : g2CartanLie := star (H.1.1 1 1) • g2CartanH 0 + star (H.1.1 2 2) • g2CartanH 1
  have hH' : H'.1.1 = H.1.1ᴴ := by rw [show H'.1.1 = star (H.1.1 1 1) • matH0 + star (H.1.1 2 2) • matH1 from rfl, g2Cartan_val_eq_diagonal H]; ext i j; fin_cases i <;> fin_cases j <;> (simp [matH0, matH1]; try ring)
  have heq := congrArg (fun M : G2C => M.1ᴴ) (hbr H')
  change (H'.1.1 * X.1 - X.1 * H'.1.1)ᴴ = (g2WtFun c₁ c₂ H' • X.1)ᴴ at heq
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH', Matrix.conjTranspose_conjTranspose] at heq
  apply Subtype.ext; change H.1.1 * X.1ᴴ - X.1ᴴ * H.1.1 = g2WtFun (-c₁) (-c₂) H • X.1ᴴ
  have hwt : star (g2WtFun c₁ c₂ H') = -g2WtFun (-c₁) (-c₂) H := by simp only [H', map_add, map_smul, g2WtFun_H0, g2WtFun_H1, smul_eq_mul, star_add, star_mul', star_star, h1, h2]; simp [g2WtFun]; ring
  rw [hwt] at heq; rw [show H.1.1 * X.1ᴴ - X.1ᴴ * H.1.1 = -(X.1ᴴ * H.1.1 - H.1.1 * X.1ᴴ) by abel, heq, neg_smul, neg_neg]
lemma g2_cartan_brackets (H : g2CartanLie) :
    (⁅(H : G2C), g2Ea1⁆ = g2WtFun 0 1 H • g2Ea1 ∧ ⁅(H : G2C), g2Fa1⁆ = g2WtFun 0 (-1) H • g2Fa1) ∧
    (⁅(H : G2C), g2Ea2⁆ = g2WtFun 1 (-1) H • g2Ea2 ∧ ⁅(H : G2C), g2Fa2⁆ = g2WtFun (-1) 1 H • g2Fa2) ∧
    (⁅(H : G2C), g2Es10⁆ = g2WtFun 1 0 H • g2Es10 ∧ ⁅(H : G2C), g2Fs10⁆ = g2WtFun (-1) 0 H • g2Fs10) ∧
    (⁅(H : G2C), g2Es11⁆ = g2WtFun 1 1 H • g2Es11 ∧ ⁅(H : G2C), g2Fs11⁆ = g2WtFun (-1) (-1) H • g2Fs11) ∧
    (⁅(H : G2C), g2El12⁆ = g2WtFun 1 2 H • g2El12 ∧ ⁅(H : G2C), g2Fl12⁆ = g2WtFun (-1) (-2) H • g2Fl12) ∧
    (⁅(H : G2C), g2El21⁆ = g2WtFun 2 1 H • g2El21 ∧ ⁅(H : G2C), g2Fl21⁆ = g2WtFun (-2) (-1) H • g2Fl21) := by
  have ha1 (H' : g2CartanLie) : ⁅(H' : G2C), g2Ea1⁆ = g2WtFun 0 1 H' • g2Ea1 := g2_cartan_bracket_aux H' g2Ea1 0 1 fun i j => by fin_cases i <;> fin_cases j <;> simp [g2Ea1, matEa1]
  have ha2 (H' : g2CartanLie) : ⁅(H' : G2C), g2Ea2⁆ = g2WtFun 1 (-1) H' • g2Ea2 := g2_cartan_bracket_aux H' g2Ea2 1 (-1) fun i j => by fin_cases i <;> fin_cases j <;> (simp [g2Ea2, matEa2]; try ring)
  have hs10 (H' : g2CartanLie) : ⁅(H' : G2C), g2Es10⁆ = g2WtFun 1 0 H' • g2Es10 := g2_cartan_bracket_aux H' g2Es10 1 0 fun i j => by fin_cases i <;> fin_cases j <;> simp [g2Es10, matEs10]
  have hs11 (H' : g2CartanLie) : ⁅(H' : G2C), g2Es11⁆ = g2WtFun 1 1 H' • g2Es11 := g2_cartan_bracket_aux H' g2Es11 1 1 fun i j => by fin_cases i <;> fin_cases j <;> (simp [g2Es11, matEs11]; try ring)
  have hl12 (H' : g2CartanLie) : ⁅(H' : G2C), g2El12⁆ = g2WtFun 1 2 H' • g2El12 := g2_cartan_bracket_aux H' g2El12 1 2 fun i j => by fin_cases i <;> fin_cases j <;> (simp [g2El12, matEl12]; try ring)
  have hl21 (H' : g2CartanLie) : ⁅(H' : G2C), g2El21⁆ = g2WtFun 2 1 H' • g2El21 := g2_cartan_bracket_aux H' g2El21 2 1 fun i j => by fin_cases i <;> fin_cases j <;> (simp [g2El21, matEl21]; try ring)
  exact ⟨⟨ha1 H, by simpa [g2Fa1] using g2_cartan_bracket_neg (by simp) (by simp) ha1 H⟩, ⟨ha2 H, by simpa [g2Fa2] using g2_cartan_bracket_neg (by simp) (by simp) ha2 H⟩,
    ⟨hs10 H, by simpa [g2Fs10] using g2_cartan_bracket_neg (by simp) (by simp) hs10 H⟩, ⟨hs11 H, by simpa [g2Fs11] using g2_cartan_bracket_neg (by simp) (by simp) hs11 H⟩,
    ⟨hl12 H, by simpa [g2Fl12] using g2_cartan_bracket_neg (by simp) (by simp) hl12 H⟩, ⟨hl21 H, by simpa [g2Fl21] using g2_cartan_bracket_neg (by simp) (by simp) hl21 H⟩⟩

def g2Basis14 : Fin 14 → G2C
  | 0 => g2H 0 | 1 => g2H 1 | 2 => g2Ea1 | 3 => g2Fa1 | 4 => g2Ea2 | 5 => g2Fa2 | 6 => g2Es10
  | 7 => g2Fs10 | 8 => g2Es11 | 9 => g2Fs11 | 10 => g2El12 | 11 => g2Fl12 | 12 => g2El21 | 13 => g2Fl21
private lemma g2Basis14_pivot (k m : Fin 14) :
    let p : Fin 14 → Fin 7 × Fin 7 := ![(1, 1), (2, 2), (0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0), (1, 4), (4, 1), (2, 6), (6, 2), (1, 6), (6, 1)]
    (m ≠ k → (g2Basis14 m).1 (p k).1 (p k).2 = 0) ∧ (g2Basis14 k).1 (p k).1 (p k).2 ≠ 0 := by
  dsimp only
  have hval (m : Fin 14) (i j : Fin 7) : (g2Basis14 m).1 i j = match m.1 with
    | 0 => matH0 i j | 1 => matH1 i j | 2 => matEa1 i j | 3 => matEa1ᴴ i j | 4 => matEa2 i j | 5 => matEa2ᴴ i j
    | 6 => matEs10 i j | 7 => matEs10ᴴ i j | 8 => matEs11 i j | 9 => matEs11ᴴ i j | 10 => matEl12 i j | 11 => matEl12ᴴ i j | 12 => matEl21 i j | _ => matEl21ᴴ i j := by fin_cases m <;> rfl
  refine ⟨fun hmk => ?_, ?_⟩
  · rw [hval]; fin_cases k <;> fin_cases m <;> first | exact absurd rfl hmk | simp [matH0, matH1, matEa1, matEa2, matEs10, matEs11, matEl12, matEl21]
  · rw [hval]; fin_cases k <;> simp [matH0, matH1, matEa1, matEa2, matEs10, matEs11, matEl12, matEl21]
lemma g2Basis14_linearIndep : LinearIndependent ℂ g2Basis14 := by
  rw [Fintype.linearIndependent_iff]; intro c hsum k
  let p : Fin 14 → Fin 7 × Fin 7 := ![(1, 1), (2, 2), (0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0), (1, 4), (4, 1), (2, 6), (6, 2), (1, 6), (6, 1)]
  have h0 : ∑ m : Fin 14, c m * (g2Basis14 m).1 (p k).1 (p k).2 = 0 := by have h := congrArg (fun X : G2C => X.1 (p k).1 (p k).2) hsum; simpa [Matrix.sum_apply, Matrix.smul_apply] using h
  rw [Finset.sum_eq_single k (fun m _ hm => by rw [(g2Basis14_pivot k m).1 hm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h0
  exact (mul_eq_zero.mp h0).resolve_right (g2Basis14_pivot k k).2
lemma g2Basis14_span_eq_top : Submodule.span ℂ (Set.range g2Basis14) = ⊤ := g2Basis14_linearIndep.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_G2C])
lemma g2Gen_ne_zero (k : Fin 14) : g2Basis14 k ≠ 0 := g2Basis14_linearIndep.ne_zero k

instance g2CartanLie_isCartanSubalgebra : g2CartanLie.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    let Hreg : g2CartanLie := (3 : ℂ) • g2CartanH 0 + (2 : ℂ) • g2CartanH 1
    have hmem : ⁅(Hreg : G2C), z⁆ ∈ g2CartanLie := by rw [← lie_skew]; exact g2CartanLie.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg.1 Hreg.2)
    have hdiag (i j : Fin 7) (hij : i ≠ j) : z.1 i j = 0 := by
      have h0 : (Hreg.1.1 * z.1 - z.1 * Hreg.1.1) i j = 0 := by have hd := congrFun (congrFun (g2Cartan_val_eq_diagonal ⟨⁅(Hreg : G2C), z⁆, hmem⟩) i) j; rwa [Matrix.diagonal_apply_ne _ hij] at hd
      have hH : Hreg.1.1 = Matrix.diagonal ![5, 3, 2, 0, -2, -3, -5] := by ext a b; fin_cases a <;> fin_cases b <;> simp [Hreg, g2CartanH, g2H, matH0, matH1] <;> norm_num
      rw [hH, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
      have hne : (![(5 : ℂ), 3, 2, 0, -2, -3, -5] i - ![(5 : ℂ), 3, 2, 0, -2, -3, -5] j) ≠ 0 := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp <;> norm_num)
      exact (mul_eq_zero.mp (by linear_combination h0 : (![(5 : ℂ), 3, 2, 0, -2, -3, -5] i - ![(5 : ℂ), 3, 2, 0, -2, -3, -5] j) * z.1 i j = 0)).resolve_left hne
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (g2Basis14_span_eq_top.symm ▸ Submodule.mem_top : z ∈ Submodule.span ℂ (Set.range g2Basis14))
    have hc0 (k : Fin 14) (hk : 2 ≤ k.1) : c k = 0 := by
      let p : Fin 14 → Fin 7 × Fin 7 := ![(1, 1), (2, 2), (0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0), (1, 4), (4, 1), (2, 6), (6, 2), (1, 6), (6, 1)]
      have hne : (p k).1 ≠ (p k).2 := by fin_cases k <;> simp [p] at hk ⊢
      have h0 : ∑ m : Fin 14, c m * (g2Basis14 m).1 (p k).1 (p k).2 = 0 := by have hz0 := hdiag (p k).1 (p k).2 hne; rw [← hc] at hz0; simpa [Matrix.sum_apply, Matrix.smul_apply] using hz0
      rw [Finset.sum_eq_single k (fun m _ hm => by rw [(g2Basis14_pivot k m).1 hm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h0
      exact (mul_eq_zero.mp h0).resolve_right (g2Basis14_pivot k k).2
    refine ⟨c 0, c 1, ?_⟩; rw [← hc, ← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin 14))) (fun m _ hm => by rw [hc0 m (by fin_cases m <;> simp at hm ⊢), zero_smul]), Finset.sum_pair (by decide)]; rfl

/-! ### 3. Twelve Roots, Coroots via `IsSl2Triple`, and Positive Base `{α₁, α₂}` -/

local instance g2Root_decEq : DecidableEq g2CartanLie.root := Classical.decEq _
lemma g2_mem_rootSpace {X : G2C} {c₁ c₂ : ℂ} (hbr : ∀ H : g2CartanLie, ⁅(H : G2C), X⁆ = g2WtFun c₁ c₂ H • X) : X ∈ rootSpace g2CartanLie (⇑(g2WtFun c₁ c₂)) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; change ⁅(H : G2C), X⁆ - g2WtFun c₁ c₂ H • X = 0; rw [hbr H, sub_self]⟩
private def mkG2Root (c₁ c₂ : ℂ) (X : G2C) (hX : X ≠ 0) (hbr : ∀ H : g2CartanLie, ⁅(H : G2C), X⁆ = g2WtFun c₁ c₂ H • X) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) : g2CartanLie.root :=
  ⟨⟨⇑(g2WtFun c₁ c₂), fun hbot => hX (by have hm := g2_mem_rootSpace hbr; rw [rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0
      rcases hne with h1 | h2
      · have h := congrFun h0 (g2CartanH 0); simp at h; exact h1 h
      · have h := congrFun h0 (g2CartanH 1); simp at h; exact h2 h⟩
/-- The twelve roots of `G2C = 𝔤₂(ℂ)`. -/
def g2RtA1P : g2CartanLie.root := mkG2Root 0 1 g2Ea1 (g2Gen_ne_zero 2) (fun H => (g2_cartan_brackets H).1.1) (Or.inr one_ne_zero)
def g2RtA1N : g2CartanLie.root := mkG2Root 0 (-1) g2Fa1 (g2Gen_ne_zero 3) (fun H => (g2_cartan_brackets H).1.2) (Or.inr (by norm_num))
def g2RtA2P : g2CartanLie.root := mkG2Root 1 (-1) g2Ea2 (g2Gen_ne_zero 4) (fun H => (g2_cartan_brackets H).2.1.1) (Or.inl one_ne_zero)
def g2RtA2N : g2CartanLie.root := mkG2Root (-1) 1 g2Fa2 (g2Gen_ne_zero 5) (fun H => (g2_cartan_brackets H).2.1.2) (Or.inl (by norm_num))
def g2RtS10P : g2CartanLie.root := mkG2Root 1 0 g2Es10 (g2Gen_ne_zero 6) (fun H => (g2_cartan_brackets H).2.2.1.1) (Or.inl one_ne_zero)
def g2RtS10N : g2CartanLie.root := mkG2Root (-1) 0 g2Fs10 (g2Gen_ne_zero 7) (fun H => (g2_cartan_brackets H).2.2.1.2) (Or.inl (by norm_num))
def g2RtS11P : g2CartanLie.root := mkG2Root 1 1 g2Es11 (g2Gen_ne_zero 8) (fun H => (g2_cartan_brackets H).2.2.2.1.1) (Or.inl one_ne_zero)
def g2RtS11N : g2CartanLie.root := mkG2Root (-1) (-1) g2Fs11 (g2Gen_ne_zero 9) (fun H => (g2_cartan_brackets H).2.2.2.1.2) (Or.inl (by norm_num))
def g2RtL12P : g2CartanLie.root := mkG2Root 1 2 g2El12 (g2Gen_ne_zero 10) (fun H => (g2_cartan_brackets H).2.2.2.2.1.1) (Or.inl one_ne_zero)
def g2RtL12N : g2CartanLie.root := mkG2Root (-1) (-2) g2Fl12 (g2Gen_ne_zero 11) (fun H => (g2_cartan_brackets H).2.2.2.2.1.2) (Or.inl (by norm_num))
def g2RtL21P : g2CartanLie.root := mkG2Root 2 1 g2El21 (g2Gen_ne_zero 12) (fun H => (g2_cartan_brackets H).2.2.2.2.2.1) (Or.inl two_ne_zero)
def g2RtL21N : g2CartanLie.root := mkG2Root (-2) (-1) g2Fl21 (g2Gen_ne_zero 13) (fun H => (g2_cartan_brackets H).2.2.2.2.2.2) (Or.inl (by norm_num))

private lemma g2_br_a1 : ⁅g2Ea1, g2Fa1⁆ = (-g2CartanH 0 + (2 : ℂ) • g2CartanH 1 : G2C) := Subtype.ext <| by change matEa1 * matEa1ᴴ - matEa1ᴴ * matEa1 = -matH0 + (2 : ℂ) • matH1; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEa1, matH0, matH1, s2_conj, s2_sq] <;> norm_num
private lemma g2_br_s10 : ⁅g2Es10, g2Fs10⁆ = ((2 : ℂ) • g2CartanH 0 - g2CartanH 1 : G2C) := Subtype.ext <| by change matEs10 * matEs10ᴴ - matEs10ᴴ * matEs10 = (2 : ℂ) • matH0 - matH1; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEs10, matH0, matH1, s2_conj, s2_sq] <;> norm_num
private lemma g2_br_s11 : ⁅g2Es11, g2Fs11⁆ = (g2CartanH 0 + g2CartanH 1 : G2C) := Subtype.ext <| by change matEs11 * matEs11ᴴ - matEs11ᴴ * matEs11 = matH0 + matH1; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEs11, matH0, matH1, s2_conj, s2_sq] <;> norm_num
private lemma g2_br_a2 : ⁅g2Ea2, g2Fa2⁆ = (g2CartanH 0 - g2CartanH 1 : G2C) := Subtype.ext <| by change matEa2 * matEa2ᴴ - matEa2ᴴ * matEa2 = matH0 - matH1; ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEa2, matH0, matH1]
private lemma g2_br_l12 : ⁅g2El12, g2Fl12⁆ = (g2CartanH 1 : G2C) := Subtype.ext <| by change matEl12 * matEl12ᴴ - matEl12ᴴ * matEl12 = matH1; ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEl12, matH1]
private lemma g2_br_l21 : ⁅g2El21, g2Fl21⁆ = (g2CartanH 0 : G2C) := Subtype.ext <| by change matEl21 * matEl21ᴴ - matEl21ᴴ * matEl21 = matH0; ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]; fin_cases i <;> fin_cases j <;> simp [matEl21, matH0]

private lemma g2_coroot_pair {r₁ r₂ : g2CartanLie.root} {h : g2CartanLie} {e f : G2C}
    (he : e ∈ rootSpace g2CartanLie r₁.1) (hf : f ∈ rootSpace g2CartanLie r₂.1) (hr : (-(r₁.1 : g2CartanLie → ℂ)) = r₂.1)
    (hne : (h : G2C) ≠ 0) (hef : ⁅e, f⁆ = (h : G2C)) (hhe : ⁅(h : G2C), e⁆ = (2 : ℕ) • e) (hhf : ⁅(h : G2C), f⁆ = -((2 : ℕ) • f)) :
    IsKilling.coroot r₁.1 = h ∧ IsKilling.coroot r₂.1 = -h :=
  ⟨Subtype.ext ((⟨hne, hef, hhe, hhf⟩ : IsSl2Triple (h : G2C) e f).h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₁) he (hr ▸ hf)).symm,
   Subtype.ext ((⟨by simpa using hne, by rw [← lie_skew, hef], by rw [neg_lie, hhf, neg_neg], by rw [neg_lie, hhe]⟩ : IsSl2Triple (-(h : G2C)) f e).h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₂) hf (by rw [← hr, neg_neg]; exact he)).symm⟩
private lemma g2_coroots :
    (IsKilling.coroot g2RtA1P.1 = -g2CartanH 0 + (2 : ℂ) • g2CartanH 1 ∧ IsKilling.coroot g2RtA1N.1 = -(-g2CartanH 0 + (2 : ℂ) • g2CartanH 1)) ∧
    (IsKilling.coroot g2RtA2P.1 = g2CartanH 0 - g2CartanH 1 ∧ IsKilling.coroot g2RtA2N.1 = -(g2CartanH 0 - g2CartanH 1)) ∧
    (IsKilling.coroot g2RtS10P.1 = (2 : ℂ) • g2CartanH 0 - g2CartanH 1 ∧ IsKilling.coroot g2RtS10N.1 = -((2 : ℂ) • g2CartanH 0 - g2CartanH 1)) ∧
    (IsKilling.coroot g2RtS11P.1 = g2CartanH 0 + g2CartanH 1 ∧ IsKilling.coroot g2RtS11N.1 = -(g2CartanH 0 + g2CartanH 1)) ∧
    (IsKilling.coroot g2RtL12P.1 = g2CartanH 1 ∧ IsKilling.coroot g2RtL12N.1 = -g2CartanH 1) ∧
    (IsKilling.coroot g2RtL21P.1 = g2CartanH 0 ∧ IsKilling.coroot g2RtL21N.1 = -g2CartanH 0) := by
  have hne (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) : ((a • g2CartanH 0 + b • g2CartanH 1 : g2CartanLie) : G2C) ≠ 0 := fun h0 => by
    rcases hab with ha | hb
    · have h := congrArg (fun X : G2C => X.1 1 1) h0; simp at h; exact ha h
    · have h := congrArg (fun X : G2C => X.1 2 2) h0; simp at h; exact hb h
  have hnw (c₁ c₂ : ℂ) : (-(⇑(g2WtFun c₁ c₂) : g2CartanLie → ℂ)) = ⇑(g2WtFun (-c₁) (-c₂)) := by funext H; simp [g2WtFun]; ring
  refine ⟨g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).1.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).1.2) (by simpa [g2RtA1P, g2RtA1N, mkG2Root] using hnw 0 1) (by simpa using hne (-1) 2 (Or.inl (by norm_num))) g2_br_a1 (by rw [(g2_cartan_brackets _).1.1, ← Nat.cast_smul_eq_nsmul ℂ, map_add, map_neg, map_smul, g2WtFun_H0, g2WtFun_H1]; norm_num) (by rw [(g2_cartan_brackets _).1.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_add, map_neg, map_smul, g2WtFun_H0, g2WtFun_H1]; norm_num),
    g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.1.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.1.2) (by simpa [g2RtA2P, g2RtA2N, mkG2Root] using hnw 1 (-1)) (by simpa [sub_eq_add_neg] using hne 1 (-1) (Or.inl one_ne_zero)) g2_br_a2 (by rw [(g2_cartan_brackets _).2.1.1, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, g2WtFun_H0, g2WtFun_H1]; norm_num) (by rw [(g2_cartan_brackets _).2.1.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, g2WtFun_H0, g2WtFun_H1]; norm_num),
    g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.1.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.1.2) (by simpa [g2RtS10P, g2RtS10N, mkG2Root] using hnw 1 0) (by simpa [sub_eq_add_neg] using hne 2 (-1) (Or.inl two_ne_zero)) g2_br_s10 (by rw [(g2_cartan_brackets _).2.2.1.1, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, map_smul, g2WtFun_H0, g2WtFun_H1]; norm_num) (by rw [(g2_cartan_brackets _).2.2.1.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, map_smul, g2WtFun_H0, g2WtFun_H1]; norm_num),
    g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.1.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.1.2) (by simpa [g2RtS11P, g2RtS11N, mkG2Root] using hnw 1 1) (by simpa using hne 1 1 (Or.inl one_ne_zero)) g2_br_s11 (by rw [(g2_cartan_brackets _).2.2.2.1.1, ← Nat.cast_smul_eq_nsmul ℂ, map_add, g2WtFun_H0, g2WtFun_H1]; norm_num) (by rw [(g2_cartan_brackets _).2.2.2.1.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_add, g2WtFun_H0, g2WtFun_H1]; norm_num),
    g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.1.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.1.2) (by simpa [g2RtL12P, g2RtL12N, mkG2Root] using hnw 1 2) (by simpa using hne 0 1 (Or.inr one_ne_zero)) g2_br_l12 (by rw [(g2_cartan_brackets _).2.2.2.2.1.1, ← Nat.cast_smul_eq_nsmul ℂ, g2WtFun_H1]; norm_num) (by rw [(g2_cartan_brackets _).2.2.2.2.1.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, g2WtFun_H1]; norm_num),
    g2_coroot_pair (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.2.1) (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.2.2) (by simpa [g2RtL21P, g2RtL21N, mkG2Root] using hnw 2 1) (by simpa using hne 1 0 (Or.inl one_ne_zero)) g2_br_l21 (by rw [(g2_cartan_brackets _).2.2.2.2.2.1, ← Nat.cast_smul_eq_nsmul ℂ, g2WtFun_H0]; norm_num) (by rw [(g2_cartan_brackets _).2.2.2.2.2.2, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, g2WtFun_H0]; norm_num)⟩

lemma g2Root_cases (α : g2CartanLie.root) :
    α = g2RtA1P ∨ α = g2RtA1N ∨ α = g2RtA2P ∨ α = g2RtA2N ∨ α = g2RtS10P ∨ α = g2RtS10N ∨
    α = g2RtS11P ∨ α = g2RtS11N ∨ α = g2RtL12P ∨ α = g2RtL12N ∨ α = g2RtL21P ∨ α = g2RtL21N := by
  by_contra hnot; push Not at hnot; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hnot
  have hne (r : g2CartanLie.root) (hr : α ≠ r) : (r.1 : g2CartanLie → ℂ) ≠ (α.1 : g2CartanLie → ℂ) := fun heq => hr (Subtype.ext (by ext H; exact (congrFun heq H).symm))
  have h0ne : (0 : g2CartanLie → ℂ) ≠ (α.1 : g2CartanLie → ℂ) := fun heq => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun heq H).symm)
  set U := ⨆ (χ : g2CartanLie → ℂ) (_ : χ ≠ (α.1 : g2CartanLie → ℂ)), genWeightSpace G2C χ
  have hHmem (i : Fin 2) : g2H i ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; change ⁅(H : G2C), g2H i⁆ - (0 : ℂ) • g2H i = 0; rw [zero_smul, sub_zero, ← g2CartanH_coe i]; exact congrArg Subtype.val (trivial_lie_zero g2CartanLie g2CartanLie H (g2CartanH i))⟩))
  have hRmem {r : g2CartanLie.root} {X : G2C} (hr : α ≠ r) (hX : X ∈ rootSpace g2CartanLie r.1) : X ∈ U := LieSubmodule.mem_iSup_of_mem r.1 (LieSubmodule.mem_iSup_of_mem (hne r hr) hX)
  have hgen (k : Fin 14) : g2Basis14 k ∈ U := by
    fin_cases k; exacts [hHmem 0, hHmem 1, hRmem h1 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).1.1), hRmem h2 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).1.2), hRmem h3 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.1.1), hRmem h4 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.1.2), hRmem h5 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.1.1), hRmem h6 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.1.2), hRmem h7 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.1.1), hRmem h8 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.1.2), hRmem h9 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.1.1), hRmem h10 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.1.2), hRmem h11 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.2.1), hRmem h12 (g2_mem_rootSpace fun H => (g2_cartan_brackets H).2.2.2.2.2.2)]
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen) (g2Basis14_span_eq_top.symm ▸ Submodule.mem_top)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ g2CartanLie G2C (α.1 : g2CartanLie → ℂ)
  change Disjoint (genWeightSpace G2C (α.1 : g2CartanLie → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma g2RtA1P_ne_A2P : g2RtA1P ≠ g2RtA2P := fun h => by have hv := congrFun (congrArg (fun x : g2CartanLie.root => (x.1 : g2CartanLie → ℂ)) h) (g2CartanH 0); change g2WtFun 0 1 (g2CartanH 0) = g2WtFun 1 (-1) (g2CartanH 0) at hv; simp at hv
private lemma linearIndepOn_pair_dual {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
    {a b : ι} (hab : a ≠ b) (v : ι → M) (f₀ f₁ : Module.Dual ℂ M) (h0a : f₀ (v a) = 0) (h0b : f₀ (v b) ≠ 0) (h1a : f₁ (v a) ≠ 0) : LinearIndepOn ℂ v ({a, b} : Finset ι) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr
  have hev (f : Module.Dual ℂ M) : (if a ∈ s then c a * f (v a) else 0) + (if b ∈ s then c b * f (v b) else 0) = 0 := by
    have h0 : ∑ x ∈ s, c x * f (v x) = 0 := by have := congrArg f hsum; rw [map_sum, map_zero] at this; simpa only [map_smul, smul_eq_mul] using this
    rwa [show ∑ x ∈ s, c x * f (v x) = ∑ x ∈ ({a, b} : Finset ι), if x ∈ s then c x * f (v x) else 0 by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs], Finset.sum_pair hab] at h0
  have h0 := hev f₀; rw [h0a, mul_zero, ite_self, zero_add] at h0; have h1 := hev f₁
  rcases Finset.mem_insert.mp (hs hr) with rfl | hr2
  · rw [if_pos hr] at h1; by_cases hb : b ∈ s
    · rw [if_pos hb] at h0 h1; rw [(mul_eq_zero.mp h0).resolve_right h0b, zero_mul, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right h1a
    · rw [if_neg hb, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right h1a
  · rw [Finset.mem_singleton.mp hr2] at hr ⊢; rw [if_pos hr] at h0; exact (mul_eq_zero.mp h0).resolve_right h0b

/-- Standard positive base `{α₁ = (0, 1), α₂ = (1, -1)}` of `IsKilling.rootSystem g2CartanLie`. -/
def g2PosBase : (IsKilling.rootSystem g2CartanLie).Base where
  support := {g2RtA1P, g2RtA2P}
  linearIndepOn_root := linearIndepOn_pair_dual g2RtA1P_ne_A2P _ (Module.Dual.eval ℂ g2CartanLie (g2CartanH 0)) (Module.Dual.eval ℂ g2CartanLie (g2CartanH 1))
    (by change g2WtFun 0 1 (g2CartanH 0) = 0; simp) (by change g2WtFun 1 (-1) (g2CartanH 0) ≠ 0; simp) (by change g2WtFun 0 1 (g2CartanH 1) ≠ 0; simp)
  linearIndepOn_coroot := linearIndepOn_pair_dual g2RtA1P_ne_A2P _ (g2WtFun 2 1) (g2WtFun 1 1)
    (by change g2WtFun 2 1 (IsKilling.coroot g2RtA1P.1) = 0; rw [g2_coroots.1.1]; simp)
    (by change g2WtFun 2 1 (IsKilling.coroot g2RtA2P.1) ≠ 0; rw [g2_coroots.2.1.1]; simp; norm_num)
    (by change g2WtFun 1 1 (IsKilling.coroot g2RtA1P.1) ≠ 0; rw [g2_coroots.1.1]; simp; norm_num)
  root_mem_or_neg_mem α := by
    let S := AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2RtA1P, g2RtA2P} : Finset g2CartanLie.root))
    have h1 : (IsKilling.rootSystem g2CartanLie).root g2RtA1P ∈ S := AddSubmonoid.subset_closure ⟨g2RtA1P, by simp, rfl⟩
    have h2 : (IsKilling.rootSystem g2CartanLie).root g2RtA2P ∈ S := AddSubmonoid.subset_closure ⟨g2RtA2P, by simp, rfl⟩
    have hmk (r : g2CartanLie.root) (a b : ℕ) (heq : ∀ H : g2CartanLie, (r.1 : g2CartanLie → ℂ) H = (a : ℂ) * g2WtFun 0 1 H + (b : ℂ) * g2WtFun 1 (-1) H) : (IsKilling.rootSystem g2CartanLie).root r ∈ S := by
      rw [show (IsKilling.rootSystem g2CartanLie).root r = a • (IsKilling.rootSystem g2CartanLie).root g2RtA1P + b • (IsKilling.rootSystem g2CartanLie).root g2RtA2P from LinearMap.ext fun H => by simpa [nsmul_eq_mul, g2RtA1P, g2RtA2P, mkG2Root] using heq H]
      exact S.add_mem (S.nsmul_mem h1 a) (S.nsmul_mem h2 b)
    have hneg (r p : g2CartanLie.root) (hp : (IsKilling.rootSystem g2CartanLie).root p ∈ S) (heq : ∀ H : g2CartanLie, -(r.1 : g2CartanLie → ℂ) H = (p.1 : g2CartanLie → ℂ) H) : -(IsKilling.rootSystem g2CartanLie).root r ∈ S := by convert hp using 1; exact LinearMap.ext heq
    have hs10 := hmk g2RtS10P 1 1 fun H => by change g2WtFun 1 0 H = _; simp [g2WtFun]
    have hs11 := hmk g2RtS11P 2 1 fun H => by change g2WtFun 1 1 H = _; simp [g2WtFun]; ring
    have hl12 := hmk g2RtL12P 3 1 fun H => by change g2WtFun 1 2 H = _; simp [g2WtFun]; ring
    have hl21 := hmk g2RtL21P 3 2 fun H => by change g2WtFun 2 1 H = _; simp [g2WtFun]; ring
    rcases g2Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl h1, Or.inr (hneg _ _ h1 fun H => by change -g2WtFun 0 (-1) H = g2WtFun 0 1 H; simp [g2WtFun]), Or.inl h2, Or.inr (hneg _ _ h2 fun H => by change -g2WtFun (-1) 1 H = g2WtFun 1 (-1) H; simp [g2WtFun]; ring), Or.inl hs10, Or.inr (hneg _ _ hs10 fun H => by change -g2WtFun (-1) 0 H = g2WtFun 1 0 H; simp [g2WtFun]), Or.inl hs11, Or.inr (hneg _ _ hs11 fun H => by change -g2WtFun (-1) (-1) H = g2WtFun 1 1 H; simp [g2WtFun]; ring), Or.inl hl12, Or.inr (hneg _ _ hl12 fun H => by change -g2WtFun (-1) (-2) H = g2WtFun 1 2 H; simp [g2WtFun]; ring), Or.inl hl21, Or.inr (hneg _ _ hl21 fun H => by change -g2WtFun (-2) (-1) H = g2WtFun 2 1 H; simp [g2WtFun]; ring)]
  coroot_mem_or_neg_mem α := by
    set S := AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2RtA1P, g2RtA2P} : Finset g2CartanLie.root))
    have h1 : -g2CartanH 0 + (2 : ℂ) • g2CartanH 1 ∈ S := by have hm : IsKilling.coroot g2RtA1P.1 ∈ S := AddSubmonoid.subset_closure ⟨g2RtA1P, by simp, rfl⟩; rwa [g2_coroots.1.1] at hm
    have h2 : g2CartanH 0 - g2CartanH 1 ∈ S := by have hm : IsKilling.coroot g2RtA2P.1 ∈ S := AddSubmonoid.subset_closure ⟨g2RtA2P, by simp, rfl⟩; rwa [g2_coroots.2.1.1] at hm
    have hH1 : g2CartanH 1 ∈ S := by convert S.add_mem h1 h2 using 1; module
    have hH0 : g2CartanH 0 ∈ S := by convert S.add_mem hH1 h2 using 1; module
    have hS10 : (2 : ℂ) • g2CartanH 0 - g2CartanH 1 ∈ S := by convert S.add_mem hH0 h2 using 1; module
    have hS11 : g2CartanH 0 + g2CartanH 1 ∈ S := S.add_mem hH0 hH1
    rcases g2Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl (by change IsKilling.coroot g2RtA1P.1 ∈ S; rw [g2_coroots.1.1]; exact h1), Or.inr (by change -IsKilling.coroot g2RtA1N.1 ∈ S; rw [g2_coroots.1.2, neg_neg]; exact h1), Or.inl (by change IsKilling.coroot g2RtA2P.1 ∈ S; rw [g2_coroots.2.1.1]; exact h2), Or.inr (by change -IsKilling.coroot g2RtA2N.1 ∈ S; rw [g2_coroots.2.1.2, neg_neg]; exact h2), Or.inl (by change IsKilling.coroot g2RtS10P.1 ∈ S; rw [g2_coroots.2.2.1.1]; exact hS10), Or.inr (by change -IsKilling.coroot g2RtS10N.1 ∈ S; rw [g2_coroots.2.2.1.2, neg_neg]; exact hS10), Or.inl (by change IsKilling.coroot g2RtS11P.1 ∈ S; rw [g2_coroots.2.2.2.1.1]; exact hS11), Or.inr (by change -IsKilling.coroot g2RtS11N.1 ∈ S; rw [g2_coroots.2.2.2.1.2, neg_neg]; exact hS11), Or.inl (by change IsKilling.coroot g2RtL12P.1 ∈ S; rw [g2_coroots.2.2.2.2.1.1]; exact hH1), Or.inr (by change -IsKilling.coroot g2RtL12N.1 ∈ S; rw [g2_coroots.2.2.2.2.1.2, neg_neg]; exact hH1), Or.inl (by change IsKilling.coroot g2RtL21P.1 ∈ S; rw [g2_coroots.2.2.2.2.2.1]; exact hH0), Or.inr (by change -IsKilling.coroot g2RtL21N.1 ∈ S; rw [g2_coroots.2.2.2.2.2.2, neg_neg]; exact hH0)]

/-! ### 4. Half-Sum of Positive Roots `ρ = (3, 2)` and `W(G₂)` Weyl Group Identification -/

/-- Half-sum of positive roots of `G2C` is `g2WtFun 3 2`. -/
theorem weylRho_g2_eq : weylRho g2PosBase = g2WtFun 3 2 := by
  refine g2PosBase.flip.toWeightBasis.ext fun i => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ g2PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem g2CartanLie).toLinearMap (weylRho g2PosBase) ((IsKilling.rootSystem g2CartanLie).coroot i.1) = _
  rw [weylRho_pairing_simple (b := g2PosBase) hi]; rcases Finset.mem_insert.mp hi with h1 | h2
  · rw [h1]; change (1 : ℂ) = g2WtFun 3 2 (IsKilling.coroot g2RtA1P.1); rw [g2_coroots.1.1]; simp; norm_num
  · rw [Finset.mem_singleton.mp h2]; change (1 : ℂ) = g2WtFun 3 2 (IsKilling.coroot g2RtA2P.1); rw [g2_coroots.2.1.1]; simp; norm_num

private abbrev g2WG := (IsKilling.rootSystem g2CartanLie).weylGroup
private def g2S1 : g2WG := weylGroup.ofIdx (IsKilling.rootSystem g2CartanLie) g2RtA1P
private def g2S2 : g2WG := weylGroup.ofIdx (IsKilling.rootSystem g2CartanLie) g2RtA2P
private def g2R : g2WG := g2S1 * g2S2
private def g2WeylToW (w : WeylG2) : g2WG := match w.1 0, w.1 1, w.2 with
  | 0, 1, false => 1 | 2, 0, true => g2R | 1, 2, false => g2R ^ 2 | 0, 1, true => g2R ^ 3 | 2, 0, false => g2R ^ 4 | 1, 2, true => g2R ^ 5
  | 1, 0, false => g2S2 | 0, 2, true => g2S2 * g2R | 2, 1, false => g2S2 * g2R ^ 2 | 1, 0, true => g2S2 * g2R ^ 3 | 0, 2, false => g2S2 * g2R ^ 4 | _, _, _ => g2S2 * g2R ^ 5
private lemma g2WeylToW_actC (w : WeylG2) (c₁ c₂ : ℂ) :
    (g2WeylToW w) • g2WtFun c₁ c₂ = g2WtFun ((if w.2 then -1 else 1) * (![c₁, c₂, 0] (w.1 0) - ![c₁, c₂, 0] (w.1 2))) ((if w.2 then -1 else 1) * (![c₁, c₂, 0] (w.1 1) - ![c₁, c₂, 0] (w.1 2))) := by
  have hs1 (a b : ℂ) : g2S1 • g2WtFun a b = g2WtFun a (a - b) := LinearMap.ext fun H => by change (g2WtFun a b - g2WtFun a b (IsKilling.coroot g2RtA1P.1) • g2WtFun 0 1) H = g2WtFun a (a - b) H; rw [g2_coroots.1.1]; simp [g2WtFun]; ring
  have hs2 (a b : ℂ) : g2S2 • g2WtFun a b = g2WtFun b a := LinearMap.ext fun H => by change (g2WtFun a b - g2WtFun a b (IsKilling.coroot g2RtA2P.1) • g2WtFun 1 (-1)) H = g2WtFun b a H; rw [g2_coroots.2.1.1]; simp [g2WtFun]; ring
  have hr (a b : ℂ) : g2R • g2WtFun a b = g2WtFun b (b - a) := by rw [g2R, mul_smul, hs2, hs1]
  have hσ : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
  rcases w with ⟨σ, b⟩; rcases hσ σ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    (simp only [g2WeylToW, Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Equiv.swap_apply_def, Function.comp_apply, id_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte, Bool.false_eq_true, pow_succ, pow_zero, one_mul, mul_smul, one_smul, hs2, hr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 1 <;> ring)
private lemma g2Weyl_ext {u v : g2WG} (h : ∀ c₁ c₂ : ℂ, u • g2WtFun c₁ c₂ = v • g2WtFun c₁ c₂) : u = v :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem g2CartanLie) <| LinearEquiv.ext fun μ => by
    have hspan : μ = g2WtFun (μ (g2CartanH 0)) (μ (g2CartanH 1)) := LinearMap.ext fun H => by
      have hH : H = H.1.1 1 1 • g2CartanH 0 + H.1.1 2 2 • g2CartanH 1 := Subtype.ext (g2Cartan_decomp H)
      conv_lhs => rw [hH, map_add, map_smul, map_smul]
      simp [g2WtFun, mul_comm]
    rw [hspan]; exact h _ _
private lemma g2WeylToW_act (w : WeylG2) (m₁ m₂ : ℤ) :
    (g2WeylToW w) • g2WtFun (m₁ : ℂ) (m₂ : ℂ) = g2WtFun (weylG2Act1 w m₁ m₂ : ℂ) (weylG2Act2 w m₁ m₂ : ℂ) := by
  rw [g2WeylToW_actC]; have hv (i : Fin 3) : (![(m₁ : ℂ), (m₂ : ℂ), 0] i) = ((![m₁, m₂, 0] i : ℤ) : ℂ) := by fin_cases i <;> simp
  change g2WtFun _ _ = g2WtFun (((if w.2 then (-1 : ℤ) else 1) * (![m₁, m₂, 0] (w.1 0) - ![m₁, m₂, 0] (w.1 2)) : ℤ) : ℂ) (((if w.2 then (-1 : ℤ) else 1) * (![m₁, m₂, 0] (w.1 1) - ![m₁, m₂, 0] (w.1 2)) : ℤ) : ℂ)
  rw [hv, hv, hv]; cases w.2 <;> simp
private lemma g2WeylToW_sign (w : WeylG2) : weylSign (IsKilling.rootSystem g2CartanLie) (g2WeylToW w) = weylG2Sign w := by
  have hsign1 : weylSign (IsKilling.rootSystem g2CartanLie) 1 = 1 := by unfold weylSign; rw [show LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem g2CartanLie) (1 : g2WG).1).toLinearMap = 1 from LinearMap.det_id]; norm_num
  have hR : weylSign (IsKilling.rootSystem g2CartanLie) g2R = 1 := by rw [g2R, weylSign_mul, g2S1, g2S2, weylSign_ofIdx, weylSign_ofIdx]; norm_num
  have hRp (n : ℕ) : weylSign (IsKilling.rootSystem g2CartanLie) (g2R ^ n) = 1 := by induction n with | zero => exact hsign1 | succ k ih => rw [pow_succ, weylSign_mul, ih, hR, mul_one]
  have hS2 : weylSign (IsKilling.rootSystem g2CartanLie) g2S2 = -1 := weylSign_ofIdx _ _
  have hσ : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
  rcases w with ⟨σ, b⟩; rcases hσ σ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> simp [g2WeylToW, weylG2Sign, hsign1, hR, hRp, hS2, weylSign_mul, Equiv.swap_apply_def]
private lemma fin3_vec_diff (s : ℂ) (x : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    (![s * (x (σ 0) - x (σ 2)), s * (x (σ 1) - x (σ 2)), 0] : Fin 3 → ℂ) a -
    (![s * (x (σ 0) - x (σ 2)), s * (x (σ 1) - x (σ 2)), 0] : Fin 3 → ℂ) b = s * (x (σ a) - x (σ b)) := by
  fin_cases a <;> fin_cases b <;> simp <;> ring
private lemma g2WeylToW_mul_mem (u v : WeylG2) : ∃ w : WeylG2, g2WeylToW w = g2WeylToW u * g2WeylToW v := by
  refine ⟨(v.1 * u.1, xor u.2 v.2), g2Weyl_ext fun c₁ c₂ => ?_⟩
  have hxor : (if xor u.2 v.2 then (-1 : ℂ) else 1) = (if u.2 then -1 else 1) * (if v.2 then -1 else 1) := by cases u.2 <;> cases v.2 <;> norm_num
  refine (g2WeylToW_actC (v.1 * u.1, xor u.2 v.2) c₁ c₂).trans (Eq.trans ?_
    ((mul_smul (g2WeylToW u) (g2WeylToW v) (g2WtFun c₁ c₂)).trans
      ((congrArg (g2WeylToW u • ·) (g2WeylToW_actC v c₁ c₂)).trans (g2WeylToW_actC u _ _))).symm)
  rw [fin3_vec_diff, fin3_vec_diff, hxor]; simp only [Equiv.Perm.coe_mul, Function.comp_apply, mul_assoc]
private lemma g2WeylToW_refl (α : g2CartanLie.root) : ∃ w : WeylG2, g2WeylToW w = weylGroup.ofIdx (IsKilling.rootSystem g2CartanLie) α := by
  have href (w : WeylG2) (r₁ r₂ : ℂ) (hr : ∀ H : g2CartanLie, (α.1 : g2CartanLie → ℂ) H = g2WtFun r₁ r₂ H)
      (h : ∀ c₁ c₂ : ℂ, ∀ H : g2CartanLie, ((g2WeylToW w) • g2WtFun c₁ c₂) H = g2WtFun c₁ c₂ H - g2WtFun c₁ c₂ (IsKilling.coroot α.1) * g2WtFun r₁ r₂ H) :
      ∃ w' : WeylG2, g2WeylToW w' = weylGroup.ofIdx (IsKilling.rootSystem g2CartanLie) α :=
    ⟨w, g2Weyl_ext fun c₁ c₂ => LinearMap.ext fun H => (h c₁ c₂ H).trans (by change _ = g2WtFun c₁ c₂ H - g2WtFun c₁ c₂ (IsKilling.coroot α.1) * (α.1 : g2CartanLie → ℂ) H; rw [hr])⟩
  rcases g2Root_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [href (Equiv.swap 0 2, true) 0 1 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.1.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 0 2, true) 0 (-1) (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.1.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring,
    href (Equiv.swap 0 1, false) 1 (-1) (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.1.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 0 1, false) (-1) 1 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.1.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring,
    href (Equiv.swap 1 2, true) 1 0 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.1.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 1 2, true) (-1) 0 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.1.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring,
    href (Equiv.swap 0 1, true) 1 1 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.1.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 0 1, true) (-1) (-1) (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.1.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring,
    href (Equiv.swap 1 2, false) 1 2 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.2.1.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 1 2, false) (-1) (-2) (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.2.1.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring,
    href (Equiv.swap 0 2, false) 2 1 (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.2.2.1]; simp [g2WtFun, Equiv.swap_apply_def]; ring, href (Equiv.swap 0 2, false) (-2) (-1) (fun _ => rfl) fun c₁ c₂ H => by rw [g2WeylToW_actC, g2_coroots.2.2.2.2.2.2]; simp [g2WtFun, Equiv.swap_apply_def]; ring]
private lemma g2WeylToW_inj : Function.Injective g2WeylToW := fun u v huv => by
  have hwt_eq {c₁ c₂ d₁ d₂ : ℂ} (h : g2WtFun c₁ c₂ = g2WtFun d₁ d₂) : c₁ = d₁ ∧ c₂ = d₂ := ⟨by simpa using LinearMap.congr_fun h (g2CartanH 0), by simpa using LinearMap.congr_fun h (g2CartanH 1)⟩
  have h32 := hwt_eq ((g2WeylToW_act u 3 2).symm.trans ((congrArg (fun g : g2WG => g • g2WtFun ((3 : ℤ) : ℂ) ((2 : ℤ) : ℂ)) huv).trans (g2WeylToW_act v 3 2)))
  have hZ : (fun w : WeylG2 => (weylG2Act1 w 3 2, weylG2Act2 w 3 2)).Injective := by decide
  exact hZ (Prod.ext (by exact_mod_cast h32.1) (by exact_mod_cast h32.2))
private lemma g2WeylToW_surj : Function.Surjective g2WeylToW := fun ⟨g, hg⟩ => by
  suffices h : ∃ w : WeylG2, (g2WeylToW w).1 = g by obtain ⟨w, hw⟩ := h; exact ⟨w, Subtype.ext hw⟩
  induction hg using RootPairing.weylGroup.induction with
  | mem α => obtain ⟨w, hw⟩ := g2WeylToW_refl α; exact ⟨w, congrArg Subtype.val hw⟩
  | one => exact ⟨(1, false), rfl⟩
  | mul _ _ _ _ ih₁ ih₂ => obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂; obtain ⟨w, hw⟩ := g2WeylToW_mul_mem w₁ w₂; exact ⟨w, (congrArg Subtype.val hw).trans (congrArg₂ (· * ·) hw₁ hw₂)⟩
/-- Explicit identification of `(IsKilling.rootSystem g2CartanLie).weylGroup` with `WeylG2`. -/
theorem g2WeylGroup_equiv_exists :
    ∃ e : WeylG2 ≃ (IsKilling.rootSystem g2CartanLie).weylGroup,
      (∀ (w : WeylG2) (m₁ m₂ : ℤ), (e w) • g2WtFun (m₁ : ℂ) (m₂ : ℂ) = g2WtFun (weylG2Act1 w m₁ m₂ : ℂ) (weylG2Act2 w m₁ m₂ : ℂ)) ∧
      (∀ w : WeylG2, weylSign (IsKilling.rootSystem g2CartanLie) (e w) = weylG2Sign w) :=
  ⟨Equiv.ofBijective g2WeylToW ⟨g2WeylToW_inj, g2WeylToW_surj⟩, g2WeylToW_act, g2WeylToW_sign⟩
end
end EverythingIsALie.CompactLie.G2Haar
