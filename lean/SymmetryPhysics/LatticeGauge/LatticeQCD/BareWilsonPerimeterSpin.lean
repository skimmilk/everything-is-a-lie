/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.LoopScreening

/-!
# Dirac Transverse-Reflection Pullout, Conjugation Reality & Rectangular Spin Bounds

Provides the 4D Euclidean Dirac spinor algebra needed for the fixed-coupling bare Wilson-loop
perimeter-law lower bound in 4D `SU(N)` dynamical Wilson-fermion Lattice QCD:

1. **Transverse Reflections & Complex Conjugation (`spinRefl1`, `spinRefl2`, `spinConjK`):**
   `S_1 = γ_1 γ_5` and `S_2 = γ_2 γ_5` generate the transverse-reflection commutant
   `CommSpin12 X ↔ X ∈ span{1, γ_0, γ_3, γ_0 γ_3}`, while `K = γ_0 γ_2` implements entrywise
   complex conjugation `Kᴴ γ_μ K = conj(γ_μ)` on all four Dirac matrices.
2. **Rank-1 Sandwich Scalar Pullout & Reality (`spin_sandwich_pullout`, `spinPulloutCoeff_real`):**
   For any `(0, 3)` Wilson projectors `P, Q ∈ {1 ± γ_0, 1 ± γ_3}` and any `B, X` in `CommSpin12`
   with `M₀ = P * B * Q ≠ 0`, `P * X * Q = spinPulloutCoeff M₀ P Q X • M₀` with strictly real
   scalar coefficient under `K`-conjugation covariance.
3. **Uniform Frobenius Bounds (`norm_spinPulloutCoeff_le`, `spinFrobNorm_rect_*side`,
   `norm_walkSpin_entry_le`):**
   Proves `‖S_b * B_{[a, b)} * S_{a-1}‖_F ≥ 2 * 2^{b - a}` across all 1-, 2-, 3-, and 4-side
   rectangular runs and `‖(walkSpin s) α β‖ ≤ 2^m`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.Lie
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Transverse Spin Reflections, Conjugation Reality & Commutant Basis -/

/-- Spinor matrices for reflections in `x_1`, `x_2`, and entrywise complex conjugation `K = γ₀ γ₂`. -/
def spinRefl1 : Matrix (Fin 4) (Fin 4) ℂ := γE 1 * γ5E
def spinRefl2 : Matrix (Fin 4) (Fin 4) ℂ := γE 2 * γ5E
def spinConjK : Matrix (Fin 4) (Fin 4) ℂ := γE 0 * γE 2

lemma spinRefl1_unitary : spinRefl1ᴴ * spinRefl1 = 1 ∧ spinRefl1 * spinRefl1ᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl1, γE, γ5E_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinRefl2_unitary : spinRefl2ᴴ * spinRefl2 = 1 ∧ spinRefl2 * spinRefl2ᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl2, γE, γ5E_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinConjK_unitary : spinConjKᴴ * spinConjK = 1 ∧ spinConjK * spinConjKᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinConjK, γE, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinRefl1_conj_γE (μ : Fin 4) :
    spinRefl1ᴴ * γE μ * spinRefl1 = if μ = 1 then -γE 1 else γE μ := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl1, γE, γ5E_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinRefl2_conj_γE (μ : Fin 4) :
    spinRefl2ᴴ * γE μ * spinRefl2 = if μ = 2 then -γE 2 else γE μ := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl2, γE, γ5E_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinConjK_conj_γE (μ : Fin 4) :
    spinConjKᴴ * γE μ * spinConjK = (γE μ).map (starRingEnd ℂ) := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinConjK, γE, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

lemma spinConjK_conj_stepSpinMat (d : DirStep) :
    spinConjKᴴ * stepSpinMat d * spinConjK = (stepSpinMat d).map (starRingEnd ℂ) := by
  rcases d with ⟨μ, b⟩
  have h1 : spinConjKᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * spinConjK =
      (1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ) := by
    rw [Matrix.mul_one, spinConjK_unitary.1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  cases b
  · change spinConjKᴴ * (1 - γE μ) * spinConjK = (1 - γE μ).map (starRingEnd ℂ)
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, spinConjK_conj_γE]
    ext i j; by_cases hij : i = j <;> simp [hij]
  · change spinConjKᴴ * (1 + γE μ) * spinConjK = (1 + γE μ).map (starRingEnd ℂ)
    rw [Matrix.mul_add, Matrix.add_mul, h1, spinConjK_conj_γE]
    ext i j; by_cases hij : i = j <;> simp [hij]

/-- Commutant of the transverse reflection spinor matrices `S_1 = γ_1 γ_5` and `S_2 = γ_2 γ_5`. -/
def CommSpin12 (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  spinRefl1 * X = X * spinRefl1 ∧ spinRefl2 * X = X * spinRefl2

lemma commSpin12_one : CommSpin12 1 := ⟨by simp, by simp⟩

lemma commSpin12_γE0 : CommSpin12 (γE 0) := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl1, spinRefl2, γE, γ5E_eq, Matrix.mul_apply, Fin.sum_univ_four])

lemma commSpin12_γE3 : CommSpin12 (γE 3) := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRefl1, spinRefl2, γE, γ5E_eq, Matrix.mul_apply, Fin.sum_univ_four])

lemma CommSpin12.add {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : CommSpin12 X) (hY : CommSpin12 Y) :
    CommSpin12 (X + Y) :=
  ⟨by rw [mul_add, add_mul, hX.1, hY.1], by rw [mul_add, add_mul, hX.2, hY.2]⟩

lemma CommSpin12.sub {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : CommSpin12 X) (hY : CommSpin12 Y) :
    CommSpin12 (X - Y) :=
  ⟨by rw [mul_sub, sub_mul, hX.1, hY.1], by rw [mul_sub, sub_mul, hX.2, hY.2]⟩

lemma CommSpin12.mul {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : CommSpin12 X) (hY : CommSpin12 Y) :
    CommSpin12 (X * Y) :=
  ⟨by rw [← Matrix.mul_assoc, hX.1, Matrix.mul_assoc, hY.1, ← Matrix.mul_assoc],
   by rw [← Matrix.mul_assoc, hX.2, Matrix.mul_assoc, hY.2, ← Matrix.mul_assoc]⟩

lemma commSpin12_stepSpinMat_03 {d : DirStep} (hd : d.1 = 0 ∨ d.1 = 3) :
    CommSpin12 (stepSpinMat d) := by
  rcases d with ⟨μ, b⟩; dsimp only at hd
  rcases hd with rfl | rfl <;> cases b
  · exact commSpin12_one.sub commSpin12_γE0
  · exact commSpin12_one.add commSpin12_γE0
  · exact commSpin12_one.sub commSpin12_γE3
  · exact commSpin12_one.add commSpin12_γE3

/-- Explicit basis decomposition of the `{S_1, S_2}` commutant into `span{1, γ₀, γ₃, γ₀ γ₃}`. -/
theorem commSpin12_decomp {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : CommSpin12 X) :
    ∃ c₀ c₁ c₂ c₃ : ℂ, X = c₀ • (1 : Matrix (Fin 4) (Fin 4) ℂ) + c₁ • γE 0 + c₂ • γE 3 + c₃ • (γE 0 * γE 3) := by
  have h1 : ∀ i j : Fin 4, (spinRefl1 * X) i j = (X * spinRefl1) i j := fun i j => congrFun (congrFun hX.1 i) j
  have h2 : ∀ i j : Fin 4, (spinRefl2 * X) i j = (X * spinRefl2) i j := fun i j => congrFun (congrFun hX.2 i) j
  have hS1 : spinRefl1 = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinRefl1, γE, γ5E_eq, Matrix.mul_apply, Fin.sum_univ_four]
  have hS2 : spinRefl2 = !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, -Complex.I, 0; 0, 0, 0, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinRefl2, γE, γ5E_eq, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hS1] at h1; rw [hS2] at h2
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hzero : ∀ i j : Fin 4, (hS2_sign : (spinRefl2 i i - spinRefl2 j j) ≠ 0) → X i j = 0 := fun i j hne => by
    have hij := h2 i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at hij
    have hdiag : ∀ a b : Fin 4, a ≠ b → spinRefl2 a b = 0 := fun a b hab => by
      rw [hS2]; fin_cases a <;> fin_cases b <;> simp_all
    rw [hS2] at hne
    have hmul : (spinRefl2 i i - spinRefl2 j j) * X i j = 0 := by
      have hL : (spinRefl2 * X) i j = spinRefl2 i i * X i j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [hdiag i k hk.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      have hR : (X * spinRefl2) i j = X i j * spinRefl2 j j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single j (fun k _ hk => by rw [hdiag k j hk, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
      have hcomm := congrFun (congrFun hX.2 i) j
      rw [hL, hR] at hcomm; linear_combination hcomm
    exact (mul_eq_zero.mp hmul).resolve_left (by rwa [hS2])
  have z01 : X 0 1 = 0 := hzero 0 1 (by rw [hS2]; simp)
  have z02 : X 0 2 = 0 := hzero 0 2 (by rw [hS2]; simp)
  have z10 : X 1 0 = 0 := hzero 1 0 (by rw [hS2]; simp; intro h; apply hI; linear_combination -h)
  have z13 : X 1 3 = 0 := hzero 1 3 (by rw [hS2]; simp; intro h; apply hI; linear_combination -h)
  have z20 : X 2 0 = 0 := hzero 2 0 (by rw [hS2]; simp; intro h; apply hI; linear_combination -h)
  have z23 : X 2 3 = 0 := hzero 2 3 (by rw [hS2]; simp; intro h; apply hI; linear_combination -h)
  have z31 : X 3 1 = 0 := hzero 3 1 (by rw [hS2]; simp)
  have z32 : X 3 2 = 0 := hzero 3 2 (by rw [hS2]; simp)
  have e01 := h1 0 1; have e02 := h1 0 2; have e23 := h1 2 3; have e31 := h1 3 1
  simp [Matrix.mul_apply, Fin.sum_univ_four] at e01 e02 e23 e31
  have eq11 : X 1 1 = X 0 0 := e01
  have eq12 : X 1 2 = X 0 3 := by linear_combination e02
  have eq33 : X 3 3 = X 2 2 := e23
  have eq21 : X 2 1 = X 3 0 := e31
  refine ⟨(X 0 0 + X 2 2) / 2, (-Complex.I * (X 0 3 - X 3 0)) / 2,
    (X 0 0 - X 2 2) / 2, (Complex.I * (X 0 3 + X 3 0)) / 2, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γE, z01, z02, z10, z13, z20, z23, z31, z32, eq11, eq12, eq33, eq21] <;>
    (ring_nf; try simp [Complex.I_sq])

/-! ### 2. Frobenius Norm & Exact Rank-1 Sandwich Scalar Pullout -/

/-- Frobenius norm of a `4 × 4` complex spinor matrix. -/
def spinFrobNorm (M : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ‖M i j‖ ^ 2)

lemma spinFrobNorm_sq (M : Matrix (Fin 4) (Fin 4) ℂ) :
    spinFrobNorm M ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, ‖M i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma spinFrobNorm_nonneg (M : Matrix (Fin 4) (Fin 4) ℂ) : 0 ≤ spinFrobNorm M := Real.sqrt_nonneg _

lemma trace_conjTranspose_mul_self (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (Mᴴ * M).trace = ((spinFrobNorm M ^ 2 : ℝ) : ℂ) := by
  rw [spinFrobNorm_sq, Matrix.trace, Complex.ofReal_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma spinFrobNorm_pos_of_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ≠ 0) :
    0 < spinFrobNorm M := by
  apply Real.sqrt_pos.mpr
  have hex : ∃ i j : Fin 4, M i j ≠ 0 := by
    by_contra h; push Not at h; exact hM (Matrix.ext h)
  rcases hex with ⟨i, j, hij⟩
  have h1 : 0 < ‖M i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have h2 : ‖M i j‖ ^ 2 ≤ ∑ b : Fin 4, ‖M i b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : Fin 4 => ‖M i b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : (∑ b : Fin 4, ‖M i b‖ ^ 2) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖M a b‖ ^ 2 :=
    Finset.single_le_sum (f := fun a : Fin 4 => ∑ b : Fin 4, ‖M a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

lemma spinFrobNorm_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    spinFrobNorm (c • M) = ‖c‖ * spinFrobNorm M := by
  unfold spinFrobNorm
  have h : (∑ i : Fin 4, ∑ j : Fin 4, ‖(c • M) i j‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4, ‖M i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma spinFrobNorm_mul_stepSpinMat_le (M : Matrix (Fin 4) (Fin 4) ℂ) (d : DirStep) :
    spinFrobNorm (M * stepSpinMat d) ≤ 2 * spinFrobNorm M := by
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, ‖(M * stepSpinMat d) i j‖ ^ 2 ≤ 4 * ∑ k : Fin 4, ‖M i k‖ ^ 2 := fun i => by
    have hproj : ∀ v : Fin 4 → ℂ, (∑ j : Fin 4, ‖(stepSpinMat d *ᵥ v) j‖ ^ 2) ≤ 4 * ∑ k : Fin 4, ‖v k‖ ^ 2 := fun v => by
      rcases d with ⟨μ, b⟩; cases b
      · have h2 := wilsonProj_norm_sq_add μ v
        have h1 : ∀ j, (stepSpinMat (μ, false) *ᵥ v) j = (2 : ℂ) * (wilsonProjMinus μ *ᵥ v) j := fun j => by
          simp [stepSpinMat, wilsonProjMinus, Matrix.mulVec, dotProduct, Finset.mul_sum]; ring_nf
        simp_rw [h1, norm_mul, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
        have hnn : 0 ≤ ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ v) α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      · have h2 := wilsonProj_norm_sq_add μ v
        have h1 : ∀ j, (stepSpinMat (μ, true) *ᵥ v) j = (2 : ℂ) * (wilsonProjPlus μ *ᵥ v) j := fun j => by
          simp [stepSpinMat, wilsonProjPlus, Matrix.mulVec, dotProduct, Finset.mul_sum]; ring_nf
        simp_rw [h1, norm_mul, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
        have hnn : 0 ≤ ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ v) α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
    have hT : ∀ j, (M * stepSpinMat d) i j = star ((stepSpinMat d *ᵥ fun k => star (M i k)) j) := fun j => by
      have hH : (stepSpinMat d)ᴴ = stepSpinMat d := by
        rcases d with ⟨μ, b⟩; cases b <;>
          simp [stepSpinMat, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, γE_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hjk := congrFun (congrFun hH k) j; simp only [Matrix.conjTranspose_apply] at hjk
      rw [hjk, mul_comm]
    simp_rw [hT, norm_star]
    simpa only [norm_star] using hproj (fun k => star (M i k))
  rw [spinFrobNorm, spinFrobNorm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin 4, ∑ j : Fin 4, ‖(M * stepSpinMat d) i j‖ ^ 2
      ≤ ∑ i : Fin 4, 4 * ∑ k : Fin 4, ‖M i k‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = 2 ^ 2 * ∑ i : Fin 4, ∑ k : Fin 4, ‖M i k‖ ^ 2 := by rw [← Finset.mul_sum]; norm_num

lemma spinFrobNorm_stepSpinMat_mul_le (d : DirStep) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    spinFrobNorm (stepSpinMat d * M) ≤ 2 * spinFrobNorm M := by
  have hH : (stepSpinMat d)ᴴ = stepSpinMat d := by
    rcases d with ⟨μ, b⟩; cases b <;>
      simp [stepSpinMat, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, γE_conjTranspose]
  have hFrobH : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, spinFrobNorm Aᴴ = spinFrobNorm A := fun A => by
    unfold spinFrobNorm; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_apply]
  rw [← hFrobH (stepSpinMat d * M), Matrix.conjTranspose_mul, hH]
  simpa only [hFrobH M] using spinFrobNorm_mul_stepSpinMat_le Mᴴ d

/-- Canonical Frobenius scalar coefficient `c` such that `P * X * Q = c • M₀`. -/
def spinPulloutCoeff (M₀ P Q X : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (M₀ᴴ * (P * X * Q)).trace / (M₀ᴴ * M₀).trace

private lemma rankOne_sandwich_03 (d₁ d₂ : DirStep) (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3) :
    ∃ E : Matrix (Fin 4) (Fin 4) ℂ, E ≠ 0 ∧
      ∀ X : Matrix (Fin 4) (Fin 4) ℂ, CommSpin12 X →
        ∃ c : ℂ, stepSpinMat d₁ * X * stepSpinMat d₂ = c • E := by
  have h0sq : γE 0 * γE 0 = 1 := γE_sq 0
  have h3sq : γE 3 * γE 3 = 1 := γE_sq 3
  have hanti : γE 3 * γE 0 = -(γE 0 * γE 3) :=
    eq_neg_of_add_eq_zero_right (by simpa [show (0 : Fin 4) ≠ 3 by decide] using γE_clifford 0 3)
  have hL : ∀ (μ : Fin 4) (b : Bool), stepSpinMat (μ, b) * γE μ = (if b then (1 : ℂ) else -1) • stepSpinMat (μ, b) := fun μ b => by
    cases b
    · change (1 - γE μ) * γE μ = (-1 : ℂ) • (1 - γE μ); rw [sub_mul, one_mul, γE_sq]; ext i j; simp
    · change (1 + γE μ) * γE μ = (1 : ℂ) • (1 + γE μ); rw [add_mul, one_mul, γE_sq, one_smul, add_comm]
  have hR : ∀ (μ : Fin 4) (b : Bool), γE μ * stepSpinMat (μ, b) = (if b then (1 : ℂ) else -1) • stepSpinMat (μ, b) := fun μ b => by
    cases b
    · change γE μ * (1 - γE μ) = (-1 : ℂ) • (1 - γE μ); rw [mul_sub, mul_one, γE_sq]; ext i j; simp
    · change γE μ * (1 + γE μ) = (1 : ℂ) • (1 + γE μ); rw [mul_add, mul_one, γE_sq, one_smul, add_comm]
  have hSq : ∀ (μ : Fin 4) (b : Bool), stepSpinMat (μ, b) * stepSpinMat (μ, b) = (2 : ℂ) • stepSpinMat (μ, b) := fun μ b => by
    simpa [pow_two] using stepSpinMat_pow_dir μ b 1
  have hOpp : ∀ (μ : Fin 4) (b : Bool), stepSpinMat (μ, b) * stepSpinMat (μ, !b) = 0 := fun μ b => by
    cases b
    · change (1 - γE μ) * (1 + γE μ) = 0; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, γE_sq]; abel
    · change (1 + γE μ) * (1 - γE μ) = 0; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, γE_sq]; abel
  have hSwap : ∀ (μ ν : Fin 4) (b : Bool), μ ≠ ν → γE ν * stepSpinMat (μ, b) = stepSpinMat (μ, !b) * γE ν := fun μ ν b hne => by
    have ha : γE ν * γE μ = -(γE μ * γE ν) := eq_neg_of_add_eq_zero_right (by simpa [hne] using γE_clifford μ ν)
    cases b
    · change γE ν * (1 - γE μ) = (1 + γE μ) * γE ν; rw [mul_sub, add_mul, mul_one, one_mul, ha, sub_neg_eq_add]
    · change γE ν * (1 + γE μ) = (1 - γE μ) * γE ν; rw [mul_add, sub_mul, mul_one, one_mul, ha, sub_eq_add_neg]
  have hbasis : ∀ (E : Matrix (Fin 4) (Fin 4) ℂ) (a₀ a₁ a₂ a₃ : ℂ),
      stepSpinMat d₁ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * stepSpinMat d₂ = a₀ • E →
      stepSpinMat d₁ * γE 0 * stepSpinMat d₂ = a₁ • E →
      stepSpinMat d₁ * γE 3 * stepSpinMat d₂ = a₂ • E →
      stepSpinMat d₁ * (γE 0 * γE 3) * stepSpinMat d₂ = a₃ • E →
      ∀ X, CommSpin12 X → ∃ c : ℂ, stepSpinMat d₁ * X * stepSpinMat d₂ = c • E := by
    intro E a₀ a₁ a₂ a₃ h0 h1' h2' h3' X hX
    rcases commSpin12_decomp hX with ⟨c₀, c₁, c₂, c₃, rfl⟩
    refine ⟨c₀ * a₀ + c₁ * a₁ + c₂ * a₂ + c₃ * a₃, ?_⟩
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h0, h1', h2', h3', smul_smul, add_smul]
  have hne0 : ∀ b : Bool, stepSpinMat (0, b) ≠ 0 := fun b h => by
    have htr := congrArg Matrix.trace h; cases b <;> (simp [stepSpinMat, γE, Matrix.trace, Fin.sum_univ_four] at htr; try norm_num at htr)
  have hne3 : ∀ b : Bool, stepSpinMat (3, b) ≠ 0 := fun b h => by
    have htr := congrArg Matrix.trace h; cases b <;> (simp [stepSpinMat, γE, Matrix.trace, Fin.sum_univ_four] at htr; try norm_num at htr)
  rcases d₁ with ⟨μ₁, b₁⟩; rcases d₂ with ⟨μ₂, b₂⟩; dsimp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · by_cases hb : b₁ = b₂
    · subst hb
      let s : ℂ := if b₁ then 1 else -1
      refine ⟨stepSpinMat (0, b₁), hne0 b₁, hbasis _ 2 (2 * s) 0 0 ?_ ?_ ?_ ?_⟩
      · rw [Matrix.mul_one, hSq]
      · rw [hL, Matrix.smul_mul, hSq, smul_smul, mul_comm]
      · rw [Matrix.mul_assoc, hSwap 0 3 b₁ (by decide), ← Matrix.mul_assoc, hOpp, Matrix.zero_mul, zero_smul]
      · rw [← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hSwap 0 3 b₁ (by decide),
          ← Matrix.mul_assoc, hOpp, Matrix.zero_mul, smul_zero, zero_smul]
    · have hb' : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
      subst hb'
      let s : ℂ := if b₁ then 1 else -1
      refine ⟨stepSpinMat (0, b₁) * γE 3, fun h => hne0 b₁ (by
        have h' := congrArg (· * γE 3) h; rwa [Matrix.mul_assoc, h3sq, Matrix.mul_one, Matrix.zero_mul] at h'),
        hbasis _ 0 0 2 (2 * s) ?_ ?_ ?_ ?_⟩
      · rw [Matrix.mul_one, hOpp, zero_smul]
      · rw [hL, Matrix.smul_mul, hOpp, smul_zero, zero_smul]
      · rw [Matrix.mul_assoc, hSwap 0 3 (!b₁) (by decide), Bool.not_not, ← Matrix.mul_assoc,
          hSq, Matrix.smul_mul]
      · rw [← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hSwap 0 3 (!b₁) (by decide),
          Bool.not_not, ← Matrix.mul_assoc, hSq, Matrix.smul_mul, smul_smul, mul_comm]
  · let s₁ : ℂ := if b₁ then 1 else -1; let s₂ : ℂ := if b₂ then 1 else -1
    have htr03 : (stepSpinMat (0, b₁) * stepSpinMat (3, b₂)).trace ≠ 0 := by
      have h0tr : (γE 0).trace = 0 := by simp [γE, Matrix.trace, Fin.sum_univ_four]
      have h3tr : (γE 3).trace = 0 := by simp [γE, Matrix.trace, Fin.sum_univ_four]
      have h03tr : (γE 0 * γE 3).trace = 0 := by
        have h := congrArg Matrix.trace hanti; rw [Matrix.trace_mul_comm, Matrix.trace_neg] at h
        exact (mul_eq_zero.mp (show (2 : ℂ) * (γE 0 * γE 3).trace = 0 by linear_combination h)).resolve_left two_ne_zero
      cases b₁ <;> cases b₂
      · change ((1 - γE 0) * (1 - γE 3)).trace ≠ 0
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h03tr]; norm_num
      · change ((1 - γE 0) * (1 + γE 3)).trace ≠ 0
        rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h03tr]; norm_num
      · change ((1 + γE 0) * (1 - γE 3)).trace ≠ 0
        rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h03tr]; norm_num
      · change ((1 + γE 0) * (1 + γE 3)).trace ≠ 0
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h03tr]; norm_num
    refine ⟨stepSpinMat (0, b₁) * stepSpinMat (3, b₂), fun h => htr03 (by rw [h, Matrix.trace_zero]),
      hbasis _ 1 s₁ s₂ (s₁ * s₂) ?_ ?_ ?_ ?_⟩
    · rw [Matrix.mul_one, one_smul]
    · rw [hL, Matrix.smul_mul]
    · rw [Matrix.mul_assoc, hR, Matrix.mul_smul]
    · rw [← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hR, Matrix.mul_smul, smul_smul, mul_comm]
  · let s₁ : ℂ := if b₁ then 1 else -1; let s₂ : ℂ := if b₂ then 1 else -1
    have htr30 : (stepSpinMat (3, b₁) * stepSpinMat (0, b₂)).trace ≠ 0 := by
      have h0tr : (γE 0).trace = 0 := by simp [γE, Matrix.trace, Fin.sum_univ_four]
      have h3tr : (γE 3).trace = 0 := by simp [γE, Matrix.trace, Fin.sum_univ_four]
      have h30tr : (γE 3 * γE 0).trace = 0 := by
        have h := congrArg Matrix.trace hanti; rw [Matrix.trace_mul_comm, Matrix.trace_neg] at h
        rw [hanti, Matrix.trace_neg]
        exact neg_eq_zero.mpr ((mul_eq_zero.mp (show (2 : ℂ) * (γE 0 * γE 3).trace = 0 by linear_combination h)).resolve_left two_ne_zero)
      cases b₁ <;> cases b₂
      · change ((1 - γE 3) * (1 - γE 0)).trace ≠ 0
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h30tr]; norm_num
      · change ((1 - γE 3) * (1 + γE 0)).trace ≠ 0
        rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h30tr]; norm_num
      · change ((1 + γE 3) * (1 - γE 0)).trace ≠ 0
        rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h30tr]; norm_num
      · change ((1 + γE 3) * (1 + γE 0)).trace ≠ 0
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_one, Fintype.card_fin, h0tr, h3tr, h30tr]; norm_num
    refine ⟨stepSpinMat (3, b₁) * stepSpinMat (0, b₂), fun h => htr30 (by rw [h, Matrix.trace_zero]),
      hbasis _ 1 s₂ s₁ (-(s₁ * s₂)) ?_ ?_ ?_ ?_⟩
    · rw [Matrix.mul_one, one_smul]
    · rw [Matrix.mul_assoc, hR, Matrix.mul_smul]
    · rw [hL, Matrix.smul_mul]
    · rw [show γE 0 * γE 3 = -(γE 3 * γE 0) by rw [hanti, neg_neg], Matrix.mul_neg, Matrix.neg_mul,
        ← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hR, Matrix.mul_smul, smul_smul,
        ← neg_smul]
  · by_cases hb : b₁ = b₂
    · subst hb
      let s : ℂ := if b₁ then 1 else -1
      refine ⟨stepSpinMat (3, b₁), hne3 b₁, hbasis _ 2 0 (2 * s) 0 ?_ ?_ ?_ ?_⟩
      · rw [Matrix.mul_one, hSq]
      · rw [Matrix.mul_assoc, hSwap 3 0 b₁ (by decide), ← Matrix.mul_assoc, hOpp, Matrix.zero_mul, zero_smul]
      · rw [hL, Matrix.smul_mul, hSq, smul_smul, mul_comm]
      · rw [show γE 0 * γE 3 = -(γE 3 * γE 0) by rw [hanti, neg_neg], Matrix.mul_neg, Matrix.neg_mul,
          ← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hSwap 3 0 b₁ (by decide),
          ← Matrix.mul_assoc, hOpp, Matrix.zero_mul, smul_zero, neg_zero, zero_smul]
    · have hb' : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
      subst hb'
      let s : ℂ := if b₁ then 1 else -1
      refine ⟨stepSpinMat (3, b₁) * γE 0, fun h => hne3 b₁ (by
        have h' := congrArg (· * γE 0) h; rwa [Matrix.mul_assoc, h0sq, Matrix.mul_one, Matrix.zero_mul] at h'),
        hbasis _ 0 2 0 (-(2 * s)) ?_ ?_ ?_ ?_⟩
      · rw [Matrix.mul_one, hOpp, zero_smul]
      · rw [Matrix.mul_assoc, hSwap 3 0 (!b₁) (by decide), Bool.not_not, ← Matrix.mul_assoc,
          hSq, Matrix.smul_mul]
      · rw [hL, Matrix.smul_mul, hOpp, smul_zero, zero_smul]
      · rw [show γE 0 * γE 3 = -(γE 3 * γE 0) by rw [hanti, neg_neg], Matrix.mul_neg, Matrix.neg_mul,
          ← Matrix.mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hSwap 3 0 (!b₁) (by decide),
          Bool.not_not, ← Matrix.mul_assoc, hSq, Matrix.smul_mul, smul_smul, ← neg_smul, mul_comm s 2]

/-- **Exact Rank-1 Sandwich Scalar Pullout:** for any `(0, 3)` Wilson projectors `P = stepSpinMat d₁`,
`Q = stepSpinMat d₂`, any `B, X` in `CommSpin12` with `M₀ = P * B * Q ≠ 0`, `P * X * Q` is an
exact scalar multiple of `M₀`. -/
theorem spin_sandwich_pullout {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    {B X : Matrix (Fin 4) (Fin 4) ℂ} (hB : CommSpin12 B) (hX : CommSpin12 X)
    (hM0 : stepSpinMat d₁ * B * stepSpinMat d₂ ≠ 0) :
    stepSpinMat d₁ * X * stepSpinMat d₂ =
      spinPulloutCoeff (stepSpinMat d₁ * B * stepSpinMat d₂) (stepSpinMat d₁) (stepSpinMat d₂) X •
        (stepSpinMat d₁ * B * stepSpinMat d₂) := by
  set M₀ := stepSpinMat d₁ * B * stepSpinMat d₂ with hM₀_def
  obtain ⟨E, _, hE⟩ := rankOne_sandwich_03 d₁ d₂ h1 h2
  obtain ⟨cB, hcB⟩ := hE B hB
  obtain ⟨cX, hcX⟩ := hE X hX
  have hcB_ne : cB ≠ 0 := fun h => hM0 (by rw [hM₀_def, hcB, h, zero_smul])
  have hEq : stepSpinMat d₁ * X * stepSpinMat d₂ = (cX / cB) • M₀ := by
    rw [hM₀_def, hcX, hcB, smul_smul, div_mul_cancel₀ _ hcB_ne]
  have htr_ne : (M₀ᴴ * M₀).trace ≠ 0 := by
    rw [trace_conjTranspose_mul_self]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (spinFrobNorm_pos_of_ne_zero hM0).ne')
  have hcoeff : spinPulloutCoeff M₀ (stepSpinMat d₁) (stepSpinMat d₂) X = cX / cB := by
    unfold spinPulloutCoeff
    rw [hEq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ htr_ne]
  rwa [hcoeff]

/-- Exact reality of `spinPulloutCoeff` under `K = γ₀ γ₂` complex-conjugation covariance. -/
theorem spinPulloutCoeff_real {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    {B X : Matrix (Fin 4) (Fin 4) ℂ} (hB : CommSpin12 B) (hX : CommSpin12 X)
    (hM0 : stepSpinMat d₁ * B * stepSpinMat d₂ ≠ 0)
    (hBK : spinConjKᴴ * B * spinConjK = B.map (starRingEnd ℂ))
    (hXK : spinConjKᴴ * X * spinConjK = X.map (starRingEnd ℂ)) :
    (spinPulloutCoeff (stepSpinMat d₁ * B * stepSpinMat d₂) (stepSpinMat d₁) (stepSpinMat d₂) X).im = 0 := by
  set M₀ := stepSpinMat d₁ * B * stepSpinMat d₂
  set c := spinPulloutCoeff M₀ (stepSpinMat d₁) (stepSpinMat d₂) X
  have hPull : stepSpinMat d₁ * X * stepSpinMat d₂ = c • M₀ := spin_sandwich_pullout h1 h2 hB hX hM0
  have hmap_mul : ∀ A C : Matrix (Fin 4) (Fin 4) ℂ,
      (A * C).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * C.map (starRingEnd ℂ) := fun A C => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hconj3 : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, spinConjKᴴ * A * spinConjK = A.map (starRingEnd ℂ) →
      (stepSpinMat d₁ * A * stepSpinMat d₂).map (starRingEnd ℂ) =
        spinConjKᴴ * (stepSpinMat d₁ * A * stepSpinMat d₂) * spinConjK := fun A hAK => by
    rw [hmap_mul, hmap_mul, ← spinConjK_conj_stepSpinMat d₁, ← spinConjK_conj_stepSpinMat d₂, ← hAK]
    have hK2 : spinConjK * spinConjKᴴ = 1 := spinConjK_unitary.2
    calc (spinConjKᴴ * stepSpinMat d₁ * spinConjK) * (spinConjKᴴ * A * spinConjK) * (spinConjKᴴ * stepSpinMat d₂ * spinConjK)
        = spinConjKᴴ * stepSpinMat d₁ * (spinConjK * spinConjKᴴ) * A * (spinConjK * spinConjKᴴ) * stepSpinMat d₂ * spinConjK := by
          simp only [Matrix.mul_assoc]
      _ = spinConjKᴴ * (stepSpinMat d₁ * A * stepSpinMat d₂) * spinConjK := by
          rw [hK2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h1' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.map (starRingEnd ℂ)) hPull
  rw [hconj3 X hXK, hPull, Matrix.mul_smul, Matrix.smul_mul] at h1'
  have h2' : (c • M₀).map (starRingEnd ℂ) = (star c) • (M₀.map (starRingEnd ℂ)) := by
    ext i j; simp
  rw [h2', hconj3 B hBK] at h1'
  have hKM_ne : spinConjKᴴ * M₀ * spinConjK ≠ 0 := fun h => hM0 (by
    have h' := congrArg (fun A => spinConjK * A * spinConjKᴴ) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, spinConjK_unitary.2, Matrix.one_mul,
      Matrix.mul_assoc, spinConjK_unitary.2, Matrix.mul_one] at h'; exact h')
  have hsub : (c - star c) • (spinConjKᴴ * M₀ * spinConjK) = 0 := by rw [sub_smul, h1', sub_self]
  have hceq : c = star c := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hKM_ne)
  have him := congrArg Complex.im hceq; simp at him; linarith

/-- Frobenius norm bound `‖spinPulloutCoeff M₀ P Q X‖ ≤ 4 * spinFrobNorm X / spinFrobNorm M₀`. -/
theorem norm_spinPulloutCoeff_le {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    {B X : Matrix (Fin 4) (Fin 4) ℂ} (hB : CommSpin12 B) (hX : CommSpin12 X)
    (hM0 : stepSpinMat d₁ * B * stepSpinMat d₂ ≠ 0) :
    ‖spinPulloutCoeff (stepSpinMat d₁ * B * stepSpinMat d₂) (stepSpinMat d₁) (stepSpinMat d₂) X‖ ≤
      4 * spinFrobNorm X / spinFrobNorm (stepSpinMat d₁ * B * stepSpinMat d₂) := by
  set M₀ := stepSpinMat d₁ * B * stepSpinMat d₂
  have hPull := spin_sandwich_pullout h1 h2 hB hX hM0
  have hpos := spinFrobNorm_pos_of_ne_zero hM0
  rw [le_div_iff₀ hpos, ← spinFrobNorm_smul, ← hPull]
  calc spinFrobNorm (stepSpinMat d₁ * X * stepSpinMat d₂)
      ≤ 2 * spinFrobNorm (stepSpinMat d₁ * X) := spinFrobNorm_mul_stepSpinMat_le _ _
    _ ≤ 2 * (2 * spinFrobNorm X) := mul_le_mul_of_nonneg_left (spinFrobNorm_stepSpinMat_mul_le _ _) zero_le_two
    _ = 4 * spinFrobNorm X := by ring

lemma spinFrobNorm_le_four_mul_max (X : Matrix (Fin 4) (Fin 4) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ i j : Fin 4, ‖X i j‖ ≤ C) : spinFrobNorm X ≤ 4 * C := by
  rw [spinFrobNorm, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * C)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin 4, ∑ j : Fin 4, ‖X i j‖ ^ 2
      ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, C ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hX i j) 2
    _ = (4 * C) ^ 2 := by simp; ring

/-! ### 3. Rectangular Spin-Product Frobenius Lower Bounds & Entry Upper Bounds -/

lemma spinFrobNorm_rect_1side {d₁ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (a : ℕ) :
    2 * (2 : ℝ) ^ a ≤ spinFrobNorm (stepSpinMat d₁ ^ (a + 1)) := by
  rw [stepSpinMat_pow_dir d₁.1 d₁.2 a, spinFrobNorm_smul, norm_pow, Complex.norm_ofNat]
  have hbase : 2 ≤ spinFrobNorm (stepSpinMat d₁) := by
    have hsq : (4 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖stepSpinMat d₁ i j‖ ^ 2 := by
      rcases d₁ with ⟨μ, b⟩; dsimp only at h1; rcases h1 with rfl | rfl <;> cases b <;>
        (simp [stepSpinMat, γE, Fin.sum_univ_four]; norm_num)
    rw [spinFrobNorm, show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hsq
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a]

lemma spinFrobNorm_rect_2side {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    (hne : d₁.1 ≠ d₂.1) (a b : ℕ) :
    2 * (2 : ℝ) ^ (a + b) ≤ spinFrobNorm (stepSpinMat d₁ ^ (a + 1) * stepSpinMat d₂ ^ (b + 1)) := by
  rw [stepSpinMat_pow_dir d₁.1 d₁.2 a, stepSpinMat_pow_dir d₂.1 d₂.2 b]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (2 : ℂ) ^ b * (2 : ℂ) ^ a = (2 : ℂ) ^ (a + b) by rw [pow_add, mul_comm],
    spinFrobNorm_smul, norm_pow, Complex.norm_ofNat]
  have hbase : 2 ≤ spinFrobNorm (stepSpinMat d₁ * stepSpinMat d₂) := by
    have hsq : (4 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖(stepSpinMat d₁ * stepSpinMat d₂) i j‖ ^ 2 := by
      rcases d₁ with ⟨μ₁, b₁⟩; rcases d₂ with ⟨μ₂, b₂⟩; dsimp only at h1 h2 hne
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · exact absurd rfl hne
    rw [spinFrobNorm, show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hsq
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a + b)]

lemma spinFrobNorm_rect_3side {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    (hne : d₁.1 ≠ d₂.1) (a b c : ℕ) :
    2 * (2 : ℝ) ^ (a + b + c + 1) ≤
      spinFrobNorm (stepSpinMat d₁ ^ (a + 1) * stepSpinMat d₂ ^ (b + 1) * stepSpinMat (revDir d₁) ^ (c + 1)) := by
  rw [stepSpinMat_pow_dir d₁.1 d₁.2 a, stepSpinMat_pow_dir d₂.1 d₂.2 b,
    stepSpinMat_pow_dir (revDir d₁).1 (revDir d₁).2 c]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (2 : ℂ) ^ c * ((2 : ℂ) ^ b * (2 : ℂ) ^ a) = (2 : ℂ) ^ (a + b + c) by rw [pow_add, pow_add]; ring,
    spinFrobNorm_smul, norm_pow, Complex.norm_ofNat]
  have hbase : 4 ≤ spinFrobNorm (stepSpinMat d₁ * stepSpinMat d₂ * stepSpinMat (revDir d₁)) := by
    have hsq : (16 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖(stepSpinMat d₁ * stepSpinMat d₂ * stepSpinMat (revDir d₁)) i j‖ ^ 2 := by
      rcases d₁ with ⟨μ₁, b₁⟩; rcases d₂ with ⟨μ₂, b₂⟩; dsimp only at h1 h2 hne
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, revDir, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, revDir, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · exact absurd rfl hne
    rw [spinFrobNorm, show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hsq
  have h2 : 2 * (2 : ℝ) ^ (a + b + c + 1) = (2 : ℝ) ^ (a + b + c) * 4 := by rw [pow_succ]; ring
  rw [h2]; exact mul_le_mul_of_nonneg_left hbase (by positivity)

lemma spinFrobNorm_rect_4side {d₁ d₂ : DirStep} (h1 : d₁.1 = 0 ∨ d₁.1 = 3) (h2 : d₂.1 = 0 ∨ d₂.1 = 3)
    (hne : d₁.1 ≠ d₂.1) (a b c e : ℕ) :
    2 * (2 : ℝ) ^ (a + b + c + e + 2) ≤
      spinFrobNorm (stepSpinMat d₁ ^ (a + 1) * stepSpinMat d₂ ^ (b + 1) *
        stepSpinMat (revDir d₁) ^ (c + 1) * stepSpinMat (revDir d₂) ^ (e + 1)) := by
  rw [stepSpinMat_pow_dir d₁.1 d₁.2 a, stepSpinMat_pow_dir d₂.1 d₂.2 b,
    stepSpinMat_pow_dir (revDir d₁).1 (revDir d₁).2 c, stepSpinMat_pow_dir (revDir d₂).1 (revDir d₂).2 e]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (2 : ℂ) ^ e * ((2 : ℂ) ^ c * ((2 : ℂ) ^ b * (2 : ℂ) ^ a)) = (2 : ℂ) ^ (a + b + c + e) by
      rw [pow_add, pow_add, pow_add]; ring,
    spinFrobNorm_smul, norm_pow, Complex.norm_ofNat]
  have hbase : 8 ≤ spinFrobNorm (stepSpinMat d₁ * stepSpinMat d₂ * stepSpinMat (revDir d₁) * stepSpinMat (revDir d₂)) := by
    have hsq : (64 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        ‖(stepSpinMat d₁ * stepSpinMat d₂ * stepSpinMat (revDir d₁) * stepSpinMat (revDir d₂)) i j‖ ^ 2 := by
      rcases d₁ with ⟨μ₁, b₁⟩; rcases d₂ with ⟨μ₂, b₂⟩; dsimp only at h1 h2 hne
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, revDir, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · cases b₁ <;> cases b₂ <;> (simp [stepSpinMat, revDir, γE, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
      · exact absurd rfl hne
    rw [spinFrobNorm, show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_le_sqrt hsq
  have h2 : 2 * (2 : ℝ) ^ (a + b + c + e + 2) = (2 : ℝ) ^ (a + b + c + e) * 8 := by rw [pow_add]; ring
  rw [h2]; exact mul_le_mul_of_nonneg_left hbase (by positivity)

/-- Entrywise bound `‖(walkSpin s) α β‖ ≤ 2^m` for any `m`-step spin product. -/
lemma norm_walkSpin_entry_le : ∀ {m : ℕ} (s : Fin m → DirStep) (α β : Fin 4),
    ‖walkSpin s α β‖ ≤ (2 : ℝ) ^ m := by
  have hrow : ∀ {m : ℕ} (s : Fin m → DirStep) (α : Fin 4), ∑ β : Fin 4, ‖walkSpin s α β‖ ≤ (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => intro _ α; simp only [walkSpin, pow_zero]; rw [Finset.sum_eq_single α] <;> simp [Matrix.one_apply, eq_comm]
    | succ k ih =>
      intro s α
      have h1 : ∑ γ : Fin 4, ‖stepSpinMat (s 0) α γ‖ ≤ 2 := by
        rcases s 0 with ⟨μ, b⟩; fin_cases μ <;> cases b <;> fin_cases α <;>
          simp [stepSpinMat, γE, Fin.sum_univ_four] <;> norm_num
      change ∑ β : Fin 4, ‖(stepSpinMat (s 0) * walkSpin (fun i : Fin k => s i.succ)) α β‖ ≤ _
      calc ∑ β : Fin 4, ‖∑ γ : Fin 4, stepSpinMat (s 0) α γ * walkSpin (fun i : Fin k => s i.succ) γ β‖
          ≤ ∑ β : Fin 4, ∑ γ : Fin 4, ‖stepSpinMat (s 0) α γ‖ * ‖walkSpin (fun i : Fin k => s i.succ) γ β‖ :=
            Finset.sum_le_sum fun β _ => (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
        _ = ∑ γ : Fin 4, ‖stepSpinMat (s 0) α γ‖ * ∑ β : Fin 4, ‖walkSpin (fun i : Fin k => s i.succ) γ β‖ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ γ : Fin 4, ‖stepSpinMat (s 0) α γ‖ * (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (ih _ γ) (norm_nonneg _)
        _ ≤ 2 * (2 : ℝ) ^ k := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (k + 1) := by ring
  intro m s α β
  exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ β)).trans (hrow s α)

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
