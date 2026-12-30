/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CCartan
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth `2 × 2` Matrix Functions, Unitary-Invariant Bumps & Left-Invariant Differential Operators

Works directly on the flat Euclidean space `Mat2 := Fin 2 → Fin 2 → ℂ`:
1. Matrix operations `matMul`, `matOne`, `matAdj`, `matComm`, and closed embedding `matOfSL2C`.
2. Smooth unitary-conjugation-invariant squared Frobenius distance `frobDistSq` and smooth
   compactly supported unitary-conjugation-invariant bump functions `matBump ε hε`.
3. Left-invariant differential operators `(matLeftDeriv X Φ)(A) := fderiv ℝ Φ A (-(matMul X A))`
   satisfying the exact Lie-bracket identity
   `matLeftDeriv X (matLeftDeriv Y Φ) - matLeftDeriv Y (matLeftDeriv X Φ) = matLeftDeriv (matComm X Y) Φ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix Filter Topology
open scoped Matrix ContDiff
noncomputable section

/-- Flat ambient Euclidean space `Fin 2 → Fin 2 → ℂ` of `2 × 2` complex matrices. -/
abbrev Mat2 := Fin 2 → Fin 2 → ℂ

/-- Matrix multiplication on `Mat2`. -/
def matMul (A B : Mat2) : Mat2 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- Identity matrix in `Mat2`. -/
def matOne : Mat2 := fun i j => if i = j then 1 else 0

/-- Conjugate transpose on `Mat2`. -/
def matAdj (A : Mat2) : Mat2 := fun i j => star (A j i)

/-- Matrix commutator `[X, Y] = X Y - Y X` on `Mat2`. -/
def matComm (X Y : Mat2) : Mat2 := matMul X Y - matMul Y X

/-- Coercion from `SL(2, ℂ)` to `Mat2`. -/
def matOfSL2C (g : SL2C) : Mat2 := fun i j => g.1 i j

lemma matMul_of_matrix (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matMul (fun i j => A i j) (fun i j => B i j) = fun i j => (A * B) i j := by
  ext i j; simp [matMul, Matrix.mul_apply, Fin.sum_univ_two]

lemma matOfSL2C_one : matOfSL2C 1 = matOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matOfSL2C, matOne]

lemma matOfSL2C_mul (g h : SL2C) : matOfSL2C (g * h) = matMul (matOfSL2C g) (matOfSL2C h) :=
  (matMul_of_matrix g.1 h.1).symm

lemma matMul_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C) := by
  ext i j; simp only [matMul]; ring

lemma matMul_one_left (A : Mat2) : matMul matOne A = A := by
  ext i j; fin_cases i <;> simp [matMul, matOne]

lemma matMul_one_right (A : Mat2) : matMul A matOne = A := by
  ext i j; fin_cases j <;> simp [matMul, matOne]

lemma matMul_add_right (X A B : Mat2) : matMul X (A + B) = matMul X A + matMul X B := by
  ext i j; simp only [matMul, Pi.add_apply]; ring

lemma matMul_add_left (X Y A : Mat2) : matMul (X + Y) A = matMul X A + matMul Y A := by
  ext i j; simp only [matMul, Pi.add_apply]; ring

lemma matMul_sub_left (X Y A : Mat2) : matMul (X - Y) A = matMul X A - matMul Y A := by
  ext i j; simp only [matMul, Pi.sub_apply]; ring

lemma matMul_neg_right (X A : Mat2) : matMul X (-A) = -matMul X A := by
  ext i j; simp only [matMul, Pi.neg_apply]; ring

lemma matMul_smul_left (c : ℝ) (X A : Mat2) : matMul (c • X) A = c • matMul X A := by
  ext i j; simp only [matMul, Pi.smul_apply, Complex.real_smul]; ring

lemma matMul_smul_right (c : ℝ) (X A : Mat2) : matMul X (c • A) = c • matMul X A := by
  ext i j; simp only [matMul, Pi.smul_apply, Complex.real_smul]; ring

lemma isClosedEmbedding_matOfSL2C : Topology.IsClosedEmbedding matOfSL2C := by
  have hclosed : IsClosed {A : Mat2 | (Matrix.of A).det = 1} := by
    have he (r c : Fin 2) : Continuous fun A : Mat2 => A r c := (continuous_apply c).comp (continuous_apply r)
    have hdet : Continuous fun A : Mat2 => (Matrix.of A).det := by
      simp_rw [Matrix.det_fin_two]; exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    exact isClosed_eq hdet continuous_const
  have hrange : Set.range matOfSL2C = {A : Mat2 | (Matrix.of A).det = 1} := by
    ext A; constructor
    · rintro ⟨g, rfl⟩; exact g.2
    · intro hdet; exact ⟨⟨Matrix.of A, hdet⟩, rfl⟩
  exact ⟨Topology.IsEmbedding.subtypeVal, by rw [hrange]; exact hclosed⟩

/-! ### Section 1: Frobenius Distance, Unitary Conjugation Invariance & Smooth Bumps -/

/-- Squared Frobenius distance `‖A - 1‖_F²` from `matOne` in `Mat2`. -/
def frobDistSq (A : Mat2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (((A - matOne) i j).re ^ 2 + ((A - matOne) i j).im ^ 2)

lemma frobDistSq_nonneg (A : Mat2) : 0 ≤ frobDistSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma frobDistSq_one : frobDistSq matOne = 0 := by simp [frobDistSq]

lemma norm_entry_sub_one_sq_le (A : Mat2) (i j : Fin 2) :
    ‖(A - matOne) i j‖ ^ 2 ≤ frobDistSq A := by
  have h1 : ‖(A - matOne) i j‖ ^ 2 = ((A - matOne) i j).re ^ 2 + ((A - matOne) i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [h1]
  have hinner : ((A - matOne) i j).re ^ 2 + ((A - matOne) i j).im ^ 2 ≤
      ∑ j' : Fin 2, (((A - matOne) i j').re ^ 2 + ((A - matOne) i j').im ^ 2) :=
    Finset.single_le_sum (f := fun j' : Fin 2 => ((A - matOne) i j').re ^ 2 + ((A - matOne) i j').im ^ 2)
      (fun j' _ => by positivity) (Finset.mem_univ j)
  exact hinner.trans (Finset.single_le_sum
    (f := fun i' : Fin 2 => ∑ j' : Fin 2, (((A - matOne) i' j').re ^ 2 + ((A - matOne) i' j').im ^ 2))
    (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity) (Finset.mem_univ i))

lemma norm_sub_one_le_sqrt_frobDistSq (A : Mat2) :
    ‖A - matOne‖ ≤ Real.sqrt (frobDistSq A) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [← Real.sqrt_sq (norm_nonneg ((A - matOne) i j))]
  exact Real.sqrt_le_sqrt (norm_entry_sub_one_sq_le A i j)

lemma frobDistSq_eq_trace (A : Mat2) :
    frobDistSq A = (((Matrix.of (A - matOne)) * (Matrix.of (A - matOne))ᴴ).trace).re := by
  simp only [frobDistSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Complex.add_re,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `frobDistSq` is invariant under conjugation by EVERY unitary `2 × 2` matrix (`k * kᴴ = 1`). -/
lemma frobDistSq_conj_unitary (k A : Mat2) (hk : matMul k (matAdj k) = matOne) :
    frobDistSq (matMul (matMul k A) (matAdj k)) = frobDistSq A := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of k
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (A - matOne)
  have hK : K * Kᴴ = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hk i) j
    simpa [K, matMul, matAdj, matOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hij
  have hK' : Kᴴ * K = 1 := mul_eq_one_comm.mp hK
  have hsub : Matrix.of (matMul (matMul k A) (matAdj k) - matOne) = K * M * Kᴴ := by
    have h1 : Matrix.of (matMul (matMul k A) (matAdj k)) = K * Matrix.of A * Kᴴ := by
      ext i j; simp [K, matMul, matAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    have h2 : Matrix.of matOne = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [matOne, Matrix.one_apply]
    have hM : M = Matrix.of A - 1 := by ext i j; simp [M, Pi.sub_apply, matOne, Matrix.one_apply]
    change Matrix.of (matMul (matMul k A) (matAdj k)) - Matrix.of matOne = _
    rw [h1, h2, hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK]
  rw [frobDistSq_eq_trace, frobDistSq_eq_trace, hsub]
  have hprod : (K * M * Kᴴ) * (K * M * Kᴴ)ᴴ = K * (M * Mᴴ) * Kᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc K * M * Kᴴ * (K * (Mᴴ * Kᴴ))
        = K * M * (Kᴴ * K) * Mᴴ * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = K * (M * Mᴴ) * Kᴴ := by rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hK', Matrix.one_mul]

lemma contDiff_mat2_entry (i j : Fin 2) : ContDiff ℝ ∞ (fun A : Mat2 => A i j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff

lemma contDiff_frobDistSq : ContDiff ℝ ∞ frobDistSq := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hsub : ContDiff ℝ ∞ (fun A : Mat2 => (A - matOne) i j) :=
    (contDiff_mat2_entry i j).sub contDiff_const
  exact ((Complex.reCLM.contDiff.comp hsub).pow 2).add ((Complex.imCLM.contDiff.comp hsub).pow 2)

lemma isCompact_frobDistSq_le (r : ℝ) : IsCompact {A : Mat2 | frobDistSq A ≤ r} := by
  have hcl : IsClosed {A : Mat2 | frobDistSq A ≤ r} :=
    isClosed_le contDiff_frobDistSq.continuous continuous_const
  have hsub : {A : Mat2 | frobDistSq A ≤ r} ⊆ Metric.closedBall matOne (Real.sqrt r) := fun A hA => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_one_le_sqrt_frobDistSq A).trans (Real.sqrt_le_sqrt hA)
  exact (isCompact_closedBall matOne (Real.sqrt r)).of_isClosed_subset hcl hsub

/-- Real 1D smooth bump supported inside `(-ε, ε)` and identically `1` on `[-ε/2, ε/2]`. -/
def realBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- Smooth compactly supported unitary-conjugation-invariant bump function on `Mat2`. -/
def matBump (ε : ℝ) (hε : 0 < ε) (A : Mat2) : ℝ :=
  (realBump ε hε) (frobDistSq A)

lemma contDiff_matBump (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (matBump ε hε) :=
  (realBump ε hε).contDiff.comp contDiff_frobDistSq

lemma matBump_nonneg (ε : ℝ) (hε : 0 < ε) (A : Mat2) : 0 ≤ matBump ε hε A :=
  (realBump ε hε).nonneg

lemma matBump_one (ε : ℝ) (hε : 0 < ε) : matBump ε hε matOne = 1 := by
  unfold matBump; rw [frobDistSq_one]
  exact (realBump ε hε).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le)

lemma matBump_eq_zero_of_ge (ε : ℝ) (hε : 0 < ε) {A : Mat2} (hA : ε ≤ frobDistSq A) :
    matBump ε hε A = 0 := by
  unfold matBump
  refine (realBump ε hε).zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobDistSq_nonneg A)]; exact hA

lemma matBump_conj_unitary (ε : ℝ) (hε : 0 < ε) (k A : Mat2) (hk : matMul k (matAdj k) = matOne) :
    matBump ε hε (matMul (matMul k A) (matAdj k)) = matBump ε hε A := by
  simp only [matBump, frobDistSq_conj_unitary k A hk]

lemma tsupport_matBump_subset (ε : ℝ) (hε : 0 < ε) :
    tsupport (matBump ε hε) ⊆ {A : Mat2 | frobDistSq A ≤ ε} := by
  refine closure_minimal (fun A hA => ?_) (isClosed_le contDiff_frobDistSq.continuous continuous_const)
  by_contra hlt
  exact hA (matBump_eq_zero_of_ge ε hε (le_of_not_ge hlt))

lemma hasCompactSupport_matBump (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (matBump ε hε) :=
  (isCompact_frobDistSq_le ε).of_isClosed_subset isClosed_closure (tsupport_matBump_subset ε hε)

/-! ### Section 2: Left-Invariant Differential Operators & Exact Commutator Bracket -/

/-- Left multiplication `A ↦ matMul X A` as a continuous `ℝ`-linear map `Mat2 →L[ℝ] Mat2`. -/
def matLeftMulCLM (X : Mat2) : Mat2 →L[ℝ] Mat2 :=
  LinearMap.mkContinuous
    { toFun := matMul X
      map_add' := matMul_add_right X
      map_smul' := fun c A => matMul_smul_right c X A }
    (2 * ‖X‖) fun A => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have h0 : ‖X i 0 * A 0 j‖ ≤ ‖X‖ * ‖A‖ := by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (X i) 0).trans (norm_le_pi_norm X i))
          ((norm_le_pi_norm (A 0) j).trans (norm_le_pi_norm A 0)) (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖X i 1 * A 1 j‖ ≤ ‖X‖ * ‖A‖ := by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (X i) 1).trans (norm_le_pi_norm X i))
          ((norm_le_pi_norm (A 1) j).trans (norm_le_pi_norm A 1)) (norm_nonneg _) (norm_nonneg _)
      calc ‖X i 0 * A 0 j + X i 1 * A 1 j‖ ≤ ‖X‖ * ‖A‖ + ‖X‖ * ‖A‖ := (norm_add_le _ _).trans (add_le_add h0 h1)
        _ = 2 * ‖X‖ * ‖A‖ := by ring

/-- Right multiplication `M ↦ matMul M B` as a continuous `ℝ`-linear map `Mat2 →L[ℝ] Mat2`. -/
def matRightMulCLM (B : Mat2) : Mat2 →L[ℝ] Mat2 :=
  LinearMap.mkContinuous
    { toFun := fun M => matMul M B
      map_add' := fun M N => matMul_add_left M N B
      map_smul' := fun c M => matMul_smul_left c M B }
    (2 * ‖B‖) fun M => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have h0 : ‖M i 0 * B 0 j‖ ≤ ‖M‖ * ‖B‖ := by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (M i) 0).trans (norm_le_pi_norm M i))
          ((norm_le_pi_norm (B 0) j).trans (norm_le_pi_norm B 0)) (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖M i 1 * B 1 j‖ ≤ ‖M‖ * ‖B‖ := by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (M i) 1).trans (norm_le_pi_norm M i))
          ((norm_le_pi_norm (B 1) j).trans (norm_le_pi_norm B 1)) (norm_nonneg _) (norm_nonneg _)
      calc ‖M i 0 * B 0 j + M i 1 * B 1 j‖ ≤ ‖M‖ * ‖B‖ + ‖M‖ * ‖B‖ := (norm_add_le _ _).trans (add_le_add h0 h1)
        _ = 2 * ‖B‖ * ‖M‖ := by ring

/-- Left-invariant differential operator `(L_X Φ)(A) = dΦ_A(-(matMul X A))` on `Mat2 → ℂ`. -/
def matLeftDeriv (X : Mat2) (Φ : Mat2 → ℂ) (A : Mat2) : ℂ :=
  fderiv ℝ Φ A (-(matMul X A))

lemma contDiff_matLeftDeriv (X : Mat2) {Φ : Mat2 → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (matLeftDeriv X Φ) :=
  (hΦ.fderiv_right (by simp)).clm_apply (-(matLeftMulCLM X)).contDiff

lemma tsupport_matLeftDeriv_subset (X : Mat2) (Φ : Mat2 → ℂ) :
    tsupport (matLeftDeriv X Φ) ⊆ tsupport Φ := by
  refine closure_minimal (fun A hA => ?_) isClosed_closure
  by_contra hnot
  have hnhds : (tsupport Φ)ᶜ ∈ 𝓝 A := isClosed_closure.isOpen_compl.mem_nhds hnot
  have heq : Φ =ᶠ[𝓝 A] Function.const Mat2 (0 : ℂ) := Filter.mem_of_superset hnhds fun B hB =>
    image_eq_zero_of_notMem_tsupport hB
  have hfd0 : fderiv ℝ Φ A = 0 := by rw [heq.fderiv_eq, fderiv_const]; rfl
  exact hA (by simp [matLeftDeriv, hfd0])

lemma hasCompactSupport_matLeftDeriv (X : Mat2) {Φ : Mat2 → ℂ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (matLeftDeriv X Φ) :=
  hc.of_isClosed_subset isClosed_closure (tsupport_matLeftDeriv_subset X Φ)

lemma matLeftDeriv_add_right (X : Mat2) {Φ₁ Φ₂ : Mat2 → ℂ}
    (h₁ : ContDiff ℝ ∞ Φ₁) (h₂ : ContDiff ℝ ∞ Φ₂) (A : Mat2) :
    matLeftDeriv X (fun B => Φ₁ B + Φ₂ B) A = matLeftDeriv X Φ₁ A + matLeftDeriv X Φ₂ A := by
  unfold matLeftDeriv
  have hd : HasFDerivAt (fun B => Φ₁ B + Φ₂ B) (fderiv ℝ Φ₁ A + fderiv ℝ Φ₂ A) A :=
    (h₁.differentiable (by simp) A).hasFDerivAt.add (h₂.differentiable (by simp) A).hasFDerivAt
  rw [hd.fderiv, _root_.add_apply]

lemma matLeftDeriv_smul_right (X : Mat2) (c : ℂ) {Φ : Mat2 → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (A : Mat2) :
    matLeftDeriv X (fun B => c * Φ B) A = c * matLeftDeriv X Φ A := by
  unfold matLeftDeriv
  let mulC : ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun z => c * z
        map_add' := mul_add c
        map_smul' := fun r z => by simp [Complex.real_smul]; ring }
      ‖c‖ fun z => by change ‖c * z‖ ≤ ‖c‖ * ‖z‖; rw [norm_mul]
  have hd : HasFDerivAt (fun B => mulC (Φ B)) (mulC.comp (fderiv ℝ Φ A)) A :=
    mulC.hasFDerivAt.comp A (hΦ.differentiable (by simp) A).hasFDerivAt
  change (fderiv ℝ (fun B => mulC (Φ B)) A) (-(matMul X A)) = _
  rw [hd.fderiv]; rfl

lemma matLeftDeriv_add_left (X Y : Mat2) (Φ : Mat2 → ℂ) (A : Mat2) :
    matLeftDeriv (X + Y) Φ A = matLeftDeriv X Φ A + matLeftDeriv Y Φ A := by
  simp only [matLeftDeriv, matMul_add_left, neg_add, map_add]

lemma matLeftDeriv_smul_left (c : ℝ) (X : Mat2) (Φ : Mat2 → ℂ) (A : Mat2) :
    matLeftDeriv (c • X) Φ A = (c : ℂ) * matLeftDeriv X Φ A := by
  simp only [matLeftDeriv, matMul_smul_left, ← smul_neg, map_smul, Complex.real_smul]

/-- **Exact Lie-Bracket Commutator Identity for `matLeftDeriv`:**
For every smooth `Φ : Mat2 → ℂ` and every `X, Y, A : Mat2`,
`L_X (L_Y Φ) A - L_Y (L_X Φ) A = L_{matComm X Y} Φ A`. -/
theorem matLeftDeriv_comm (X Y : Mat2) {Φ : Mat2 → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (A : Mat2) :
    matLeftDeriv X (matLeftDeriv Y Φ) A - matLeftDeriv Y (matLeftDeriv X Φ) A =
      matLeftDeriv (matComm X Y) Φ A := by
  have hdiff2 (Z : Mat2) :
      HasFDerivAt (matLeftDeriv Z Φ)
        ((fderiv ℝ Φ A).comp (-(matLeftMulCLM Z)) + (fderiv ℝ (fderiv ℝ Φ) A).flip (-(matMul Z A))) A := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    exact ((hfd.differentiable (by simp) A).hasFDerivAt).clm_apply (-(matLeftMulCLM Z)).hasFDerivAt
  have hXY : matLeftDeriv X (matLeftDeriv Y Φ) A =
      fderiv ℝ Φ A (matMul (matMul Y X) A) + fderiv ℝ (fderiv ℝ Φ) A (-(matMul X A)) (-(matMul Y A)) := by
    change fderiv ℝ (matLeftDeriv Y Φ) A (-(matMul X A)) = _
    rw [(hdiff2 Y).fderiv]
    simp [matLeftMulCLM, matMul_neg_right, matMul_assoc]
  have hYX : matLeftDeriv Y (matLeftDeriv X Φ) A =
      fderiv ℝ Φ A (matMul (matMul X Y) A) + fderiv ℝ (fderiv ℝ Φ) A (-(matMul Y A)) (-(matMul X A)) := by
    change fderiv ℝ (matLeftDeriv X Φ) A (-(matMul Y A)) = _
    rw [(hdiff2 X).fderiv]
    simp [matLeftMulCLM, matMul_neg_right, matMul_assoc]
  have hsymm : fderiv ℝ (fderiv ℝ Φ) A (-(matMul X A)) (-(matMul Y A)) =
      fderiv ℝ (fderiv ℝ Φ) A (-(matMul Y A)) (-(matMul X A)) :=
    (hΦ.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq (-(matMul X A)) (-(matMul Y A))
  rw [hXY, hYX, hsymm]
  simp only [matLeftDeriv, matComm, matMul_sub_left, neg_sub, map_sub]
  ring

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
