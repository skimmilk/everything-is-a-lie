/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNGeometryAndCenter

/-!
# Matrix Exponential and Hilbert–Schmidt Perturbation Estimates on `CompactSU N`

Provides the elementary Hilbert–Schmidt matrix algebra and skew-Hermitian traceless matrix
exponential `suNExp` used to prove both the Haar-ball upper bound (`suNHaar_ball_le`) and the
Grassmannian commutator packing bound (`suN_commutator_integral_le`) in `SUNHaarPacking.lean`:

1. **Hilbert–Schmidt Norm (`matHSNormSq`, `matHSNorm`):** triangle inequality, homogeneity,
   submultiplicativity `matHSNorm (A * B) ≤ matHSNorm A * matHSNorm B`, and unitary invariance.
2. **Entrywise Exponential Series (`matExpSeries`):** exact conjugation equivariance, diagonal
   evaluation `matExpSeries (Matrix.diagonal d) = Matrix.diagonal (Complex.exp ∘ d)`, and
   `suNExp X hSkew hTr : CompactSU N` via `Matrix.IsHermitian.spectral_theorem`.
3. **First-Order Difference Bound (`matHSNorm_suNExp_sub_sub_le`):** for `‖X‖_HS, ‖Y‖_HS ≤ R ≤ 1/2`,
   `matHSNorm ((suNExp X).1 - (suNExp Y).1 - (X - Y)) ≤ 2 * R * matHSNorm (X - Y)`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Hilbert–Schmidt Norm on `Matrix (Fin N) (Fin N) ℂ` -/

/-- Squared Hilbert–Schmidt (Frobenius) norm on `N × N` complex matrices. -/
def matHSNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2

/-- Hilbert–Schmidt (Frobenius) norm `√(∑_{i,j} ‖A_{ij}‖²)` on `N × N` complex matrices. -/
def matHSNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.sqrt (matHSNormSq A)

lemma matHSNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ matHSNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matHSNorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ matHSNorm A :=
  Real.sqrt_nonneg _

lemma matHSNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (matHSNorm A) ^ 2 = matHSNormSq A :=
  Real.sq_sqrt (matHSNormSq_nonneg A)

lemma matHSNorm_zero (N : ℕ) : matHSNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [matHSNorm, matHSNormSq]

lemma matHSNorm_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : matHSNorm (-A) = matHSNorm A := by
  simp [matHSNorm, matHSNormSq]

lemma matHSNorm_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (c • A) = ‖c‖ * matHSNorm A := by
  unfold matHSNorm matHSNormSq
  have h : (∑ i : Fin N, ∑ j : Fin N, ‖(c • A) i j‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma norm_entry_le_matHSNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ matHSNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ matHSNormSq A := by
    unfold matHSNormSq
    refine le_trans (Finset.single_le_sum (f := fun k => ‖A i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum (f := fun r => ∑ k : Fin N, ‖A r k‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h1)

lemma matHSNorm_sub_suN {N : ℕ} (U V : CompactSU N) :
    matHSNorm (U.1 - V.1) = hsDist N U V := rfl

lemma matHSNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (A + B) ≤ matHSNorm A + matHSNorm B := by
  have hsq : matHSNormSq (A + B) ≤ (matHSNorm A + matHSNorm B) ^ 2 := by
    have hcs : (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ matHSNormSq A * matHSNormSq B := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
      simpa [matHSNormSq, Fintype.sum_prod_type] using h1
    have hAB : ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ ≤ matHSNorm A * matHSNorm B := by
      have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h2 : (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ (matHSNorm A * matHSNorm B) ^ 2 := by
        rw [mul_pow, matHSNorm_sq, matHSNorm_sq]; exact hcs
      nlinarith [mul_nonneg (matHSNorm_nonneg A) (matHSNorm_nonneg B)]
    calc matHSNormSq (A + B)
        ≤ ∑ i : Fin N, ∑ j : Fin N, (‖A i j‖ + ‖B i j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = matHSNormSq A + 2 * (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖) + matHSNormSq B := by
          unfold matHSNormSq
          have hsq' : ∀ i j : Fin N, (‖A i j‖ + ‖B i j‖) ^ 2 =
              ‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2 := fun i j => by ring
          simp_rw [hsq', Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ matHSNormSq A + 2 * (matHSNorm A * matHSNorm B) + matHSNormSq B := by linarith
      _ = (matHSNorm A + matHSNorm B) ^ 2 := by rw [add_sq, matHSNorm_sq, matHSNorm_sq]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (matHSNorm_nonneg A) (matHSNorm_nonneg B)))

lemma matHSNorm_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (A - B) ≤ matHSNorm A + matHSNorm B := by
  rw [sub_eq_add_neg]; exact (matHSNorm_add_le A (-B)).trans_eq (by rw [matHSNorm_neg])

lemma matHSNorm_finsetSum_le {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, matHSNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matHSNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matHSNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma matHSNorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (A * B) ≤ matHSNorm A * matHSNorm B := by
  have hsq : matHSNormSq (A * B) ≤ matHSNormSq A * matHSNormSq B := by
    have hent : ∀ i j : Fin N, ‖(A * B) i j‖ ^ 2 ≤
        (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := fun i j => by
      have h1 : ‖(A * B) i j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      calc ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ * ‖B k j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖)
    calc matHSNormSq (A * B)
        ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ j : Fin N, ∑ k : Fin N, ‖B k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = matHSNormSq A * matHSNormSq B := by
          unfold matHSNormSq; congr 1; exact Finset.sum_comm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul (matHSNormSq_nonneg A) _)

lemma matHSNorm_pow_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, 1 ≤ k → matHSNorm (A ^ k) ≤ (matHSNorm A) ^ k
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, pow_succ]
      exact (matHSNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (matHSNorm_pow_le A (k + 1) (by omega)) (matHSNorm_nonneg A))

lemma matHSNormSq_eq_re_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matHSNormSq A = ((A * Aᴴ).trace).re := by
  unfold matHSNormSq; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma matHSNorm_unitary_mul {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (U.1 * A) = matHSNorm A := by
  unfold matHSNorm; congr 1
  rw [matHSNormSq_eq_re_trace, matHSNormSq_eq_re_trace, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [show U.1ᴴ * (U.1 * A * Aᴴ) = (U.1ᴴ * U.1) * (A * Aᴴ) by simp [Matrix.mul_assoc], hU, Matrix.one_mul]

lemma matHSNorm_mul_unitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    matHSNorm (A * U.1) = matHSNorm A := by
  unfold matHSNorm; congr 1
  rw [matHSNormSq_eq_re_trace, matHSNormSq_eq_re_trace, Matrix.conjTranspose_mul]
  have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [show A * U.1 * (U.1ᴴ * Aᴴ) = A * (U.1 * U.1ᴴ) * Aᴴ by simp [Matrix.mul_assoc], hU, Matrix.mul_one]

lemma matHSNorm_suN_mul {N : ℕ} (U : CompactSU N) (A : Matrix (Fin N) (Fin N) ℂ) :
    matHSNorm (U.1 * A) = matHSNorm A :=
  matHSNorm_unitary_mul ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩ A

lemma matHSNorm_mul_suN {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (U : CompactSU N) :
    matHSNorm (A * U.1) = matHSNorm A :=
  matHSNorm_mul_unitary A ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩

/-! ### 2. Entrywise Matrix Exponential Series and `suNExp` -/

/-- Entrywise matrix exponential series `∑' k, (k!)⁻¹ X^k`. -/
def matExpSeries {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (X ^ k) i j

lemma summable_matExpSeries {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (X ^ k) i j) := by
  have hdom : Summable (fun k : ℕ => (max (matHSNorm X) 1) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial _
  refine Summable.of_norm_bounded (g := fun k => (max (matHSNorm X) 1) ^ k / (k.factorial : ℝ)) hdom fun k => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases k with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m =>
    exact (norm_entry_le_matHSNorm (X ^ (m + 1)) i j).trans <|
      (matHSNorm_pow_le X (m + 1) (Nat.succ_pos m)).trans <|
        pow_le_pow_left₀ (matHSNorm_nonneg X) (le_max_left _ _) _

lemma matExpSeries_diagonal {N : ℕ} (d : Fin N → ℂ) :
    matExpSeries (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  ext i j
  unfold matExpSeries
  have hpow : ∀ k : ℕ, ((Matrix.diagonal d) ^ k) i j = if i = j then (d i) ^ k else 0 := fun k => by
    rw [Matrix.diagonal_pow]; simp [Matrix.diagonal_apply]
  simp_rw [hpow]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun k => by ring
  · simp [hij]

lemma matExpSeries_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matExpSeries (U.1 * A * U.1ᴴ) = U.1 * matExpSeries A * U.1ᴴ := by
  have hU1 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hpow : ∀ k : ℕ, (U.1 * A * U.1ᴴ) ^ k = U.1 * (A ^ k) * U.1ᴴ := fun k => by
    induction k with
    | zero => simp [hU2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc U.1 * A ^ k * U.1ᴴ * (U.1 * A * U.1ᴴ)
          = U.1 * A ^ k * (U.1ᴴ * U.1) * A * U.1ᴴ := by simp [Matrix.mul_assoc]
        _ = U.1 * (A ^ k * A) * U.1ᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
  ext i j; unfold matExpSeries; simp_rw [hpow]
  have hmul : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹) * (U.1 * A ^ k * U.1ᴴ) i j =
      ∑ a : Fin N, ∑ b : Fin N, U.1 i a * (((k.factorial : ℂ)⁻¹) * (A ^ k) a b) * U.1ᴴ b j := fun k => by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hmul]
  rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ =>
    ((summable_matExpSeries A a b).mul_left _).mul_right _]
  simp_rw [Summable.tsum_finsetSum fun b _ => ((summable_matExpSeries A _ b).mul_left _).mul_right _,
    tsum_mul_right, tsum_mul_left]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm

private lemma conj_diag_exp_mem_suN {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (ev : Fin N → ℝ)
    (hsum : ∑ k : Fin N, Complex.I * (ev k : ℂ) = 0) :
    U.1 * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hU1 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  constructor
  · change U.1 * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ *
      (U.1 * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hD : Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) *
        Matrix.diagonal (star fun k => Complex.exp (Complex.I * (ev k : ℂ))) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
          ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp
      · simp [hab]
    calc U.1 * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ *
          (U.1 * (Matrix.diagonal (star fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ))
        = U.1 * (Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) *
            (U.1ᴴ * U.1) * Matrix.diagonal (star fun k => Complex.exp (Complex.I * (ev k : ℂ)))) * U.1ᴴ := by
          simp [Matrix.mul_assoc]
      _ = U.1 * U.1ᴴ := by rw [hU1, Matrix.mul_one, hD, Matrix.mul_one]
      _ = 1 := hU2
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU2, Matrix.det_one, one_mul,
      Matrix.det_diagonal, ← Complex.exp_sum, hsum, Complex.exp_zero]

/-- Exponential map from skew-Hermitian traceless matrices `su(N)` into `CompactSU N`. -/
def suNExp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hSkew : Xᴴ = -X) (hTr : X.trace = 0) :
    CompactSU N := by
  let H : Matrix (Fin N) (Fin N) ℂ := (-Complex.I) • X
  have hH : H.IsHermitian := by
    change ((-Complex.I) • X)ᴴ = (-Complex.I) • X
    rw [Matrix.conjTranspose_smul, hSkew, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg, neg_smul]
  let U : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
  let ev : Fin N → ℝ := hH.eigenvalues
  have hXeq : X = U.1 * Matrix.diagonal (fun k => Complex.I * (ev k : ℂ)) * U.1ᴴ := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h1 : X = Complex.I • H := by simp [H, smul_smul]
    rw [h1, hspec]
    change Complex.I • (U.1 * Matrix.diagonal (RCLike.ofReal ∘ ev) * U.1ᴴ) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hU1 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsum : ∑ k : Fin N, Complex.I * (ev k : ℂ) = 0 := by
    have htr : X.trace = ∑ k : Fin N, Complex.I * (ev k : ℂ) := by
      rw [hXeq, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← htr, hTr]
  have hexpEq : matExpSeries X = U.1 * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ))) * U.1ᴴ := by
    rw [hXeq, matExpSeries_conj_unitary, matExpSeries_diagonal]
  exact ⟨matExpSeries X, hexpEq ▸ conj_diag_exp_mem_suN U ev hsum⟩

/-! ### 3. First-Order Difference Estimate for `suNExp` -/

/-- Exact first-order Taylor difference bound on `matExpSeries`:
for `matHSNorm X ≤ R`, `matHSNorm Y ≤ R`, `0 ≤ R ≤ 1/2`,
`matHSNorm (matExpSeries X - matExpSeries Y - (X - Y)) ≤ 2 * R * matHSNorm (X - Y)`. -/
theorem matHSNorm_matExpSeries_sub_sub_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1 / 2) (hX : matHSNorm X ≤ R) (hY : matHSNorm Y ≤ R) :
    matHSNorm (matExpSeries X - matExpSeries Y - (X - Y)) ≤ 2 * R * matHSNorm (X - Y) := by
  have hpowDiff : ∀ k : ℕ, 1 ≤ k →
      matHSNorm (X ^ k - Y ^ k) ≤ (k : ℝ) * R ^ (k - 1) * matHSNorm (X - Y) := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have hdecomp : X ^ (m' + 2) - Y ^ (m' + 2) =
            (X ^ (m' + 1) - Y ^ (m' + 1)) * X + Y ^ (m' + 1) * (X - Y) := by
          rw [pow_succ, pow_succ]; noncomm_ring
        rw [hdecomp]
        have h1 : matHSNorm ((X ^ (m' + 1) - Y ^ (m' + 1)) * X) ≤
            ((m' + 1 : ℕ) : ℝ) * R ^ (m' + 1) * matHSNorm (X - Y) := by
          calc matHSNorm ((X ^ (m' + 1) - Y ^ (m' + 1)) * X)
              ≤ matHSNorm (X ^ (m' + 1) - Y ^ (m' + 1)) * matHSNorm X := matHSNorm_mul_le _ _
            _ ≤ (((m' + 1 : ℕ) : ℝ) * R ^ m' * matHSNorm (X - Y)) * R :=
                mul_le_mul (ih (Nat.succ_pos _)) hX (matHSNorm_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 _)) (matHSNorm_nonneg _))
            _ = ((m' + 1 : ℕ) : ℝ) * R ^ (m' + 1) * matHSNorm (X - Y) := by rw [pow_succ]; ring
        have h2 : matHSNorm (Y ^ (m' + 1) * (X - Y)) ≤ R ^ (m' + 1) * matHSNorm (X - Y) :=
          (matHSNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((matHSNorm_pow_le Y (m' + 1) (Nat.succ_pos _)).trans (pow_le_pow_left₀ (matHSNorm_nonneg Y) hY _))
            (matHSNorm_nonneg _))
        refine (matHSNorm_add_le _ _).trans ?_
        have hcast : ((m' + 2 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [show m' + 2 - 1 = m' + 1 by omega, hcast]; linarith
  -- Partial-sum bound `matHSNorm (S_K) ≤ (exp R - 1) * matHSNorm (X - Y)` for every `K ≥ 2`
  let term : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k => ((k.factorial : ℂ)⁻¹) • (X ^ k - Y ^ k)
  let partSum : ℕ → Matrix (Fin N) (Fin N) ℂ := fun K => ∑ k ∈ Finset.Ico 2 (K + 2), term k
  have hexpR : Real.exp R - 1 ≤ 2 * R := by
    have h1 : Real.exp R ≤ (1 - R)⁻¹ := by
      have h := Real.add_one_le_exp (-R); rw [Real.exp_neg] at h
      have hpos : 0 < 1 - R := by linarith
      rw [le_inv_comm₀ (Real.exp_pos R) hpos]; linarith
    have h2 : (1 - R)⁻¹ - 1 ≤ 2 * R := by
      have hpos : 0 < 1 - R := by linarith
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hpos]; nlinarith
    linarith
  have hpartBd : ∀ K : ℕ, matHSNorm (partSum K) ≤ 2 * R * matHSNorm (X - Y) := fun K => by
    refine (matHSNorm_finsetSum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico 2 (K + 2),
        matHSNorm (term k) ≤ (R ^ (k - 1) / ((k - 1).factorial : ℝ)) * matHSNorm (X - Y) := fun k hk => by
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have : k.factorial = k * (k - 1).factorial := by
          cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
        exact_mod_cast this
      dsimp only [term]
      rw [matHSNorm_smul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (hpowDiff k (by omega)) (by positivity)).trans_eq ?_
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]; field_simp [hk0]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (matHSNorm_nonneg _)
    have hshift : ∑ k ∈ Finset.Ico 2 (K + 2), R ^ (k - 1) / ((k - 1).factorial : ℝ) =
        ∑ m ∈ Finset.Ico 1 (K + 1), R ^ m / (m.factorial : ℝ) :=
      Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega), by omega⟩)
        (fun _ _ => rfl)
    rw [hshift]
    have hts : ∑ m ∈ Finset.Ico 1 (K + 1), R ^ m / (m.factorial : ℝ) ≤ Real.exp R - 1 := by
      have h0 : (1 : ℝ) + ∑ m ∈ Finset.Ico 1 (K + 1), R ^ m / (m.factorial : ℝ) =
          ∑ m ∈ Finset.range (K + 1), R ^ m / (m.factorial : ℝ) := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]; simp
      have hle := Real.sum_le_exp_of_nonneg hR0 (K + 1)
      linarith
    exact hts.trans hexpR
  -- Pass `K → ∞` entrywise to obtain `matHSNorm (matExpSeries X - matExpSeries Y - (X - Y))`
  have hlim_ent : ∀ i j : Fin N,
      Filter.Tendsto (fun K : ℕ => partSum K i j) Filter.atTop
        (nhds ((matExpSeries X - matExpSeries Y - (X - Y)) i j)) := fun i j => by
    have hsum : Summable (fun k : ℕ => term k i j) := by
      have hEq : (fun k : ℕ => term k i j) =
          fun k => ((k.factorial : ℂ)⁻¹) * (X ^ k) i j - ((k.factorial : ℂ)⁻¹) * (Y ^ k) i j :=
        funext fun k => by simp [term, mul_sub]
      rw [hEq]; exact (summable_matExpSeries X i j).sub (summable_matExpSeries Y i j)
    have hts : ∑' k : ℕ, term k i j = (matExpSeries X - matExpSeries Y) i j := by
      have hEq : (fun k : ℕ => term k i j) =
          fun k => ((k.factorial : ℂ)⁻¹) * (X ^ k) i j - ((k.factorial : ℂ)⁻¹) * (Y ^ k) i j :=
        funext fun k => by simp [term, mul_sub]
      rw [hEq, Summable.tsum_sub (summable_matExpSeries X i j) (summable_matExpSeries Y i j)]; rfl
    have hT0 := hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)
    have hsub := hT0.sub_const (term 0 i j + term 1 i j)
    refine hsub.congr' (Filter.Eventually.of_forall fun K => ?_) |>.trans_eq ?_
    · simp only [Function.comp_apply, partSum, Matrix.sum_apply]
      rw [← Finset.sum_range_add_sum_Ico (fun k => term k i j) (by omega : 2 ≤ K + 2),
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    · rw [hts]; simp [term]
  have hlim_norm : Filter.Tendsto (fun K : ℕ => matHSNorm (partSum K)) Filter.atTop
      (nhds (matHSNorm (matExpSeries X - matExpSeries Y - (X - Y)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp <|
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((continuous_norm.pow 2).continuousAt.tendsto).comp (hlim_ent i j)
  exact le_of_tendsto hlim_norm (Filter.Eventually.of_forall hpartBd)

lemma matHSNorm_suNExp_sub_sub_le {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hSX : Xᴴ = -X) (hTX : X.trace = 0) (hSY : Yᴴ = -Y) (hTY : Y.trace = 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1 / 2) (hX : matHSNorm X ≤ R) (hY : matHSNorm Y ≤ R) :
    matHSNorm ((suNExp X hSX hTX).1 - (suNExp Y hSY hTY).1 - (X - Y)) ≤ 2 * R * matHSNorm (X - Y) :=
  matHSNorm_matExpSeries_sub_sub_le X Y hR0 hR1 hX hY

lemma hsDist_suNExp_ge {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hSX : Xᴴ = -X) (hTX : X.trace = 0) (hSY : Yᴴ = -Y) (hTY : Y.trace = 0)
    (hX : matHSNorm X ≤ 1 / 4) (hY : matHSNorm Y ≤ 1 / 4) :
    (1 / 2 : ℝ) * matHSNorm (X - Y) ≤ hsDist N (suNExp X hSX hTX) (suNExp Y hSY hTY) := by
  have h1 := matHSNorm_suNExp_sub_sub_le hSX hTX hSY hTY (R := 1 / 4) (by norm_num) (by norm_num) hX hY
  have htri : matHSNorm (X - Y) ≤
      matHSNorm ((suNExp X hSX hTX).1 - (suNExp Y hSY hTY).1) +
        matHSNorm ((suNExp X hSX hTX).1 - (suNExp Y hSY hTY).1 - (X - Y)) := by
    have hEq : X - Y = ((suNExp X hSX hTX).1 - (suNExp Y hSY hTY).1) -
        ((suNExp X hSX hTX).1 - (suNExp Y hSY hTY).1 - (X - Y)) := by abel
    conv_lhs => rw [hEq]
    exact matHSNorm_sub_le _ _
  rw [matHSNorm_sub_suN] at htri; linarith

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
