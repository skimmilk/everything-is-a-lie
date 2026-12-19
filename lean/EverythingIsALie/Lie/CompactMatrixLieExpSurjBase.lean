/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Frobenius Geometry, Matrix Exponential Estimates, and `sinh` Monotonicity on `O(n)`

Foundational layer for surjectivity of the matrix exponential map on connected closed subgroups
`G ≤ Matrix.orthogonalGroup ι ℝ`:
1. Frobenius inner product `frobInner A B = (Aᵀ * B).trace`, squared norm `frobNormSq`,
   skew/symmetric decomposition, and the diamond-free Frobenius normed-ring wrapper `FrobMat ι`
   bridging `Matrix.frobeniusNormedRing` to the canonical product topology and `NormedSpace.exp`.
2. Core matrix exponential identities (`exp_transpose`, `exp_neg_mul_exp`, `exp_nsmul_mat`,
   `exp_mem_orth_of_skew`, `orth_zpow_exp`, `hasDerivAt_exp_smul_entry`, `norm_exp_sub_one_le`).
3. Two elementary inequalities:
   - `orth_eq_of_skewPart_eq`: injectivity of `skewPart` on `O(ι)` in the `1 / 2`-ball around `1`.
   - `frobInner_matSinh_sub_ge`: strict monotonicity of `matSinh` on the closed `1 / 2`-ball.
-/

namespace EverythingIsALie.Lie

open scoped Matrix BigOperators
noncomputable section

/-! ### 1. Frobenius Inner Product, Skew/Symmetric Parts, and `FrobMat` Wrapper -/

/-- Frobenius inner product `⟨A, B⟩_F = Tr(Aᵀ B)` on real square matrices. -/
def frobInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : ℝ := (Aᵀ * B).trace

/-- Squared Frobenius norm `‖A‖_F² = Tr(Aᵀ A) = ∑ i, ∑ j, (A i j)²`. -/
def frobNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := frobInner A A

/-- Skew-symmetric part `(1 / 2) • (A - Aᵀ)`. -/
def skewPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A - Aᵀ)

/-- Symmetric part `(1 / 2) • (A + Aᵀ)`. -/
def symmPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ)

/-- Matrix hyperbolic sine `(1 / 2) • (exp X - exp (-X))`. -/
def matSinh {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp (-X))

/-- The real Lie algebra `so(ι)` of skew-symmetric `ι × ι` matrices as a submodule. -/
def soSub (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := { X | Xᵀ = -X }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by change (X + Y)ᵀ = -(X + Y); rw [Matrix.transpose_add, hX, hY, neg_add]
  smul_mem' c {X} hX := by change (c • X)ᵀ = -(c • X); rw [Matrix.transpose_smul, hX, smul_neg]

/-- Frobenius-orthogonal complement of `𝔤` inside `so(ι)`. -/
def orthCompInSo {ι : Type*} [Fintype ι] (𝔤 : Submodule ℝ (Matrix ι ι ℝ)) :
    Submodule ℝ (Matrix ι ι ℝ) where
  carrier := { Y | Yᵀ = -Y ∧ ∀ X ∈ 𝔤, frobInner X Y = 0 }
  zero_mem' := ⟨by simp, fun _ _ => by simp [frobInner]⟩
  add_mem' {Y₁ Y₂} h₁ h₂ :=
    ⟨by rw [Matrix.transpose_add, h₁.1, h₂.1, neg_add], fun X hX => by
      have e1 : (Xᵀ * Y₁).trace = 0 := h₁.2 X hX; have e2 : (Xᵀ * Y₂).trace = 0 := h₂.2 X hX
      simp only [frobInner, Matrix.mul_add, Matrix.trace_add, e1, e2, add_zero]⟩
  smul_mem' c {Y} hY :=
    ⟨by rw [Matrix.transpose_smul, hY.1, smul_neg], fun X hX => by
      have e : (Xᵀ * Y).trace = 0 := hY.2 X hX
      simp only [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, e, mul_zero]⟩

section BasicFrob
variable {ι : Type*} [Fintype ι]

lemma frobInner_eq_sum (A B : Matrix ι ι ℝ) :
    frobInner A B = ∑ i : ι, ∑ j : ι, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobNormSq_eq_sum (A : Matrix ι ι ℝ) : frobNormSq A = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [frobNormSq, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm

lemma frobNormSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobInner_comm (A B : Matrix ι ι ℝ) : frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma frobInner_add_left (A₁ A₂ B : Matrix ι ι ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

lemma frobInner_add_right (A B₁ B₂ : Matrix ι ι ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

lemma frobInner_sub_left (A₁ A₂ B : Matrix ι ι ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp [frobInner, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma frobNormSq_eq_zero_iff (A : Matrix ι ι ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h; rw [frobNormSq_eq_sum] at h; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (A a b)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      sq_nonneg (A i b)).mp hi j (Finset.mem_univ j))
  · rintro rfl; simp [frobNormSq, frobInner]

lemma continuous_frobNormSq : Continuous (frobNormSq (ι := ι)) := by
  have heq : (frobNormSq (ι := ι)) = fun A => ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := funext frobNormSq_eq_sum
  rw [heq]; exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp (continuous_apply i)).pow 2)

lemma frobInner_sq_le (A B : Matrix ι ι ℝ) : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  rw [frobInner_eq_sum, frobNormSq_eq_sum, frobNormSq_eq_sum]
  have h1 : (∑ i : ι, ∑ j : ι, A i j * B i j) = ∑ p : ι × ι, A p.1 p.2 * B p.1 p.2 :=
    (Fintype.sum_prod_type fun p : ι × ι => A p.1 p.2 * B p.1 p.2).symm
  have h2 : (∑ i : ι, ∑ j : ι, (A i j) ^ 2) = ∑ p : ι × ι, (A p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type fun p : ι × ι => (A p.1 p.2) ^ 2).symm
  have h3 : (∑ i : ι, ∑ j : ι, (B i j) ^ 2) = ∑ p : ι × ι, (B p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type fun p : ι × ι => (B p.1 p.2) ^ 2).symm
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => A p.1 p.2) (fun p => B p.1 p.2)

end BasicFrob

lemma skewPart_transpose {ι : Type*} (A : Matrix ι ι ℝ) : (skewPart A)ᵀ = -skewPart A := by
  simp only [skewPart, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]

lemma symmPart_transpose {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A)ᵀ = symmPart A := by
  simp only [symmPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

lemma symmPart_add_skewPart {ι : Type*} (A : Matrix ι ι ℝ) : symmPart A + skewPart A = A := by
  ext i j; simp [symmPart, skewPart]; ring

lemma skewPart_eq_self_of_skew {ι : Type*} {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) : skewPart X = X := by
  ext i j; simp [skewPart, hX]; ring

lemma skewPart_sub_one {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : skewPart (A - 1) = skewPart A := by
  simp [skewPart, Matrix.transpose_sub, Matrix.transpose_one]

lemma orth_mul_t_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix.orthogonalGroup ι ℝ) :
    Q.1 * Q.1ᵀ = 1 := by have h := Q.2; rwa [Matrix.mem_orthogonalGroup_iff] at h

lemma orth_t_mul_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix.orthogonalGroup ι ℝ) :
    Q.1ᵀ * Q.1 = 1 := by have h := Q.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h

lemma orth_inv_val_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix.orthogonalGroup ι ℝ) :
    (Q⁻¹).1 = Q.1ᵀ := by
  change star Q.1 = Q.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma frobNormSq_orth_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.orthogonalGroup ι ℝ) :
    frobNormSq (Q.1 - 1) = 2 * (Fintype.card ι : ℝ) - 2 * Q.1.trace := by
  rw [frobNormSq, frobInner, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, orth_t_mul_gen Q, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_transpose]; ring

/-- Wrapper carrying `Matrix.frobeniusNormedRing` without clashing with `Pi.topologicalSpace`. -/
def FrobMat (ι : Type*) := Matrix ι ι ℝ

namespace FrobMat

def of {ι : Type*} (A : Matrix ι ι ℝ) : FrobMat ι := A
def toMat {ι : Type*} (A : FrobMat ι) : Matrix ι ι ℝ := A

@[simp] lemma toMat_of {ι : Type*} (A : Matrix ι ι ℝ) : (of A).toMat = A := rfl
@[simp] lemma of_toMat {ι : Type*} (A : FrobMat ι) : of A.toMat = A := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : NormedRing (FrobMat ι) := Matrix.frobeniusNormedRing
instance : NormedAlgebra ℝ (FrobMat ι) := Matrix.frobeniusNormedAlgebra
instance : NormedAlgebra ℚ (FrobMat ι) := NormedAlgebra.restrictScalars ℚ ℝ (FrobMat ι)
instance : FiniteDimensional ℝ (FrobMat ι) := inferInstanceAs (FiniteDimensional ℝ (Matrix ι ι ℝ))
instance : ProperSpace (FrobMat ι) := FiniteDimensional.proper ℝ (FrobMat ι)
instance : CompleteSpace (FrobMat ι) := FiniteDimensional.complete ℝ (FrobMat ι)

@[simp] lemma of_zero : of (0 : Matrix ι ι ℝ) = 0 := rfl
@[simp] lemma of_one : of (1 : Matrix ι ι ℝ) = 1 := rfl
@[simp] lemma of_add (A B : Matrix ι ι ℝ) : of (A + B) = of A + of B := rfl
@[simp] lemma of_sub (A B : Matrix ι ι ℝ) : of (A - B) = of A - of B := rfl
@[simp] lemma of_neg (A : Matrix ι ι ℝ) : of (-A) = -of A := rfl
@[simp] lemma of_smul (c : ℝ) (A : Matrix ι ι ℝ) : of (c • A) = c • of A := rfl
@[simp] lemma of_mul (A B : Matrix ι ι ℝ) : of (A * B) = of A * of B := rfl
@[simp] lemma of_pow (A : Matrix ι ι ℝ) (n : ℕ) : of (A ^ n) = (of A) ^ n := rfl

lemma norm_sq_eq_frobNormSq (A : Matrix ι ι ℝ) : ‖of A‖ ^ 2 = frobNormSq A := by
  rw [frobNormSq_eq_sum]
  have hdef : ‖of A‖ = (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Matrix.frobenius_norm_def A
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma norm_transpose (A : Matrix ι ι ℝ) : ‖of Aᵀ‖ = ‖of A‖ := Matrix.frobenius_norm_transpose A

lemma continuous_toMat : Continuous (toMat (ι := ι)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rw [Metric.continuous_iff]; intro A ε hε; refine ⟨ε, hε, fun B hB => ?_⟩
  rw [dist_eq_norm] at hB ⊢
  have h1 : (B.toMat i j - A.toMat i j) ^ 2 ≤ frobNormSq (B - A).toMat := by
    rw [frobNormSq_eq_sum]
    exact (Finset.single_le_sum (f := fun b => ((B - A).toMat i b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : ι, ((B - A).toMat a b) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← norm_sq_eq_frobNormSq, of_toMat] at h1
  have hle : ‖B.toMat i j - A.toMat i j‖ ≤ ‖B - A‖ := by
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (B.toMat i j - A.toMat i j),
      abs_nonneg (B.toMat i j - A.toMat i j), norm_nonneg (B - A)]
  exact hle.trans_lt hB

lemma continuous_of : Continuous (of (ι := ι)) := by
  rw [continuous_iff_continuousAt]; intro A; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont : Continuous (fun B : Matrix ι ι ℝ => frobNormSq (B - A)) :=
    continuous_frobNormSq.comp (continuous_id.sub continuous_const)
  have hmem : Set.Iio (ε ^ 2) ∈ nhds ((fun B : Matrix ι ι ℝ => frobNormSq (B - A)) A) := by
    change Set.Iio (ε ^ 2) ∈ nhds (frobNormSq (A - A))
    rw [show frobNormSq (A - A) = 0 by simp [frobNormSq, frobInner]]; exact Iio_mem_nhds (by positivity)
  filter_upwards [(hcont.continuousAt (x := A)).eventually hmem] with B hB
  rw [dist_eq_norm, ← of_sub]
  have hsq : ‖of (B - A)‖ ^ 2 < ε ^ 2 := by rwa [norm_sq_eq_frobNormSq]
  nlinarith [norm_nonneg (of (B - A))]

lemma toMat_exp (A : Matrix ι ι ℝ) : (NormedSpace.exp (of A)).toMat = NormedSpace.exp A := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (of A) ^ n) (NormedSpace.exp (of A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (of A)
  let f : FrobMat ι →+ Matrix ι ι ℝ := { toFun := toMat, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hmap : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp (of A)).toMat :=
    hsum.map f continuous_toMat
  conv_rhs => rw [NormedSpace.exp_eq_tsum ℝ]
  exact hmap.tsum_eq.symm

lemma of_exp (A : Matrix ι ι ℝ) : of (NormedSpace.exp A) = NormedSpace.exp (of A) := by
  rw [← toMat_exp A, of_toMat]

end FrobMat

/-! ### 2. Matrix Exponential Identities and the Two Elementary Inequalities -/

section ExpAndInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma frobInner_abs_le_norm (A B : Matrix ι ι ℝ) :
    |frobInner A B| ≤ ‖FrobMat.of A‖ * ‖FrobMat.of B‖ := by
  have hcs := frobInner_sq_le A B
  rw [← FrobMat.norm_sq_eq_frobNormSq, ← FrobMat.norm_sq_eq_frobNormSq] at hcs
  have hsq : |frobInner A B| ^ 2 ≤ (‖FrobMat.of A‖ * ‖FrobMat.of B‖) ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (frobInner A B), mul_nonneg (norm_nonneg (FrobMat.of A)) (norm_nonneg (FrobMat.of B))]

lemma norm_skewPart_le (A : Matrix ι ι ℝ) : ‖FrobMat.of (skewPart A)‖ ≤ ‖FrobMat.of A‖ := by
  have h : FrobMat.of (skewPart A) = (1 / 2 : ℝ) • (FrobMat.of A - FrobMat.of Aᵀ) := rfl
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hb := norm_sub_le (FrobMat.of A) (FrobMat.of Aᵀ); rw [FrobMat.norm_transpose] at hb; linarith

lemma norm_symmPart_le (A : Matrix ι ι ℝ) : ‖FrobMat.of (symmPart A)‖ ≤ ‖FrobMat.of A‖ := by
  have h : FrobMat.of (symmPart A) = (1 / 2 : ℝ) • (FrobMat.of A + FrobMat.of Aᵀ) := rfl
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hb := norm_add_le (FrobMat.of A) (FrobMat.of Aᵀ); rw [FrobMat.norm_transpose] at hb; linarith

/-- **Elementary Inequality 1:** `skewPart` is injective on the `1 / 2`-ball of `O(ι)` around `1`. -/
theorem orth_eq_of_skewPart_eq {Q₁ Q₂ : Matrix.orthogonalGroup ι ℝ}
    (h1 : ‖FrobMat.of (Q₁.1 - 1)‖ < 1 / 2) (h2 : ‖FrobMat.of (Q₂.1 - 1)‖ < 1 / 2)
    (hskew : skewPart Q₁.1 = skewPart Q₂.1) : Q₁ = Q₂ := by
  set S₁ := symmPart Q₁.1; set S₂ := symmPart Q₂.1; set A := skewPart Q₁.1
  have hQ1 : Q₁.1 = S₁ + A := (symmPart_add_skewPart Q₁.1).symm
  have hQ2 : Q₂.1 = S₂ + A := by rw [hskew]; exact (symmPart_add_skewPart Q₂.1).symm
  have hS1t : S₁ᵀ = S₁ := symmPart_transpose Q₁.1; have hS2t : S₂ᵀ = S₂ := symmPart_transpose Q₂.1
  have hAt : Aᵀ = -A := skewPart_transpose Q₁.1
  have hsq (Q : Matrix.orthogonalGroup ι ℝ) (S : Matrix ι ι ℝ)
      (hQ : Q.1 = S + A) (hSt : Sᵀ = S) : S * S = 1 + A * A := by
    have hQt : Q.1ᵀ = S - A := by rw [hQ, Matrix.transpose_add, hSt, hAt, sub_eq_add_neg]
    have hsum : (S - A) * (S + A) + (S + A) * (S - A) = (1 : Matrix ι ι ℝ) + 1 := by
      rw [← hQt, ← hQ, orth_t_mul_gen Q, orth_mul_t_gen Q]
    ext i j; have hij := congrFun (congrFun hsum i) j
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.add_apply, Matrix.sub_apply] at hij
    simp only [Matrix.add_apply]; linarith
  have hSsq : S₁ * S₁ = S₂ * S₂ := (hsq Q₁ S₁ hQ1 hS1t).trans (hsq Q₂ S₂ hQ2 hS2t).symm
  set D := S₁ - S₂; set M := (1 / 2 : ℝ) • (S₁ + S₂)
  have hDt : Dᵀ = D := by simp [D, Matrix.transpose_sub, hS1t, hS2t]
  have hMD : M * D + D * M = 0 := by
    have h1' : (S₁ + S₂) * (S₁ - S₂) + (S₁ - S₂) * (S₁ + S₂) = (2 : ℝ) • (S₁ * S₁ - S₂ * S₂) := by
      ext i j; simp [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add]; ring
    rw [show M * D + D * M = (1 / 2 : ℝ) • ((S₁ + S₂) * (S₁ - S₂) + (S₁ - S₂) * (S₁ + S₂)) by
      rw [show M = (1 / 2 : ℝ) • (S₁ + S₂) from rfl, show D = S₁ - S₂ from rfl,
        Matrix.smul_mul, Matrix.mul_smul, smul_add], h1', hSsq, sub_self, smul_zero, smul_zero]
  have hMnorm : ‖FrobMat.of (M - 1)‖ < 1 / 2 := by
    have hS1_sub : S₁ - 1 = symmPart (Q₁.1 - 1) := by
      ext i j; simp [S₁, symmPart, Matrix.transpose_sub, Matrix.transpose_one]; ring
    have hS2_sub : S₂ - 1 = symmPart (Q₂.1 - 1) := by
      ext i j; simp [S₂, symmPart, Matrix.transpose_sub, Matrix.transpose_one]; ring
    have hM_sub : FrobMat.of (M - 1) = (1 / 2 : ℝ) • (FrobMat.of (S₁ - 1) + FrobMat.of (S₂ - 1)) := by
      change M - 1 = (1 / 2 : ℝ) • ((S₁ - 1) + (S₂ - 1)); ext i j; simp [M]; ring
    rw [hM_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hb1 : ‖FrobMat.of (S₁ - 1)‖ < 1 / 2 := (hS1_sub ▸ norm_symmPart_le (Q₁.1 - 1)).trans_lt h1
    have hb2 : ‖FrobMat.of (S₂ - 1)‖ < 1 / 2 := (hS2_sub ▸ norm_symmPart_le (Q₂.1 - 1)).trans_lt h2
    linarith [norm_add_le (FrobMat.of (S₁ - 1)) (FrobMat.of (S₂ - 1))]
  have htr0 : 2 * frobNormSq D + 2 * frobInner (D * D) (M - 1) = 0 := by
    have hrew : (2 : ℝ) • D + (M - 1) * D + D * (M - 1) = 0 := by
      rw [show (2 : ℝ) • D + (M - 1) * D + D * (M - 1) = M * D + D * M by
        ext i j; simp [Matrix.sub_mul, Matrix.mul_sub]; ring, hMD]
    have hmul : (D * ((2 : ℝ) • D + (M - 1) * D + D * (M - 1))).trace = 0 := by
      rw [hrew, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul] at hmul
    have hcyc : (D * ((M - 1) * D)).trace = (D * (D * (M - 1))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hDD : (D * D).trace = frobNormSq D := by rw [frobNormSq, frobInner, hDt]
    have hDDM : (D * (D * (M - 1))).trace = frobInner (D * D) (M - 1) := by
      rw [frobInner, Matrix.transpose_mul, hDt, Matrix.mul_assoc]
    linarith
  have hD0 : D = 0 := by
    by_contra hne
    have hpos : 0 < ‖FrobMat.of D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hne : FrobMat.of D ≠ 0))
    have hbd : |frobInner (D * D) (M - 1)| ≤ ‖FrobMat.of D‖ ^ 2 * ‖FrobMat.of (M - 1)‖ := by
      calc |frobInner (D * D) (M - 1)|
          ≤ ‖FrobMat.of (D * D)‖ * ‖FrobMat.of (M - 1)‖ := frobInner_abs_le_norm _ _
        _ ≤ (‖FrobMat.of D‖ * ‖FrobMat.of D‖) * ‖FrobMat.of (M - 1)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le (FrobMat.of D) (FrobMat.of D)) (norm_nonneg _)
        _ = ‖FrobMat.of D‖ ^ 2 * ‖FrobMat.of (M - 1)‖ := by ring
    rw [← FrobMat.norm_sq_eq_frobNormSq] at htr0
    have hlt := mul_lt_mul_of_pos_left hMnorm hpos
    linarith [neg_le_abs (frobInner (D * D) (M - 1))]
  exact Subtype.ext (by rw [hQ1, hQ2, sub_eq_zero.mp hD0])

lemma exp_continuous_mat : Continuous (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  have heq : (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun A => (NormedSpace.exp (FrobMat.of A)).toMat := funext fun A => (FrobMat.toMat_exp A).symm
  rw [heq]; exact FrobMat.continuous_toMat.comp (NormedSpace.exp_continuous.comp FrobMat.continuous_of)

lemma exp_transpose (A : Matrix ι ι ℝ) : (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (FrobMat.of A) ^ n) (NormedSpace.exp (FrobMat.of A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (FrobMat.of A)
  have hsumT : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (FrobMat.of Aᵀ) ^ n) (NormedSpace.exp (FrobMat.of Aᵀ)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (FrobMat.of Aᵀ)
  let f : FrobMat ι →+ FrobMat ι :=
    { toFun := fun M => FrobMat.of M.toMatᵀ, map_zero' := Matrix.transpose_zero
      map_add' := fun X Y => Matrix.transpose_add X.toMat Y.toMat }
  have hcont : Continuous f := FrobMat.continuous_of.comp <|
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)).comp
      FrobMat.continuous_toMat
  have hmap : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (FrobMat.of Aᵀ) ^ n)
      (FrobMat.of (NormedSpace.exp A)ᵀ) := by
    have hm : HasSum (fun n : ℕ => f ((n.factorial : ℝ)⁻¹ • (FrobMat.of A) ^ n))
        (FrobMat.of (NormedSpace.exp (FrobMat.of A)).toMatᵀ) := hsum.map f hcont
    have heq1 : (fun n : ℕ => f ((n.factorial : ℝ)⁻¹ • (FrobMat.of A) ^ n)) =
        fun n : ℕ => (n.factorial : ℝ)⁻¹ • (FrobMat.of Aᵀ) ^ n := funext fun n => by
      change FrobMat.of ((n.factorial : ℝ)⁻¹ • A ^ n)ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_pow]; rfl
    rw [← FrobMat.toMat_exp A, ← heq1]; exact hm
  have hu := hmap.unique hsumT; rw [← FrobMat.of_exp Aᵀ] at hu; exact congrArg FrobMat.toMat hu

lemma exp_neg_mul_exp (A : Matrix ι ι ℝ) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  have h : NormedSpace.exp (-FrobMat.of A) * NormedSpace.exp (FrobMat.of A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl (FrobMat.of A))),
      neg_add_cancel, NormedSpace.exp_zero]
  rw [← FrobMat.of_neg, ← FrobMat.of_exp, ← FrobMat.of_exp, ← FrobMat.of_mul, ← FrobMat.of_one] at h
  exact congrArg FrobMat.toMat h

lemma exp_mul_exp_neg (A : Matrix ι ι ℝ) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  have h : NormedSpace.exp (FrobMat.of A) * NormedSpace.exp (-FrobMat.of A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (FrobMat.of A))),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [← FrobMat.of_neg, ← FrobMat.of_exp, ← FrobMat.of_exp, ← FrobMat.of_mul, ← FrobMat.of_one] at h
  exact congrArg FrobMat.toMat h

lemma exp_nsmul_mat (n : ℕ) (A : Matrix ι ι ℝ) :
    NormedSpace.exp ((n : ℝ) • A) = (NormedSpace.exp A) ^ n := by
  have h := NormedSpace.exp_nsmul n (FrobMat.of A)
  rw [← Nat.cast_smul_eq_nsmul ℝ n (FrobMat.of A), ← FrobMat.of_smul, ← FrobMat.of_exp,
    ← FrobMat.of_exp, ← FrobMat.of_pow] at h
  exact congrArg FrobMat.toMat h

lemma exp_mem_orth_of_skew {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) :
    NormedSpace.exp X ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, exp_transpose, hX, exp_mul_exp_neg]

lemma orth_zpow_exp {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (k : ℤ) :
    ((⟨NormedSpace.exp X, exp_mem_orth_of_skew hX⟩ : Matrix.orthogonalGroup ι ℝ) ^ k).1 =
      NormedSpace.exp ((k : ℝ) • X) := by
  set h : Matrix.orthogonalGroup ι ℝ := ⟨NormedSpace.exp X, exp_mem_orth_of_skew hX⟩
  have hnat (n : ℕ) : (h ^ n).1 = NormedSpace.exp ((n : ℝ) • X) := by
    have h1 : (h ^ n).1 = (NormedSpace.exp X) ^ n := by
      induction n with | zero => rfl | succ m ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]
    rw [h1, exp_nsmul_mat]
  cases k with
  | ofNat n => simpa [zpow_natCast] using hnat n
  | negSucc n =>
    rw [zpow_negSucc, orth_inv_val_gen, hnat (n + 1), exp_transpose, Matrix.transpose_smul, hX,
      smul_neg, ← neg_smul]; congr 2; push_cast; ring

lemma hasDerivAt_exp_smul_entry (X : Matrix ι ι ℝ) (i j : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) ((X * NormedSpace.exp (s • X)) i j) s := by
  let proj : FrobMat ι →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toMat i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hd := proj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (FrobMat.of X) s)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · change NormedSpace.exp (t • X) i j = (NormedSpace.exp (FrobMat.of (t • X))).toMat i j
    rw [FrobMat.toMat_exp]
  · change (FrobMat.of X * NormedSpace.exp (FrobMat.of (s • X))).toMat i j = _
    rw [← FrobMat.of_exp, ← FrobMat.of_mul, FrobMat.toMat_of]

private lemma norm_pow_succ_le (A : FrobMat ι) (k : ℕ) : ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma norm_pow_succ_sub_le {X Y : FrobMat ι} {r : ℝ}
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (k : ℕ) :
    ‖X ^ (k + 1) - Y ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show X ^ (m + 2) - Y ^ (m + 2) = (X ^ (m + 1) - Y ^ (m + 1)) * X + Y ^ (m + 1) * (X - Y) by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel]
    have h1 : ‖(X ^ (m + 1) - Y ^ (m + 1)) * X‖ ≤ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * ‖X - Y‖ := by
      calc ‖(X ^ (m + 1) - Y ^ (m + 1)) * X‖ ≤ ‖X ^ (m + 1) - Y ^ (m + 1)‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ (((m + 1 : ℕ) : ℝ) * r ^ m * ‖X - Y‖) * r := mul_le_mul ih hX (norm_nonneg X) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * ‖X - Y‖ := by rw [pow_succ]; ring
    have h2 : ‖Y ^ (m + 1) * (X - Y)‖ ≤ r ^ (m + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_succ_le Y m).trans (pow_le_pow_left₀ (norm_nonneg Y) hY (m + 1))) (norm_nonneg _))
    calc ‖(X ^ (m + 1) - Y ^ (m + 1)) * X + Y ^ (m + 1) * (X - Y)‖
        ≤ ‖(X ^ (m + 1) - Y ^ (m + 1)) * X‖ + ‖Y ^ (m + 1) * (X - Y)‖ := norm_add_le _ _
      _ ≤ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * ‖X - Y‖ + r ^ (m + 1) * ‖X - Y‖ := add_le_add h1 h2
      _ = ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖X - Y‖ := by push_cast; ring

private lemma tendsto_exp_partial_sum (A : FrobMat ι) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • A ^ n)
      Filter.atTop (nhds (NormedSpace.exp A)) := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
  exact hsum.tendsto_sum_nat

lemma norm_exp_sub_one_le (X : Matrix ι ι ℝ) :
    ‖FrobMat.of (NormedSpace.exp X - 1)‖ ≤ ‖FrobMat.of X‖ * Real.exp ‖FrobMat.of X‖ := by
  set A := FrobMat.of X
  have htL : Filter.Tendsto
      (fun N : ℕ => ‖∑ k ∈ Finset.range N, ((k + 1).factorial : ℝ)⁻¹ • A ^ (k + 1)‖)
      Filter.atTop (nhds ‖NormedSpace.exp A - 1‖) := by
    have hshift := ((tendsto_exp_partial_sum A).comp (Filter.tendsto_add_atTop_nat 1)).sub
      (tendsto_const_nhds (x := (1 : FrobMat ι)))
    have heq (N : ℕ) : (∑ n ∈ Finset.range (N + 1), (n.factorial : ℝ)⁻¹ • A ^ n) - 1 =
        ∑ k ∈ Finset.range N, ((k + 1).factorial : ℝ)⁻¹ • A ^ (k + 1) := by rw [Finset.sum_range_succ']; simp
    simpa only [Function.comp_def, heq] using hshift.norm
  have htR : Filter.Tendsto (fun N : ℕ => ‖A‖ * ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k)
      Filter.atTop (nhds (‖A‖ * Real.exp ‖A‖)) := by
    have hR : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]; simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp ‖A‖
    exact tendsto_const_nhds.mul hR.tendsto_sum_nat
  rw [FrobMat.of_sub, FrobMat.of_exp, FrobMat.of_one]
  refine le_of_tendsto_of_tendsto' htL htR fun N => ?_
  rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfac : ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
  calc ((k + 1).factorial : ℝ)⁻¹ * ‖A ^ (k + 1)‖
      ≤ ((k + 1).factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 1) := mul_le_mul_of_nonneg_left (norm_pow_succ_le A k) (by positivity)
    _ ≤ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 1) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ‖A‖ * ((k.factorial : ℝ)⁻¹ * ‖A‖ ^ k) := by rw [pow_succ]; ring

private lemma norm_exp_rem_sub_le {X Y : FrobMat ι} {r : ℝ}
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
    ‖(NormedSpace.exp X - 1 - X) - (NormedSpace.exp Y - 1 - Y)‖ ≤ (Real.exp r - 1) * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  have hrem (A : FrobMat ι) : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2))
      Filter.atTop (nhds (NormedSpace.exp A - 1 - A)) := by
    have hshift := (((tendsto_exp_partial_sum A).comp (Filter.tendsto_add_atTop_nat 2)).sub
      (tendsto_const_nhds (x := (1 : FrobMat ι)))).sub (tendsto_const_nhds (x := A))
    have heq (N : ℕ) : (∑ n ∈ Finset.range (N + 2), (n.factorial : ℝ)⁻¹ • A ^ n) - 1 - A =
        ∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [sub_eq_add_neg]
    simpa only [Function.comp_def, heq] using hshift
  have htL : Filter.Tendsto
      (fun N : ℕ => ‖∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • (X ^ (k + 2) - Y ^ (k + 2))‖)
      Filter.atTop (nhds ‖(NormedSpace.exp X - 1 - X) - (NormedSpace.exp Y - 1 - Y)‖) := by
    have heq (N : ℕ) : (∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)) -
        (∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • Y ^ (k + 2)) =
        ∑ k ∈ Finset.range N, ((k + 2).factorial : ℝ)⁻¹ • (X ^ (k + 2) - Y ^ (k + 2)) := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih, smul_sub]; abel
    simpa only [heq] using ((hrem X).sub (hrem Y)).norm
  have htR : Filter.Tendsto
      (fun N : ℕ => (∑ k ∈ Finset.range N, ((k + 1).factorial : ℝ)⁻¹ * r ^ (k + 1)) * ‖X - Y‖)
      Filter.atTop (nhds ((Real.exp r - 1) * ‖X - Y‖)) := by
    have hR : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * r ^ n) (Real.exp r) := by
      rw [Real.exp_eq_exp_ℝ]; simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp r
    have hshift := (hR.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have heq (N : ℕ) : (∑ n ∈ Finset.range (N + 1), (n.factorial : ℝ)⁻¹ * r ^ n) - 1 =
        ∑ k ∈ Finset.range N, ((k + 1).factorial : ℝ)⁻¹ * r ^ (k + 1) := by rw [Finset.sum_range_succ']; simp
    simpa only [Function.comp_def, heq] using hshift.mul_const ‖X - Y‖
  refine le_of_tendsto_of_tendsto' htL htR fun N => ?_
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfac : ((k + 2).factorial : ℝ)⁻¹ * ((k + 2 : ℕ) : ℝ) = ((k + 1).factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]; field_simp
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2) - Y ^ (k + 2)‖
      ≤ ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * ‖X - Y‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_succ_sub_le hX hY (k + 1)) (by positivity)
    _ = (((k + 2).factorial : ℝ)⁻¹ * ((k + 2 : ℕ) : ℝ)) * r ^ (k + 1) * ‖X - Y‖ := by ring
    _ = ((k + 1).factorial : ℝ)⁻¹ * r ^ (k + 1) * ‖X - Y‖ := by rw [hfac]

lemma two_sub_exp_half_pos : 0 < 2 - Real.exp (1 / 2) := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2)]

/-- **Elementary Inequality 2:** strict monotonicity of `matSinh` on the closed `1 / 2`-ball. -/
theorem frobInner_matSinh_sub_ge {X Y : Matrix ι ι ℝ}
    (hX : frobNormSq X ≤ (1 / 2) ^ 2) (hY : frobNormSq Y ≤ (1 / 2) ^ 2) :
    (2 - Real.exp (1 / 2)) * frobNormSq (X - Y) ≤
      frobInner (matSinh X - matSinh Y) (X - Y) := by
  have hXn : ‖FrobMat.of X‖ ≤ 1 / 2 := by
    rw [← FrobMat.norm_sq_eq_frobNormSq] at hX; nlinarith [norm_nonneg (FrobMat.of X)]
  have hYn : ‖FrobMat.of Y‖ ≤ 1 / 2 := by
    rw [← FrobMat.norm_sq_eq_frobNormSq] at hY; nlinarith [norm_nonneg (FrobMat.of Y)]
  set R : FrobMat ι → FrobMat ι := fun A => NormedSpace.exp A - 1 - A
  have hR1 : ‖R (FrobMat.of X) - R (FrobMat.of Y)‖ ≤
      (Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖ := norm_exp_rem_sub_le hXn hYn
  have hR2 : ‖R (FrobMat.of (-X)) - R (FrobMat.of (-Y))‖ ≤
      (Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖ := by
    have h := norm_exp_rem_sub_le (X := FrobMat.of (-X)) (Y := FrobMat.of (-Y)) (r := 1 / 2)
      (by rw [FrobMat.of_neg, norm_neg]; exact hXn) (by rw [FrobMat.of_neg, norm_neg]; exact hYn)
    have hneg : FrobMat.of (-X) - FrobMat.of (-Y) = -FrobMat.of (X - Y) := by
      rw [FrobMat.of_neg, FrobMat.of_neg, FrobMat.of_sub]; abel
    rwa [hneg, norm_neg] at h
  set E : FrobMat ι :=
    (1 / 2 : ℝ) • ((R (FrobMat.of X) - R (FrobMat.of Y)) - (R (FrobMat.of (-X)) - R (FrobMat.of (-Y))))
  have hEn : ‖E‖ ≤ (Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖ := by
    rw [show E = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_sub_le (R (FrobMat.of X) - R (FrobMat.of Y)) (R (FrobMat.of (-X)) - R (FrobMat.of (-Y)))]
  have hsplit : matSinh X - matSinh Y = (X - Y) + E.toMat := by
    have hEmat : E.toMat = (1 / 2 : ℝ) •
        (((NormedSpace.exp X - 1 - X) - (NormedSpace.exp Y - 1 - Y)) -
          ((NormedSpace.exp (-X) - 1 - (-X)) - (NormedSpace.exp (-Y) - 1 - (-Y)))) := by
      simp only [E, R, ← FrobMat.of_exp, ← FrobMat.of_one, ← FrobMat.of_sub, ← FrobMat.of_smul, FrobMat.toMat_of]
    rw [hEmat]; ext i j; simp [matSinh]; ring
  have hEinn : |frobInner E.toMat (X - Y)| ≤ (Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖ ^ 2 := by
    calc |frobInner E.toMat (X - Y)| ≤ ‖E‖ * ‖FrobMat.of (X - Y)‖ := frobInner_abs_le_norm E.toMat (X - Y)
      _ ≤ ((Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖) * ‖FrobMat.of (X - Y)‖ :=
        mul_le_mul_of_nonneg_right hEn (norm_nonneg _)
      _ = (Real.exp (1 / 2) - 1) * ‖FrobMat.of (X - Y)‖ ^ 2 := by ring
  rw [hsplit, frobInner_add_left, show frobInner (X - Y) (X - Y) = frobNormSq (X - Y) from rfl,
    ← FrobMat.norm_sq_eq_frobNormSq]
  linarith [neg_le_abs (frobInner E.toMat (X - Y))]

lemma frobInner_matSinh_eq_neg_trace {X Z : Matrix ι ι ℝ} (hX : Xᵀ = -X) (hZ : Zᵀ = -Z) :
    frobInner (matSinh X) Z = -(NormedSpace.exp X * Z).trace := by
  have ht : (NormedSpace.exp (-X) * Z).trace = -(NormedSpace.exp X * Z).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hZ, exp_transpose, Matrix.transpose_neg,
      hX, neg_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  have hshT : (matSinh X)ᵀ = -matSinh X := by
    simp only [matSinh, Matrix.transpose_smul, Matrix.transpose_sub, exp_transpose,
      Matrix.transpose_neg, hX, neg_neg, ← smul_neg, neg_sub]
  rw [frobInner, hshT, Matrix.neg_mul, Matrix.trace_neg, matSinh, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, ht]; ring

end ExpAndInequalities

end
end EverythingIsALie.Lie
