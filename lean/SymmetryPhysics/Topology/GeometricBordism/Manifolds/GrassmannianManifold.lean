/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# The Real Grassmannian as a Smooth Compact Boundaryless Manifold

This module realizes the real Grassmannian `Gr_k(ℝ^N)` as the space of `N × N` symmetric
idempotent real matrices of trace `k` (orthogonal projections onto `k`-dimensional subspaces of
`ℝ^N`), and proves:

1. **Compact Hausdorff topology:** `CompactSpace (Grassmannian k N)` and `T2Space (Grassmannian k N)`.
2. **Smooth manifold structure:** explicit rational graph charts indexed by coordinate splits
   `e : Fin k ⊕ Fin (N - k) ≃ Fin N`, giving `ChartedSpace (EuclideanSpace ℝ (Fin (k * (N - k))))`,
   `IsManifold (𝓡 (k * (N - k))) ω` (and hence `∞`), and `BoundarylessManifold`.
3. **Identification with `ℝℙⁿ`:** explicit homeomorphism
   `realProjHomeomorphGrassmannian : RealProjManifold n ≃ₜ Grassmannian 1 (n + 1)`.
-/

noncomputable section

open Matrix Set Metric Topology
open scoped Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism.Thom

open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. The Grassmannian as Symmetric Idempotent Trace-`k` Projectors -/

/-- The real Grassmannian `Gr_k(ℝ^N)` realized as orthogonal projection matrices of trace `k`. -/
abbrev Grassmannian (k N : ℕ) : Type :=
  {P : Matrix (Fin N) (Fin N) ℝ // Pᵀ = P ∧ P * P = P ∧ P.trace = (k : ℝ)}

lemma continuous_grassmannian_val {k N : ℕ} :
    Continuous (Subtype.val : Grassmannian k N → Matrix (Fin N) (Fin N) ℝ) :=
  continuous_subtype_val

lemma dotProduct_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ)
    (v : Fin m → ℝ) : dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Every diagonal entry of a symmetric idempotent real matrix equals the sum of squares of its row. -/
lemma symm_idemp_diag_eq_sum_sq {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hsym : Pᵀ = P) (hidemp : P * P = P) (i : Fin N) :
    P i i = ∑ l : Fin N, (P i l) ^ 2 := by
  have h := congrFun (congrFun hidemp i) i
  rw [Matrix.mul_apply] at h; rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hli : P l i = P i l := congrFun (congrFun hsym i) l
  rw [hli, sq]

lemma symm_idemp_entry_mem_Icc {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hsym : Pᵀ = P) (hidemp : P * P = P) (i j : Fin N) : P i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hdiag := symm_idemp_diag_eq_sum_sq hsym hidemp i
  have hle_diag : (P i i) ^ 2 ≤ P i i :=
    (Finset.single_le_sum (fun l _ => sq_nonneg (P i l)) (Finset.mem_univ i)).trans_eq hdiag.symm
  have hsq_le : (P i j) ^ 2 ≤ 1 :=
    ((Finset.single_le_sum (fun l _ => sq_nonneg (P i l)) (Finset.mem_univ j)).trans_eq
      hdiag.symm).trans (by nlinarith)
  exact ⟨by nlinarith, by nlinarith⟩

/-- A symmetric idempotent real matrix with trace `0` is the zero matrix. -/
lemma symm_idemp_eq_zero_of_trace_zero {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hsym : Qᵀ = Q) (hidemp : Q * Q = Q) (htr : Q.trace = 0) : Q = 0 := by
    have hsum : ∑ i : Fin N, ∑ j : Fin N, (Q i j) ^ 2 = 0 := by
      rw [← htr]; simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => (symm_idemp_diag_eq_sum_sq hsym hidemp i).symm
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    simpa using sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j))

lemma isEmpty_grassmannian_of_gt {k N : ℕ} (h : N < k) : IsEmpty (Grassmannian k N) := by
  refine ⟨fun P => ?_⟩
  have hle : P.1.trace ≤ (N : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact (Finset.sum_le_sum fun i _ => (symm_idemp_entry_mem_Icc P.2.1 P.2.2.1 i i).2).trans_eq
      (by simp)
  linarith [P.2.2.2, Nat.cast_lt (α := ℝ).mpr h]

instance instCompactSpaceGrassmannian (k N : ℕ) : CompactSpace (Grassmannian k N) := by
  have he : ∀ a b : Fin N, Continuous (fun P : Matrix (Fin N) (Fin N) ℝ => P a b) :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  have hmul : Continuous (fun P : Matrix (Fin N) (Fin N) ℝ => P * P) :=
    continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.mul_apply]; exact continuous_finsetSum _ fun l _ => (he i l).mul (he l j)
  have hclosed : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | Pᵀ = P ∧ P * P = P ∧ P.trace = (k : ℝ)} :=
    (isClosed_eq (continuous_pi fun i => continuous_pi fun j => he j i) continuous_id).inter
      ((isClosed_eq hmul continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => he i i) continuous_const))
  exact isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed
      fun P hP i _ j _ => symm_idemp_entry_mem_Icc hP.1 hP.2.1 i j

/-! ### 2. Matrix Nonsingularity, Continuity, and Smoothness Helpers -/

private lemma isUnit_det_of_mulVecLin_injective {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hinj : Function.Injective M.mulVecLin) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  let eL : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Q : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' eL.symm.toLinearMap
  refine ⟨⟨M, Q,
    Matrix.toLin'.injective <| LinearMap.ext fun v => by
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply, Q,
        Matrix.toLin'_toMatrix']; exact eL.apply_symm_apply v,
    Matrix.toLin'.injective <| LinearMap.ext fun v => by
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply, Q,
        Matrix.toLin'_toMatrix']; exact eL.symm_apply_apply v⟩, rfl⟩

lemma continuousOn_matrix_det {X : Type*} [TopologicalSpace X] {k : ℕ} {s : Set X}
    {M : X → Matrix (Fin k) (Fin k) ℝ} (hM : ∀ i j, ContinuousOn (fun x => M x i j) s) :
    ContinuousOn (fun x => (M x).det) s := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finsetSum _ fun σ _ =>
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hM (σ i) i)

lemma continuousOn_matrix_inv {X : Type*} [TopologicalSpace X] {k : ℕ} {s : Set X}
    {M : X → Matrix (Fin k) (Fin k) ℝ} (hM : ∀ i j, ContinuousOn (fun x => M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : Fin k) : ContinuousOn (fun x => (M x)⁻¹ i j) s := by
  have hadj : ContinuousOn (fun x => (M x).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]; refine continuousOn_matrix_det fun a b => ?_
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne h]; exact hM a b
  exact (((continuousOn_matrix_det hM).inv₀ hdet).mul hadj).congr fun x _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']

private lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {s : Set E} {M : E → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ω (fun x => M x i j) s) : ContDiffOn ℝ ω (fun x => (M x).det) s := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {s : Set E} {M : E → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ω (fun x => M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : Fin k) : ContDiffOn ℝ ω (fun x => (M x)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ ω (fun x => (M x).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]; refine contDiffOn_matrix_det fun a b => ?_
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne h]; exact hM a b
  exact (((contDiffOn_matrix_det hM).inv hdet).mul hadj).congr fun x _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']

/-! ### 3. Graph Coordinate Charts on `Gr_k(ℝ^N)` -/

/-- Identify `Matrix (Fin m) (Fin k) ℝ` with `EuclideanSpace ℝ (Fin (k * m))`. -/
def matToEuclid {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : EuclideanSpace ℝ (Fin (k * m)) :=
  (EuclideanSpace.equiv (Fin (k * m)) ℝ).symm
    (fun idx => A (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1)

/-- Identify `EuclideanSpace ℝ (Fin (k * m))` with `Matrix (Fin m) (Fin k) ℝ`. -/
def euclidToMat {k m : ℕ} (y : EuclideanSpace ℝ (Fin (k * m))) : Matrix (Fin m) (Fin k) ℝ :=
  fun b a => y (finProdFinEquiv (a, b))

@[simp] lemma euclidToMat_matToEuclid {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    euclidToMat (matToEuclid A) = A := by
  ext b a; exact congrArg (fun p : Fin k × Fin m => A p.2 p.1) (finProdFinEquiv.symm_apply_apply (a, b))

@[simp] lemma matToEuclid_euclidToMat {k m : ℕ} (y : EuclideanSpace ℝ (Fin (k * m))) :
    matToEuclid (euclidToMat y) = y := by
  ext idx; exact congrArg (fun i => y i) (finProdFinEquiv.apply_symm_apply idx)

/-- Upper-left `k × k` block of `P` in the coordinate split `e : Fin k ⊕ Fin m ≃ Fin N`. -/
def block11 {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun a a' => P (e (Sum.inl a)) (e (Sum.inl a'))

/-- Lower-left `m × k` block of `P` in the coordinate split `e : Fin k ⊕ Fin m ≃ Fin N`. -/
def block21 {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin m) (Fin k) ℝ := fun b a => P (e (Sum.inr b)) (e (Sum.inl a))

/-- The `N × k` graph frame matrix `B_e(A)` with `I_k` on `e(inl ·)` and `A` on `e(inr ·)`. -/
def graphFrame {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin N) (Fin k) ℝ :=
  fun i a => match e.symm i with | Sum.inl a' => if a' = a then 1 else 0 | Sum.inr b => A b a

lemma graphFrame_inl {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ)
    (a' a : Fin k) : graphFrame e A (e (Sum.inl a')) a = (1 : Matrix (Fin k) (Fin k) ℝ) a' a := by
  simp [graphFrame, Matrix.one_apply]
lemma graphFrame_inr {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m) (a : Fin k) : graphFrame e A (e (Sum.inr b)) a = A b a := by simp [graphFrame]

lemma graphFrame_transpose_mul_self {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N)
    (A : Matrix (Fin m) (Fin k) ℝ) : (graphFrame e A)ᵀ * graphFrame e A = 1 + Aᵀ * A := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply,
    ← e.sum_comp (fun i => (graphFrame e A)ᵀ a₁ i * graphFrame e A i a₂), Fintype.sum_sum_type]
  congr 1 <;> simp [graphFrame_inl, graphFrame_inr, Matrix.one_apply, eq_comm]

/-- `1 + Aᵀ * A` is always nonsingular. -/
lemma isUnit_det_one_add_transpose_mul {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    IsUnit (1 + Aᵀ * A).det := by
  refine isUnit_det_of_mulVecLin_injective _ ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  have hdot : dotProduct v ((1 + Aᵀ * A) *ᵥ v) = 0 := by
    change dotProduct v ((1 + Aᵀ * A).mulVecLin v) = 0; rw [hv, dotProduct_zero]
  have hexpand : dotProduct v ((1 + Aᵀ * A) *ᵥ v) =
      ∑ a : Fin k, (v a) ^ 2 + ∑ b : Fin m, ((A *ᵥ v) b) ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_left]; simp [dotProduct, sq]
  have hvsq : ∑ a : Fin k, (v a) ^ 2 = 0 := le_antisymm
    (by linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => sq_nonneg ((A *ᵥ v) b)])
    (Finset.sum_nonneg fun a _ => sq_nonneg (v a))
  funext a; exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (v x)).mp hvsq a (Finset.mem_univ a))

/-- The orthogonal projection matrix `P(A) = B_e(A) (1 + Aᵀ A)⁻¹ B_e(A)ᵀ ∈ Gr_k(ℝ^N)`. -/
def graphProj {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ) :
    Grassmannian k N :=
  let B := graphFrame e A; let G := (1 + Aᵀ * A)⁻¹
  have hGmul : (1 + Aᵀ * A) * G = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_one_add_transpose_mul A)
  ⟨B * G * Bᵀ, ⟨by
    have hGt : Gᵀ = G := by
      dsimp only [G]; rw [Matrix.transpose_nonsing_inv]
      congr 1; simp [Matrix.transpose_add, Matrix.transpose_mul]
    simp [Matrix.transpose_mul, hGt, Matrix.mul_assoc],
   by calc (B * G * Bᵀ) * (B * G * Bᵀ) = B * G * ((Bᵀ * B) * G) * Bᵀ := by simp only [Matrix.mul_assoc]
        _ = B * G * Bᵀ := by rw [graphFrame_transpose_mul_self, hGmul, Matrix.mul_one],
   by calc (B * G * Bᵀ).trace = ((Bᵀ * B) * G).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (k : ℝ) := by rw [graphFrame_transpose_mul_self, hGmul]; simp [Matrix.trace]⟩⟩

lemma block11_graphProj {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ) :
    block11 e (graphProj e A).1 = (1 + Aᵀ * A)⁻¹ := by
  ext a₁ a₂; simp [block11, graphProj, Matrix.mul_apply, graphFrame_inl, Matrix.one_apply]

lemma block21_graphProj {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (A : Matrix (Fin m) (Fin k) ℝ) :
    block21 e (graphProj e A).1 = A * (1 + Aᵀ * A)⁻¹ := by
  ext b a; simp [block21, graphProj, Matrix.mul_apply, graphFrame_inl, graphFrame_inr, Matrix.one_apply]

/-- Domain of the graph chart associated to `e : Fin k ⊕ Fin (N - k) ≃ Fin N`. -/
def grChartSource {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : Set (Grassmannian k N) :=
  {P | (block11 e P.1).det ≠ 0}

lemma isOpen_grChartSource {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    IsOpen (grChartSource e) :=
  isOpen_ne.preimage <| continuousOn_univ.mp <| continuousOn_matrix_det fun a₁ a₂ =>
    ((continuous_apply (e (Sum.inl a₂))).comp
      ((continuous_apply (e (Sum.inl a₁))).comp continuous_grassmannian_val)).continuousOn

/-- If `P ∈ Gr_k(ℝ^N)` has invertible `block11 e P`, then
`P = graphProj e (block21 e P * (block11 e P)⁻¹)`. -/
lemma graphProj_chart_eq {k m N : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) (P : Grassmannian k N)
    (hdet : (block11 e P.1).det ≠ 0) :
    graphProj e (block21 e P.1 * (block11 e P.1)⁻¹) = P := by
  set P₁₁ := block11 e P.1; set P₂₁ := block21 e P.1; set A := P₂₁ * P₁₁⁻¹
  have hunit : IsUnit P₁₁.det := isUnit_iff_ne_zero.mpr hdet
  have hP₁₁_inv : P₁₁ * P₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv P₁₁ hunit
  have hinv_P₁₁ : P₁₁⁻¹ * P₁₁ = 1 := Matrix.nonsing_inv_mul P₁₁ hunit
  have hP₁₁_T : P₁₁ᵀ = P₁₁ := by
    ext a₁ a₂; exact congrFun (congrFun P.2.1 (e (Sum.inl a₁))) (e (Sum.inl a₂))
  let C : Matrix (Fin N) (Fin k) ℝ := fun i a => P.1 i (e (Sum.inl a))
  have hCB : C = graphFrame e A * P₁₁ := by
    ext i a; rw [← e.apply_symm_apply i]
    cases e.symm i with
    | inl a' => simp only [C, Matrix.mul_apply, graphFrame_inl, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, P₁₁, block11]
    | inr b => simp only [C, Matrix.mul_apply, graphFrame_inr]
               change P₂₁ b a = (A * P₁₁) b a; simp [A, Matrix.mul_assoc, hinv_P₁₁]
  have hPC : P.1 * C = C := by
    ext i a; rw [Matrix.mul_apply]
    simpa [C, Matrix.mul_apply] using congrFun (congrFun P.2.2.1 i) (e (Sum.inl a))
  have hCTC : Cᵀ * C = P₁₁ := by
    ext a₁ a₂
    have h := congrFun (congrFun P.2.2.1 (e (Sum.inl a₁))) (e (Sum.inl a₂))
    rw [Matrix.mul_apply] at h ⊢
    change ∑ l : Fin N, C l a₁ * C l a₂ = P.1 (e (Sum.inl a₁)) (e (Sum.inl a₂))
    rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_
    have hsym : P.1 l (e (Sum.inl a₁)) = P.1 (e (Sum.inl a₁)) l :=
      congrFun (congrFun P.2.1 (e (Sum.inl a₁))) l
    simp [C, hsym]
  have hGinv : 1 + Aᵀ * A = P₁₁⁻¹ := by
    have h1 : P₁₁ * (1 + Aᵀ * A) * P₁₁ = P₁₁ := calc
      P₁₁ * (1 + Aᵀ * A) * P₁₁ = (graphFrame e A * P₁₁)ᵀ * (graphFrame e A * P₁₁) := by
        rw [Matrix.transpose_mul (graphFrame e A) P₁₁, hP₁₁_T]
        simp only [Matrix.mul_assoc, ← graphFrame_transpose_mul_self e A]
      _ = P₁₁ := by rw [← hCB, hCTC]
    calc 1 + Aᵀ * A = P₁₁⁻¹ * (P₁₁ * (1 + Aᵀ * A) * P₁₁) * P₁₁⁻¹ := by
          simp only [← Matrix.mul_assoc, hinv_P₁₁, Matrix.one_mul]
          rw [Matrix.mul_assoc, hP₁₁_inv, Matrix.mul_one]
      _ = P₁₁⁻¹ := by rw [h1, hinv_P₁₁, Matrix.one_mul]
  have hPA_eq : (graphProj e A).1 = C * P₁₁⁻¹ * Cᵀ := by
    change graphFrame e A * (1 + Aᵀ * A)⁻¹ * (graphFrame e A)ᵀ = C * P₁₁⁻¹ * Cᵀ
    rw [hGinv, Matrix.nonsing_inv_nonsing_inv P₁₁ hunit, hCB]
    simp only [Matrix.transpose_mul, hP₁₁_T, Matrix.mul_assoc, hP₁₁_inv, Matrix.mul_one]
  have hP_mul_PA : P.1 * (graphProj e A).1 = (graphProj e A).1 := by
    rw [hPA_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPC]
  have hPA_mul_P : (graphProj e A).1 * P.1 = (graphProj e A).1 := by
    simpa [Matrix.transpose_mul, P.2.1, (graphProj e A).2.1] using congrArg Matrix.transpose hP_mul_PA
  exact Subtype.ext (sub_eq_zero.mp <| symm_idemp_eq_zero_of_trace_zero (Q := P.1 - (graphProj e A).1)
    (by simp [Matrix.transpose_sub, P.2.1, (graphProj e A).2.1])
    (by simp only [Matrix.sub_mul, Matrix.mul_sub, P.2.2.1, (graphProj e A).2.2.1, hP_mul_PA, hPA_mul_P]; abel)
    (by simp [Matrix.trace_sub, P.2.2.2, (graphProj e A).2.2.2])).symm

private lemma contDiffOn_graphProj_entry {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (s : Set (EuclideanSpace ℝ (Fin (k * (N - k))))) (i j : Fin N) :
    ContDiffOn ℝ ω
      (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => (graphProj e (euclidToMat y)).1 i j) s := by
  have hA : ∀ b a, ContDiffOn ℝ ω (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => euclidToMat y b a) s :=
    fun b a => (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (a, b))).contDiff.contDiffOn
  have hB : ∀ r c, ContDiffOn ℝ ω
      (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => graphFrame e (euclidToMat y) r c) s := fun r c => by
    dsimp [graphFrame]; cases e.symm r with | inl _ => exact contDiffOn_const | inr b => exact hA b c
  have hG0 : ∀ a₁ a₂, ContDiffOn ℝ ω (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) =>
      (1 + (euclidToMat y)ᵀ * euclidToMat y : Matrix (Fin k) (Fin k) ℝ) a₁ a₂) s := fun a₁ a₂ => by
    change ContDiffOn ℝ ω (fun y => (1 : Matrix (Fin k) (Fin k) ℝ) a₁ a₂ +
      ∑ b : Fin (N - k), euclidToMat y b a₁ * euclidToMat y b a₂) s
    exact contDiffOn_const.add (ContDiffOn.sum fun b _ => (hA b a₁).mul (hA b a₂))
  have hG := contDiffOn_matrix_inv hG0 (fun y _ => (isUnit_det_one_add_transpose_mul _).ne_zero)
  change ContDiffOn ℝ ω (fun y => ∑ a₂ : Fin k, (∑ a₁ : Fin k, graphFrame e (euclidToMat y) i a₁ *
      (1 + (euclidToMat y)ᵀ * euclidToMat y : Matrix (Fin k) (Fin k) ℝ)⁻¹ a₁ a₂) *
    graphFrame e (euclidToMat y) j a₂) s
  exact ContDiffOn.sum fun a₂ _ => (ContDiffOn.sum fun a₁ _ => (hB i a₁).mul (hG a₁ a₂)).mul (hB j a₂)

/-- The graph chart `U_e → ℝ^{k(N-k)}` on `Gr_k(ℝ^N)`. -/
def grChart {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    OpenPartialHomeomorph (Grassmannian k N) (EuclideanSpace ℝ (Fin (k * (N - k)))) where
  toFun P := matToEuclid (block21 e P.1 * (block11 e P.1)⁻¹)
  invFun y := graphProj e (euclidToMat y)
  source := grChartSource e
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    change (block11 e (graphProj e (euclidToMat y)).1).det ≠ 0
    rw [block11_graphProj, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (isUnit_det_one_add_transpose_mul _).ne_zero
  left_inv' P hP := by simp only [euclidToMat_matToEuclid]; exact graphProj_chart_eq e P hP
  right_inv' y _ := by
    rw [block21_graphProj, block11_graphProj,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_one_add_transpose_mul _),
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_one_add_transpose_mul _),
      Matrix.mul_one, matToEuclid_euclidToMat]
  open_source := isOpen_grChartSource e
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (EuclideanSpace.equiv (Fin (k * (N - k))) ℝ).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro idx
    have hB11 : ∀ a₁ a₂, ContinuousOn (fun P : Grassmannian k N => block11 e P.1 a₁ a₂) (grChartSource e) :=
      fun a₁ a₂ => ((continuous_apply (e (Sum.inl a₂))).comp
        ((continuous_apply (e (Sum.inl a₁))).comp continuous_grassmannian_val)).continuousOn
    have hB21 : ∀ b a, ContinuousOn (fun P : Grassmannian k N => block21 e P.1 b a) (grChartSource e) :=
      fun b a => ((continuous_apply (e (Sum.inl a))).comp
        ((continuous_apply (e (Sum.inr b))).comp continuous_grassmannian_val)).continuousOn
    have hinv := continuousOn_matrix_inv hB11 (fun _ hP => hP)
    change ContinuousOn (fun P : Grassmannian k N => ∑ l : Fin k,
      block21 e P.1 (finProdFinEquiv.symm idx).2 l * (block11 e P.1)⁻¹ l (finProdFinEquiv.symm idx).1) _
    exact continuousOn_finsetSum _ fun l _ => (hB21 _ l).mul (hinv l _)
  continuousOn_invFun := Continuous.continuousOn <| Continuous.subtype_mk
    (continuous_pi fun i => continuous_pi fun j =>
      continuousOn_univ.mp (contDiffOn_graphProj_entry e Set.univ i j).continuousOn) _

/-! ### 4. Covering Lemma and Smooth Manifold Structure -/

private lemma finrank_range_of_grassmannian {k N : ℕ} (P : Grassmannian k N) :
    Module.finrank ℝ (LinearMap.range P.1.mulVecLin) = k := by
  set f := P.1.mulVecLin; set W := LinearMap.range f; set K := LinearMap.ker f
  have hf_idem : ∀ x, f (f x) = f x := fun x => by
    change P.1 *ᵥ (P.1 *ᵥ x) = P.1 *ᵥ x; rw [Matrix.mulVec_mulVec, P.2.2.1]
  have hcompl : IsCompl W K := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun x ⟨⟨y, hy⟩, hx⟩ => by rw [← hy] at hx ⊢; rw [← hf_idem y]; exact hx,
      eq_top_iff.mpr fun x _ => Submodule.mem_sup.mpr
        ⟨f x, ⟨x, rfl⟩, x - f x, by change f (x - f x) = 0; rw [map_sub, hf_idem, sub_self], by abel⟩⟩
  let bW := Module.finBasis ℝ W; let bK := Module.finBasis ℝ K
  let b := (bW.prod bK).map (Submodule.prodEquivOfIsCompl W K hcompl)
  have htr : LinearMap.trace ℝ (Fin N → ℝ) f = (Module.finrank ℝ W : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]; simp only [Matrix.diag_apply, Fintype.sum_sum_type]
    have h1 : ∀ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := fun i => by
      have hbi : b (Sum.inl i) = (bW i).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]; change (W.subtype.coprod K.subtype) (bW i, 0) = _; simp
      have hf : f (b (Sum.inl i)) = b (Sum.inl i) := by rw [hbi]; rcases (bW i).2 with ⟨y, hy⟩; rw [← hy]; exact hf_idem y
      rw [LinearMap.toMatrix_apply, hf, b.repr_self, Finsupp.single_eq_same]
    have h2 : ∀ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := fun j => by
      have hbj : b (Sum.inr j) = (bK j).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]; change (W.subtype.coprod K.subtype) (0, bK j) = _; simp
      rw [LinearMap.toMatrix_apply, show f (b (Sum.inr j)) = 0 by rw [hbj]; exact (bK j).2, map_zero, Finsupp.zero_apply]
    simp [h1, h2]
  have htrP : LinearMap.trace ℝ (Fin N → ℝ) f = P.1.trace := Matrix.trace_toLin'_eq P.1
  exact Nat.cast_injective (R := ℝ) (by linarith [htr, htrP, P.2.2.2])

lemma grChart_exists_mem {k N : ℕ} (P : Grassmannian k N) :
    ∃ e : Fin k ⊕ Fin (N - k) ≃ Fin N, P ∈ grChartSource e := by
  set W := LinearMap.range P.1.mulVecLin
  let bW : Module.Basis (Fin k) ℝ W :=
    Module.finBasisOfFinrankEq ℝ W (finrank_range_of_grassmannian P)
  let M : Matrix (Fin N) (Fin k) ℝ := fun i j => (bW j).1 i
  have hM_inj : Function.Injective M.mulVecLin := (injective_iff_map_eq_zero _).mpr fun c hc => by
    have hcomb : ∑ j : Fin k, c j • bW j = 0 := by
      apply Subtype.ext; funext i
      have hi : (M *ᵥ c) i = 0 := congrFun hc i
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
    funext j; exact Fintype.linearIndependent_iff.mp bW.linearIndependent c hcomb j
  have hspan : Submodule.span ℝ (Set.range M) = ⊤ := by
    have hMTM_inj : Function.Injective (Mᵀ * M).mulVecLin := (injective_iff_map_eq_zero _).mpr fun c hc => by
      have hdot : dotProduct c ((Mᵀ * M) *ᵥ c) = 0 := by
        change dotProduct c ((Mᵀ * M).mulVecLin c) = 0; rw [hc, dotProduct_zero]
      have hsq : ∑ i : Fin N, ((M *ᵥ c) i) ^ 2 = 0 := by
        rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left] at hdot; simpa [dotProduct, sq] using hdot
      exact (injective_iff_map_eq_zero M.mulVecLin).mp hM_inj c <| funext fun i => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp hsq i (Finset.mem_univ i))
    rw [eq_top_iff]; intro u _; rcases (LinearMap.injective_iff_surjective.mp hMTM_inj) u with ⟨c, hc⟩
    have hu : u = ∑ i : Fin N, (M *ᵥ c) i • M i := by
      rw [← hc]; funext j; change ((Mᵀ * M) *ᵥ c) j = _
      rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hu]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨ι, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ M
  have : Finite ι := Finite.of_injective a ha_inj; have : Fintype ι := Fintype.ofFinite ι
  let bR : Module.Basis ι ℝ (Fin k → ℝ) := Module.Basis.mk ha_li (by rw [ha_span, hspan])
  let s : Finset (Fin N) := Finset.univ.image a
  have hcard_s : s.card = k := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, ← Module.finrank_eq_card_basis bR, Module.finrank_fin_fun]
  let e1 : Fin k ≃ s := (s.equivFinOfCardEq hcard_s).symm
  let e2 : Fin (N - k) ≃ (sᶜ : Finset (Fin N)) :=
    (sᶜ.equivFinOfCardEq (by rw [Finset.card_compl, Fintype.card_fin, hcard_s])).symm
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N :=
    (Equiv.sumCongr e1 e2).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ s then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
        left_inv := fun x => by cases x with | inl y => simp [y.2] | inr y => simp [Finset.mem_compl.mp y.2]
        right_inv := fun i => by by_cases h : i ∈ s <;> simp [h] }
  refine ⟨e, (isUnit_det_of_mulVecLin_injective (block11 e P.1)
    ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)).ne_zero⟩
  let w : Fin N → ℝ := fun i => match e.symm i with | Sum.inl a' => v a' | Sum.inr _ => 0
  have hPw : P.1 *ᵥ w = 0 := by
    have hdot : dotProduct w (P.1 *ᵥ w) = 0 := by
      have hw1 : dotProduct w (P.1 *ᵥ w) = dotProduct v ((block11 e P.1) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec]; rw [← e.sum_comp]
        simp only [Fintype.sum_sum_type, w, Equiv.symm_apply_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun a₁ _ => congrArg (v a₁ * ·) ?_
        rw [← e.sum_comp]; simp [Fintype.sum_sum_type, block11]
      rw [hw1]; change dotProduct v ((block11 e P.1).mulVecLin v) = 0; rw [hv, dotProduct_zero]
    have hsq : ∑ i : Fin N, ((P.1 *ᵥ w) i) ^ 2 = 0 := by
      have h : dotProduct (P.1 *ᵥ w) (P.1 *ᵥ w) = dotProduct w (P.1 *ᵥ w) := by
        rw [dotProduct_mulVec_left, P.2.1, Matrix.mulVec_mulVec, P.2.2.1]
      rw [← hdot, ← h]; simp [dotProduct, sq]
    funext i; exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp hsq i (Finset.mem_univ i))
  have hcomb0 : ∑ a' : Fin k, v a' • M (e (Sum.inl a')) = 0 := by
    funext j
    have hbw_mem : P.1 *ᵥ (bW j).1 = (bW j).1 := by
      rcases (bW j).2 with ⟨y, hy⟩
      rw [← hy]; change P.1 *ᵥ (P.1 *ᵥ y) = P.1 *ᵥ y; rw [Matrix.mulVec_mulVec, P.2.2.1]
    have h0 : dotProduct (bW j).1 w = 0 := by
      rw [← hbw_mem, dotProduct_mulVec_left, P.2.1, hPw, dotProduct_zero]
    change (∑ a' : Fin k, v a' • M (e (Sum.inl a'))) j = 0
    rw [← h0]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [← e.sum_comp]; simp [Fintype.sum_sum_type, w, M, mul_comm]
  let φ : ι ≃ s := Equiv.ofBijective
    (fun x : ι => (⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩ : s))
    ⟨fun x y h => ha_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩
  have hli_e : LinearIndependent ℝ (fun a' : Fin k => M (e (Sum.inl a'))) := by
    have heq : (fun a' : Fin k => M (e (Sum.inl a'))) = (M ∘ a) ∘ (e1.trans φ.symm) := by
      funext a'
      have hσ : a (φ.symm (e1 a')) = (e1 a').1 := congrArg Subtype.val (φ.apply_symm_apply (e1 a'))
      change M (e1 a').1 = M (a (φ.symm (e1 a'))); rw [hσ]
    rw [heq]; exact ha_li.comp _ (e1.trans φ.symm).injective
  funext a'; exact Fintype.linearIndependent_iff.mp hli_e v hcomb0 a'

instance instChartedSpaceGrassmannian (k N : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (k * (N - k)))) (Grassmannian k N) where
  atlas := Set.range (grChart (k := k) (N := N))
  chartAt P := grChart (Classical.choose (grChart_exists_mem P))
  mem_chart_source P := Classical.choose_spec (grChart_exists_mem P)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- `Gr_k(ℝ^N)` is a real-analytic (hence `C^∞` smooth) `k * (N - k)`-manifold. -/
instance instIsManifoldGrassmannian (k N : ℕ) :
    IsManifold (𝓡 (k * (N - k))) ω (Grassmannian k N) := by
  refine isManifold_of_contDiffOn (𝓡 (k * (N - k))) ω (Grassmannian k N) ?_
  rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
  let s := (𝓡 (k * (N - k))).symm ⁻¹' ((grChart e₁).symm ≫ₕ grChart e₂).source ∩
    Set.range (𝓡 (k * (N - k)))
  have hP := contDiffOn_graphProj_entry e₁ s
  have hB11_inv := contDiffOn_matrix_inv
    (fun r c => hP (e₂ (Sum.inl r)) (e₂ (Sum.inl c))) (fun y hy => hy.1.2)
  refine (EuclideanSpace.equiv (Fin (k * (N - k))) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]; intro idx
  change ContDiffOn ℝ ω (fun x => ∑ l : Fin k,
    (graphProj e₁ (euclidToMat x)).1 (e₂ (Sum.inr (finProdFinEquiv.symm idx).2)) (e₂ (Sum.inl l)) *
      (block11 e₂ (graphProj e₁ (euclidToMat x)).1)⁻¹ l (finProdFinEquiv.symm idx).1) s
  exact ContDiffOn.sum fun l _ =>
    (hP (e₂ (Sum.inr (finProdFinEquiv.symm idx).2)) (e₂ (Sum.inl l))).mul
      (hB11_inv l (finProdFinEquiv.symm idx).1)

/-- `Gr_k(ℝ^N)` is a `C^∞` smooth boundaryless manifold. -/
instance instIsManifoldSmoothGrassmannian (k N : ℕ) :
    IsManifold (𝓡 (k * (N - k))) ∞ (Grassmannian k N) := IsManifold.of_le (n := ω) (by simp)
instance instBoundarylessGrassmannian (k N : ℕ) :
    BoundarylessManifold (𝓡 (k * (N - k))) (Grassmannian k N) := inferInstance

/-! ### 5. Homeomorphism `RealProjManifold n ≃ₜ Grassmannian 1 (n + 1)` -/

/-- Orthogonal rank-one projector `[x] ↦ x xᵀ` from `ℝℙⁿ` to `Gr_1(ℝ^{n+1})`. -/
def rpToGrassmannian (n : ℕ) : RealProjManifold n → Grassmannian 1 (n + 1) :=
  Quotient.lift
    (fun x : SmoothSphere n =>
      ⟨fun i j => x.1 i * x.1 j, by
        have hsq : ∑ l : Fin (n + 1), (x.1 l) ^ 2 = 1 := by
          have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
          have := congrArg (· ^ 2) hnorm
          rw [EuclideanSpace.norm_sq_eq] at this; simp at this; exact this
        refine ⟨by ext i j; change x.1 j * x.1 i = x.1 i * x.1 j; ring, ?_, ?_⟩
        · ext i j
          calc ∑ l : Fin (n + 1), x.1 i * x.1 l * (x.1 l * x.1 j)
              = x.1 i * x.1 j * ∑ l : Fin (n + 1), (x.1 l) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
            _ = x.1 i * x.1 j := by rw [hsq, mul_one]
        · rw [Nat.cast_one]; change ∑ i : Fin (n + 1), x.1 i * x.1 i = 1
          simpa only [sq] using hsq⟩)
    (fun x y h => by apply Subtype.ext; ext i j; rcases h with rfl | rfl <;> simp)

lemma continuous_rpToGrassmannian (n : ℕ) : Continuous (rpToGrassmannian n) :=
  (isQuotientMap_rpProj n).continuous_iff.mpr <|
    continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)

lemma injective_rpToGrassmannian (n : ℕ) : Function.Injective (rpToGrassmannian n) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      have hxy : ∀ i j, x.1 i * x.1 j = y.1 i * y.1 j := fun i j =>
        congrFun (congrFun (congrArg Subtype.val hpq) i) j
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), x.1 k ≠ 0 := by
        by_contra hall; push Not at hall; exact ne_zero_of_mem_unit_sphere x (PiLp.ext hall)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using hxy k k) with hpos | hneg
      · apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
        have hi := hxy i k; rw [← hpos] at hi; exact mul_right_cancel₀ hk hi
      · apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i
        have hi := hxy i k; rw [show y.1 k = -(x.1 k) by linarith] at hi
        simpa using mul_right_cancel₀ hk (show x.1 i * x.1 k = (-(y.1 i)) * x.1 k by linarith)

lemma surjective_rpToGrassmannian (n : ℕ) : Function.Surjective (rpToGrassmannian n) := by
  intro P
  have htr : ∑ i : Fin (n + 1), P.1 i i = 1 := by simpa [Matrix.trace] using P.2.2.2
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), 0 < P.1 i₀ i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hall i]
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun j => P.1 j i₀ / Real.sqrt (P.1 i₀ i₀))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin (n + 1), ‖v j‖ ^ 2 =
          (∑ j : Fin (n + 1), (P.1 i₀ j) ^ 2) / P.1 i₀ i₀ := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        change (P.1 j i₀ / Real.sqrt (P.1 i₀ i₀)) ^ 2 = (P.1 i₀ j) ^ 2 / P.1 i₀ i₀
        have hsym : P.1 j i₀ = P.1 i₀ j := congrFun (congrFun P.2.1 i₀) j
        rw [div_pow, Real.sq_sqrt hi₀.le, hsym]
      rw [hsum, ← symm_idemp_diag_eq_sum_sq P.2.1 P.2.2.1 i₀, div_self hi₀.ne']
    nlinarith [norm_nonneg v]
  let x : SmoothSphere n := ⟨v, by rw [Metric.mem_sphere, dist_zero_right]; exact hv_norm⟩
  refine ⟨rpProj n x, ?_⟩
  let P' := rpToGrassmannian n (rpProj n x)
  have hPP' : P.1 * P'.1 = P'.1 := by
    ext i j
    have hmul : ∑ l : Fin (n + 1), P.1 i l * P.1 l i₀ = P.1 i i₀ := congrFun (congrFun P.2.2.1 i) i₀
    change ∑ l : Fin (n + 1), P.1 i l *
        ((P.1 l i₀ / Real.sqrt (P.1 i₀ i₀)) * (P.1 j i₀ / Real.sqrt (P.1 i₀ i₀))) =
        (P.1 i i₀ / Real.sqrt (P.1 i₀ i₀)) * (P.1 j i₀ / Real.sqrt (P.1 i₀ i₀))
    have hfact : ∑ l : Fin (n + 1), P.1 i l *
          ((P.1 l i₀ / Real.sqrt (P.1 i₀ i₀)) * (P.1 j i₀ / Real.sqrt (P.1 i₀ i₀))) =
        (∑ l : Fin (n + 1), P.1 i l * P.1 l i₀) *
          (P.1 j i₀ / Real.sqrt (P.1 i₀ i₀)) / Real.sqrt (P.1 i₀ i₀) := by
      rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hfact, hmul]; ring
  have hP'P : P'.1 * P.1 = P'.1 := by
    simpa [Matrix.transpose_mul, P.2.1, P'.2.1] using congrArg Matrix.transpose hPP'
  exact Subtype.ext (sub_eq_zero.mp <| symm_idemp_eq_zero_of_trace_zero (Q := P.1 - P'.1)
    (by simp [Matrix.transpose_sub, P.2.1, P'.2.1])
    (by simp only [Matrix.sub_mul, Matrix.mul_sub, P.2.2.1, P'.2.2.1, hPP', hP'P]; abel)
    (by simp [Matrix.trace_sub, P.2.2.2, P'.2.2.2])).symm

/-- Canonical homeomorphism `ℝℙⁿ ≃ₜ Gr_1(ℝ^{n+1})`. -/
def realProjHomeomorphGrassmannian (n : ℕ) : RealProjManifold n ≃ₜ Grassmannian 1 (n + 1) :=
  (continuous_rpToGrassmannian n).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (rpToGrassmannian n)
      ⟨injective_rpToGrassmannian n, surjective_rpToGrassmannian n⟩)

end SymmetryPhysics.Topology.GeometricBordism.Thom
