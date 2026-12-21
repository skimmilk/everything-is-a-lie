/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete `SU(N)` / `sl_N(ℂ)` Representation-to-Formula Bridge

Constructs concrete Mathlib Lie-algebra homomorphisms
`SpecialLinear.sl (Fin N) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V` for all `N : ℕ` across the six standard
building-block representations (`trivial`, `fund`, `antifund`, `antisym2`, `sym2`, `adjoint`),
and proves that their actual vector-space dimension `Module.finrank ℂ V`, actual quadratic trace
`LinearMap.trace ℂ V (ρ X * ρ Y)` for all `X, Y : SpecialLinear.sl (Fin N) ℂ`, and actual
symmetrized cubic anomaly trace `repSymCubicTraceK ℂ ρ X Y Z` for all `X, Y, Z` match the exact
highest-weight formulas in `HighestWeightAnomalyIndices` and `CertifiedReductiveEnumerator`.
-/

namespace EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Gauge.CertifiedReductive

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev SL (N : ℕ) := SpecialLinear.sl (Fin N) ℂ
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-! ### 1. Matrix-Endomorphism Trace Calculus & Product Trace Splitting -/

private lemma sl_trace_val {N : ℕ} (X : SL N) : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.2
private lemma toLin'_mul_end {N : ℕ} (A B : Mat N) :
    Matrix.toLin' (A * B) = Matrix.toLin' A * Matrix.toLin' B := Matrix.toLin'_mul A B
private lemma trace_mul_cycle3 {N : ℕ} (A B C : Mat N) :
    Matrix.trace (A * B * C) = Matrix.trace (B * C * A) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (B * C)]
private lemma conj_mul {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : U ≃ₗ[ℂ] V) (F G : Module.End ℂ U) : e.conj (F * G) = e.conj F * e.conj G :=
  LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
private lemma prodMap_mul {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f₁ f₂ : Module.End ℂ U) (g₁ g₂ : Module.End ℂ V) :
    LinearMap.prodMap f₁ g₁ * LinearMap.prodMap f₂ g₂ = LinearMap.prodMap (f₁ * f₂) (g₁ * g₂) :=
  LinearMap.ext fun ⟨_, _⟩ => rfl

private lemma trace_prodMap {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (f : Module.End ℂ U) (g : Module.End ℂ V) :
    LinearMap.trace ℂ (U × V) (LinearMap.prodMap f g) = LinearMap.trace ℂ U f + LinearMap.trace ℂ V g := by
  have hsplit : LinearMap.prodMap f g =
      (LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V + (LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V :=
    LinearMap.ext fun ⟨_, _⟩ => by simp
  have h1 : LinearMap.trace ℂ (U × V) ((LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V) =
      LinearMap.trace ℂ U (LinearMap.fst ℂ U V ∘ₗ (LinearMap.inl ℂ U V ∘ₗ f)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) U)
      (LinearMap.inl ℂ U V ∘ₗ f)) (LinearMap.fst ℂ U V)
  have h2 : LinearMap.trace ℂ (U × V) ((LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V) =
      LinearMap.trace ℂ V (LinearMap.snd ℂ U V ∘ₗ (LinearMap.inr ℂ U V ∘ₗ g)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) V)
      (LinearMap.inr ℂ U V ∘ₗ g)) (LinearMap.snd ℂ U V)
  rw [hsplit, map_add, h1, h2]; rfl

private def matEquivFun (N : ℕ) : Mat N ≃ₗ[ℂ] (Fin N × Fin N → ℂ) :=
  ⟨⟨⟨fun M p => M p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
private lemma matEquivFun_symm_single (N : ℕ) (i j : Fin N) :
    (matEquivFun N).symm (Pi.single (i, j) (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
  ext a b; change (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ)) (a, b) = Matrix.single i j (1 : ℂ) a b
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha; subst hb; simp [Matrix.single]
  · subst ha; simp [Matrix.single, hb, eq_comm, Prod.ext_iff]
  · subst hb; simp [Matrix.single, ha, eq_comm, Prod.ext_iff]
  · simp [Matrix.single, ha, hb, eq_comm, Prod.ext_iff]
private lemma trace_mat_eq_sum {N : ℕ} (F : Module.End ℂ (Mat N)) :
    LinearMap.trace ℂ (Mat N) F = ∑ i : Fin N, ∑ j : Fin N, F (Matrix.single i j 1) i j := by
  rw [← LinearMap.trace_conj' F (matEquivFun N),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin N × Fin N)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (matEquivFun N (F ((matEquivFun N).symm (Pi.single (i, j) (1 : ℂ))))) (i, j) = _
  rw [matEquivFun_symm_single]; rfl

/-- Left-right matrix multiplication operator `M ↦ A * M * B` on `Mat N`. -/
def lrMap {N : ℕ} (A B : Mat N) : Module.End ℂ (Mat N) :=
  ⟨⟨fun M => A * M * B, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩
/-- Transpose involution `M ↦ Mᵀ` on `Mat N`. -/
def transMap (N : ℕ) : Module.End ℂ (Mat N) :=
  ⟨⟨fun M => Mᵀ, fun _ _ => Matrix.transpose_add _ _⟩, fun _ _ => Matrix.transpose_smul _ _⟩
private lemma lrMap_mul {N : ℕ} (A₁ B₁ A₂ B₂ : Mat N) : lrMap A₁ B₁ * lrMap A₂ B₂ = lrMap (A₁ * A₂) (B₂ * B₁) :=
  LinearMap.ext fun _ => by simp [lrMap, Matrix.mul_assoc]
private lemma lrMap_single_apply {N : ℕ} (A B : Mat N) (i j a b : Fin N) :
    lrMap A B (Matrix.single i j (1 : ℂ)) a b = A a i * B j b := by
  change ((A * Matrix.single i j (1 : ℂ)) * B) a b = A a i * B j b
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hkj; rw [Finset.sum_eq_zero fun l _ => by simp [hkj.symm], zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Master trace identity 1: `Tr_{M_N}(M ↦ A M B) = Tr(A) · Tr(B)`. -/
theorem trace_lrMap {N : ℕ} (A B : Mat N) : LinearMap.trace ℂ (Mat N) (lrMap A B) = Matrix.trace A * Matrix.trace B := by
  rw [trace_mat_eq_sum]; simp_rw [lrMap_single_apply, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
/-- Master trace identity 2: `Tr_{M_N}(M ↦ (A M B)ᵀ) = Tr(A Bᵀ)`. -/
theorem trace_transMap_mul_lrMap {N : ℕ} (A B : Mat N) :
    LinearMap.trace ℂ (Mat N) (transMap N * lrMap A B) = Matrix.trace (A * Bᵀ) := by
  rw [trace_mat_eq_sum]
  have h : ∀ i j : Fin N, (transMap N * lrMap A B) (Matrix.single i j 1) i j = A j i * Bᵀ i j :=
    fun i j => lrMap_single_apply A B i j j i
  simp_rw [h]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]

/-! ### 2. Trivial, Fundamental, and Antifundamental Representations -/

/-- The 1-dimensional trivial representation of `sl_N(ℂ)` on `ℂ`. -/
def slTrivialRep (N : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0

/-- The defining `N`-dimensional fundamental representation `X ↦ X` on `Fin N → ℂ`. -/
def slFundRep (N : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (Fin N → ℂ) where
  toFun X := Matrix.toLin' X.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  map_lie' {X Y} := by
    change Matrix.toLin' (X.val * Y.val - Y.val * X.val) =
      Matrix.toLin' X.val * Matrix.toLin' Y.val - Matrix.toLin' Y.val * Matrix.toLin' X.val
    rw [map_sub, toLin'_mul_end, toLin'_mul_end]

/-- The dual `N`-dimensional antifundamental representation `X ↦ -Xᵀ` on `Fin N → ℂ`. -/
def slAntifundRep (N : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (Fin N → ℂ) where
  toFun X := Matrix.toLin' (-X.valᵀ)
  map_add' X Y := by
    change Matrix.toLin' (-(X.val + Y.val)ᵀ) = Matrix.toLin' (-X.valᵀ) + Matrix.toLin' (-Y.valᵀ)
    rw [Matrix.transpose_add, neg_add, map_add]
  map_smul' c X := by
    change Matrix.toLin' (-(c • X.val)ᵀ) = c • Matrix.toLin' (-X.valᵀ)
    rw [Matrix.transpose_smul, ← smul_neg, map_smul]
  map_lie' {X Y} := by
    change Matrix.toLin' (-(X.val * Y.val - Y.val * X.val)ᵀ) =
      Matrix.toLin' (-X.valᵀ) * Matrix.toLin' (-Y.valᵀ) - Matrix.toLin' (-Y.valᵀ) * Matrix.toLin' (-X.valᵀ)
    rw [← toLin'_mul_end, ← toLin'_mul_end, ← map_sub]
    congr 1; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]; simp [sub_eq_add_neg]

theorem slTrivialRep_bridge (N : ℕ) (X Y Z : SL N) :
    (Module.finrank ℂ ℂ : ℚ) = suWeylDim N (trivialWeight N) ∧
    LinearMap.trace ℂ ℂ (slTrivialRep N X * slTrivialRep N Y) =
      2 * (suDynkinIndex N (trivialWeight N) : ℂ) * Matrix.trace (X.val * Y.val) ∧
    repSymCubicTraceK ℂ (slTrivialRep N) X Y Z =
      (suCubicAnomaly N (trivialWeight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  simp [slTrivialRep, repSymCubicTraceK, suWeylDim_trivial, suDynkinIndex_trivial, suCubicAnomaly_trivial]

lemma slFundRep_quadTrace_eq {N : ℕ} (X Y : SL N) :
    LinearMap.trace ℂ (Fin N → ℂ) (slFundRep N X * slFundRep N Y) = Matrix.trace (X.val * Y.val) := by
  change LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' X.val * Matrix.toLin' Y.val) = _
  rw [← toLin'_mul_end, Matrix.trace_toLin'_eq]
lemma slFundRep_cubicTrace_eq {N : ℕ} (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slFundRep N) X Y Z = Matrix.trace (X.val * Y.val * Z.val) + Matrix.trace (Y.val * X.val * Z.val) := by
  change LinearMap.trace ℂ (Fin N → ℂ)
      (Matrix.toLin' X.val * Matrix.toLin' Y.val * Matrix.toLin' Z.val +
       Matrix.toLin' Y.val * Matrix.toLin' X.val * Matrix.toLin' Z.val) = _
  rw [map_add, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
theorem slFundRep_dim_dynkin {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    (Module.finrank ℂ (Fin N → ℂ) : ℚ) = suWeylDim N (fundWeight N) ∧
    LinearMap.trace ℂ (Fin N → ℂ) (slFundRep N X * slFundRep N Y) =
      2 * (suDynkinIndex N (fundWeight N) : ℂ) * Matrix.trace (X.val * Y.val) :=
  ⟨by rw [Module.finrank_fin_fun, suWeylDim_fund hN], by rw [slFundRep_quadTrace_eq, suDynkinIndex_fund hN]; push_cast; ring⟩
theorem slFundRep_cubic {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slFundRep N) X Y Z = (suCubicAnomaly N (fundWeight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  rw [suCubicAnomaly_fund hN]; norm_num
lemma slAntifundRep_quadTrace_eq {N : ℕ} (X Y : SL N) :
    LinearMap.trace ℂ (Fin N → ℂ) (slAntifundRep N X * slAntifundRep N Y) = Matrix.trace (X.val * Y.val) := by
  change LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' (-X.valᵀ) * Matrix.toLin' (-Y.valᵀ)) = _
  rw [← toLin'_mul_end, Matrix.trace_toLin'_eq, neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
lemma slAntifundRep_cubicTrace_eq {N : ℕ} (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slAntifundRep N) X Y Z = -repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  change LinearMap.trace ℂ (Fin N → ℂ)
      (Matrix.toLin' (-X.valᵀ) * Matrix.toLin' (-Y.valᵀ) * Matrix.toLin' (-Z.valᵀ) +
       Matrix.toLin' (-Y.valᵀ) * Matrix.toLin' (-X.valᵀ) * Matrix.toLin' (-Z.valᵀ)) = _
  rw [map_add, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end,
    Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, slFundRep_cubicTrace_eq]
  have hterm : ∀ A B C : Mat N, Matrix.trace ((-Aᵀ) * (-Bᵀ) * (-Cᵀ)) = -Matrix.trace (B * A * C) := fun A B C => by
    rw [neg_mul_neg, mul_neg, Matrix.trace_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      Matrix.trace_transpose, Matrix.trace_mul_comm C (B * A)]
  rw [hterm X.val Y.val Z.val, hterm Y.val X.val Z.val]; ring
theorem slAntifundRep_dim_dynkin {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    (Module.finrank ℂ (Fin N → ℂ) : ℚ) = suWeylDim N (antifundWeight N) ∧
    LinearMap.trace ℂ (Fin N → ℂ) (slAntifundRep N X * slAntifundRep N Y) =
      2 * (suDynkinIndex N (antifundWeight N) : ℂ) * Matrix.trace (X.val * Y.val) :=
  ⟨by rw [Module.finrank_fin_fun, suWeylDim_antifund hN], by rw [slAntifundRep_quadTrace_eq, suDynkinIndex_antifund hN]; push_cast; ring⟩
theorem slAntifundRep_cubic {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slAntifundRep N) X Y Z = (suCubicAnomaly N (antifundWeight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  rw [slAntifundRep_cubicTrace_eq, suCubicAnomaly_antifund hN]; norm_num

/-! ### 3. Tensor Square `M_N(ℂ) = Sym²(ℂ^N) ⊕ Λ²(ℂ^N)` & Parity-Projection Traces -/

/-- Symmetric `N × N` matrices realizing `Sym²(ℂ^N)`. -/
def Sym2Space (N : ℕ) : Submodule ℂ (Mat N) where
  carrier := { M | Mᵀ = M }
  add_mem' {A B} hA hB := by change Aᵀ = A at hA; change Bᵀ = B at hB; change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {A} hA := by change Aᵀ = A at hA; change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA]

/-- Skew-symmetric `N × N` matrices realizing `Λ²(ℂ^N)`. -/
def Antisym2Space (N : ℕ) : Submodule ℂ (Mat N) where
  carrier := { M | Mᵀ = -M }
  add_mem' {A B} hA hB := by change Aᵀ = -A at hA; change Bᵀ = -B at hB; change (A + B)ᵀ = -(A + B); rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by change Aᵀ = -A at hA; change (c • A)ᵀ = -(c • A); rw [Matrix.transpose_smul, hA, smul_neg]

/-- Direct-sum splitting `Mat N ≃ₗ[ℂ] Sym2Space N × Antisym2Space N`. -/
def matSymAntisymEquiv (N : ℕ) : Mat N ≃ₗ[ℂ] Sym2Space N × Antisym2Space N where
  toFun M :=
    (⟨(2 : ℂ)⁻¹ • (M + Mᵀ), by
        change ((2 : ℂ)⁻¹ • (M + Mᵀ))ᵀ = (2 : ℂ)⁻¹ • (M + Mᵀ)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩,
     ⟨(2 : ℂ)⁻¹ • (M - Mᵀ), by
        change ((2 : ℂ)⁻¹ • (M - Mᵀ))ᵀ = -((2 : ℂ)⁻¹ • (M - Mᵀ))
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]⟩)
  invFun p := p.1.1 + p.2.1
  map_add' _ _ := by ext i j <;> simp [Matrix.transpose_add, smul_add] <;> ring
  map_smul' _ _ := by ext i j <;> simp [Matrix.transpose_smul, smul_smul, mul_comm] <;> ring
  left_inv M := by ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  right_inv := fun ⟨⟨S, hS⟩, ⟨A, hA⟩⟩ => by
    change Sᵀ = S at hS; change Aᵀ = -A at hA; ext i j
    · change ((2 : ℂ)⁻¹ • (S + A + (S + A)ᵀ)) i j = S i j
      rw [Matrix.transpose_add, hS, hA]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring
    · change ((2 : ℂ)⁻¹ • (S + A - (S + A)ᵀ)) i j = A i j
      rw [Matrix.transpose_add, hS, hA]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring

/-- Tensor-square action `L_X(M) = X M + M Xᵀ` on `Mat N`. -/
def slTensor2Op {N : ℕ} (X : SL N) : Module.End ℂ (Mat N) := lrMap X.val 1 + lrMap 1 X.valᵀ

private lemma slTensor2Op_apply {N : ℕ} (X : SL N) (M : Mat N) : slTensor2Op X M = X.val * M + M * X.valᵀ := by simp [slTensor2Op, lrMap]
private lemma slTensor2Op_mem_sym2 {N : ℕ} (X : SL N) {M : Mat N} (hM : M ∈ Sym2Space N) : slTensor2Op X M ∈ Sym2Space N := by
  change Mᵀ = M at hM; rw [slTensor2Op_apply]; change (X.val * M + M * X.valᵀ)ᵀ = X.val * M + M * X.valᵀ
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM, add_comm]
private lemma slTensor2Op_mem_antisym2 {N : ℕ} (X : SL N) {M : Mat N} (hM : M ∈ Antisym2Space N) : slTensor2Op X M ∈ Antisym2Space N := by
  change Mᵀ = -M at hM; rw [slTensor2Op_apply]; change (X.val * M + M * X.valᵀ)ᵀ = -(X.val * M + M * X.valᵀ)
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM]; simp [add_comm]
private lemma slTensor2Op_lie {N : ℕ} (X Y : SL N) :
    slTensor2Op ⁅X, Y⁆ = slTensor2Op X * slTensor2Op Y - slTensor2Op Y * slTensor2Op X :=
  LinearMap.ext fun M => by
    ext i j; simp only [slTensor2Op, lrMap, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.coe_mk, AddHom.coe_mk, SpecialLinear.sl_bracket, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.add_apply, Matrix.sub_apply]; ring
private def slTensor2Restrict {N : ℕ} (S : Submodule ℂ (Mat N)) (hS : ∀ (X : SL N) {M : Mat N}, M ∈ S → slTensor2Op X M ∈ S) :
    SL N →ₗ⁅ℂ⁆ Module.End ℂ S where
  toFun X := LinearMap.restrict (slTensor2Op X) fun _ h => hS X h
  map_add' _ _ := by ext ⟨_, _⟩ i j; simp [slTensor2Op_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; ring
  map_smul' _ _ := by ext ⟨_, _⟩ i j; simp [slTensor2Op_apply, Matrix.transpose_smul]; ring
  map_lie' {X Y} := LinearMap.ext fun ⟨M, _⟩ => Subtype.ext <| by
    change slTensor2Op ⁅X, Y⁆ M = slTensor2Op X (slTensor2Op Y M) - slTensor2Op Y (slTensor2Op X M); rw [slTensor2Op_lie]; rfl

/-- Concrete Lie-algebra homomorphism `sl_N(ℂ) →ₗ⁅ℂ⁆ End(Sym²(ℂ^N))`. -/
def slSym2Rep (N : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (Sym2Space N) := slTensor2Restrict (Sym2Space N) fun X _ => slTensor2Op_mem_sym2 X
/-- Concrete Lie-algebra homomorphism `sl_N(ℂ) →ₗ⁅ℂ⁆ End(Λ²(ℂ^N))`. -/
def slAntisym2Rep (N : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (Antisym2Space N) := slTensor2Restrict (Antisym2Space N) fun X _ => slTensor2Op_mem_antisym2 X

private lemma trace_sym2_antisym2_split {N : ℕ} (F : Module.End ℂ (Mat N))
    (FS : Module.End ℂ (Sym2Space N)) (FA : Module.End ℂ (Antisym2Space N))
    (hS : ∀ s : Sym2Space N, F s.1 = (FS s).1) (hA : ∀ a : Antisym2Space N, F a.1 = (FA a).1) :
    LinearMap.trace ℂ (Sym2Space N) FS = (LinearMap.trace ℂ (Mat N) F + LinearMap.trace ℂ (Mat N) (transMap N * F)) / 2 ∧
    LinearMap.trace ℂ (Antisym2Space N) FA = (LinearMap.trace ℂ (Mat N) F - LinearMap.trace ℂ (Mat N) (transMap N * F)) / 2 := by
  have hconj1 : (matSymAntisymEquiv N).conj F = LinearMap.prodMap FS FA := by
    apply LinearMap.ext; rintro ⟨s, a⟩; change matSymAntisymEquiv N (F (s.1 + a.1)) = (FS s, FA a)
    rw [map_add, hS s, hA a]; exact (matSymAntisymEquiv N).right_inv (FS s, FA a)
  have hconj2 : (matSymAntisymEquiv N).conj (transMap N * F) = LinearMap.prodMap FS (-FA) := by
    apply LinearMap.ext; rintro ⟨s, a⟩; change matSymAntisymEquiv N ((F (s.1 + a.1))ᵀ) = (FS s, -FA a)
    rw [map_add, hS s, hA a, Matrix.transpose_add, (FS s).2, (FA a).2]; exact (matSymAntisymEquiv N).right_inv (FS s, -FA a)
  have ht1 : LinearMap.trace ℂ (Mat N) F = LinearMap.trace ℂ (Sym2Space N) FS + LinearMap.trace ℂ (Antisym2Space N) FA := by
    rw [← LinearMap.trace_conj' F (matSymAntisymEquiv N), hconj1, trace_prodMap]
  have hneg : LinearMap.trace ℂ (Antisym2Space N) (-FA) = -LinearMap.trace ℂ (Antisym2Space N) FA :=
    map_neg (LinearMap.trace ℂ (Antisym2Space N)) FA
  have ht2 : LinearMap.trace ℂ (Mat N) (transMap N * F) = LinearMap.trace ℂ (Sym2Space N) FS - LinearMap.trace ℂ (Antisym2Space N) FA := by
    rw [← LinearMap.trace_conj' (transMap N * F) (matSymAntisymEquiv N), hconj2, trace_prodMap, hneg, sub_eq_add_neg]
  exact ⟨by linear_combination -(ht1 + ht2) / 2, by linear_combination -(ht1 - ht2) / 2⟩

/-- Exact complex dimensions of `Sym²(ℂ^N)` and `Λ²(ℂ^N)` for all `N : ℕ`. -/
theorem sym2_antisym2_finrank (N : ℕ) :
    (Module.finrank ℂ (Sym2Space N) : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 ∧
    (Module.finrank ℂ (Antisym2Space N) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  have hsp := trace_sym2_antisym2_split (1 : Module.End ℂ (Mat N)) 1 1 (fun _ => rfl) (fun _ => rfl)
  have h1eq : (1 : Module.End ℂ (Mat N)) = lrMap (1 : Mat N) 1 := LinearMap.ext fun _ => by simp [lrMap]
  have h1 : LinearMap.trace ℂ (Mat N) (1 : Module.End ℂ (Mat N)) = (N : ℂ) ^ 2 := by
    rw [h1eq, trace_lrMap, Matrix.trace_one, Fintype.card_fin]; ring
  have h2 : LinearMap.trace ℂ (Mat N) (transMap N * 1) = (N : ℂ) := by
    rw [h1eq, trace_transMap_mul_lrMap, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  have hS : (Module.finrank ℂ (Sym2Space N) : ℂ) = (N : ℂ) * ((N : ℂ) + 1) / 2 := by
    have h := hsp.1; change LinearMap.trace ℂ _ LinearMap.id = _ at h; rw [LinearMap.trace_id, h1, h2] at h; linear_combination h
  have hA : (Module.finrank ℂ (Antisym2Space N) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
    have h := hsp.2; change LinearMap.trace ℂ _ LinearMap.id = _ at h; rw [LinearMap.trace_id, h1, h2] at h; linear_combination h
  exact ⟨Rat.cast_injective (α := ℂ) (by push_cast; exact hS), Rat.cast_injective (α := ℂ) (by push_cast; exact hA)⟩

/-- Exact quadratic traces on `Sym²(ℂ^N)` and `Λ²(ℂ^N)` for all `N : ℕ` and `X, Y ∈ sl_N(ℂ)`. -/
theorem sym2_antisym2_quadTrace {N : ℕ} (X Y : SL N) :
    LinearMap.trace ℂ (Sym2Space N) (slSym2Rep N X * slSym2Rep N Y) = ((N : ℂ) + 2) * Matrix.trace (X.val * Y.val) ∧
    LinearMap.trace ℂ (Antisym2Space N) (slAntisym2Rep N X * slAntisym2Rep N Y) = ((N : ℂ) - 2) * Matrix.trace (X.val * Y.val) := by
  have hsp := trace_sym2_antisym2_split (slTensor2Op X * slTensor2Op Y)
    (slSym2Rep N X * slSym2Rep N Y) (slAntisym2Rep N X * slAntisym2Rep N Y) (fun _ => rfl) (fun _ => rfl)
  have hexp : slTensor2Op X * slTensor2Op Y =
      lrMap (X.val * Y.val) 1 + lrMap X.val Y.valᵀ + lrMap Y.val X.valᵀ + lrMap 1 (X.val * Y.val)ᵀ := by
    simp only [slTensor2Op, add_mul, mul_add, lrMap_mul, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul]; abel
  have ht1 : LinearMap.trace ℂ (Mat N) (slTensor2Op X * slTensor2Op Y) = 2 * (N : ℂ) * Matrix.trace (X.val * Y.val) := by
    rw [hexp]; simp only [map_add, trace_lrMap, Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose, sl_trace_val X, sl_trace_val Y]; ring
  have ht2 : LinearMap.trace ℂ (Mat N) (transMap N * (slTensor2Op X * slTensor2Op Y)) = 4 * Matrix.trace (X.val * Y.val) := by
    rw [hexp]; simp only [mul_add, map_add, trace_transMap_mul_lrMap, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_one, Matrix.one_mul, Matrix.trace_mul_comm Y.val X.val]; ring
  exact ⟨by rw [hsp.1, ht1, ht2]; ring, by rw [hsp.2, ht1, ht2]; ring⟩

private lemma slTensor2Op_triple_expand {N : ℕ} (X Y Z : SL N) :
    slTensor2Op X * slTensor2Op Y * slTensor2Op Z =
      lrMap (X.val * Y.val * Z.val) 1 + lrMap (X.val * Y.val) Z.valᵀ +
      lrMap (X.val * Z.val) Y.valᵀ + lrMap X.val (Y.val * Z.val)ᵀ +
      lrMap (Y.val * Z.val) X.valᵀ + lrMap Y.val (X.val * Z.val)ᵀ +
      lrMap Z.val (X.val * Y.val)ᵀ + lrMap 1 (X.val * Y.val * Z.val)ᵀ := by
  simp only [slTensor2Op, add_mul, mul_add, lrMap_mul, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul, Matrix.mul_assoc]; abel

private lemma trace_slTensor2Op_triple {N : ℕ} (X Y Z : SL N) :
    LinearMap.trace ℂ (Mat N) (slTensor2Op X * slTensor2Op Y * slTensor2Op Z) = 2 * (N : ℂ) * Matrix.trace (X.val * Y.val * Z.val) := by
  rw [slTensor2Op_triple_expand]
  simp only [map_add, trace_lrMap, Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose, sl_trace_val X, sl_trace_val Y, sl_trace_val Z]; ring

private lemma trace_transMap_slTensor2Op_triple {N : ℕ} (X Y Z : SL N) :
    LinearMap.trace ℂ (Mat N) (transMap N * (slTensor2Op X * slTensor2Op Y * slTensor2Op Z)) =
      6 * Matrix.trace (X.val * Y.val * Z.val) + 2 * Matrix.trace (Y.val * X.val * Z.val) := by
  rw [slTensor2Op_triple_expand]
  simp only [mul_add, map_add, trace_transMap_mul_lrMap, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mul_one, Matrix.one_mul]
  rw [show Matrix.trace (X.val * Z.val * Y.val) = Matrix.trace (Y.val * X.val * Z.val) from (trace_mul_cycle3 Y.val X.val Z.val).symm,
      ← Matrix.mul_assoc X.val Y.val Z.val,
      show Matrix.trace (Y.val * Z.val * X.val) = Matrix.trace (X.val * Y.val * Z.val) from (trace_mul_cycle3 X.val Y.val Z.val).symm,
      ← Matrix.mul_assoc Y.val X.val Z.val,
      show Matrix.trace (Z.val * (X.val * Y.val)) = Matrix.trace (X.val * Y.val * Z.val) from Matrix.trace_mul_comm Z.val (X.val * Y.val)]; ring

/-- Exact symmetrized cubic anomaly traces on `Sym²(ℂ^N)` and `Λ²(ℂ^N)` for all `N` and `X, Y, Z`. -/
theorem sym2_antisym2_cubicTrace {N : ℕ} (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slSym2Rep N) X Y Z = ((N : ℂ) + 4) * repSymCubicTraceK ℂ (slFundRep N) X Y Z ∧
    repSymCubicTraceK ℂ (slAntisym2Rep N) X Y Z = ((N : ℂ) - 4) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  have hsp := trace_sym2_antisym2_split
    (slTensor2Op X * slTensor2Op Y * slTensor2Op Z + slTensor2Op Y * slTensor2Op X * slTensor2Op Z)
    (slSym2Rep N X * slSym2Rep N Y * slSym2Rep N Z + slSym2Rep N Y * slSym2Rep N X * slSym2Rep N Z)
    (slAntisym2Rep N X * slAntisym2Rep N Y * slAntisym2Rep N Z + slAntisym2Rep N Y * slAntisym2Rep N X * slAntisym2Rep N Z)
    (fun _ => rfl) (fun _ => rfl)
  have ht1 : LinearMap.trace ℂ (Mat N) (slTensor2Op X * slTensor2Op Y * slTensor2Op Z + slTensor2Op Y * slTensor2Op X * slTensor2Op Z) =
      2 * (N : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
    rw [map_add, trace_slTensor2Op_triple, trace_slTensor2Op_triple, slFundRep_cubicTrace_eq]; ring
  have ht2 : LinearMap.trace ℂ (Mat N) (transMap N *
      (slTensor2Op X * slTensor2Op Y * slTensor2Op Z + slTensor2Op Y * slTensor2Op X * slTensor2Op Z)) =
      8 * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
    rw [mul_add, map_add, trace_transMap_slTensor2Op_triple, trace_transMap_slTensor2Op_triple, slFundRep_cubicTrace_eq]; ring
  exact ⟨by change LinearMap.trace ℂ (Sym2Space N) _ = _; rw [hsp.1, ht1, ht2]; ring,
    by change LinearMap.trace ℂ (Antisym2Space N) _ = _; rw [hsp.2, ht1, ht2]; ring⟩

theorem slSym2Rep_dim_dynkin {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    (Module.finrank ℂ (Sym2Space N) : ℚ) = suWeylDim N (sym2Weight N) ∧
    LinearMap.trace ℂ (Sym2Space N) (slSym2Rep N X * slSym2Rep N Y) =
      2 * (suDynkinIndex N (sym2Weight N) : ℂ) * Matrix.trace (X.val * Y.val) :=
  ⟨by rw [(sym2_antisym2_finrank N).1, suWeylDim_sym2 hN], by rw [(sym2_antisym2_quadTrace X Y).1, suDynkinIndex_sym2 hN]; push_cast; ring⟩
theorem slSym2Rep_cubic {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slSym2Rep N) X Y Z = (suCubicAnomaly N (sym2Weight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  rw [(sym2_antisym2_cubicTrace X Y Z).1, suCubicAnomaly_sym2 hN]; push_cast; rfl
theorem slAntisym2Rep_dim_dynkin {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    (Module.finrank ℂ (Antisym2Space N) : ℚ) = suWeylDim N (antisym2Weight N) ∧
    LinearMap.trace ℂ (Antisym2Space N) (slAntisym2Rep N X * slAntisym2Rep N Y) =
      2 * (suDynkinIndex N (antisym2Weight N) : ℂ) * Matrix.trace (X.val * Y.val) :=
  ⟨by rw [(sym2_antisym2_finrank N).2, suWeylDim_antisym2 hN], by rw [(sym2_antisym2_quadTrace X Y).2, suDynkinIndex_antisym2 hN]; push_cast; ring⟩
theorem slAntisym2Rep_cubic {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (slAntisym2Rep N) X Y Z = (suCubicAnomaly N (antisym2Weight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  rw [(sym2_antisym2_cubicTrace X Y Z).2, suCubicAnomaly_antisym2 hN]; push_cast; rfl

/-! ### 4. Adjoint Representation `LieAlgebra.ad ℂ (SpecialLinear.sl (Fin N) ℂ)` -/

/-- Direct-sum splitting `Mat N ≃ₗ[ℂ] SL N × ℂ` for `N ≥ 1`. -/
def matSLScalarEquiv {N : ℕ} (hN : 1 ≤ N) : Mat N ≃ₗ[ℂ] SL N × ℂ where
  toFun M :=
    (⟨M - ((N : ℂ)⁻¹ * Matrix.trace M) • 1, by
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change Matrix.trace (M - ((N : ℂ)⁻¹ * Matrix.trace M) • (1 : Mat N)) = 0
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; field_simp [hNc]; ring⟩,
     Matrix.trace M)
  invFun p := p.1.val + ((N : ℂ)⁻¹ * p.2) • 1
  map_add' M₁ M₂ := Prod.ext (Subtype.ext (by simp [Matrix.trace_add, mul_add, add_smul]; abel)) (Matrix.trace_add M₁ M₂)
  map_smul' c M := Prod.ext (Subtype.ext (by simp [Matrix.trace_smul, smul_sub, smul_smul]; ring_nf)) (Matrix.trace_smul c M)
  left_inv M := by simp [sub_add_cancel]
  right_inv := fun ⟨A, c⟩ => by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr : Matrix.trace (A.val + ((N : ℂ)⁻¹ * c) • (1 : Mat N)) = c := by
      rw [Matrix.trace_add, sl_trace_val A, zero_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; field_simp [hNc]
    exact Prod.ext (Subtype.ext (by simp [htr])) htr

/-- Ambient commutator operator `M ↦ X M - M X` on `Mat N`. -/
def slAdMatOp {N : ℕ} (X : SL N) : Module.End ℂ (Mat N) := lrMap X.val 1 - lrMap 1 X.val

private lemma matSLScalarEquiv_conj_adMat {N : ℕ} (hN : 1 ≤ N) (X : SL N) :
    (matSLScalarEquiv hN).conj (slAdMatOp X) = LinearMap.prodMap (LieAlgebra.ad ℂ (SL N) X) 0 := by
  apply LinearMap.ext; rintro ⟨A, c⟩
  change matSLScalarEquiv hN (slAdMatOp X (A.val + ((N : ℂ)⁻¹ * c) • (1 : Mat N))) = (LieAlgebra.ad ℂ (SL N) X A, 0)
  have hop : slAdMatOp X (A.val + ((N : ℂ)⁻¹ * c) • (1 : Mat N)) = (LieAlgebra.ad ℂ (SL N) X A).val := by
    change X.val * (A.val + ((N : ℂ)⁻¹ * c) • 1) * 1 - 1 * (A.val + ((N : ℂ)⁻¹ * c) • 1) * X.val = X.val * A.val - A.val * X.val
    simp [Matrix.mul_add, Matrix.add_mul]
  have hrinv := (matSLScalarEquiv hN).right_inv (LieAlgebra.ad ℂ (SL N) X A, 0)
  change matSLScalarEquiv hN ((LieAlgebra.ad ℂ (SL N) X A).val + ((N : ℂ)⁻¹ * 0) • (1 : Mat N)) = _ at hrinv
  rw [hop]; simpa using hrinv

theorem slAdjointRep_finrank {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℂ (SL N) = N ^ 2 - 1 ∧ (Module.finrank ℂ (SL N) : ℚ) = suWeylDim N (adjointWeight N) := by
  have h1 : Module.finrank ℂ (Mat N) = Module.finrank ℂ (SL N) + 1 := by
    rw [(matSLScalarEquiv (by omega : 1 ≤ N)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h2 : Module.finrank ℂ (Mat N) = N ^ 2 := by
    rw [(matEquivFun N).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, sq]
  have hfr : Module.finrank ℂ (SL N) = N ^ 2 - 1 := by omega
  exact ⟨hfr, by rw [hfr, suWeylDim_adjoint hN, Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2)]; push_cast; rfl⟩

theorem slAdjointRep_quadTrace {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) X * LieAlgebra.ad ℂ (SL N) Y) = 2 * (N : ℂ) * Matrix.trace (X.val * Y.val) ∧
    LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) X * LieAlgebra.ad ℂ (SL N) Y) =
      2 * (suDynkinIndex N (adjointWeight N) : ℂ) * Matrix.trace (X.val * Y.val) := by
  have h1 : 1 ≤ N := by omega
  have htr : LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) X * LieAlgebra.ad ℂ (SL N) Y) =
      LinearMap.trace ℂ (Mat N) (slAdMatOp X * slAdMatOp Y) := by
    rw [← LinearMap.trace_conj' (slAdMatOp X * slAdMatOp Y) (matSLScalarEquiv h1), conj_mul,
      matSLScalarEquiv_conj_adMat h1 X, matSLScalarEquiv_conj_adMat h1 Y, prodMap_mul, mul_zero, trace_prodMap, map_zero, add_zero]
  have hexp : slAdMatOp X * slAdMatOp Y = lrMap (X.val * Y.val) 1 - lrMap X.val Y.val - lrMap Y.val X.val + lrMap 1 (Y.val * X.val) := by
    simp only [slAdMatOp, sub_mul, mul_sub, lrMap_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have heval : LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) X * LieAlgebra.ad ℂ (SL N) Y) = 2 * (N : ℂ) * Matrix.trace (X.val * Y.val) := by
    rw [htr, hexp, map_add, map_sub, map_sub, trace_lrMap, trace_lrMap, trace_lrMap, trace_lrMap,
      Matrix.trace_one, Fintype.card_fin, sl_trace_val X, sl_trace_val Y, Matrix.trace_mul_comm Y.val X.val]; ring
  exact ⟨heval, by rw [heval, suDynkinIndex_adjoint hN]; push_cast; rfl⟩

theorem slAdjointRep_cubicTrace {N : ℕ} (hN : 2 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL N)) X Y Z = 0 ∧
    repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL N)) X Y Z =
      (suCubicAnomaly N (adjointWeight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  have h1 : 1 ≤ N := by omega
  have htr3 : ∀ A B C : SL N,
      LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) A * LieAlgebra.ad ℂ (SL N) B * LieAlgebra.ad ℂ (SL N) C) =
      (N : ℂ) * Matrix.trace (A.val * B.val * C.val) - (N : ℂ) * Matrix.trace (B.val * A.val * C.val) := fun A B C => by
    have htr : LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) A * LieAlgebra.ad ℂ (SL N) B * LieAlgebra.ad ℂ (SL N) C) =
        LinearMap.trace ℂ (Mat N) (slAdMatOp A * slAdMatOp B * slAdMatOp C) := by
      rw [← LinearMap.trace_conj' _ (matSLScalarEquiv h1), conj_mul, conj_mul,
        matSLScalarEquiv_conj_adMat h1 A, matSLScalarEquiv_conj_adMat h1 B, matSLScalarEquiv_conj_adMat h1 C,
        prodMap_mul, prodMap_mul, mul_zero, trace_prodMap, map_zero, add_zero]
    have hexp : slAdMatOp A * slAdMatOp B * slAdMatOp C =
        lrMap (A.val * B.val * C.val) 1 - lrMap (A.val * B.val) C.val - lrMap (A.val * C.val) B.val + lrMap A.val (C.val * B.val) -
        lrMap (B.val * C.val) A.val + lrMap B.val (C.val * A.val) + lrMap C.val (B.val * A.val) - lrMap 1 (C.val * B.val * A.val) := by
      simp only [slAdMatOp, sub_mul, mul_sub, lrMap_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [htr, hexp]; simp only [map_add, map_sub, trace_lrMap, Matrix.trace_one, Fintype.card_fin,
      sl_trace_val A, sl_trace_val B, sl_trace_val C, trace_mul_cycle3 C.val B.val A.val]; ring
  have h0 : repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL N)) X Y Z = 0 := by
    unfold repSymCubicTraceK; rw [map_add, htr3 X Y Z, htr3 Y X Z]; ring
  exact ⟨h0, by rw [h0, suCubicAnomaly_adjoint hN]; simp⟩

/-! ### 5. Non-Vacuity Witnesses, Physics Corollaries & Unified Master Bridge -/

/-- Non-vacuity witness for quadratic traces: for all `N ≥ 2`, `Tr(H²) = 2 ≠ 0` on `sl_N(ℂ)`. -/
theorem exists_slFundRep_quadTrace_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    ∃ X : SL N, Matrix.trace (X.val * X.val) = 2 ∧ Matrix.trace (X.val * X.val) ≠ 0 := by
  let d : Fin N → ℂ := fun i => (if i = ⟨0, by omega⟩ then (1 : ℂ) else 0) + (if i = ⟨1, by omega⟩ then (-1 : ℂ) else 0)
  let H : SL N := ⟨Matrix.diagonal d, by change Matrix.trace (Matrix.diagonal d) = 0; simp [d, Matrix.trace_diagonal, Finset.sum_add_distrib]⟩
  have htr : Matrix.trace (H.val * H.val) = 2 := by
    change Matrix.trace (Matrix.diagonal d * Matrix.diagonal d) = 2; rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hsq : ∀ i : Fin N, d i * d i = (if i = ⟨0, by omega⟩ then (1 : ℂ) else 0) + (if i = ⟨1, by omega⟩ then (1 : ℂ) else 0) :=
      fun i => by simp only [d, Fin.ext_iff]; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]; norm_num
  exact ⟨H, htr, by rw [htr]; norm_num⟩

/-- Non-vacuity witness for cubic traces: for all `N ≥ 3`, `A_fund(H,H,H) = -12 ≠ 0` on `sl_N(ℂ)`. -/
theorem exists_slFundRep_cubicTrace_ne_zero {N : ℕ} (hN : 3 ≤ N) :
    ∃ X : SL N, repSymCubicTraceK ℂ (slFundRep N) X X X = -12 ∧ repSymCubicTraceK ℂ (slFundRep N) X X X ≠ 0 := by
  let d : Fin N → ℂ := fun i => (if i = ⟨0, by omega⟩ then (1 : ℂ) else 0) +
    (if i = ⟨1, by omega⟩ then (1 : ℂ) else 0) + (if i = ⟨2, by omega⟩ then (-2 : ℂ) else 0)
  let H : SL N := ⟨Matrix.diagonal d, by
    change Matrix.trace (Matrix.diagonal d) = 0; simp [d, Matrix.trace_diagonal, Finset.sum_add_distrib]; norm_num⟩
  have htr : Matrix.trace (H.val * H.val * H.val) = -6 := by
    change Matrix.trace (Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d) = -6
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hcb : ∀ i : Fin N, d i * d i * d i = (if i = ⟨0, by omega⟩ then (1 : ℂ) else 0) +
        (if i = ⟨1, by omega⟩ then (1 : ℂ) else 0) + (if i = ⟨2, by omega⟩ then (-8 : ℂ) else 0) := fun i => by
      simp only [d, Fin.ext_iff]; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> by_cases h2 : i.1 = 2 <;> (simp [h0, h1, h2]; try norm_num)
    simp_rw [hcb, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]; norm_num
  have hcub : repSymCubicTraceK ℂ (slFundRep N) H H H = -12 := by rw [slFundRep_cubicTrace_eq, htr]; norm_num
  exact ⟨H, hcub, by rw [hcub]; norm_num⟩

/-- **Trace-Level Georgi–Glashow `SU(5)` Anomaly Cancellation (`10 ⊕ 5̄`):** -/
theorem su5_georgi_glashow_trace_cubic_cancels (X Y Z : SL 5) :
    repSymCubicTraceK ℂ (slAntisym2Rep 5) X Y Z + repSymCubicTraceK ℂ (slAntifundRep 5) X Y Z = 0 := by
  rw [(sym2_antisym2_cubicTrace X Y Z).2, slAntifundRep_cubicTrace_eq]; push_cast; ring
/-- **Trace-Level `SU(4)` `Λ²(ℂ⁴) = 6` Anomaly Freedom:** -/
theorem su4_antisym2_trace_cubic_vanishes (X Y Z : SL 4) :
    repSymCubicTraceK ℂ (slAntisym2Rep 4) X Y Z = 0 := by
  rw [(sym2_antisym2_cubicTrace X Y Z).2]; push_cast; ring
/-- **Trace-Level `SU(3)` `Sym²(ℂ³) = 6` Cubic Anomaly (`A(6) = 7`):** -/
theorem su3_sym2_trace_cubic_eq_seven_fund (X Y Z : SL 3) :
    repSymCubicTraceK ℂ (slSym2Rep 3) X Y Z = 7 * repSymCubicTraceK ℂ (slFundRep 3) X Y Z := by
  rw [(sym2_antisym2_cubicTrace X Y Z).1]; push_cast; ring

/-- **Unified `SU(N)` Standard-Representation Bridge Master Theorem (`N ≥ 3`):**
Links `Module.finrank`, `LinearMap.trace`, and `repSymCubicTraceK` of the six concrete `sl_N(ℂ)`
representations (`trivial`, `fund`, `antifund`, `antisym2`, `sym2`, `adjoint`) to `repDim`,
`repDynkinIndex`, and `repCubicAnomaly` of `CertifiedReductiveEnumerator` for all `X, Y, Z`. -/
theorem sun_standard_reps_bridge_master {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    ((Module.finrank ℂ ℂ : ℚ) = repDim (.su N) hwTrivial ∧
     LinearMap.trace ℂ ℂ (slTrivialRep N X * slTrivialRep N Y) = 2 * (repDynkinIndex (.su N) hwTrivial : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (slTrivialRep N) X Y Z = (repCubicAnomaly (.su N) hwTrivial : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    ((Module.finrank ℂ (Fin N → ℂ) : ℚ) = repDim (.su N) hwSUFund ∧
     LinearMap.trace ℂ (Fin N → ℂ) (slFundRep N X * slFundRep N Y) = 2 * (repDynkinIndex (.su N) hwSUFund : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (slFundRep N) X Y Z = (repCubicAnomaly (.su N) hwSUFund : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    ((Module.finrank ℂ (Fin N → ℂ) : ℚ) = repDim (.su N) (hwSUAntifund N) ∧
     LinearMap.trace ℂ (Fin N → ℂ) (slAntifundRep N X * slAntifundRep N Y) = 2 * (repDynkinIndex (.su N) (hwSUAntifund N) : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (slAntifundRep N) X Y Z = (repCubicAnomaly (.su N) (hwSUAntifund N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    ((Module.finrank ℂ (Antisym2Space N) : ℚ) = repDim (.su N) hwSUAntisym2 ∧
     LinearMap.trace ℂ (Antisym2Space N) (slAntisym2Rep N X * slAntisym2Rep N Y) = 2 * (repDynkinIndex (.su N) hwSUAntisym2 : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (slAntisym2Rep N) X Y Z = (repCubicAnomaly (.su N) hwSUAntisym2 : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    ((Module.finrank ℂ (Sym2Space N) : ℚ) = repDim (.su N) hwSUSym2 ∧
     LinearMap.trace ℂ (Sym2Space N) (slSym2Rep N X * slSym2Rep N Y) = 2 * (repDynkinIndex (.su N) hwSUSym2 : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (slSym2Rep N) X Y Z = (repCubicAnomaly (.su N) hwSUSym2 : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    ((Module.finrank ℂ (SL N) : ℚ) = repDim (.su N) (hwSUAdjoint N) ∧
     LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) X * LieAlgebra.ad ℂ (SL N) Y) = 2 * (repDynkinIndex (.su N) (hwSUAdjoint N) : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL N)) X Y Z = (repCubicAnomaly (.su N) (hwSUAdjoint N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) := by
  have h2 : 2 ≤ N := by omega
  obtain ⟨⟨ht1, ht2, ht3⟩, ⟨hf1, hf2, hf3⟩, ⟨haf1, haf2, haf3⟩, ⟨had1, had2, had3⟩, ⟨ha1, ha2, ha3⟩, ⟨hs1, hs2, hs3⟩⟩ := su_standard_invariants hN
  refine ⟨⟨by rw [ht1, Module.finrank_self]; norm_num, by rw [ht2]; simp [slTrivialRep], by rw [ht3]; simp [slTrivialRep, repSymCubicTraceK]⟩,
    ⟨by rw [hf1, Module.finrank_fin_fun], by rw [hf2, slFundRep_quadTrace_eq]; push_cast; ring, by rw [hf3]; norm_num⟩,
    ⟨by rw [haf1, Module.finrank_fin_fun], by rw [haf2, slAntifundRep_quadTrace_eq]; push_cast; ring, by rw [haf3, slAntifundRep_cubicTrace_eq]; norm_num⟩,
    ⟨by rw [ha1, (sym2_antisym2_finrank N).2], by rw [ha2, (sym2_antisym2_quadTrace X Y).2]; push_cast; ring, by rw [ha3, (sym2_antisym2_cubicTrace X Y Z).2]; push_cast; rfl⟩,
    ⟨by rw [hs1, (sym2_antisym2_finrank N).1], by rw [hs2, (sym2_antisym2_quadTrace X Y).1]; push_cast; ring, by rw [hs3, (sym2_antisym2_cubicTrace X Y Z).1]; push_cast; rfl⟩,
    ⟨by rw [had1, (slAdjointRep_finrank h2).2, suWeylDim_adjoint h2], by rw [had2, (slAdjointRep_quadTrace h2 X Y).1]; push_cast; rfl,
     by rw [had3, (slAdjointRep_cubicTrace h2 X Y Z).1]; simp⟩⟩

end
end EverythingIsALie.Lie.SUNRepBridge
