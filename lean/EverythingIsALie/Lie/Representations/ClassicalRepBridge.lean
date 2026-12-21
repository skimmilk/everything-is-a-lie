/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete Classical Orthogonal (`so(n, ℂ)`) & Symplectic (`sp(2k, ℂ)`) Representation-to-Formula Bridge

Constructs concrete Mathlib Lie-algebra representations for the orthogonal family
`soLie n ℂ = LieAlgebra.Orthogonal.so (Fin n) ℂ` (`n : ℕ`) and the symplectic family
`spLie k ℂ = LieAlgebra.Symplectic.sp (Fin k) ℂ` (`k : ℕ`):
vector/adjoint (`soVecRep`, `soAdjRep`) and fundamental/adjoint (`spFundRep`, `spAdjRep`).
Proves all-rank `Module.finrank`, all-rank quadratic Dynkin trace ratios (`n - 2` and `2k + 2`),
all-rank off-Cartan cubic trace vanishing (`repSymCubicTraceK = 0`), calculator bridges
(`SO(5), SO(10), Sp(2), Sp(4)`), and non-vacuity witnesses (`Tr(X²) ≠ 0`).
-/

namespace EverythingIsALie.Lie.ClassicalRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Gauge.CertifiedReductive

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev soLie (n : ℕ) (K : Type*) [CommRing K] := LieAlgebra.Orthogonal.so (Fin n) K
abbrev spLie (k : ℕ) (K : Type*) [CommRing K] := LieAlgebra.Symplectic.sp (Fin k) K
abbrev JMat (k : ℕ) : Mat (Fin k ⊕ Fin k) := Matrix.J (Fin k) ℂ

/-! ### 1. Generic Matrix Trace Calculus & Involution Splitting -/

private lemma toLin'_mul_end {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) :
    Matrix.toLin' (A * B) = Matrix.toLin' A * Matrix.toLin' B := Matrix.toLin'_mul A B
private def subalgStdRep {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LieSubalgebra ℂ (Mat ι)) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (ι → ℂ) where
  toFun X := Matrix.toLin' X.val; map_add' _ _ := map_add _ _ _; map_smul' _ _ := map_smul _ _ _
  map_lie' {X Y} := by
    change Matrix.toLin' (X.val * Y.val - Y.val * X.val) = Matrix.toLin' X.val * Matrix.toLin' Y.val - Matrix.toLin' Y.val * Matrix.toLin' X.val
    rw [map_sub, toLin'_mul_end, toLin'_mul_end]
private lemma subalgStdRep_quadTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LieSubalgebra ℂ (Mat ι)) (X Y : L) :
    LinearMap.trace ℂ (ι → ℂ) (subalgStdRep L X * subalgStdRep L Y) = Matrix.trace (X.val * Y.val) := by
  change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' X.val * Matrix.toLin' Y.val) = _; rw [← toLin'_mul_end, Matrix.trace_toLin'_eq]
private lemma subalgStdRep_cubicTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LieSubalgebra ℂ (Mat ι)) (X Y Z : L) :
    repSymCubicTraceK ℂ (subalgStdRep L) X Y Z = Matrix.trace (X.val * Y.val * Z.val) + Matrix.trace (Y.val * X.val * Z.val) := by
  change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' X.val * Matrix.toLin' Y.val * Matrix.toLin' Z.val +
    Matrix.toLin' Y.val * Matrix.toLin' X.val * Matrix.toLin' Z.val) = _
  rw [map_add, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
private lemma trace_prodMap {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (f : Module.End ℂ U) (g : Module.End ℂ V) :
    LinearMap.trace ℂ (U × V) (LinearMap.prodMap f g) = LinearMap.trace ℂ U f + LinearMap.trace ℂ V g := by
  have hsplit : LinearMap.prodMap f g = (LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V + (LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V :=
    LinearMap.ext fun ⟨_, _⟩ => by simp
  have h1 : LinearMap.trace ℂ (U × V) ((LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V) = LinearMap.trace ℂ U (LinearMap.fst ℂ U V ∘ₗ (LinearMap.inl ℂ U V ∘ₗ f)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) U) (LinearMap.inl ℂ U V ∘ₗ f)) (LinearMap.fst ℂ U V)
  have h2 : LinearMap.trace ℂ (U × V) ((LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V) = LinearMap.trace ℂ V (LinearMap.snd ℂ U V ∘ₗ (LinearMap.inr ℂ U V ∘ₗ g)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) V) (LinearMap.inr ℂ U V ∘ₗ g)) (LinearMap.snd ℂ U V)
  rw [hsplit, map_add, h1, h2]; rfl
private def matEquivFun (ι : Type*) : Mat ι ≃ₗ[ℂ] (ι × ι → ℂ) :=
  ⟨⟨⟨fun M p => M p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
private lemma matEquivFun_symm_single {ι : Type*} [DecidableEq ι] (i j : ι) :
    (matEquivFun ι).symm (Pi.single (i, j) (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
  ext a b; change (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ)) (a, b) = Matrix.single i j (1 : ℂ) a b
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha; subst hb; simp [Matrix.single]
  · subst ha; simp [Matrix.single, hb, eq_comm, Prod.ext_iff]
  · subst hb; simp [Matrix.single, ha, eq_comm, Prod.ext_iff]
  · simp [Matrix.single, ha, hb, eq_comm, Prod.ext_iff]
private lemma trace_mat_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Module.End ℂ (Mat ι)) :
    LinearMap.trace ℂ (Mat ι) F = ∑ i : ι, ∑ j : ι, F (Matrix.single i j 1) i j := by
  rw [← LinearMap.trace_conj' F (matEquivFun ι), LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ι × ι)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (matEquivFun ι (F ((matEquivFun ι).symm (Pi.single (i, j) (1 : ℂ))))) (i, j) = _; rw [matEquivFun_symm_single]; rfl

/-- Left-right matrix multiplication `M ↦ A M B`, transpose `M ↦ Mᵀ`, and commutator `M ↦ X M - M X`. -/
def lrMap {ι : Type*} [Fintype ι] (A B : Mat ι) : Module.End ℂ (Mat ι) :=
  ⟨⟨fun M => A * M * B, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩
def transMap (ι : Type*) : Module.End ℂ (Mat ι) :=
  ⟨⟨fun M => Mᵀ, fun _ _ => Matrix.transpose_add _ _⟩, fun _ _ => Matrix.transpose_smul _ _⟩
def adMatOp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Mat ι) : Module.End ℂ (Mat ι) := lrMap X 1 - lrMap 1 X

private lemma lrMap_mul {ι : Type*} [Fintype ι] (A₁ B₁ A₂ B₂ : Mat ι) :
    lrMap A₁ B₁ * lrMap A₂ B₂ = lrMap (A₁ * A₂) (B₂ * B₁) := LinearMap.ext fun _ => by simp [lrMap, Matrix.mul_assoc]
private lemma lrMap_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (i j a b : ι) :
    lrMap A B (Matrix.single i j (1 : ℂ)) a b = A a i * B j b := by
  change ((A * Matrix.single i j (1 : ℂ)) * B) a b = A a i * B j b; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro k _ hkj; rw [Finset.sum_eq_zero fun l _ => by simp [hkj.symm], zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem trace_lrMap {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) :
    LinearMap.trace ℂ (Mat ι) (lrMap A B) = Matrix.trace A * Matrix.trace B := by
  rw [trace_mat_eq_sum]; simp_rw [lrMap_single_apply, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
theorem trace_transMap_mul_lrMap {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) :
    LinearMap.trace ℂ (Mat ι) (transMap ι * lrMap A B) = Matrix.trace (A * Bᵀ) := by
  rw [trace_mat_eq_sum]
  have h : ∀ i j : ι, (transMap ι * lrMap A B) (Matrix.single i j 1) i j = A j i * Bᵀ i j := fun i j => lrMap_single_apply A B i j j i
  simp_rw [h]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]
theorem trace_lrMap_mul_transMap {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Mat ι) :
    LinearMap.trace ℂ (Mat ι) (lrMap A B * transMap ι) = Matrix.trace (A * Bᵀ) := by rw [LinearMap.trace_mul_comm, trace_transMap_mul_lrMap]

private lemma adMatOp_mul_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Mat ι) :
    adMatOp X * adMatOp Y = lrMap (X * Y) 1 - lrMap X Y - lrMap Y X + lrMap 1 (Y * X) := by
  simp only [adMatOp, sub_mul, mul_sub, lrMap_mul, Matrix.mul_one, Matrix.one_mul]; abel
private lemma trace_adMatOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Mat ι} (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    LinearMap.trace ℂ (Mat ι) (adMatOp X * adMatOp Y) = 2 * (Fintype.card ι : ℂ) * Matrix.trace (X * Y) := by
  rw [adMatOp_mul_expand]; simp only [map_add, map_sub, trace_lrMap, Matrix.trace_one, hX, hY, Matrix.trace_mul_comm Y X]; ring

/-- `+1`- and `-1`-eigenspaces of a linear involution `τ` on `Mat ι`. -/
def invPlus {ι : Type*} (τ : Module.End ℂ (Mat ι)) : Submodule ℂ (Mat ι) where
  carrier := { M | τ M = M }; zero_mem' := map_zero τ
  add_mem' {A B} hA hB := by change τ (A + B) = A + B; rw [map_add, hA, hB]
  smul_mem' c {A} hA := by change τ (c • A) = c • A; rw [map_smul, hA]
def invMinus {ι : Type*} (τ : Module.End ℂ (Mat ι)) : Submodule ℂ (Mat ι) where
  carrier := { M | τ M = -M }; zero_mem' := by change τ 0 = -0; simp
  add_mem' {A B} hA hB := by change τ (A + B) = -(A + B); rw [map_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by change τ (c • A) = -(c • A); rw [map_smul, hA, smul_neg]

/-- Direct-sum splitting `Mat ι ≃ₗ[ℂ] invPlus τ × invMinus τ` for any linear involution `τ`. -/
def matInvEquiv {ι : Type*} (τ : Module.End ℂ (Mat ι)) (hτ : ∀ M, τ (τ M) = M) :
    Mat ι ≃ₗ[ℂ] invPlus τ × invMinus τ where
  toFun M :=
    (⟨(2 : ℂ)⁻¹ • (M + τ M), by change τ ((2 : ℂ)⁻¹ • (M + τ M)) = _; rw [map_smul, map_add, hτ, add_comm]⟩,
     ⟨(2 : ℂ)⁻¹ • (M - τ M), by change τ ((2 : ℂ)⁻¹ • (M - τ M)) = _; rw [map_smul, map_sub, hτ, ← smul_neg, neg_sub]⟩)
  invFun p := p.1.1 + p.2.1
  map_add' _ _ := by ext i j <;> simp [map_add, smul_add] <;> ring
  map_smul' _ _ := by ext i j <;> simp [map_smul, smul_smul, mul_comm] <;> ring
  left_inv M := by ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  right_inv := fun ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ => by
    change τ P = P at hP; change τ Q = -Q at hQ; ext i j
    · change ((2 : ℂ)⁻¹ • (P + Q + τ (P + Q))) i j = P i j; rw [map_add, hP, hQ]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring
    · change ((2 : ℂ)⁻¹ • (P + Q - τ (P + Q))) i j = Q i j; rw [map_add, hP, hQ]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring

private lemma trace_inv_split {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Module.End ℂ (Mat ι)) (hτ : ∀ M, τ (τ M) = M)
    (F : Module.End ℂ (Mat ι)) (Fp : Module.End ℂ (invPlus τ)) (Fm : Module.End ℂ (invMinus τ))
    (hp : ∀ u : invPlus τ, F u.1 = (Fp u).1) (hm : ∀ v : invMinus τ, F v.1 = (Fm v).1) :
    LinearMap.trace ℂ (invPlus τ) Fp = (LinearMap.trace ℂ (Mat ι) F + LinearMap.trace ℂ (Mat ι) (τ * F)) / 2 ∧
    LinearMap.trace ℂ (invMinus τ) Fm = (LinearMap.trace ℂ (Mat ι) F - LinearMap.trace ℂ (Mat ι) (τ * F)) / 2 := by
  have hconj1 : (matInvEquiv τ hτ).conj F = LinearMap.prodMap Fp Fm := LinearMap.ext fun ⟨u, v⟩ => by
    change matInvEquiv τ hτ (F (u.1 + v.1)) = (Fp u, Fm v); rw [map_add, hp u, hm v]; exact (matInvEquiv τ hτ).right_inv (Fp u, Fm v)
  have hconj2 : (matInvEquiv τ hτ).conj (τ * F) = LinearMap.prodMap Fp (-Fm) := LinearMap.ext fun ⟨u, v⟩ => by
    change matInvEquiv τ hτ (τ (F (u.1 + v.1))) = (Fp u, -Fm v); rw [map_add, hp u, hm v, map_add, (Fp u).2, (Fm v).2]; exact (matInvEquiv τ hτ).right_inv (Fp u, -Fm v)
  have ht1 : LinearMap.trace ℂ (Mat ι) F = LinearMap.trace ℂ (invPlus τ) Fp + LinearMap.trace ℂ (invMinus τ) Fm := by
    rw [← LinearMap.trace_conj' F (matInvEquiv τ hτ), hconj1, trace_prodMap]
  have ht2 : LinearMap.trace ℂ (Mat ι) (τ * F) = LinearMap.trace ℂ (invPlus τ) Fp - LinearMap.trace ℂ (invMinus τ) Fm := by
    rw [← LinearMap.trace_conj' (τ * F) (matInvEquiv τ hτ), hconj2, trace_prodMap, map_neg (LinearMap.trace ℂ (invMinus τ)) Fm, sub_eq_add_neg]
  exact ⟨by linear_combination -(ht1 + ht2) / 2, by linear_combination -(ht1 - ht2) / 2⟩

private lemma trace_ad_of_inv_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Module.End ℂ (Mat ι)) (hτ : ∀ M, τ (τ M) = M)
    (L : LieSubalgebra ℂ (Mat ι)) (X Y : L)
    (hX : ∀ M, τ (adMatOp X.val M) = adMatOp X.val (τ M)) (hY : ∀ M, τ (adMatOp Y.val M) = adMatOp Y.val (τ M)) :
    (∀ e : L ≃ₗ[ℂ] invPlus τ, (∀ Z : L, (e Z).1 = Z.val) →
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L X * LieAlgebra.ad ℂ L Y) =
        (LinearMap.trace ℂ (Mat ι) (adMatOp X.val * adMatOp Y.val) + LinearMap.trace ℂ (Mat ι) (τ * (adMatOp X.val * adMatOp Y.val))) / 2) ∧
    (∀ e : L ≃ₗ[ℂ] invMinus τ, (∀ Z : L, (e Z).1 = Z.val) →
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L X * LieAlgebra.ad ℂ L Y) =
        (LinearMap.trace ℂ (Mat ι) (adMatOp X.val * adMatOp Y.val) - LinearMap.trace ℂ (Mat ι) (τ * (adMatOp X.val * adMatOp Y.val))) / 2) := by
  let F : Module.End ℂ (Mat ι) := adMatOp X.val * adMatOp Y.val
  have hF : ∀ M, τ (F M) = F (τ M) := fun M => by change τ (adMatOp X.val (adMatOp Y.val M)) = _; rw [hX, hY]; rfl
  let Fp : Module.End ℂ (invPlus τ) := LinearMap.restrict F fun M hM => by change τ (F M) = F M; rw [hF, hM]
  let Fm : Module.End ℂ (invMinus τ) := LinearMap.restrict F fun M hM => by change τ (F M) = -F M; rw [hF, hM, map_neg]
  have hsp := trace_inv_split τ hτ F Fp Fm (fun _ => rfl) (fun _ => rfl)
  have hact : ∀ (S : Submodule ℂ (Mat ι)) (e : L ≃ₗ[ℂ] S) (he : ∀ Z : L, (e Z).1 = Z.val) (FS : Module.End ℂ S),
      (∀ u : S, (FS u).1 = F u.1) → e.conj (LieAlgebra.ad ℂ L X * LieAlgebra.ad ℂ L Y) = FS := fun S e he FS hFS => by
    apply LinearMap.ext; rintro ⟨M, hM⟩; apply Subtype.ext
    have hs : (e.symm ⟨M, hM⟩).val = M := by rw [← he, e.apply_symm_apply]
    rw [LinearEquiv.conj_apply]; change (e (LieAlgebra.ad ℂ L X (LieAlgebra.ad ℂ L Y (e.symm ⟨M, hM⟩)))).1 = _; rw [he, hFS]
    change X.val * (Y.val * (e.symm ⟨M, hM⟩).val - (e.symm ⟨M, hM⟩).val * Y.val) - (Y.val * (e.symm ⟨M, hM⟩).val - (e.symm ⟨M, hM⟩).val * Y.val) * X.val =
      X.val * (Y.val * M * 1 - 1 * M * Y.val) * 1 - 1 * (Y.val * M * 1 - 1 * M * Y.val) * X.val; rw [hs]; simp
  exact ⟨fun e he => by rw [← LinearMap.trace_conj' _ e, hact _ e he Fp (fun _ => rfl), hsp.1],
    fun e he => by rw [← LinearMap.trace_conj' _ e, hact _ e he Fm (fun _ => rfl), hsp.2]⟩

private lemma trace_eq_zero_of_invPlus_invMinus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Module.End ℂ (Mat ι)) (hsym : ∀ A B : Mat ι, Matrix.trace (A * τ B) = Matrix.trace (τ A * B))
    {A B : Mat ι} (hA : τ A = A) (hB : τ B = -B) : Matrix.trace (A * B) = 0 := by
  have h : Matrix.trace (A * B) = -Matrix.trace (A * B) := by
    calc Matrix.trace (A * B) = Matrix.trace (τ A * B) := by rw [hA]
      _ = Matrix.trace (A * τ B) := (hsym A B).symm
      _ = -Matrix.trace (A * B) := by rw [hB, Matrix.mul_neg, Matrix.trace_neg]
  linear_combination h / 2
private lemma trace_mul_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Mat ι) (i j : ι) :
    Matrix.trace (A * Matrix.single j i (1 : ℂ)) = A i j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hterm : ∀ k : ι, (A * Matrix.single j i (1 : ℂ)) k k = if k = i then A i j else 0 := fun k => by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj.symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [if_neg hki]; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
  simp_rw [hterm]; simp
private def subalgTraceBilin {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LieSubalgebra ℂ (Mat ι)) : LinearMap.BilinForm ℂ L :=
  LinearMap.mk₂ ℂ (fun X Y : L => Matrix.trace (X.val * Y.val))
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) (fun _ _ _ => by simp)
private lemma subalgTraceBilin_ad_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LieSubalgebra ℂ (Mat ι)) (X U V : L) :
    subalgTraceBilin L (LieAlgebra.ad ℂ L X U) V + subalgTraceBilin L U (LieAlgebra.ad ℂ L X V) = 0 := by
  change Matrix.trace ((X.val * U.val - U.val * X.val) * V.val) + Matrix.trace (U.val * (X.val * V.val - V.val * X.val)) = 0
  rw [← Matrix.trace_add, show (X.val * U.val - U.val * X.val) * V.val + U.val * (X.val * V.val - V.val * X.val) =
      X.val * (U.val * V.val) - (U.val * V.val) * X.val by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
    Matrix.trace_sub, Matrix.trace_mul_comm X.val (U.val * V.val), sub_self]
private lemma subalgTraceBilin_nondegenerate_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Module.End ℂ (Mat ι)) (hτ : ∀ M, τ (τ M) = M) (hsym : ∀ A B : Mat ι, Matrix.trace (A * τ B) = Matrix.trace (τ A * B))
    (L : LieSubalgebra ℂ (Mat ι)) (hL : (∀ M, M ∈ L ↔ τ M = M) ∨ (∀ M, M ∈ L ↔ τ M = -M)) :
    (subalgTraceBilin L).Nondegenerate := by
  have hsep : ∀ U : L, (∀ V : L, Matrix.trace (U.val * V.val) = 0) → U = 0 := fun U hU => Subtype.ext <| by
    ext i j
    have hAll : ∀ M : Mat ι, Matrix.trace (U.val * M) = 0 := fun M => by
      let p := matInvEquiv τ hτ M
      rw [← (matInvEquiv τ hτ).left_inv M]; change Matrix.trace (U.val * (p.1.1 + p.2.1)) = 0; rw [Matrix.mul_add, Matrix.trace_add]
      rcases hL with hP | hM
      · rw [hU ⟨p.1.1, (hP _).mpr p.1.2⟩, trace_eq_zero_of_invPlus_invMinus τ hsym ((hP _).mp U.2) p.2.2, add_zero]
      · rw [Matrix.trace_mul_comm U.val p.1.1, trace_eq_zero_of_invPlus_invMinus τ hsym p.1.2 ((hM _).mp U.2), hU ⟨p.2.1, (hM _).mpr p.2.2⟩, add_zero]
    simpa [trace_mul_single_eq] using hAll (Matrix.single j i 1)
  exact ⟨hsep, fun U hU => hsep U fun V => by rw [Matrix.trace_mul_comm]; exact hU V⟩

/-! ### 2. Orthogonal Family `so(n, ℂ)`: Vector & Adjoint Representations (All `n`) -/

/-- The defining `n`-dimensional vector representation `X ↦ X` and adjoint representation `X ↦ ad_X` of `so(n, ℂ)`. -/
def soVecRep (n : ℕ) : soLie n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) := subalgStdRep (soLie n ℂ)
def soAdjRep (n : ℕ) : soLie n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (soLie n ℂ) := LieAlgebra.ad ℂ (soLie n ℂ)
lemma soVecRep_apply {n : ℕ} (X : soLie n ℂ) (v : Fin n → ℂ) : soVecRep n X v = X.val.mulVec v := rfl
lemma soAdjRep_apply {n : ℕ} (X Y : soLie n ℂ) : (soAdjRep n X Y).val = X.val * Y.val - Y.val * X.val := rfl
lemma soLie_transpose_eq {n : ℕ} (X : soLie n ℂ) : X.valᵀ = -X.val := (Orthogonal.mem_so (Fin n) ℂ X.val).mp X.property
lemma soLie_trace_zero {n : ℕ} (X : soLie n ℂ) : Matrix.trace X.val = 0 := by
  have h : Matrix.trace X.val = -Matrix.trace X.val := by
    calc Matrix.trace X.val = Matrix.trace X.valᵀ := (Matrix.trace_transpose X.val).symm
      _ = -Matrix.trace X.val := by rw [soLie_transpose_eq, Matrix.trace_neg]
  linear_combination h / 2
private lemma transMap_invol (n : ℕ) (M : Mat (Fin n)) : transMap (Fin n) (transMap (Fin n) M) = M := Matrix.transpose_transpose M
private def soLieEquivInvMinus (n : ℕ) : soLie n ℂ ≃ₗ[ℂ] invMinus (transMap (Fin n)) where
  toFun X := ⟨X.val, soLie_transpose_eq X⟩; invFun X := ⟨X.val, (Orthogonal.mem_so (Fin n) ℂ X.val).mpr X.property⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
private lemma transMap_adMatOp_comm {n : ℕ} (X : soLie n ℂ) (M : Mat (Fin n)) :
    transMap (Fin n) (adMatOp X.val M) = adMatOp X.val (transMap (Fin n) M) := by
  change (X.val * M * 1 - 1 * M * X.val)ᵀ = X.val * Mᵀ * 1 - 1 * Mᵀ * X.val
  rw [Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, soLie_transpose_eq X]; simp [sub_eq_add_neg, add_comm]

theorem finrank_soVecRep (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
theorem finrank_soLie_rat (n : ℕ) : (Module.finrank ℂ (soLie n ℂ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have hsp := trace_inv_split (transMap (Fin n)) (transMap_invol n) (1 : Module.End ℂ (Mat (Fin n))) 1 1 (fun _ => rfl) (fun _ => rfl)
  have h1eq : (1 : Module.End ℂ (Mat (Fin n))) = lrMap (1 : Mat (Fin n)) 1 := LinearMap.ext fun _ => by simp [lrMap]
  have h1 : LinearMap.trace ℂ (Mat (Fin n)) (1 : Module.End ℂ (Mat (Fin n))) = (n : ℂ) ^ 2 := by rw [h1eq, trace_lrMap, Matrix.trace_one, Fintype.card_fin]; ring
  have h2 : LinearMap.trace ℂ (Mat (Fin n)) (transMap (Fin n) * 1) = (n : ℂ) := by
    rw [h1eq, trace_transMap_mul_lrMap, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  have hC : (Module.finrank ℂ (soLie n ℂ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
    rw [(soLieEquivInvMinus n).finrank_eq]; have h := hsp.2; change LinearMap.trace ℂ _ LinearMap.id = _ at h; rw [LinearMap.trace_id, h1, h2] at h; linear_combination h
  exact Rat.cast_injective (α := ℂ) (by push_cast; exact hC)
theorem finrank_soLie (n : ℕ) : Module.finrank ℂ (soLie n ℂ) = n * (n - 1) / 2 := by
  have hq := finrank_soLie_rat n
  cases n with
  | zero => simp at hq; exact hq
  | succ m =>
    have hdiv : 2 ∣ (m + 1) * m := by rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> [exact ⟨(2 * r + 1) * r, by ring⟩; exact ⟨(r + 1) * (2 * r + 1), by ring⟩]
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hdiv
    have hnat : 2 * Module.finrank ℂ (soLie (m + 1) ℂ) = (m + 1) * m := by
      exact_mod_cast (show (2 : ℚ) * (Module.finrank ℂ (soLie (m + 1) ℂ) : ℚ) = ((m + 1) * m : ℕ) by push_cast at hq ⊢; linarith)
    simp only [Nat.add_sub_cancel]; omega
theorem finrank_soLie_eq_choose (n : ℕ) : Module.finrank ℂ (soLie n ℂ) = Nat.choose n 2 := by rw [finrank_soLie, Nat.choose_two_right]
theorem finrank_soLie_eq_dimAlgOf (n : ℕ) : (Module.finrank ℂ (soLie n ℂ) : ℚ) = dimAlgOf (.so n) := finrank_soLie_rat n
theorem soVecRep_quadTrace_eq {n : ℕ} (X Y : soLie n ℂ) :
    LinearMap.trace ℂ (Fin n → ℂ) (soVecRep n X * soVecRep n Y) = Matrix.trace (X.val * Y.val) := subalgStdRep_quadTrace _ X Y

/-- **All-Rank Orthogonal Quadratic Dynkin Trace Identity:** `Tr_{so(n)}(ad_X ad_Y) = (n - 2) · Tr_{ℂ^n}(X Y)`. -/
theorem so_adj_trace_eq_mul_vec_trace {n : ℕ} (X Y : soLie n ℂ) :
    LinearMap.trace ℂ (soLie n ℂ) (soAdjRep n X * soAdjRep n Y) = ((n : ℂ) - 2) * Matrix.trace (X.val * Y.val) := by
  have hsp := (trace_ad_of_inv_comm (transMap (Fin n)) (transMap_invol n) (soLie n ℂ) X Y
    (transMap_adMatOp_comm X) (transMap_adMatOp_comm Y)).2 (soLieEquivInvMinus n) (fun _ => rfl)
  have ht1 : LinearMap.trace ℂ (Mat (Fin n)) (adMatOp X.val * adMatOp Y.val) = 2 * (n : ℂ) * Matrix.trace (X.val * Y.val) := by
    simpa [Fintype.card_fin] using trace_adMatOp_mul (soLie_trace_zero X) (soLie_trace_zero Y)
  have ht2 : LinearMap.trace ℂ (Mat (Fin n)) (transMap (Fin n) * (adMatOp X.val * adMatOp Y.val)) = 4 * Matrix.trace (X.val * Y.val) := by
    rw [adMatOp_mul_expand, mul_add, mul_sub, mul_sub, map_add, map_sub, map_sub,
      trace_transMap_mul_lrMap, trace_transMap_mul_lrMap, trace_transMap_mul_lrMap, trace_transMap_mul_lrMap,
      Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul, soLie_transpose_eq X, soLie_transpose_eq Y,
      Matrix.mul_neg, Matrix.mul_neg, neg_mul_neg, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm Y.val X.val]; ring
  change LinearMap.trace ℂ (soLie n ℂ) (LieAlgebra.ad ℂ (soLie n ℂ) X * LieAlgebra.ad ℂ (soLie n ℂ) Y) = _; rw [hsp, ht1, ht2]; ring

theorem so_adj_trace_eq_mul_soVecRep_trace {n : ℕ} (X Y : soLie n ℂ) :
    LinearMap.trace ℂ (soLie n ℂ) (soAdjRep n X * soAdjRep n Y) = ((n : ℂ) - 2) * LinearMap.trace ℂ (Fin n → ℂ) (soVecRep n X * soVecRep n Y) := by
  rw [soVecRep_quadTrace_eq, so_adj_trace_eq_mul_vec_trace]

/-- **All-Rank Orthogonal Vector & Adjoint Cubic Vanishing:** `repSymCubicTraceK = 0`. -/
theorem so_vec_symCubicTrace_eq_zero {n : ℕ} (X Y Z : soLie n ℂ) : repSymCubicTraceK ℂ (soVecRep n) X Y Z = 0 := by
  rw [soVecRep, subalgStdRep_cubicTrace]
  have h : Matrix.trace (X.val * Y.val * Z.val) = -Matrix.trace (Y.val * X.val * Z.val) := by
    calc Matrix.trace (X.val * Y.val * Z.val) = Matrix.trace ((X.val * Y.val * Z.val)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace ((-Z.val) * ((-Y.val) * (-X.val))) := by rw [Matrix.transpose_mul, Matrix.transpose_mul, soLie_transpose_eq, soLie_transpose_eq, soLie_transpose_eq]
      _ = -Matrix.trace (Y.val * X.val * Z.val) := by simp [Matrix.trace_mul_comm Z.val (Y.val * X.val)]
  rw [h, neg_add_cancel]

theorem so_adj_symCubicTrace_eq_zero {n : ℕ} (X Y Z : soLie n ℂ) : repSymCubicTraceK ℂ (soAdjRep n) X Y Z = 0 :=
  (repSymCubicTraceK_eq_zero_of_invariant_bilin (soAdjRep n) (subalgTraceBilin (soLie n ℂ))
    (subalgTraceBilin_nondegenerate_of_inv (transMap (Fin n)) (transMap_invol n)
      (fun A B => by change Matrix.trace (A * Bᵀ) = Matrix.trace (Aᵀ * B); rw [← Matrix.trace_transpose (A * Bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm])
      (soLie n ℂ) (Or.inr fun M => Orthogonal.mem_so (Fin n) ℂ M))
    (subalgTraceBilin_ad_inv (soLie n ℂ))).1 X Y Z

/-! ### 3. Symplectic Family `sp(2k, ℂ)`: Fundamental & Adjoint Representations (All `k`) -/

/-- The defining `2k`-dimensional fundamental representation `X ↦ X` and adjoint representation `X ↦ ad_X` of `sp(2k, ℂ)`. -/
def spFundRep (k : ℕ) : spLie k ℂ →ₗ⁅ℂ⁆ Module.End ℂ ((Fin k ⊕ Fin k) → ℂ) := subalgStdRep (spLie k ℂ)
def spAdjRep (k : ℕ) : spLie k ℂ →ₗ⁅ℂ⁆ Module.End ℂ (spLie k ℂ) := LieAlgebra.ad ℂ (spLie k ℂ)
lemma spFundRep_apply {k : ℕ} (X : spLie k ℂ) (v : Fin k ⊕ Fin k → ℂ) : spFundRep k X v = X.val.mulVec v := rfl
lemma spAdjRep_apply {k : ℕ} (X Y : spLie k ℂ) : (spAdjRep k X Y).val = X.val * Y.val - Y.val * X.val := rfl
lemma JMat_transpose (k : ℕ) : (JMat k)ᵀ = -JMat k := Matrix.J_transpose (Fin k) ℂ
lemma JMat_sq (k : ℕ) : JMat k * JMat k = -1 := Matrix.J_squared (Fin k) ℂ
lemma mem_spLie_iff {k : ℕ} (A : Mat (Fin k ⊕ Fin k)) : A ∈ spLie k ℂ ↔ Aᵀ * JMat k + JMat k * A = 0 := by
  change A ∈ skewAdjointMatricesLieSubalgebra (JMat k) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
/-- Symplectic involution `M ↦ J * Mᵀ * J` on `Mat (Fin k ⊕ Fin k)`. -/
def spInvOp (k : ℕ) : Module.End ℂ (Mat (Fin k ⊕ Fin k)) := lrMap (JMat k) (JMat k) * transMap (Fin k ⊕ Fin k)
private lemma spInvOp_apply {k : ℕ} (M : Mat (Fin k ⊕ Fin k)) : spInvOp k M = JMat k * Mᵀ * JMat k := rfl
private lemma spInvOp_invol (k : ℕ) (M : Mat (Fin k ⊕ Fin k)) : spInvOp k (spInvOp k M) = M := by
  rw [spInvOp_apply, spInvOp_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, JMat_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc JMat k * (JMat k * (M * JMat k)) * JMat k = (JMat k * JMat k) * M * (JMat k * JMat k) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [JMat_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]
lemma mem_spLie_iff_spInv {k : ℕ} (A : Mat (Fin k ⊕ Fin k)) : A ∈ spLie k ℂ ↔ spInvOp k A = A := by
  rw [mem_spLie_iff, spInvOp_apply]; constructor
  · intro h
    calc JMat k * Aᵀ * JMat k = -((JMat k * JMat k) * A) := by rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h, Matrix.mul_neg, Matrix.mul_assoc]
      _ = A := by rw [JMat_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  · intro h
    have h1 : -(Aᵀ * JMat k) = JMat k * A := by
      calc -(Aᵀ * JMat k) = JMat k * (JMat k * Aᵀ * JMat k) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, JMat_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul]
        _ = JMat k * A := by rw [h]
    rw [← h1, add_neg_cancel]
lemma spLie_inv_eq {k : ℕ} (X : spLie k ℂ) : JMat k * X.valᵀ * JMat k = X.val := (mem_spLie_iff_spInv X.val).mp X.property
lemma spLie_transpose_eq {k : ℕ} (X : spLie k ℂ) : X.valᵀ = JMat k * X.val * JMat k := by
  have h := congrArg Matrix.transpose (spLie_inv_eq X)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, JMat_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h
  rw [← Matrix.mul_assoc] at h; exact h.symm
lemma spLie_trace_zero {k : ℕ} (X : spLie k ℂ) : Matrix.trace X.val = 0 := by
  have h : Matrix.trace X.val = -Matrix.trace X.val := by
    calc Matrix.trace X.val = Matrix.trace (JMat k * X.val * JMat k) := by rw [← Matrix.trace_transpose, spLie_transpose_eq]
      _ = Matrix.trace (X.val * (JMat k * JMat k)) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm (JMat k), ← Matrix.mul_assoc]
      _ = -Matrix.trace X.val := by rw [JMat_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  linear_combination h / 2
private def spLieEquivInvPlus (k : ℕ) : spLie k ℂ ≃ₗ[ℂ] invPlus (spInvOp k) where
  toFun X := ⟨X.val, (mem_spLie_iff_spInv X.val).mp X.property⟩; invFun X := ⟨X.val, (mem_spLie_iff_spInv X.val).mpr X.property⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private lemma spInvOp_adMatOp_comm {k : ℕ} (X : spLie k ℂ) (M : Mat (Fin k ⊕ Fin k)) :
    spInvOp k (adMatOp X.val M) = adMatOp X.val (spInvOp k M) := by
  have hXJ : X.valᵀ * JMat k = -(JMat k * X.val) := eq_neg_of_add_eq_zero_left ((mem_spLie_iff X.val).mp X.property)
  have hJX : JMat k * X.valᵀ = -(X.val * JMat k) := by
    calc JMat k * X.valᵀ = (JMat k * JMat k) * X.val * JMat k := by rw [spLie_transpose_eq]; simp only [Matrix.mul_assoc]
      _ = -(X.val * JMat k) := by rw [JMat_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul]
  change JMat k * (X.val * M * 1 - 1 * M * X.val)ᵀ * JMat k = X.val * (JMat k * Mᵀ * JMat k) * 1 - 1 * (JMat k * Mᵀ * JMat k) * X.val
  rw [Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
  have t1 : JMat k * (Mᵀ * X.valᵀ) * JMat k = -(JMat k * Mᵀ * JMat k * X.val) := by
    calc JMat k * (Mᵀ * X.valᵀ) * JMat k = JMat k * Mᵀ * (X.valᵀ * JMat k) := by simp only [Matrix.mul_assoc]
      _ = -(JMat k * Mᵀ * JMat k * X.val) := by rw [hXJ]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have t2 : JMat k * (X.valᵀ * Mᵀ) * JMat k = -(X.val * (JMat k * Mᵀ * JMat k)) := by
    rw [← Matrix.mul_assoc (JMat k) X.valᵀ, hJX]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [t1, t2]; abel

private lemma trace_spInvOp_mul_lrMap {k : ℕ} (A B : Mat (Fin k ⊕ Fin k)) :
    LinearMap.trace ℂ (Mat (Fin k ⊕ Fin k)) (spInvOp k * lrMap A B) = -Matrix.trace (JMat k * Bᵀ * JMat k * A) := by
  have heq : spInvOp k * lrMap A B = lrMap (JMat k * Bᵀ) (Aᵀ * JMat k) * transMap (Fin k ⊕ Fin k) :=
    LinearMap.ext fun M => by change JMat k * (A * M * B)ᵀ * JMat k = (JMat k * Bᵀ) * Mᵀ * (Aᵀ * JMat k); simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq, trace_lrMap_mul_transMap, Matrix.transpose_mul, Matrix.transpose_transpose, JMat_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]; simp only [Matrix.mul_assoc]

theorem finrank_spFundRep (k : ℕ) : Module.finrank ℂ ((Fin k ⊕ Fin k) → ℂ) = 2 * k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]; omega
theorem finrank_spLie (k : ℕ) : Module.finrank ℂ (spLie k ℂ) = k * (2 * k + 1) := by
  have hsp := trace_inv_split (spInvOp k) (spInvOp_invol k) (1 : Module.End ℂ (Mat (Fin k ⊕ Fin k))) 1 1 (fun _ => rfl) (fun _ => rfl)
  have h1eq : (1 : Module.End ℂ (Mat (Fin k ⊕ Fin k))) = lrMap (1 : Mat (Fin k ⊕ Fin k)) 1 := LinearMap.ext fun _ => by simp [lrMap]
  have hcard : (Fintype.card (Fin k ⊕ Fin k) : ℂ) = 2 * (k : ℂ) := by rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have h1 : LinearMap.trace ℂ (Mat (Fin k ⊕ Fin k)) (1 : Module.End ℂ (Mat (Fin k ⊕ Fin k))) = (2 * (k : ℂ)) ^ 2 := by rw [h1eq, trace_lrMap, Matrix.trace_one, hcard]; ring
  have h2 : LinearMap.trace ℂ (Mat (Fin k ⊕ Fin k)) (spInvOp k * 1) = 2 * (k : ℂ) := by
    rw [h1eq, trace_spInvOp_mul_lrMap, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, JMat_sq, Matrix.trace_neg, neg_neg, Matrix.trace_one, hcard]
  have hC : (Module.finrank ℂ (spLie k ℂ) : ℂ) = ((k * (2 * k + 1) : ℕ) : ℂ) := by
    rw [(spLieEquivInvPlus k).finrank_eq]; have h := hsp.1; change LinearMap.trace ℂ _ LinearMap.id = _ at h; rw [LinearMap.trace_id, h1, h2] at h; push_cast; linear_combination h
  exact Nat.cast_injective hC
theorem finrank_spLie_eq_dimAlgOf (k : ℕ) : (Module.finrank ℂ (spLie k ℂ) : ℚ) = dimAlgOf (.sp k) := by rw [finrank_spLie]; simp only [dimAlgOf]; push_cast; rfl
theorem spFundRep_quadTrace_eq {k : ℕ} (X Y : spLie k ℂ) :
    LinearMap.trace ℂ ((Fin k ⊕ Fin k) → ℂ) (spFundRep k X * spFundRep k Y) = Matrix.trace (X.val * Y.val) := subalgStdRep_quadTrace _ X Y

/-- **All-Rank Symplectic Quadratic Dynkin Trace Identity:** `Tr_{sp(2k)}(ad_X ad_Y) = (2k + 2) · Tr_{ℂ^{2k}}(X Y)`. -/
theorem sp_adj_trace_eq_mul_fund_trace {k : ℕ} (X Y : spLie k ℂ) :
    LinearMap.trace ℂ (spLie k ℂ) (spAdjRep k X * spAdjRep k Y) = (2 * (k : ℂ) + 2) * Matrix.trace (X.val * Y.val) := by
  have hsp := (trace_ad_of_inv_comm (spInvOp k) (spInvOp_invol k) (spLie k ℂ) X Y
    (spInvOp_adMatOp_comm X) (spInvOp_adMatOp_comm Y)).1 (spLieEquivInvPlus k) (fun _ => rfl)
  have hcard : (Fintype.card (Fin k ⊕ Fin k) : ℂ) = 2 * (k : ℂ) := by rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have ht1 : LinearMap.trace ℂ (Mat (Fin k ⊕ Fin k)) (adMatOp X.val * adMatOp Y.val) = 4 * (k : ℂ) * Matrix.trace (X.val * Y.val) := by
    have h := trace_adMatOp_mul (spLie_trace_zero X) (spLie_trace_zero Y); rw [hcard] at h; rw [h]; ring
  have hYX : JMat k * (Y.val * X.val)ᵀ * JMat k = -(X.val * Y.val) := by
    calc JMat k * (Y.val * X.val)ᵀ * JMat k = (JMat k * JMat k) * X.val * (JMat k * JMat k) * Y.val * (JMat k * JMat k) := by
            rw [Matrix.transpose_mul, spLie_transpose_eq X, spLie_transpose_eq Y]; simp only [Matrix.mul_assoc]
      _ = -(X.val * Y.val) := by rw [JMat_sq]; simp
  have ht2 : LinearMap.trace ℂ (Mat (Fin k ⊕ Fin k)) (spInvOp k * (adMatOp X.val * adMatOp Y.val)) = 4 * Matrix.trace (X.val * Y.val) := by
    rw [adMatOp_mul_expand, mul_add, mul_sub, mul_sub, map_add, map_sub, map_sub,
      trace_spInvOp_mul_lrMap, trace_spInvOp_mul_lrMap, trace_spInvOp_mul_lrMap, trace_spInvOp_mul_lrMap,
      Matrix.transpose_one, Matrix.mul_one, JMat_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg,
      spLie_inv_eq Y, spLie_inv_eq X, hYX, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_mul_comm Y.val X.val]; ring
  change LinearMap.trace ℂ (spLie k ℂ) (LieAlgebra.ad ℂ (spLie k ℂ) X * LieAlgebra.ad ℂ (spLie k ℂ) Y) = _; rw [hsp, ht1, ht2]; ring

theorem sp_adj_trace_eq_mul_spFundRep_trace {k : ℕ} (X Y : spLie k ℂ) :
    LinearMap.trace ℂ (spLie k ℂ) (spAdjRep k X * spAdjRep k Y) = (2 * (k : ℂ) + 2) * LinearMap.trace ℂ ((Fin k ⊕ Fin k) → ℂ) (spFundRep k X * spFundRep k Y) := by
  rw [spFundRep_quadTrace_eq, sp_adj_trace_eq_mul_fund_trace]

/-- **All-Rank Symplectic Fundamental & Adjoint Cubic Vanishing:** `repSymCubicTraceK = 0`. -/
theorem sp_fund_symCubicTrace_eq_zero {k : ℕ} (X Y Z : spLie k ℂ) : repSymCubicTraceK ℂ (spFundRep k) X Y Z = 0 := by
  rw [spFundRep, subalgStdRep_cubicTrace]
  have h : Matrix.trace (X.val * Y.val * Z.val) = -Matrix.trace (Y.val * X.val * Z.val) := by
    calc Matrix.trace (X.val * Y.val * Z.val) = Matrix.trace ((X.val * Y.val * Z.val)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (JMat k * Z.val * (JMat k * JMat k) * Y.val * (JMat k * JMat k) * X.val * JMat k) := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, spLie_transpose_eq, spLie_transpose_eq, spLie_transpose_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (JMat k * (Z.val * Y.val * X.val * JMat k)) := by rw [JMat_sq]; simp [Matrix.mul_assoc]
      _ = Matrix.trace (Z.val * Y.val * X.val * (JMat k * JMat k)) := by rw [Matrix.trace_mul_comm (JMat k), Matrix.mul_assoc, Matrix.mul_assoc]
      _ = -Matrix.trace (Y.val * X.val * Z.val) := by rw [JMat_sq]; simp [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Z.val (Y.val * X.val), Matrix.mul_assoc]
  rw [h, neg_add_cancel]

theorem sp_adj_symCubicTrace_eq_zero {k : ℕ} (X Y Z : spLie k ℂ) : repSymCubicTraceK ℂ (spAdjRep k) X Y Z = 0 :=
  (repSymCubicTraceK_eq_zero_of_invariant_bilin (spAdjRep k) (subalgTraceBilin (spLie k ℂ))
    (subalgTraceBilin_nondegenerate_of_inv (spInvOp k) (spInvOp_invol k)
      (fun A B => by
        change Matrix.trace (A * (JMat k * Bᵀ * JMat k)) = Matrix.trace ((JMat k * Aᵀ * JMat k) * B)
        calc Matrix.trace (A * (JMat k * Bᵀ * JMat k)) = Matrix.trace ((A * (JMat k * Bᵀ * JMat k))ᵀ) := (Matrix.trace_transpose _).symm
          _ = Matrix.trace ((JMat k * B) * (JMat k * Aᵀ)) := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, JMat_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          _ = Matrix.trace ((JMat k * Aᵀ * JMat k) * B) := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc])
      (spLie k ℂ) (Or.inl fun M => mem_spLie_iff_spInv M))
    (subalgTraceBilin_ad_inv (spLie k ℂ))).1 X Y Z

/-! ### 4. Calculator Bridges, Non-Vacuity Witnesses & Unified Master Theorem -/

/-- Exact calculator bridge for `SO(5)` (`B₂`: `5/10`) and `SO(10)` (`D₅`: `10/45`) vector and adjoint reps. -/
theorem so5_rep_bridge (X Y Z : soLie 5 ℂ) :
    ((Module.finrank ℂ (Fin 5 → ℂ) : ℚ) = repDim (.so 5) [1, 0] ∧
     LinearMap.trace ℂ (Fin 5 → ℂ) (soVecRep 5 X * soVecRep 5 Y) = (repDynkinIndex (.so 5) [1, 0] : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (soVecRep 5) X Y Z = (repCubicAnomaly (.so 5) [1, 0] : ℂ)) ∧
    ((Module.finrank ℂ (soLie 5 ℂ) : ℚ) = repDim (.so 5) [1, 1] ∧
     LinearMap.trace ℂ (soLie 5 ℂ) (soAdjRep 5 X * soAdjRep 5 Y) = (repDynkinIndex (.so 5) [1, 1] : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (soAdjRep 5) X Y Z = (repCubicAnomaly (.so 5) [1, 1] : ℂ)) := by
  have hdV : repDim (.so 5) [1, 0] = 5 := by decide +kernel
  have htV : repDynkinIndex (.so 5) [1, 0] = 1 := by decide +kernel
  have hdA : repDim (.so 5) [1, 1] = 10 := by decide +kernel
  have htA : repDynkinIndex (.so 5) [1, 1] = 3 := by decide +kernel
  exact ⟨⟨by rw [finrank_soVecRep, hdV]; norm_num, by rw [soVecRep_quadTrace_eq, htV]; norm_num, by simp [so_vec_symCubicTrace_eq_zero, repCubicAnomaly]⟩,
    ⟨by rw [finrank_soLie, hdA]; norm_num, by rw [so_adj_trace_eq_mul_vec_trace, htA]; norm_num, by simp [so_adj_symCubicTrace_eq_zero, repCubicAnomaly]⟩⟩

theorem so10_rep_bridge (X Y Z : soLie 10 ℂ) :
    ((Module.finrank ℂ (Fin 10 → ℂ) : ℚ) = repDim (.so 10) [1, 0, 0, 0, 0] ∧
     LinearMap.trace ℂ (Fin 10 → ℂ) (soVecRep 10 X * soVecRep 10 Y) = (repDynkinIndex (.so 10) [1, 0, 0, 0, 0] : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (soVecRep 10) X Y Z = (repCubicAnomaly (.so 10) [1, 0, 0, 0, 0] : ℂ)) ∧
    ((Module.finrank ℂ (soLie 10 ℂ) : ℚ) = repDim (.so 10) [1, 1, 0, 0, 0] ∧
     LinearMap.trace ℂ (soLie 10 ℂ) (soAdjRep 10 X * soAdjRep 10 Y) = (repDynkinIndex (.so 10) [1, 1, 0, 0, 0] : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (soAdjRep 10) X Y Z = (repCubicAnomaly (.so 10) [1, 1, 0, 0, 0] : ℂ)) := by
  have hdv : repDim (.so 10) [1, 0, 0, 0, 0] = 10 := by simpa [toRatVec] using exceptional_and_so10_dims.1
  have hda : repDim (.so 10) [1, 1, 0, 0, 0] = 45 := by simpa [toRatVec] using exceptional_and_so10_dims.2.2.1
  have htv : repDynkinIndex (.so 10) [1, 0, 0, 0, 0] = 1 := by simpa [toRatVec] using so10_and_g2_dynkin.1
  have hta : repDynkinIndex (.so 10) [1, 1, 0, 0, 0] = 8 := by decide +kernel
  exact ⟨⟨by rw [finrank_soVecRep, hdv]; norm_num, by rw [soVecRep_quadTrace_eq, htv]; norm_num, by simp [so_vec_symCubicTrace_eq_zero, repCubicAnomaly]⟩,
    ⟨by rw [finrank_soLie, hda]; norm_num, by rw [so_adj_trace_eq_mul_vec_trace, hta]; norm_num, by simp [so_adj_symCubicTrace_eq_zero, repCubicAnomaly]⟩⟩

/-- Exact calculator bridge for `Sp(2)` (`C₁`: `2/3`) and `Sp(4)` (`C₂`: `4/10`) fundamental and adjoint reps. -/
theorem sp2_sp4_rep_bridge (X₁ Y₁ Z₁ : spLie 1 ℂ) (X₂ Y₂ Z₂ : spLie 2 ℂ) :
    ((Module.finrank ℂ ((Fin 1 ⊕ Fin 1) → ℂ) : ℚ) = repDim (.sp 1) [1] ∧
     LinearMap.trace ℂ ((Fin 1 ⊕ Fin 1) → ℂ) (spFundRep 1 X₁ * spFundRep 1 Y₁) = 2 * (repDynkinIndex (.sp 1) [1] : ℂ) * Matrix.trace (X₁.val * Y₁.val) ∧
     repSymCubicTraceK ℂ (spFundRep 1) X₁ Y₁ Z₁ = (repCubicAnomaly (.sp 1) [1] : ℂ)) ∧
    ((Module.finrank ℂ (spLie 1 ℂ) : ℚ) = repDim (.sp 1) [2] ∧
     LinearMap.trace ℂ (spLie 1 ℂ) (spAdjRep 1 X₁ * spAdjRep 1 Y₁) = 2 * (repDynkinIndex (.sp 1) [2] : ℂ) * Matrix.trace (X₁.val * Y₁.val) ∧
     repSymCubicTraceK ℂ (spAdjRep 1) X₁ Y₁ Z₁ = (repCubicAnomaly (.sp 1) [2] : ℂ)) ∧
    ((Module.finrank ℂ ((Fin 2 ⊕ Fin 2) → ℂ) : ℚ) = repDim (.sp 2) [1, 0] ∧
     LinearMap.trace ℂ ((Fin 2 ⊕ Fin 2) → ℂ) (spFundRep 2 X₂ * spFundRep 2 Y₂) = 2 * (repDynkinIndex (.sp 2) [1, 0] : ℂ) * Matrix.trace (X₂.val * Y₂.val) ∧
     repSymCubicTraceK ℂ (spFundRep 2) X₂ Y₂ Z₂ = (repCubicAnomaly (.sp 2) [1, 0] : ℂ)) ∧
    ((Module.finrank ℂ (spLie 2 ℂ) : ℚ) = repDim (.sp 2) [2, 0] ∧
     LinearMap.trace ℂ (spLie 2 ℂ) (spAdjRep 2 X₂ * spAdjRep 2 Y₂) = 2 * (repDynkinIndex (.sp 2) [2, 0] : ℂ) * Matrix.trace (X₂.val * Y₂.val) ∧
     repSymCubicTraceK ℂ (spAdjRep 2) X₂ Y₂ Z₂ = (repCubicAnomaly (.sp 2) [2, 0] : ℂ)) := by
  have h1df : repDim (.sp 1) [1] = 2 := by decide +kernel
  have h1da : repDim (.sp 1) [2] = 3 := by decide +kernel
  have h1tfC : 2 * (repDynkinIndex (.sp 1) [1] : ℂ) = 1 := by exact_mod_cast (show 2 * repDynkinIndex (.sp 1) [1] = 1 by decide +kernel)
  have h1taC : 2 * (repDynkinIndex (.sp 1) [2] : ℂ) = 4 := by exact_mod_cast (show 2 * repDynkinIndex (.sp 1) [2] = 4 by decide +kernel)
  obtain ⟨h2df, h2tf, _, _, h2da, h2ta, _, _⟩ := sp4_fund_witten_odd_and_adj_even
  have h2tfC : 2 * (repDynkinIndex (.sp 2) [1, 0] : ℂ) = 1 := by exact_mod_cast h2tf
  have h2taC : 2 * (repDynkinIndex (.sp 2) [2, 0] : ℂ) = 6 := by exact_mod_cast h2ta
  exact ⟨⟨by rw [finrank_spFundRep, h1df]; norm_num, by rw [spFundRep_quadTrace_eq, h1tfC, one_mul], by simp [sp_fund_symCubicTrace_eq_zero, repCubicAnomaly]⟩,
    ⟨by rw [finrank_spLie, h1da]; norm_num, by rw [sp_adj_trace_eq_mul_fund_trace, h1taC]; norm_num, by simp [sp_adj_symCubicTrace_eq_zero, repCubicAnomaly]⟩,
    ⟨by rw [finrank_spFundRep, h2df]; norm_num, by rw [spFundRep_quadTrace_eq, h2tfC, one_mul], by simp [sp_fund_symCubicTrace_eq_zero, repCubicAnomaly]⟩,
    ⟨by rw [finrank_spLie, h2da]; norm_num, by rw [sp_adj_trace_eq_mul_fund_trace, h2taC]; norm_num, by simp [sp_adj_symCubicTrace_eq_zero, repCubicAnomaly]⟩⟩

/-- All-rank non-vacuity witness for `so(n, ℂ)` (`n ≥ 2`): `E_{01} - E_{10}` satisfies `Tr(X²) = -2 ≠ 0`. -/
theorem exists_soVecRep_quadTrace_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ X : soLie n ℂ, Matrix.trace (X.val * X.val) = -2 ∧ Matrix.trace (X.val * X.val) ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let A : Mat (Fin n) := Matrix.single i0 i1 (1 : ℂ) - Matrix.single i1 i0 (1 : ℂ)
  have hmem : A ∈ soLie n ℂ := by rw [Orthogonal.mem_so]; simp [A, Matrix.transpose_sub]
  have h00 : Matrix.single i0 i1 (1 : ℂ) * Matrix.single i0 i1 (1 : ℂ) = 0 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by split_ifs with h1 h2 <;> [exact absurd (h2.1.trans h1.2.symm) h01; simp; simp; simp]
  have h11 : Matrix.single i1 i0 (1 : ℂ) * Matrix.single i1 i0 (1 : ℂ) = 0 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by split_ifs with h1 h2 <;> [exact absurd (h1.2.trans h2.1.symm) h01; simp; simp; simp]
  have hsq : A * A = -(Matrix.single i0 i0 (1 : ℂ)) - Matrix.single i1 i1 (1 : ℂ) := by
    simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same, h00, h11]; simp [sub_eq_add_neg]; abel
  have htr : Matrix.trace ((⟨A, hmem⟩ : soLie n ℂ).val * (⟨A, hmem⟩ : soLie n ℂ).val) = -2 := by
    change Matrix.trace (A * A) = -2; rw [hsq, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]; ring
  exact ⟨⟨A, hmem⟩, htr, by rw [htr]; norm_num⟩

/-- All-rank non-vacuity witness for `sp(2k, ℂ)` (`k ≥ 1`): `diag(E_{00}, -E_{00})` satisfies `Tr(X²) = 2 ≠ 0`. -/
theorem exists_spFundRep_quadTrace_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : spLie k ℂ, Matrix.trace (X.val * X.val) = 2 ∧ Matrix.trace (X.val * X.val) ≠ 0 := by
  let i0 : Fin k := ⟨0, by omega⟩; let E : Mat (Fin k) := Matrix.single i0 i0 (1 : ℂ)
  have hET : Eᵀ = E := by simp [E]
  let A : Mat (Fin k ⊕ Fin k) := Matrix.fromBlocks E 0 0 (-E)
  have hmem : A ∈ spLie k ℂ := by
    rw [mem_spLie_iff]; simp only [A, JMat, Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      hET, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, neg_neg, Matrix.fromBlocks_add, neg_add_cancel, neg_zero, Matrix.fromBlocks_zero]
  have htr : Matrix.trace ((⟨A, hmem⟩ : spLie k ℂ).val * (⟨A, hmem⟩ : spLie k ℂ).val) = 2 := by
    change Matrix.trace (A * A) = 2; rw [show A * A = Matrix.fromBlocks E 0 0 E by simp [A, Matrix.fromBlocks_multiply, E],
      show Matrix.trace (Matrix.fromBlocks E 0 0 E) = Matrix.trace E + Matrix.trace E by simp [Matrix.trace, Fintype.sum_sum_type],
      show Matrix.trace E = 1 from Matrix.trace_single_eq_same i0 (1 : ℂ)]; norm_num
  exact ⟨⟨A, hmem⟩, htr, by rw [htr]; norm_num⟩

/-- Concrete non-vacuity sanity checks on `so(3)`, `so(10)`, `sp(2)`, and `sp(4)`. -/
theorem so3_so10_sp2_sp4_nonvacuity_witnesses :
    (∃ X : soLie 3 ℂ, Matrix.trace (X.val * X.val) = -2 ∧ LinearMap.trace ℂ (soLie 3 ℂ) (soAdjRep 3 X * soAdjRep 3 X) = -2) ∧
    (∃ X : soLie 10 ℂ, Matrix.trace (X.val * X.val) = -2 ∧ LinearMap.trace ℂ (soLie 10 ℂ) (soAdjRep 10 X * soAdjRep 10 X) = -16) ∧
    (∃ X : spLie 1 ℂ, Matrix.trace (X.val * X.val) = 2 ∧ LinearMap.trace ℂ (spLie 1 ℂ) (spAdjRep 1 X * spAdjRep 1 X) = 8) ∧
    (∃ X : spLie 2 ℂ, Matrix.trace (X.val * X.val) = 2 ∧ LinearMap.trace ℂ (spLie 2 ℂ) (spAdjRep 2 X * spAdjRep 2 X) = 12) := by
  obtain ⟨X3, h3, _⟩ := exists_soVecRep_quadTrace_ne_zero (n := 3) (by omega)
  obtain ⟨X10, h10, _⟩ := exists_soVecRep_quadTrace_ne_zero (n := 10) (by omega)
  obtain ⟨Y1, hy1, _⟩ := exists_spFundRep_quadTrace_ne_zero (k := 1) (by omega)
  obtain ⟨Y2, hy2, _⟩ := exists_spFundRep_quadTrace_ne_zero (k := 2) (by omega)
  exact ⟨⟨X3, h3, by rw [so_adj_trace_eq_mul_vec_trace, h3]; norm_num⟩, ⟨X10, h10, by rw [so_adj_trace_eq_mul_vec_trace, h10]; norm_num⟩,
    ⟨Y1, hy1, by rw [sp_adj_trace_eq_mul_fund_trace, hy1]; norm_num⟩, ⟨Y2, hy2, by rw [sp_adj_trace_eq_mul_fund_trace, hy2]; norm_num⟩⟩

/-- **Unified Classical `so(n, ℂ)` & `sp(2k, ℂ)` Representation-to-Formula Bridge Master Theorem.** -/
theorem classical_so_sp_rep_bridge_master {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (X Y Z : soLie n ℂ) (U V W : spLie k ℂ) :
    (Module.finrank ℂ (Fin n → ℂ) = n ∧ Module.finrank ℂ (soLie n ℂ) = n * (n - 1) / 2 ∧
     (Module.finrank ℂ (soLie n ℂ) : ℚ) = dimAlgOf (.so n) ∧
     LinearMap.trace ℂ (Fin n → ℂ) (soVecRep n X * soVecRep n Y) = Matrix.trace (X.val * Y.val) ∧
     LinearMap.trace ℂ (soLie n ℂ) (soAdjRep n X * soAdjRep n Y) = ((n : ℂ) - 2) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ (soVecRep n) X Y Z = 0 ∧ repSymCubicTraceK ℂ (soAdjRep n) X Y Z = 0 ∧
     (∀ lam : HighestWeight, repCubicAnomaly (.so n) lam = 0) ∧
     ∃ X₀ : soLie n ℂ, Matrix.trace (X₀.val * X₀.val) ≠ 0 ∧ LinearMap.trace ℂ (soLie n ℂ) (soAdjRep n X₀ * soAdjRep n X₀) ≠ 0) ∧
    (Module.finrank ℂ ((Fin k ⊕ Fin k) → ℂ) = 2 * k ∧ Module.finrank ℂ (spLie k ℂ) = k * (2 * k + 1) ∧
     (Module.finrank ℂ (spLie k ℂ) : ℚ) = dimAlgOf (.sp k) ∧
     LinearMap.trace ℂ ((Fin k ⊕ Fin k) → ℂ) (spFundRep k U * spFundRep k V) = Matrix.trace (U.val * V.val) ∧
     LinearMap.trace ℂ (spLie k ℂ) (spAdjRep k U * spAdjRep k V) = (2 * (k : ℂ) + 2) * Matrix.trace (U.val * V.val) ∧
     repSymCubicTraceK ℂ (spFundRep k) U V W = 0 ∧ repSymCubicTraceK ℂ (spAdjRep k) U V W = 0 ∧
     (∀ lam : HighestWeight, repCubicAnomaly (.sp k) lam = 0) ∧
     ∃ U₀ : spLie k ℂ, Matrix.trace (U₀.val * U₀.val) ≠ 0 ∧ LinearMap.trace ℂ (spLie k ℂ) (spAdjRep k U₀ * spAdjRep k U₀) ≠ 0) := by
  obtain ⟨X₀, _, hX₀ne⟩ := exists_soVecRep_quadTrace_ne_zero (n := n) (by omega)
  obtain ⟨U₀, _, hU₀ne⟩ := exists_spFundRep_quadTrace_ne_zero (k := k) hk
  have hn2 : ((n : ℂ) - 2) ≠ 0 := fun h => by
    have := Nat.cast_injective (show (n : ℂ) = (2 : ℕ) by push_cast; linear_combination h); omega
  have hk2 : (2 * (k : ℂ) + 2) ≠ 0 := fun h => by
    have := Nat.cast_injective (show ((2 * k + 2 : ℕ) : ℂ) = (0 : ℕ) by push_cast; linear_combination h); omega
  exact ⟨⟨finrank_soVecRep n, finrank_soLie n, finrank_soLie_eq_dimAlgOf n,
      soVecRep_quadTrace_eq X Y, so_adj_trace_eq_mul_vec_trace X Y,
      so_vec_symCubicTrace_eq_zero X Y Z, so_adj_symCubicTrace_eq_zero X Y Z,
      fun _ => rfl, ⟨X₀, hX₀ne, by rw [so_adj_trace_eq_mul_vec_trace]; exact mul_ne_zero hn2 hX₀ne⟩⟩,
    ⟨finrank_spFundRep k, finrank_spLie k, finrank_spLie_eq_dimAlgOf k,
      spFundRep_quadTrace_eq U V, sp_adj_trace_eq_mul_fund_trace U V,
      sp_fund_symCubicTrace_eq_zero U V W, sp_adj_symCubicTrace_eq_zero U V W,
      fun _ => rfl, ⟨U₀, hU₀ne, by rw [sp_adj_trace_eq_mul_fund_trace]; exact mul_ne_zero hk2 hU₀ne⟩⟩⟩

end
end EverythingIsALie.Lie.ClassicalRepBridge
