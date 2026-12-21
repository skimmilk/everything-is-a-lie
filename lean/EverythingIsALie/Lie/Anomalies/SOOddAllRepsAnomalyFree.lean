/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge

/-!
# Infinite Classical Family `B_n = Orthogonal.typeB (Fin n) ℚ` (`n ≥ 1`): `[IsKilling]`, `-1 ∈ W`, & Unconditional All-Rep Anomaly Freedom

Uniformly establishes Mathlib `[LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ)]`, exact
`-1 ∈ (IsKilling.rootSystem (typeBCartanLie n)).weylGroup`, and unconditional all-representation
cubic & odd-power anomaly vanishing across `SO(2n + 1)` (`SO(3), SO(5), SO(7), SO(9), ...`) for
ALL `n ≥ 1`: `typeBRootSpaceDecomp`, `typeB_killingForm_cartan`, `typeB_isKilling`,
`typeB_neg_one_in_weylGroup`, `so_odd_all_fin_dim_reps_anomaly_free`, and
`so_odd_all_fin_dim_reps_odd_pow_cartan_zero`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Reindexing, Killing-Form Trace Helper, & General `n`-Orthogonal `sl₂`-Triple `-1 ∈ W` -/
section GeneralOrthWeylEngine
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

private def reindexRootSpaceDecomp {ι ι' : Type*} (D : RootSpaceDecomp L ι) (e : ι ≃ ι') : RootSpaceDecomp L ι' where
  H := D.H; H_abelian := D.H_abelian; zero_weight_mem_H := D.zero_weight_mem_H
  vec i' := D.vec (e.symm i'); root i' := D.root (e.symm i')
  root_ne_zero i' := D.root_ne_zero (e.symm i'); isRootVec i' := D.isRootVec (e.symm i')
  span_eq_top := by
    rw [show Set.range (fun i' => D.vec (e.symm i')) = Set.range D.vec from
      Set.ext fun _ => ⟨fun ⟨i', hi⟩ => ⟨e.symm i', hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩, D.span_eq_top]

private noncomputable def mkBasisOfDual {ιH ιR : Type*} [Fintype ιH] [Fintype ιR] [DecidableEq ιH] [DecidableEq ιR]
    (D : RootSpaceDecomp L ιR) (hGen : ιH → L) (hSpanH : D.H ≤ Submodule.span ℚ (Set.range hGen))
    (proj : ιH ⊕ ιR → (L →ₗ[ℚ] ℚ)) (hDual : ∀ a b, proj a (Sum.elim hGen D.vec b) = if a = b then 1 else 0) :
    Module.Basis (ιH ⊕ ιR) ℚ L := by
  have hli : LinearIndependent ℚ (Sum.elim hGen D.vec) := Fintype.linearIndependent_iff.mpr fun c hc a => by
    have hp := congrArg (proj a) hc
    simp only [map_sum, map_smul, map_zero, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp; exact hp
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim hGen D.vec)) := by
    rw [← D.span_eq_top]; exact sup_le (hSpanH.trans (Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩))
      (Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨Sum.inr k, hk⟩)
  exact Module.Basis.mk hli hsp

private lemma killingForm_cartan_eq_sum_roots_gen {ιH ιR : Type*} [Fintype ιH] [Fintype ιR] [DecidableEq ιH] [DecidableEq ιR]
    (D : RootSpaceDecomp L ιR) (b : Module.Basis (ιH ⊕ ιR) ℚ L) (hbH : ∀ i, b (Sum.inl i) ∈ D.H)
    (hbV : ∀ k, b (Sum.inr k) = D.vec k) (h₁ h₂ : D.H) :
    killingForm ℚ L (h₁ : L) (h₂ : L) = ∑ k : ιR, D.root k h₁ * D.root k h₂ := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun i _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, D.H_abelian h₂ ⟨_, hbH i⟩], zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hact : (LieAlgebra.ad ℚ L h₁ ∘ₗ LieAlgebra.ad ℚ L h₂) (b (Sum.inr k)) = (D.root k h₁ * D.root k h₂) • b (Sum.inr k) := by
    change ⁅(h₁ : L), ⁅(h₂ : L), b (Sum.inr k)⁆⁆ = _; rw [hbV k, D.isRootVec k h₂, lie_smul, D.isRootVec k h₁, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **`n` Pairwise Orthogonal `sl₂`-Triples ⇒ `-1 ∈ (IsKilling.rootSystem H).weylGroup`** (`∏_{i < n} s_{α_i}`). -/
theorem neg_one_in_weylGroup_of_orth_sl2Triples [FiniteDimensional ℚ L] [LieAlgebra.IsKilling ℚ L]
    (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    {n : ℕ} (hB : Fin n → H) (hSpan : ∀ h : H, ∃ c : Fin n → ℚ, h = ∑ i, c i • hB i)
    (e f : Fin n → L) (ht : ∀ i, IsSl2Triple (hB i : L) (e i) (f i)) (α : Fin n → (H → ℚ))
    (he : ∀ i (h : H), ⁅(h : L), e i⁆ = α i h • e i) (hf : ∀ i (h : H), ⁅(h : L), f i⁆ = (-α i h) • f i)
    (horth : ∀ i j, i ≠ j → α i (hB j) = 0) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, w.coweightMap h = -h := by
  let P := LieAlgebra.IsKilling.rootSystem H
  have hα_self : ∀ i, α i (hB i) = 2 := fun i => by
    have h1 := he i (hB i); rw [(ht i).lie_h_e_smul (R := ℚ)] at h1; exact smul_left_injective ℚ (ht i).e_ne_zero h1.symm
  have mkRoot : ∀ i : Fin n, ∃ r : H.root, (∀ h : H, (r.1 : H → ℚ) h = α i h) ∧ P.coroot r = hB i := fun i => by
    have he_m : e i ∈ LieAlgebra.rootSpace H (α i) := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, he i h]⟩
    have hf_m : f i ∈ LieAlgebra.rootSpace H (-α i) := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, Pi.neg_apply, hf i h]⟩
    let wt : LieModule.Weight ℚ H L := ⟨α i, fun hb => (ht i).e_ne_zero (by simpa [hb] using he_m)⟩
    have hnz : wt.IsNonZero := fun hz => by have h0 : α i (hB i) = 0 := congrFun hz.eq (hB i); rw [hα_self i] at h0; norm_num at h0
    exact ⟨⟨wt, by simpa [LieSubalgebra.root] using hnz⟩, fun _ => rfl, Subtype.ext ((ht i).h_eq_coroot hnz he_m hf_m).symm⟩
  choose r hr_val hr_cor using mkRoot
  have hrefl : ∀ i j : Fin n, P.coreflection (r i) (hB j) = if i = j then -hB j else hB j := fun i j => by
    have hs : P.coreflection (r i) (hB j) = hB j - α i (hB j) • hB i := by rw [RootPairing.coreflection_apply, hr_cor i]; exact congrArg (fun c => hB j - c • hB i) (hr_val i (hB j))
    rw [hs]; by_cases hij : i = j
    · subst hij; rw [hα_self i, if_pos rfl]; module
    · rw [horth i j hij, if_neg hij, zero_smul, sub_zero]
  have hprefix : ∀ k ≤ n, ∃ w ∈ P.weylGroup, ∀ j : Fin n, w.coweightMap (hB j) = if j.1 < k then -hB j else hB j := by
    intro k hk; induction k with
    | zero => exact ⟨1, Subgroup.one_mem _, fun j => by simp⟩
    | succ k ih =>
      obtain ⟨w, hwW, hwAct⟩ := ih (Nat.le_of_succ_le hk); let i : Fin n := ⟨k, hk⟩
      refine ⟨w * RootPairing.Equiv.reflection P (r i), Subgroup.mul_mem _ hwW (P.reflection_mem_weylGroup (r i)), fun j => ?_⟩
      change P.coreflection (r i) (w.coweightMap (hB j)) = _; rw [hwAct j]
      by_cases hlt : j.1 < k
      · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), map_neg, hrefl i j, if_neg fun h => by subst h; exact Nat.lt_irrefl _ hlt]
      · by_cases heq : j.1 = k
        · rw [if_neg hlt, if_pos (by omega), hrefl i j, if_pos (Fin.ext heq.symm)]
        · rw [if_neg hlt, if_neg (by omega), hrefl i j, if_neg fun h => heq (congrArg Fin.val h).symm]
  obtain ⟨w, hwW, hwNeg⟩ := hprefix n le_rfl; refine ⟨w, hwW, fun h => ?_⟩
  obtain ⟨c, rfl⟩ := hSpan h; rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hwNeg j, if_pos j.2, smul_neg]
end GeneralOrthWeylEngine

/-! ### 2. Uniform Root-Space Decomposition of `B_n = Orthogonal.typeB (Fin n) ℚ` (`n : ℕ`) -/
section TypeBRootDecomp
/-- Matrix index type `Unit ⊕ (Fin n ⊕ Fin n)` and `2 n²`-element root index type of `Orthogonal.typeB (Fin n) ℚ`. -/
abbrev TypeBIdx (n : ℕ) := Unit ⊕ (Fin n ⊕ Fin n)
inductive TypeBRootIdx (n : ℕ) where
  | diff (i j : Fin n) (hij : i ≠ j) | sumPos (i j : Fin n) (hij : i < j)
  | sumNeg (i j : Fin n) (hij : i < j) | shortPos (i : Fin n) | shortNeg (i : Fin n)
  deriving DecidableEq
private abbrev TypeBRootSum (n : ℕ) :=
  { p : Fin n × Fin n // p.1 ≠ p.2 } ⊕ ({ p : Fin n × Fin n // p.1 < p.2 } ⊕ { p : Fin n × Fin n // p.1 < p.2 }) ⊕ (Fin n ⊕ Fin n)
private def typeBRootIdxEquiv (n : ℕ) : TypeBRootIdx n ≃ TypeBRootSum n where
  toFun | .diff i j h => Sum.inl ⟨(i, j), h⟩ | .sumPos i j h => Sum.inr (Sum.inl (Sum.inl ⟨(i, j), h⟩))
        | .sumNeg i j h => Sum.inr (Sum.inl (Sum.inr ⟨(i, j), h⟩)) | .shortPos i => Sum.inr (Sum.inr (Sum.inl i)) | .shortNeg i => Sum.inr (Sum.inr (Sum.inr i))
  invFun | Sum.inl ⟨(i, j), h⟩ => .diff i j h | Sum.inr (Sum.inl (Sum.inl ⟨(i, j), h⟩)) => .sumPos i j h
         | Sum.inr (Sum.inl (Sum.inr ⟨(i, j), h⟩)) => .sumNeg i j h | Sum.inr (Sum.inr (Sum.inl i)) => .shortPos i | Sum.inr (Sum.inr (Sum.inr i)) => .shortNeg i
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _⟩ | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | (_ | _) <;> rfl
instance (n : ℕ) : Fintype (TypeBRootIdx n) := Fintype.ofEquiv _ (typeBRootIdxEquiv n).symm
private lemma sum_typeBRootIdx {n : ℕ} {M : Type*} [AddCommMonoid M] (f : TypeBRootIdx n → M) :
    ∑ k : TypeBRootIdx n, f k = (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, f (.diff p.1.1 p.1.2 p.2)) +
      ((∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f (.sumPos p.1.1 p.1.2 p.2)) + (∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f (.sumNeg p.1.1 p.1.2 p.2))) +
      ((∑ i : Fin n, f (.shortPos i)) + (∑ i : Fin n, f (.shortNeg i))) := by
  rw [Fintype.sum_equiv (typeBRootIdxEquiv n) f (fun x => f ((typeBRootIdxEquiv n).symm x)) (fun k => by simp)]
  simp only [Fintype.sum_sum_type, typeBRootIdxEquiv, Equiv.coe_fn_symm_mk]; abel

private lemma mem_typeB_iff {n : ℕ} (M : Matrix (TypeBIdx n) (TypeBIdx n) ℚ) :
    M ∈ Orthogonal.typeB (Fin n) ℚ ↔ Mᵀ * Orthogonal.JB (Fin n) ℚ + Orthogonal.JB (Fin n) ℚ * M = 0 := by
  rw [Orthogonal.typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
private lemma typeBMk_mem (n : ℕ) (r₁ r₂ : Fin n → ℚ) (A B C : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.fromBlocks (0 : Matrix Unit Unit ℚ) (Matrix.of fun _ => Sum.elim r₁ r₂)
      (Matrix.of fun x _ => Sum.elim ((-2 : ℚ) • r₂) ((-2 : ℚ) • r₁) x) (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ)) ∈ Orthogonal.typeB (Fin n) ℚ := by
  rw [mem_typeB_iff, Orthogonal.JB, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have h12 : (Matrix.of fun x (_ : Unit) => Sum.elim ((-2 : ℚ) • r₂) ((-2 : ℚ) • r₁) x)ᵀ * Orthogonal.JD (Fin n) ℚ + ((2 : ℚ) • (1 : Matrix Unit Unit ℚ)) * Matrix.of (fun _ => Sum.elim r₁ r₂) = 0 := by
    ext ⟨⟩ (i | i) <;> simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h21 : (Matrix.of fun (_ : Unit) => Sum.elim r₁ r₂)ᵀ * ((2 : ℚ) • (1 : Matrix Unit Unit ℚ)) + Orthogonal.JD (Fin n) ℚ * Matrix.of (fun x (_ : Unit) => Sum.elim ((-2 : ℚ) • r₂) ((-2 : ℚ) • r₁) x) = 0 := by
    ext (i | i) ⟨⟩ <;> simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h22 : (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ))ᵀ * Orthogonal.JD (Fin n) ℚ + Orthogonal.JD (Fin n) ℚ * Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ) = 0 := by
    rw [Orthogonal.JD, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [← Matrix.fromBlocks_zero]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]; rw [h12, h21, h22, Matrix.fromBlocks_zero]
/-- Proof-free block constructor for elements of Mathlib's `Orthogonal.typeB (Fin n) ℚ`. -/
def typeBMk (n : ℕ) (r₁ r₂ : Fin n → ℚ) (A B C : Matrix (Fin n) (Fin n) ℚ) : Orthogonal.typeB (Fin n) ℚ :=
  ⟨Matrix.fromBlocks 0 (Matrix.of fun _ => Sum.elim r₁ r₂) (Matrix.of fun x _ => Sum.elim ((-2 : ℚ) • r₂) ((-2 : ℚ) • r₁) x)
    (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ)), typeBMk_mem n r₁ r₂ A B C⟩
@[simp] private lemma typeBMk_11 {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (u v : Unit) : (typeBMk n r₁ r₂ A B C).val (Sum.inl u) (Sum.inl v) = 0 := rfl
@[simp] private lemma typeBMk_12l {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (u : Unit) (j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inl u) (Sum.inr (Sum.inl j)) = r₁ j := rfl
@[simp] private lemma typeBMk_12r {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (u : Unit) (j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inl u) (Sum.inr (Sum.inr j)) = r₂ j := rfl
@[simp] private lemma typeBMk_21l {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i : Fin n) (v : Unit) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inl v) = -2 * r₂ i := rfl
@[simp] private lemma typeBMk_21r {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i : Fin n) (v : Unit) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inl v) = -2 * r₁ i := rfl
@[simp] private lemma typeBMk_22ll {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = A i j := rfl
@[simp] private lemma typeBMk_22lr {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = B i j - B j i := rfl
@[simp] private lemma typeBMk_22rl {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = C i j - C j i := rfl
@[simp] private lemma typeBMk_22rr {n : ℕ} {r₁ r₂ : Fin n → ℚ} {A B C : Matrix (Fin n) (Fin n) ℚ} (i j : Fin n) : (typeBMk n r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = -A j i := rfl
private lemma typeB_val_add {n : ℕ} (x y : Orthogonal.typeB (Fin n) ℚ) : (x + y).val = x.val + y.val := rfl

/-- Diagonal Cartan basis `H_i`, Cartan submodule `𝔥_n`, `2 n²` root vectors, and roots of `Orthogonal.typeB (Fin n) ℚ`. -/
def typeBH (n : ℕ) (i : Fin n) : Orthogonal.typeB (Fin n) ℚ := typeBMk n 0 0 (Matrix.single i i (1 : ℚ)) 0 0
def typeBCartan (n : ℕ) : Submodule ℚ (Orthogonal.typeB (Fin n) ℚ) := Submodule.span ℚ (Set.range (typeBH n))
def typeBRootVec (n : ℕ) : TypeBRootIdx n → Orthogonal.typeB (Fin n) ℚ
  | .diff i j _ => typeBMk n 0 0 (Matrix.single i j (1 : ℚ)) 0 0 | .sumPos i j _ => typeBMk n 0 0 0 (Matrix.single i j (1 : ℚ)) 0
  | .sumNeg i j _ => typeBMk n 0 0 0 0 (Matrix.single i j (1 : ℚ)) | .shortPos i => typeBMk n 0 (Pi.single i (1 : ℚ)) 0 0 0
  | .shortNeg i => typeBMk n (Pi.single i (1 : ℚ)) 0 0 0 0
private def typeBEntryLin (n : ℕ) (p q : TypeBIdx n) : Orthogonal.typeB (Fin n) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun M => M.val p q, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] private lemma typeBEntryLin_apply (n : ℕ) (p q : TypeBIdx n) (M : Orthogonal.typeB (Fin n) ℚ) : typeBEntryLin n p q M = M.val p q := rfl
private def typeBCartanCoord (n : ℕ) (i : Fin n) : typeBCartan n →ₗ[ℚ] ℚ := (typeBEntryLin n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))).comp (typeBCartan n).subtype
def typeBRoot (n : ℕ) : TypeBRootIdx n → (typeBCartan n →ₗ[ℚ] ℚ)
  | .diff i j _ => typeBCartanCoord n i - typeBCartanCoord n j | .sumPos i j _ => typeBCartanCoord n i + typeBCartanCoord n j
  | .sumNeg i j _ => -(typeBCartanCoord n i + typeBCartanCoord n j) | .shortPos i => typeBCartanCoord n i | .shortNeg i => -typeBCartanCoord n i
private def typeBDualIdx (n : ℕ) : Fin n ⊕ TypeBRootIdx n → TypeBIdx n × TypeBIdx n
  | Sum.inl i => (Sum.inr (Sum.inl i), Sum.inr (Sum.inl i)) | Sum.inr (.diff i j _) => (Sum.inr (Sum.inl i), Sum.inr (Sum.inl j))
  | Sum.inr (.sumPos i j _) => (Sum.inr (Sum.inl i), Sum.inr (Sum.inr j)) | Sum.inr (.sumNeg i j _) => (Sum.inr (Sum.inr i), Sum.inr (Sum.inl j))
  | Sum.inr (.shortPos i) => (Sum.inl (), Sum.inr (Sum.inr i)) | Sum.inr (.shortNeg i) => (Sum.inl (), Sum.inr (Sum.inl i))
private def typeBHDiag (n : ℕ) (m : Fin n) : TypeBIdx n → ℚ
  | Sum.inl _ => 0 | Sum.inr (Sum.inl i) => if i = m then 1 else 0 | Sum.inr (Sum.inr i) => if i = m then -1 else 0

private lemma typeBH_eq_diagonal (n : ℕ) (m : Fin n) : (typeBH n m).val = Matrix.diagonal (typeBHDiag n m) := by
  ext (u | i | i) (v | j | j) <;> simp [typeBH, typeBHDiag, Matrix.single, Matrix.diagonal] <;> (try split_ifs <;> simp_all [eq_comm])
  · exact ‹¬i = j› (‹m = i ∧ m = j›.1.symm.trans ‹m = i ∧ m = j›.2)
  · exact ‹¬i = j› (‹m = j ∧ m = i›.2.symm.trans ‹m = j ∧ m = i›.1)
private lemma typeBH_bracket_apply (n : ℕ) (m : Fin n) (M : Orthogonal.typeB (Fin n) ℚ) (p q : TypeBIdx n) :
    ⁅typeBH n m, M⁆.val p q = (typeBHDiag n m p - typeBHDiag n m q) * M.val p q := by
  change ((typeBH n m).val * M.val - M.val * (typeBH n m).val) p q = _
  rw [typeBH_eq_diagonal n m]; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
private lemma typeBH_comm (n : ℕ) (a b : Fin n) : ⁅typeBH n a, typeBH n b⁆ = 0 := by
  apply Subtype.ext; ext p q; rw [typeBH_bracket_apply, typeBH_eq_diagonal n b]; by_cases hpq : p = q <;> simp [hpq, Matrix.diagonal]
private lemma typeBCartan_eq_sum {n : ℕ} (h : typeBCartan n) :
    (h : Orthogonal.typeB (Fin n) ℚ) = ∑ i : Fin n, h.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) • typeBH n i := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℚ, (h : Orthogonal.typeB (Fin n) ℚ) = ∑ i, c i • typeBH n i :=
    Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
      (by rintro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, by simp [h₁, h₂, add_smul, Finset.sum_add_distrib]⟩)
      (by rintro s _ _ ⟨c, hc⟩; exact ⟨s • c, by simp [hc, Finset.smul_sum, smul_smul]⟩) h.2
  have hce : ∀ i : Fin n, h.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = c i := fun i => by
    simpa [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, typeBH, Matrix.single] using
      congrArg (fun M : Orthogonal.typeB (Fin n) ℚ => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) hc
  simp only [hce]; exact hc
private lemma typeBCartan_abelian (n : ℕ) (h₁ h₂ : typeBCartan n) : ⁅(h₁ : Orthogonal.typeB (Fin n) ℚ), (h₂ : Orthogonal.typeB (Fin n) ℚ)⁆ = 0 := by
  rw [typeBCartan_eq_sum h₁, typeBCartan_eq_sum h₂, sum_lie]
  exact Finset.sum_eq_zero fun _ _ => by rw [lie_sum]; exact Finset.sum_eq_zero fun _ _ => by rw [smul_lie, lie_smul, typeBH_comm, smul_zero, smul_zero]
private lemma typeBRoot_on_H (n : ℕ) (k : TypeBRootIdx n) (m : Fin n) :
    typeBRoot n k ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ =
      match k with
      | .diff i j _ => (if i = m then (1 : ℚ) else 0) - (if j = m then 1 else 0)
      | .sumPos i j _ => (if i = m then (1 : ℚ) else 0) + (if j = m then 1 else 0)
      | .sumNeg i j _ => -((if i = m then (1 : ℚ) else 0) + (if j = m then 1 else 0))
      | .shortPos i => if i = m then (1 : ℚ) else 0
      | .shortNeg i => -(if i = m then (1 : ℚ) else 0) := by
  cases k <;> simp [typeBRoot, typeBCartanCoord, typeBH, Matrix.single, eq_comm]
private lemma typeB_root_brackets (n : ℕ) (k : TypeBRootIdx n) : IsRootVec (typeBCartan n) (typeBRoot n k) (typeBRootVec n k) := by
  have hgen : ∀ m : Fin n, ⁅typeBH n m, typeBRootVec n k⁆ = typeBRoot n k ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ • typeBRootVec n k := fun m => by
    apply Subtype.ext; ext (u | a | a) (v | b | b) <;>
    · rw [typeBH_bracket_apply, typeBRoot_on_H]
      cases k <;> simp [typeBRootVec, typeBHDiag, Matrix.single, Pi.single_apply] <;> (try split_ifs <;> simp_all [eq_comm])
  intro h; conv_lhs => rw [typeBCartan_eq_sum h]; rw [sum_lie]
  have hr : typeBRoot n k h = ∑ m : Fin n, h.1.val (Sum.inr (Sum.inl m)) (Sum.inr (Sum.inl m)) * typeBRoot n k ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ := by
    have hh : h = ∑ m : Fin n, h.1.val (Sum.inr (Sum.inl m)) (Sum.inr (Sum.inl m)) • (⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ : typeBCartan n) := Subtype.ext (by simpa using typeBCartan_eq_sum h)
    conv_lhs => rw [hh]; simp only [map_sum, map_smul, smul_eq_mul]
  rw [hr, Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ => by rw [smul_lie, hgen m, smul_smul]

private lemma typeB_entry_relations {n : ℕ} (M : Orthogonal.typeB (Fin n) ℚ) :
    (∀ u v : Unit, M.val (Sum.inl u) (Sum.inl v) = 0) ∧
    (∀ (u : Unit) i, M.val (Sum.inr (Sum.inl i)) (Sum.inl u) = -2 * M.val (Sum.inl u) (Sum.inr (Sum.inr i))) ∧
    (∀ (u : Unit) i, M.val (Sum.inr (Sum.inr i)) (Sum.inl u) = -2 * M.val (Sum.inl u) (Sum.inr (Sum.inl i))) ∧
    (∀ i j, M.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = -M.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i))) ∧
    (∀ i j, M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = -M.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))) ∧
    (∀ i j, M.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = -M.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i))) := by
  have atE : ∀ p q : TypeBIdx n, (M.valᵀ * Orthogonal.JB (Fin n) ℚ + Orthogonal.JB (Fin n) ℚ * M.val) p q = 0 :=
    fun p q => by rw [(mem_typeB_iff M.val).mp M.2]; rfl
  refine ⟨fun ⟨⟩ ⟨⟩ => by have h := atE (Sum.inl ()) (Sum.inl ()); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type] at h; linarith,
    fun ⟨⟩ i => by have h := atE (Sum.inl ()) (Sum.inr (Sum.inr i)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linarith,
    fun ⟨⟩ i => by have h := atE (Sum.inl ()) (Sum.inr (Sum.inl i)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linarith,
    fun i j => by have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linarith,
    fun i j => by have h := atE (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linarith,
    fun i j => by have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linarith⟩

private lemma skew_kronecker_lt {n : ℕ} {i j i' j' : Fin n} (h₁ : i < j) (h₂ : i' < j') :
    (if i' = i ∧ j' = j then (1 : ℚ) else 0) - (if i' = j ∧ j' = i then 1 else 0) = if i = i' ∧ j = j' then 1 else 0 := by
  by_cases h : i = i' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩; simp [ne_of_lt h₁, ne_of_gt h₁]
  · simp [h, show ¬(i' = i ∧ j' = j) from fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩, show ¬(i' = j ∧ j' = i) from fun ⟨a, b⟩ => by omega]

private lemma typeB_dual_kronecker (n : ℕ) (a b : Fin n ⊕ TypeBRootIdx n) :
    typeBEntryLin n (typeBDualIdx n a).1 (typeBDualIdx n a).2 (Sum.elim (typeBH n) (typeBRootVec n) b) = if a = b then 1 else 0 := by
  rw [typeBEntryLin_apply]
  rcases a with i | (⟨i, j, hij⟩ | ⟨i, j, hij⟩ | ⟨i, j, hij⟩ | i | i) <;>
    rcases b with i' | (⟨i', j', hij'⟩ | ⟨i', j', hij'⟩ | ⟨i', j', hij'⟩ | i' | i') <;>
    simp only [typeBDualIdx, Sum.elim_inl, Sum.elim_inr, typeBH, typeBRootVec, typeBMk_12l, typeBMk_12r,
      typeBMk_22ll, typeBMk_22lr, typeBMk_22rl, Matrix.single, Matrix.of_apply, Pi.single_apply,
      Pi.zero_apply, Matrix.zero_apply, sub_zero, Sum.inl.injEq, Sum.inr.injEq,
      TypeBRootIdx.diff.injEq, TypeBRootIdx.sumPos.injEq, TypeBRootIdx.sumNeg.injEq,
      TypeBRootIdx.shortPos.injEq, TypeBRootIdx.shortNeg.injEq, reduceCtorEq, ↓reduceIte]
  · by_cases h : i = i' <;> simp [h, eq_comm]
  · simp [show ¬(i' = i ∧ j' = i) from fun ⟨a, b⟩ => hij' (a.trans b.symm)]
  · simp [show ¬(i' = i ∧ i' = j) from fun ⟨a, b⟩ => hij (a.symm.trans b)]
  · by_cases h : i = i' ∧ j = j'
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h, show ¬(i' = i ∧ j' = j) from fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩]
  · exact skew_kronecker_lt hij hij'
  · exact skew_kronecker_lt hij hij'

private lemma sum_single_ne {n : ℕ} (f : Fin n → Fin n → ℚ) (i j : Fin n) :
    (∑ m : Fin n, f m m * Matrix.single m m (1 : ℚ) i j) +
    (∑ x : { p : Fin n × Fin n // p.1 ≠ p.2 }, f x.1.1 x.1.2 * Matrix.single x.1.1 x.1.2 (1 : ℚ) i j) = f i j := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.single, show ∀ x : { p : Fin n × Fin n // p.1 ≠ p.2 }, ¬(x.1.1 = i ∧ x.1.2 = i) from fun x ⟨a, b⟩ => x.2 (a.trans b.symm)]
  · rw [Finset.sum_eq_zero (fun m _ => by simp [Matrix.single, show ¬(m = i ∧ m = j) from fun ⟨a, b⟩ => hij (a.symm.trans b)]),
      zero_add, Finset.sum_eq_single ⟨(i, j), hij⟩ (fun x _ hx => by simp [Matrix.single, show ¬(x.1.1 = i ∧ x.1.2 = j) from fun ⟨a, b⟩ => hx (Subtype.ext (Prod.ext a b))])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]

private lemma sum_skew_lt {n : ℕ} (f : Fin n → Fin n → ℚ) (hskew : ∀ a b, f a b = -f b a) (i j : Fin n) :
    ∑ x : { p : Fin n × Fin n // p.1 < p.2 }, f x.1.1 x.1.2 * (Matrix.single x.1.1 x.1.2 (1 : ℚ) i j - Matrix.single x.1.1 x.1.2 (1 : ℚ) j i) = f i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [Finset.sum_eq_single ⟨(i, j), hlt⟩ (fun x _ hx => by simp [Matrix.single, show ¬(x.1.1 = i ∧ x.1.2 = j) from fun ⟨a, b⟩ => hx (Subtype.ext (Prod.ext a b)),
      show ¬(x.1.1 = j ∧ x.1.2 = i) from fun ⟨a, b⟩ => by have := x.2; omega]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single, ne_of_lt hlt, ne_of_gt hlt]
  · rw [show f i i = 0 by linarith [hskew i i]]; exact Finset.sum_eq_zero fun _ _ => by simp
  · rw [Finset.sum_eq_single ⟨(j, i), hgt⟩ (fun x _ hx => by simp [Matrix.single, show ¬(x.1.1 = i ∧ x.1.2 = j) from fun ⟨a, b⟩ => by have := x.2; omega,
      show ¬(x.1.1 = j ∧ x.1.2 = i) from fun ⟨a, b⟩ => hx (Subtype.ext (Prod.ext a b))]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single, ne_of_lt hgt, ne_of_gt hgt, hskew i j]

private lemma typeB_decomp (n : ℕ) (M : Orthogonal.typeB (Fin n) ℚ) :
    M = (∑ i : Fin n, M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) • typeBH n i) +
        ∑ k : TypeBRootIdx n, M.val (typeBDualIdx n (Sum.inr k)).1 (typeBDualIdx n (Sum.inr k)).2 • typeBRootVec n k := by
  have ⟨hU, hC1, hC2, hDD, hBB, hCC⟩ := typeB_entry_relations M
  apply Subtype.ext; ext (u | i | i) (v | j | j) <;>
    simp only [typeB_val_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, sum_typeBRootIdx, typeBH, typeBRootVec, typeBDualIdx, typeBMk_11, typeBMk_12l,
      typeBMk_12r, typeBMk_21l, typeBMk_21r, typeBMk_22ll, typeBMk_22lr, typeBMk_22rl, typeBMk_22rr, Pi.zero_apply,
      Matrix.zero_apply, sub_zero, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · exact hU u v
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]
  · rw [hC1 v i]; simp [Pi.single_apply]; ring
  · exact (sum_single_ne (fun a b => M.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b))) i j).symm
  · exact (sum_skew_lt (fun a b => M.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b))) hBB i j).symm
  · rw [hC2 v i]; simp [Pi.single_apply]; ring
  · exact (sum_skew_lt (fun a b => M.val (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b))) hCC i j).symm
  · rw [hDD i j, ← sum_single_ne (fun a b => M.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b))) j i]; simp [mul_neg, Finset.sum_neg_distrib, add_comm]

private def typeBReg (n : ℕ) : typeBCartan n :=
  ⟨∑ i : Fin n, ((i.1 : ℚ) + 1) • typeBH n i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
private lemma typeBCartanCoord_reg (n : ℕ) (i : Fin n) : typeBCartanCoord n i (typeBReg n) = (i.1 : ℚ) + 1 := by
  simp [typeBCartanCoord, typeBReg, typeBH, Matrix.single]
private lemma typeBRoot_reg_ne_zero (n : ℕ) (k : TypeBRootIdx n) : typeBRoot n k (typeBReg n) ≠ 0 := by
  cases k with
  | diff i j hij => simp only [typeBRoot, LinearMap.sub_apply, typeBCartanCoord_reg]; intro h0; exact hij (Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℚ) = (j.1 : ℚ))))
  | sumPos _ _ _ => simp only [typeBRoot, LinearMap.add_apply, typeBCartanCoord_reg]; positivity
  | sumNeg i j _ => simp only [typeBRoot, LinearMap.neg_apply, LinearMap.add_apply, typeBCartanCoord_reg]; intro h0; linarith [Nat.cast_nonneg (α := ℚ) i.1, Nat.cast_nonneg (α := ℚ) j.1]
  | shortPos _ => simp only [typeBRoot, typeBCartanCoord_reg]; positivity
  | shortNeg i => simp only [typeBRoot, LinearMap.neg_apply, typeBCartanCoord_reg]; intro h0; linarith [Nat.cast_nonneg (α := ℚ) i.1]

/-- **Uniform Root-Space Decomposition of `B_n = Orthogonal.typeB (Fin n) ℚ` for ALL `n : ℕ`.** -/
def typeBRootSpaceDecomp (n : ℕ) : RootSpaceDecomp (Orthogonal.typeB (Fin n) ℚ) (TypeBRootIdx n) where
  H := typeBCartan n; H_abelian := typeBCartan_abelian n; vec := typeBRootVec n; root := typeBRoot n; isRootVec := typeB_root_brackets n
  root_ne_zero k h0 := typeBRoot_reg_ne_zero n k (by simpa using LinearMap.congr_fun h0 (typeBReg n))
  zero_weight_mem_H z hz := by
    have hdec := typeB_decomp n z; let h₀ := ∑ i : Fin n, z.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) • typeBH n i
    have hh₀ : h₀ ∈ typeBCartan n := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let c : TypeBRootIdx n → ℚ := fun k => z.val (typeBDualIdx n (Sum.inr k)).1 (typeBDualIdx n (Sum.inr k)).2
    have hsum0 : ∑ k : TypeBRootIdx n, (c k * typeBRoot n k (typeBReg n)) • typeBRootVec n k = 0 := by
      have h0 := hz (typeBReg n); rw [hdec, lie_add, typeBCartan_abelian n (typeBReg n) ⟨h₀, hh₀⟩, zero_add, lie_sum] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun k _ => by rw [lie_smul, typeB_root_brackets n k (typeBReg n), smul_smul]
    have hc : ∀ j, c j = 0 := fun j => by
      have hp := congrArg (typeBEntryLin n (typeBDualIdx n (Sum.inr j)).1 (typeBDualIdx n (Sum.inr j)).2) hsum0
      have hkr : ∀ k, typeBEntryLin n (typeBDualIdx n (Sum.inr j)).1 (typeBDualIdx n (Sum.inr j)).2 (typeBRootVec n k) = if j = k then 1 else 0 := fun k => by simpa using typeB_dual_kronecker n (Sum.inr j) (Sum.inr k)
      simp only [map_sum, map_zero, map_smul, hkr, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp
      exact (mul_eq_zero.mp hp).resolve_right (typeBRoot_reg_ne_zero n j)
    have hEq : z = h₀ := by simpa [h₀, c, hc] using hdec
    rwa [hEq]
  span_eq_top := by
    rw [eq_top_iff]; intro M _; rw [typeB_decomp n M]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The diagonal Cartan `LieSubalgebra` and explicit Cartan + root basis (`dim = n + 2 n²`) of `Orthogonal.typeB (Fin n) ℚ`. -/
def typeBCartanLie (n : ℕ) : LieSubalgebra ℚ (Orthogonal.typeB (Fin n) ℚ) := cartanLieOfDecomp (typeBRootSpaceDecomp n)
instance typeBCartanLie_isTriangularizable (n : ℕ) : LieModule.IsTriangularizable ℚ (typeBCartanLie n) (Orthogonal.typeB (Fin n) ℚ) := cartanLieOfDecomp_isTriangularizable (typeBRootSpaceDecomp n)
noncomputable def typeBBasis (n : ℕ) : Module.Basis (Fin n ⊕ TypeBRootIdx n) ℚ (Orthogonal.typeB (Fin n) ℚ) :=
  mkBasisOfDual (typeBRootSpaceDecomp n) (typeBH n) le_rfl (fun a => typeBEntryLin n (typeBDualIdx n a).1 (typeBDualIdx n a).2) (typeB_dual_kronecker n)
private lemma typeBBasis_inl (n : ℕ) (i : Fin n) : typeBBasis n (Sum.inl i) = typeBH n i := by simp [typeBBasis, mkBasisOfDual]
private lemma typeBBasis_inr (n : ℕ) (k : TypeBRootIdx n) : typeBBasis n (Sum.inr k) = typeBRootVec n k := by simp [typeBBasis, mkBasisOfDual, typeBRootSpaceDecomp]
instance typeBCartanLie_isCartanSubalgebra (n : ℕ) : (typeBCartanLie n).IsCartanSubalgebra := by
  let e := Fintype.equivFin (TypeBRootIdx n)
  exact cartanLieOfDecomp_isCartan (reindexRootSpaceDecomp (typeBRootSpaceDecomp n) e) ((typeBBasis n).reindex (Equiv.sumCongr (Equiv.refl (Fin n)) e))
    (fun i => by rw [Module.Basis.reindex_apply]; simp [typeBBasis_inl]; exact Submodule.subset_span ⟨i, rfl⟩)
    (fun k => by rw [Module.Basis.reindex_apply]; simp [reindexRootSpaceDecomp, typeBBasis_inr, typeBRootSpaceDecomp]) (typeBReg n) (fun k => typeBRoot_reg_ne_zero n (e.symm k))
end TypeBRootDecomp

/-! ### 3. Uniform `[LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ)]` for ALL `n ≥ 1` -/
section TypeBIsKilling
private lemma typeB_cartan_gram (n : ℕ) (a b : Fin n) :
    ∑ k : TypeBRootIdx n, typeBRoot n k ⟨typeBH n a, Submodule.subset_span ⟨a, rfl⟩⟩ *
      typeBRoot n k ⟨typeBH n b, Submodule.subset_span ⟨b, rfl⟩⟩ = if a = b then 4 * (n : ℚ) - 2 else 0 := by
  rw [sum_typeBRootIdx]; let δ : Fin n → Fin n → ℚ := fun x y => if x = y then 1 else 0
  have hlt_eq : ∀ f : Fin n × Fin n → ℚ, (∀ i j, f (i, j) = f (j, i)) →
      (∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f p.1) + (∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f p.1) = ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, f p.1 := fun f hsym => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) f, ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) (by simp) f]
    have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p :=
      Finset.sum_bij (fun p _ => (p.2, p.1)) (fun _ hp => by simpa using hp) (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun p hp => ⟨(p.2, p.1), by simpa using hp, rfl⟩) (fun p _ => hsym p.1 p.2)
    conv_lhs => arg 2; rw [hgt]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]; congr 1; ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt.symm
  have hδsum : ∑ i : Fin n, δ i a * δ i b = δ a b := by
    by_cases hab : a = b
    · subst hab; simp [δ]
    · simp only [δ, if_neg hab]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp_all
  have hfst : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, δ p.1.1 a * δ p.1.1 b = ((n : ℚ) - 1) * δ a b := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) (by simp) (fun p => δ p.1 a * δ p.1 b),
      show Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) = Finset.univ.biUnion fun i : Fin n => (Finset.univ.erase i).image fun j => (i, j) by ext ⟨i, j⟩; simp [ne_comm], Finset.sum_biUnion]
    · have himg : ∀ i : Fin n, ∑ p ∈ (Finset.univ.erase i).image (fun j => (i, j)), δ p.1 a * δ p.1 b = ((n : ℚ) - 1) * (δ i a * δ i b) := fun i => by
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]; dsimp only
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le a.1) a.2)), Nat.cast_one]
      simp_rw [himg, ← Finset.mul_sum, hδsum]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro _ hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2; obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2; exact hij (congrArg Prod.fst h2).symm
  have hsnd : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, δ p.1.2 a * δ p.1.2 b = ((n : ℚ) - 1) * δ a b := by
    rw [← hfst]; exact Fintype.sum_equiv ⟨fun p => ⟨(p.1.2, p.1.1), Ne.symm p.2⟩, fun p => ⟨(p.1.2, p.1.1), Ne.symm p.2⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩ _ _ fun _ => rfl
  simp_rw [typeBRoot_on_H, neg_mul_neg]
  change (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, (δ p.1.1 a - δ p.1.2 a) * (δ p.1.1 b - δ p.1.2 b)) +
    ((∑ p : { p : Fin n × Fin n // p.1 < p.2 }, (δ p.1.1 a + δ p.1.2 a) * (δ p.1.1 b + δ p.1.2 b)) + (∑ p : { p : Fin n × Fin n // p.1 < p.2 }, (δ p.1.1 a + δ p.1.2 a) * (δ p.1.1 b + δ p.1.2 b))) +
    ((∑ i : Fin n, δ i a * δ i b) + (∑ i : Fin n, δ i a * δ i b)) = _
  rw [hlt_eq (fun p => (δ p.1 a + δ p.2 a) * (δ p.1 b + δ p.2 b)) (fun _ _ => by ring), ← Finset.sum_add_distrib]
  have halg : ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, (δ p.1.1 a - δ p.1.2 a) * (δ p.1.1 b - δ p.1.2 b) + (δ p.1.1 a + δ p.1.2 a) * (δ p.1.1 b + δ p.1.2 b) = 2 * (δ p.1.1 a * δ p.1.1 b + δ p.1.2 a * δ p.1.2 b) := fun _ => by ring
  simp_rw [halg, ← Finset.mul_sum, Finset.sum_add_distrib, hfst, hsnd, hδsum]
  by_cases hab : a = b
  · simp [δ, hab]; ring
  · simp [δ, hab]

/-- Exact Killing form on the Cartan subalgebra of `Orthogonal.typeB (Fin n) ℚ`: `κ(H_a, H_b) = (4n - 2) δ_{a,b}`. -/
theorem typeB_killingForm_cartan (n : ℕ) (a b : Fin n) :
    killingForm ℚ (Orthogonal.typeB (Fin n) ℚ) (typeBH n a) (typeBH n b) = if a = b then 4 * (n : ℚ) - 2 else 0 :=
  (killingForm_cartan_eq_sum_roots_gen (typeBRootSpaceDecomp n) (typeBBasis n) (fun i => by rw [typeBBasis_inl]; exact Submodule.subset_span ⟨i, rfl⟩)
    (typeBBasis_inr n) ⟨typeBH n a, Submodule.subset_span ⟨a, rfl⟩⟩ ⟨typeBH n b, Submodule.subset_span ⟨b, rfl⟩⟩).trans (typeB_cartan_gram n a b)

private def typeBPair (n : ℕ) : TypeBRootIdx n → TypeBRootIdx n
  | .diff i j hij => .diff j i (Ne.symm hij) | .sumPos i j hij => .sumNeg i j hij
  | .sumNeg i j hij => .sumPos i j hij | .shortPos i => .shortNeg i | .shortNeg i => .shortPos i
private lemma typeB_root_pair (n : ℕ) (k : TypeBRootIdx n) : typeBRoot n (typeBPair n k) = -typeBRoot n k := by cases k <;> ext h <;> simp [typeBPair, typeBRoot]
private lemma lt_pair_eq_of_sum {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (h : ∀ m : Fin n, (if i₁ = m then (1 : ℚ) else 0) + (if j₁ = m then 1 else 0) = (if i₂ = m then 1 else 0) + (if j₂ = m then 1 else 0)) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := h i₁; have hj := h j₁; simp only [↓reduceIte, if_neg (ne_of_gt h₁), if_neg (ne_of_lt h₁), add_zero, zero_add] at hi hj
  have h1 : i₁ = i₂ ∨ i₁ = j₂ := by by_contra hc; push Not at hc; simp [Ne.symm hc.1, Ne.symm hc.2] at hi
  have h2 : j₁ = i₂ ∨ j₁ = j₂ := by by_contra hc; push Not at hc; simp [Ne.symm hc.1, Ne.symm hc.2] at hj
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
private lemma typeB_root_injective (n : ℕ) : Function.Injective (typeBRoot n) := by
  intro k₁ k₂ hk
  have hval : ∀ m, typeBRoot n k₁ ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ = typeBRoot n k₂ ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ := fun m => LinearMap.congr_fun hk _
  have hsum : ∀ k : TypeBRootIdx n, ∑ m : Fin n, typeBRoot n k ⟨typeBH n m, Submodule.subset_span ⟨m, rfl⟩⟩ =
      match k with | .diff _ _ _ => 0 | .sumPos _ _ _ => 2 | .sumNeg _ _ _ => -2 | .shortPos _ => 1 | .shortNeg _ => -1 :=
    fun k => by cases k <;> simp [typeBRoot_on_H, Finset.sum_sub_distrib, Finset.sum_add_distrib] <;> norm_num
  have hseq := Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) => hval m; rw [hsum k₁, hsum k₂] at hseq
  cases k₁ with
  | diff i₁ j₁ h₁ => cases k₂ with
    | diff i₂ j₂ _ =>
      have hi := hval i₁; have hj := hval j₁; simp only [typeBRoot_on_H, ↓reduceIte, if_neg (Ne.symm h₁), if_neg h₁, sub_zero, zero_sub] at hi hj
      have hi' : i₁ = i₂ := by by_contra hne; rw [if_neg (Ne.symm hne)] at hi; split_ifs at hi <;> norm_num at hi
      have hj' : j₁ = j₂ := by by_contra hne; rw [if_neg (Ne.symm hne)] at hj; split_ifs at hj <;> norm_num at hj
      subst hi' hj'; rfl
    | _ => norm_num at hseq
  | sumPos i₁ j₁ h₁ => cases k₂ with | sumPos i₂ j₂ h₂ => obtain ⟨rfl, rfl⟩ := lt_pair_eq_of_sum h₁ h₂ (fun m => by simpa [typeBRoot_on_H] using hval m); rfl | _ => norm_num at hseq
  | sumNeg i₁ j₁ h₁ => cases k₂ with | sumNeg i₂ j₂ h₂ => obtain ⟨rfl, rfl⟩ := lt_pair_eq_of_sum h₁ h₂ (fun m => neg_inj.mp (by simpa [typeBRoot_on_H] using hval m)); rfl | _ => norm_num at hseq
  | shortPos i₁ => cases k₂ with | shortPos i₂ => have hi : (1 : ℚ) = if i₂ = i₁ then 1 else 0 := by simpa [typeBRoot_on_H] using hval i₁
                                                  have heq : i₁ = i₂ := by by_contra h; simp [Ne.symm h] at hi
                                                  subst heq; rfl | _ => norm_num at hseq
  | shortNeg i₁ => cases k₂ with | shortNeg i₂ => have hi : (-1 : ℚ) = -(if i₂ = i₁ then 1 else 0) := by simpa [typeBRoot_on_H] using hval i₁
                                                  have heq : i₁ = i₂ := by by_contra h; simp [Ne.symm h] at hi
                                                  subst heq; rfl | _ => norm_num at hseq

private lemma typeB_bracket_diff {n : ℕ} {i j : Fin n} (hij : i ≠ j) : ⁅typeBRootVec n (.diff i j hij), typeBRootVec n (.diff j i (Ne.symm hij))⁆ = typeBH n i - typeBH n j := by
  apply Subtype.ext; ext (u | a | a) (v | b | b) <;> simp [Ring.lie_def, typeBRootVec, typeBH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
private lemma typeB_bracket_sum {n : ℕ} {i j : Fin n} (hij : i < j) : ⁅typeBRootVec n (.sumPos i j hij), typeBRootVec n (.sumNeg i j hij)⁆ = -(typeBH n i + typeBH n j) := by
  have hne : i ≠ j := ne_of_lt hij
  apply Subtype.ext; ext (u | a | a) (v | b | b) <;> simp [Ring.lie_def, typeBRootVec, typeBH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single, mul_sub, Finset.sum_sub_distrib]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
private lemma typeB_bracket_short (n : ℕ) (i : Fin n) : ⁅typeBRootVec n (.shortPos i), typeBRootVec n (.shortNeg i)⁆ = (-2 : ℚ) • typeBH n i := by
  apply Subtype.ext; ext (u | a | a) (v | b | b) <;> simp [Ring.lie_def, typeBRootVec, typeBH, Matrix.mul_apply, Fintype.sum_sum_type, Pi.single_apply, Matrix.single]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [eq_comm]

private theorem typeB_isKilling_aux (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (e : TypeBRootIdx n ≃ Fin m) : LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ) := by
  have h4n2 : (4 * (n : ℚ) - 2) ≠ 0 := by have : (1 : ℚ) ≤ (n : ℚ) := Nat.one_le_cast.mpr hn; linarith
  let D' := reindexRootSpaceDecomp (typeBRootSpaceDecomp n) e; let b' := (typeBBasis n).reindex (Equiv.sumCongr (Equiv.refl (Fin n)) e)
  have hbH_eq : ∀ i : Fin n, b' (Sum.inl i) = typeBH n i := fun i => by rw [Module.Basis.reindex_apply]; simp [typeBBasis_inl]
  have hbH : ∀ i : Fin n, b' (Sum.inl i) ∈ D'.H := fun i => by rw [hbH_eq i]; exact Submodule.subset_span ⟨i, rfl⟩
  have hbV : ∀ k : Fin m, b' (Sum.inr k) = D'.vec k := fun k => by rw [Module.Basis.reindex_apply]; simp [D', reindexRootSpaceDecomp, typeBBasis_inr, typeBRootSpaceDecomp]
  have hgram : ∀ a b : Fin n, ∑ k : Fin m, D'.root k ⟨b' (Sum.inl a), hbH a⟩ * D'.root k ⟨b' (Sum.inl b), hbH b⟩ = if a = b then 4 * (n : ℚ) - 2 else 0 := fun a b =>
    (Fintype.sum_equiv e.symm _ _ fun k => by change typeBRoot n (e.symm k) ⟨b' (Sum.inl a), hbH a⟩ * typeBRoot n (e.symm k) ⟨b' (Sum.inl b), hbH b⟩ = _; congr 2 <;> exact Subtype.ext (hbH_eq _)).trans (typeB_cartan_gram n a b)
  refine isKilling_of_rootBasis D' b' hbH hbV (fun k => e (typeBPair n (e.symm k)))
    (fun k => by change typeBRoot n (e.symm (e (typeBPair n (e.symm k)))) = -typeBRoot n (e.symm k); rw [e.symm_apply_apply, typeB_root_pair])
    (fun k₁ k₂ h => e.symm.injective (typeB_root_injective n h))
    (fun c hc j => by have h0 := hc j; simp_rw [hgram] at h0; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0; exact (mul_eq_zero.mp h0).resolve_right h4n2)
    fun k => ?_
  change ∃ h : typeBCartan n, killingForm ℚ _ (h : Orthogonal.typeB (Fin n) ℚ) ⁅typeBRootVec n (e.symm (e (typeBPair n (e.symm k)))), typeBRootVec n (e.symm k)⁆ ≠ 0
  rw [e.symm_apply_apply]; cases e.symm k with
  | diff i j hij => exact ⟨⟨typeBH n j, Submodule.subset_span ⟨j, rfl⟩⟩, by simp only [typeBPair, typeB_bracket_diff (Ne.symm hij), map_sub, typeB_killingForm_cartan, if_neg (Ne.symm hij), ↓reduceIte, sub_zero]; exact h4n2⟩
  | sumPos i j hij => have hbr : ⁅typeBRootVec n (.sumNeg i j hij), typeBRootVec n (.sumPos i j hij)⁆ = typeBH n i + typeBH n j := by rw [← lie_skew, typeB_bracket_sum hij, neg_neg]
                      exact ⟨⟨typeBH n i, Submodule.subset_span ⟨i, rfl⟩⟩, by simp only [typeBPair, hbr, map_add, typeB_killingForm_cartan, if_neg (ne_of_lt hij), ↓reduceIte, add_zero]; exact h4n2⟩
  | sumNeg i j hij => exact ⟨⟨typeBH n i, Submodule.subset_span ⟨i, rfl⟩⟩, by simp only [typeBPair, typeB_bracket_sum hij, map_neg, map_add, typeB_killingForm_cartan, if_neg (ne_of_lt hij), ↓reduceIte, add_zero]; exact neg_ne_zero.mpr h4n2⟩
  | shortPos i => have hbr : ⁅typeBRootVec n (.shortNeg i), typeBRootVec n (.shortPos i)⁆ = (2 : ℚ) • typeBH n i := by rw [← lie_skew, typeB_bracket_short n i, ← neg_smul]; norm_num
                  exact ⟨⟨typeBH n i, Submodule.subset_span ⟨i, rfl⟩⟩, by simp only [typeBPair, hbr, map_smul, smul_eq_mul, typeB_killingForm_cartan, ↓reduceIte]; exact mul_ne_zero two_ne_zero h4n2⟩
  | shortNeg i => exact ⟨⟨typeBH n i, Submodule.subset_span ⟨i, rfl⟩⟩, by simp only [typeBPair, typeB_bracket_short n i, map_smul, smul_eq_mul, typeB_killingForm_cartan, ↓reduceIte]; exact mul_ne_zero (by norm_num) h4n2⟩

/-- **Headline Theorem 1 (Uniform `[LieAlgebra.IsKilling]` for ALL `B_n`, `n ≥ 1`):** `Orthogonal.typeB (Fin n) ℚ` satisfies `IsKilling`. -/
theorem typeB_isKilling (n : ℕ) (hn : 1 ≤ n) : LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ) := typeB_isKilling_aux n hn (Fintype.equivFin (TypeBRootIdx n))
instance typeB_isKilling_neZero (n : ℕ) [NeZero n] : LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ) := typeB_isKilling n (Nat.pos_of_ne_zero (NeZero.ne n))
end TypeBIsKilling

/-! ### 4. Exact `-1 ∈ W(B_n)` & Unconditional All-Rep Anomaly Freedom for ALL `SO(2n + 1)` (`n ≥ 1`) -/
section TypeBUnconditionalAllReps
/-- **Headline Theorem 2 (`-1 ∈ W(B_n)` for ALL `n ≥ 1`):** realized as `∏ i : Fin n, s_{e_i}` via `(2 • H_i, S_i^+, -S_i^-)`. -/
theorem typeB_neg_one_in_weylGroup (n : ℕ) [NeZero n] :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (typeBCartanLie n)).weylGroup, ∀ h : typeBCartanLie n, w.coweightMap h = -h := by
  let hB : Fin n → typeBCartanLie n := fun i => ⟨(2 : ℚ) • typeBH n i, Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hSpan : ∀ h : typeBCartanLie n, ∃ c : Fin n → ℚ, h = ∑ i, c i • hB i := fun h => by
    refine ⟨fun i => (2 : ℚ)⁻¹ * h.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)), Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]; conv_lhs => rw [typeBCartan_eq_sum ⟨h.1, h.2⟩]
    exact Finset.sum_congr rfl fun i _ => by change _ = ((2 : ℚ)⁻¹ * _) • ((2 : ℚ) • typeBH n i); rw [smul_smul]; congr 1; ring
  let e : Fin n → Orthogonal.typeB (Fin n) ℚ := fun i => typeBRootVec n (.shortPos i)
  let f : Fin n → Orthogonal.typeB (Fin n) ℚ := fun i => -typeBRootVec n (.shortNeg i)
  let α : Fin n → (typeBCartanLie n → ℚ) := fun i h => typeBRoot n (.shortPos i) ⟨h.1, h.2⟩
  have he : ∀ i (h : typeBCartanLie n), ⁅(h : Orthogonal.typeB (Fin n) ℚ), e i⁆ = α i h • e i := fun i h => typeB_root_brackets n (.shortPos i) ⟨h.1, h.2⟩
  have hf : ∀ i (h : typeBCartanLie n), ⁅(h : Orthogonal.typeB (Fin n) ℚ), f i⁆ = (-α i h) • f i := fun i h => by simp only [f, α, lie_neg, typeB_root_brackets n (.shortNeg i) ⟨h.1, h.2⟩]; simp [typeBRoot]
  have hα_val : ∀ i j : Fin n, α i (hB j) = if i = j then 2 else 0 := fun i j => by simp [α, hB, typeBRoot, typeBCartanCoord, typeBH, Matrix.single, eq_comm]
  have ht : ∀ i : Fin n, IsSl2Triple (hB i : Orthogonal.typeB (Fin n) ℚ) (e i) (f i) := fun i =>
    ⟨fun hz => by have h0 := congrArg (fun M : Orthogonal.typeB (Fin n) ℚ => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) hz; simp [hB, typeBH, Matrix.single] at h0,
     by simp only [e, f, hB, lie_neg, typeB_bracket_short n i, ← neg_smul]; norm_num,
     by rw [he i (hB i), hα_val i i, if_pos rfl]; module, by rw [hf i (hB i), hα_val i i, if_pos rfl]; module⟩
  exact neg_one_in_weylGroup_of_orth_sl2Triples (typeBCartanLie n) hB hSpan e f ht α he hf (fun i j hij => by rw [hα_val i j, if_neg hij])

/-- Dual weight-space form of `-1 ∈ W(B_n)`: `∀ α : Module.Dual ℚ (typeBCartanLie n), w • α = -α`. -/
theorem typeB_neg_one_in_weylGroup_dual (n : ℕ) [NeZero n] :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (typeBCartanLie n)).weylGroup, ∀ α : Module.Dual ℚ (typeBCartanLie n), w • α = -α := by
  obtain ⟨w, hwW, hwNeg⟩ := typeB_neg_one_in_weylGroup n; exact ⟨w, hwW, (rootSystem_coweightMap_eq_neg_iff (typeBCartanLie n) w).mp hwNeg⟩

/-- **Headline Theorem 3 (`B_n = so(2n + 1)` Unconditional All-Rep Cubic Anomaly Freedom, ALL `n ≥ 1`):**
ZERO hypotheses on `ρ` across `SO(3), SO(5), SO(7), SO(9), SO(11), ...`! -/
theorem so_odd_all_fin_dim_reps_anomaly_free (n : ℕ) (hn : 1 ≤ n) {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Orthogonal.typeB (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeB (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeB (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) := by
  have : NeZero n := ⟨by omega⟩; exact isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_coweight (typeBCartanLie n) (typeB_neg_one_in_weylGroup n) ρ

/-- **All Odd-Power Cartan Trace Vanishing for `B_n = so(2n + 1)` (`n ≥ 1`):** `Tr_V((ρ h)^(2k+1)) = 0`. -/
theorem so_odd_all_fin_dim_reps_odd_pow_cartan_zero (n : ℕ) (hn : 1 ≤ n) {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Orthogonal.typeB (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : typeBCartanLie n) :
    LinearMap.trace ℚ V ((ρ (h : Orthogonal.typeB (Fin n) ℚ)) ^ (2 * k + 1)) = 0 := by
  have : NeZero n := ⟨by omega⟩; exact isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl (typeBCartanLie n) (typeB_neg_one_in_weylGroup_dual n) ρ k h

/-- Defining `(2n + 1)`-dimensional representation & non-vacuity / concrete `SO(7), SO(9)` corollaries. -/
abbrev typeBStdRep (n : ℕ) : Orthogonal.typeB (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ (TypeBIdx n → ℚ) := matLieSubalgebraStdRep (Orthogonal.typeB (Fin n) ℚ)
theorem so_odd_stdRep_unconditional_anomaly_free (n : ℕ) (hn : 1 ≤ n) :
    (∀ x y z : Orthogonal.typeB (Fin n) ℚ, repSymCubicTraceK ℚ (typeBStdRep n) x y z = 0) ∧ (∀ x : Orthogonal.typeB (Fin n) ℚ, LinearMap.trace ℚ (TypeBIdx n → ℚ) ((typeBStdRep n x) ^ 3) = 0) :=
  so_odd_all_fin_dim_reps_anomaly_free n hn (typeBStdRep n)
theorem so7_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Orthogonal.typeB (Fin 3) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeB (Fin 3) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeB (Fin 3) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  so_odd_all_fin_dim_reps_anomaly_free 3 (by decide) ρ
theorem so9_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Orthogonal.typeB (Fin 4) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeB (Fin 4) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeB (Fin 4) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  so_odd_all_fin_dim_reps_anomaly_free 4 (by decide) ρ
end TypeBUnconditionalAllReps

end EverythingIsALie.Lie.Anomalies