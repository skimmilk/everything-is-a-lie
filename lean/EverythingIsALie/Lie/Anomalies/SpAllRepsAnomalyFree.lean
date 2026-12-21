/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge

/-!
# Infinite Classical Family `C_n = Symplectic.sp (Fin n) ℚ` (`n ≥ 1`): `[IsKilling]`, `-1 ∈ W`, & Unconditional All-Rep Anomaly Freedom

Proves uniformly for ALL ranks `n ≥ 1` of Mathlib's `LieAlgebra.Symplectic.sp (Fin n) ℚ`:
1. **Uniform `RootSpaceDecomp` (`§1`):** Cartan `spCartan n`, `2 n²` root vectors (`E_{i,j}`, `B_{i,j}`, `C_{i,j}`), dual basis `spBasis n`, and `spRootSpaceDecomp n`.
2. **Uniform `[LieAlgebra.IsKilling]` (`§2`):** exact Gram identity `κ(H_a, H_b) = (4 n + 4) δ_{a b}` and `sp_isKilling` via `isKilling_of_rootBasis`.
3. **Exact `-1 ∈ W(C_n)` (`§3`):** realized as `∏ i : Fin n, s_{2 e_i}` from the `n` orthogonal long-root `sl₂`-triples `(H_i, B_{i,i}, C_{i,i})`.
4. **Unconditional All-Rep Cubic & Odd-Power Anomaly Freedom (`§4`):** `sp_all_fin_dim_reps_anomaly_free` and `sp_all_fin_dim_reps_cartan_odd_pow_zero` (zero hypotheses on `ρ`), plus defining & adjoint witnesses.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Block Characterization, Cartan Subalgebra & Uniform `RootSpaceDecomp` for `sp(2n)` -/
section SpRootSpaceDecomp
private lemma sp_mem_iff {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ) :
    M ∈ Symplectic.sp (Fin n) ℚ ↔ Mᵀ * Matrix.J (Fin n) ℚ + Matrix.J (Fin n) ℚ * M = 0 := by
  rw [Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
private lemma spMk_mem {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    Matrix.fromBlocks A B C (-Aᵀ) ∈ Symplectic.sp (Fin n) ℚ := by
  rw [sp_mem_iff, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [hB, hC, ← Matrix.fromBlocks_zero]
/-- Construct `fromBlocks A B C (-Aᵀ) ∈ Symplectic.sp (Fin n) ℚ` for symmetric `B, C`. -/
def spMk {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) (hB : Bᵀ = B) (hC : Cᵀ = C) : Symplectic.sp (Fin n) ℚ :=
  ⟨Matrix.fromBlocks A B C (-Aᵀ), spMk_mem A B C hB hC⟩
private lemma sp_entry_relations {n : ℕ} (M : Symplectic.sp (Fin n) ℚ) :
    (∀ i j : Fin n, M.val (Sum.inr i) (Sum.inr j) = -M.val (Sum.inl j) (Sum.inl i)) ∧
    (∀ i j : Fin n, M.val (Sum.inl i) (Sum.inr j) = M.val (Sum.inl j) (Sum.inr i)) ∧
    (∀ i j : Fin n, M.val (Sum.inr i) (Sum.inl j) = M.val (Sum.inr j) (Sum.inl i)) := by
  have h0 := (sp_mem_iff M.val).mp M.2
  rw [← Matrix.fromBlocks_toBlocks M.val, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero] at h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at h0
  obtain ⟨hC, hAD, _, hB⟩ := Matrix.fromBlocks_inj.mp h0
  exact ⟨fun i j => by have h := congrFun (congrFun hAD i) j; simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] at h; linarith,
    fun i j => by have h := congrFun (congrFun hB j) i; simp [Matrix.toBlocks₁₂] at h; linarith,
    fun i j => by have h := congrFun (congrFun hC i) j; simp [Matrix.toBlocks₂₁] at h; linarith⟩
/-- Symmetric unit matrix with `1` at `(i, j)` and `(j, i)` (single `1` at `(i, i)` if `i = j`). -/
def spSymSingle {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (1 : ℚ) else 0
private lemma spSymSingle_transpose {n : ℕ} (i j : Fin n) : (spSymSingle i j)ᵀ = spSymSingle i j := by ext a b; simp [spSymSingle, and_comm, or_comm]
private lemma transpose_single_one {n : ℕ} (i j : Fin n) : (Matrix.single i j (1 : ℚ))ᵀ = Matrix.single j i (1 : ℚ) := by ext a b; simp [Matrix.single, and_comm]
/-- Cartan generator `H_i = fromBlocks (single i i 1) 0 0 (-single i i 1)` of `sp(2n)`. -/
def spH {n : ℕ} (i : Fin n) : Symplectic.sp (Fin n) ℚ := spMk (Matrix.single i i 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
/-- Root vector `E_{i, j}` (`i ≠ j`) of weight `e_i - e_j`. -/
def spE {n : ℕ} (i j : Fin n) : Symplectic.sp (Fin n) ℚ := spMk (Matrix.single i j 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
/-- Upper-right root vector `B_{i, j}` (`i ≤ j`) of weight `e_i + e_j` (`2 e_i` if `i = j`). -/
def spB {n : ℕ} (i j : Fin n) : Symplectic.sp (Fin n) ℚ := spMk 0 (spSymSingle i j) 0 (spSymSingle_transpose i j) Matrix.transpose_zero
/-- Lower-left root vector `C_{i, j}` (`i ≤ j`) of weight `-(e_i + e_j)` (`-2 e_i` if `i = j`). -/
def spC {n : ℕ} (i j : Fin n) : Symplectic.sp (Fin n) ℚ := spMk 0 0 (spSymSingle i j) Matrix.transpose_zero (spSymSingle_transpose i j)
/-- Diagonal Cartan submodule `spCartan n = span {H_0, ..., H_{n-1}}` of `Symplectic.sp (Fin n) ℚ`. -/
def spCartan (n : ℕ) : Submodule ℚ (Symplectic.sp (Fin n) ℚ) := Submodule.span ℚ (Set.range (spH (n := n)))
abbrev SpDiffIdx (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }
abbrev SpLeIdx (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }
/-- Root index type for `C_n = Symplectic.sp (Fin n) ℚ` (`2 n²` roots). -/
abbrev SpRootIdx (n : ℕ) := SpDiffIdx n ⊕ (SpLeIdx n ⊕ SpLeIdx n)
/-- Root vectors of `Symplectic.sp (Fin n) ℚ` indexed by `SpRootIdx n`. -/
def spRootVec (n : ℕ) : SpRootIdx n → Symplectic.sp (Fin n) ℚ
  | Sum.inl p => spE p.1.1 p.1.2 | Sum.inr (Sum.inl p) => spB p.1.1 p.1.2 | Sum.inr (Sum.inr p) => spC p.1.1 p.1.2
private def spEntryLin (n : ℕ) (r s : Fin n ⊕ Fin n) : Symplectic.sp (Fin n) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun M => M.val r s, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] private lemma spEntryLin_apply (n : ℕ) (r s : Fin n ⊕ Fin n) (M : Symplectic.sp (Fin n) ℚ) : spEntryLin n r s M = M.val r s := rfl
/-- Linear root functionals on `spCartan n` indexed by `SpRootIdx n`. -/
def spRoot (n : ℕ) : SpRootIdx n → (spCartan n →ₗ[ℚ] ℚ)
  | Sum.inl p => (spEntryLin n (Sum.inl p.1.1) (Sum.inl p.1.1) - spEntryLin n (Sum.inl p.1.2) (Sum.inl p.1.2)).comp (spCartan n).subtype
  | Sum.inr (Sum.inl p) => (spEntryLin n (Sum.inl p.1.1) (Sum.inl p.1.1) + spEntryLin n (Sum.inl p.1.2) (Sum.inl p.1.2)).comp (spCartan n).subtype
  | Sum.inr (Sum.inr p) => (-(spEntryLin n (Sum.inl p.1.1) (Sum.inl p.1.1) + spEntryLin n (Sum.inl p.1.2) (Sum.inl p.1.2))).comp (spCartan n).subtype

private lemma spCartan_val_eq_fromBlocks {n : ℕ} {h : Symplectic.sp (Fin n) ℚ} (hh : h ∈ spCartan n) :
    h.val = Matrix.fromBlocks (Matrix.diagonal fun i => h.val (Sum.inl i) (Sum.inl i)) 0 0 (-Matrix.diagonal fun i => h.val (Sum.inl i) (Sum.inl i)) := by
  have hex : ∃ d : Fin n → ℚ, h.val = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) := by
    refine Submodule.span_induction ?_ ⟨0, by simp [← Matrix.fromBlocks_zero]⟩ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩; refine ⟨fun a => if a = i then 1 else 0, ?_⟩
      have hdiag : Matrix.single i i (1 : ℚ) = Matrix.diagonal (fun a => if a = i then 1 else 0) := by
        ext a b; by_cases hab : a = b; · subst hab; simp [Matrix.single, Matrix.diagonal, eq_comm]
        · simp [Matrix.single, Matrix.diagonal, hab]; intro h1 h2; exact absurd (h1.symm.trans h2) hab
      change Matrix.fromBlocks (Matrix.single i i 1) 0 0 (-(Matrix.single i i 1)ᵀ) = _; rw [hdiag, Matrix.diagonal_transpose]
    · rintro x y _ _ ⟨d₁, hx⟩ ⟨d₂, hy⟩; refine ⟨d₁ + d₂, ?_⟩; change x.val + y.val = _
      have hd : Matrix.diagonal d₁ + Matrix.diagonal d₂ = Matrix.diagonal (d₁ + d₂) := by ext a b; simp [Matrix.diagonal]; split_ifs <;> simp
      rw [hx, hy, Matrix.fromBlocks_add, add_zero, ← neg_add, hd]
    · rintro c x _ ⟨d, hx⟩; refine ⟨c • d, ?_⟩; change c • x.val = _; rw [hx, Matrix.fromBlocks_smul, Matrix.diagonal_smul, smul_zero, smul_neg]
  obtain ⟨d, hd⟩ := hex; have hd_eq : d = fun i => h.val (Sum.inl i) (Sum.inl i) := funext fun i => by rw [hd]; simp
  rwa [hd_eq] at hd
private lemma spCartan_abelian {n : ℕ} (h₁ h₂ : spCartan n) : ⁅(h₁ : Symplectic.sp (Fin n) ℚ), (h₂ : Symplectic.sp (Fin n) ℚ)⁆ = 0 := by
  apply Subtype.ext; change h₁.1.val * h₂.1.val - h₂.1.val * h₁.1.val = 0
  rw [spCartan_val_eq_fromBlocks h₁.2, spCartan_val_eq_fromBlocks h₂.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.diagonal_mul_diagonal]
  rw [sub_eq_zero]; congr 1 <;> (ext a b; simp [mul_comm])
private lemma spCartan_bracket_E {n : ℕ} (h : spCartan n) (i j : Fin n) :
    ⁅(h : Symplectic.sp (Fin n) ℚ), spE i j⁆ = (h.1.val (Sum.inl i) (Sum.inl i) - h.1.val (Sum.inl j) (Sum.inl j)) • spE i j := by
  apply Subtype.ext; let d : Fin n → ℚ := fun a => h.1.val (Sum.inl a) (Sum.inl a)
  change h.1.val * (spE i j).val - (spE i j).val * h.1.val = (d i - d j) • (spE i j).val; rw [spCartan_val_eq_fromBlocks h.2]
  change Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) * Matrix.fromBlocks (Matrix.single i j 1) 0 0 (-(Matrix.single i j 1)ᵀ) -
    Matrix.fromBlocks (Matrix.single i j 1) 0 0 (-(Matrix.single i j 1)ᵀ) * Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) =
    (d i - d j) • Matrix.fromBlocks (Matrix.single i j 1) 0 0 (-(Matrix.single i j 1)ᵀ)
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single]
  · by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  · by_cases ha : i = b <;> by_cases hb : j = a <;> simp [ha, hb]
private lemma spCartan_bracket_B {n : ℕ} (h : spCartan n) (i j : Fin n) :
    ⁅(h : Symplectic.sp (Fin n) ℚ), spB i j⁆ = (h.1.val (Sum.inl i) (Sum.inl i) + h.1.val (Sum.inl j) (Sum.inl j)) • spB i j := by
  apply Subtype.ext; let d : Fin n → ℚ := fun a => h.1.val (Sum.inl a) (Sum.inl a)
  change h.1.val * (spB i j).val - (spB i j).val * h.1.val = (d i + d j) • (spB i j).val; rw [spCartan_val_eq_fromBlocks h.2]
  change Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) * Matrix.fromBlocks 0 (spSymSingle i j) 0 0 -
    Matrix.fromBlocks 0 (spSymSingle i j) 0 0 * Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) =
    (d i + d j) • Matrix.fromBlocks 0 (spSymSingle i j) 0 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, spSymSingle]
  by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i); · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_comm]
  · simp [h1]
private lemma spCartan_bracket_C {n : ℕ} (h : spCartan n) (i j : Fin n) :
    ⁅(h : Symplectic.sp (Fin n) ℚ), spC i j⁆ = (-(h.1.val (Sum.inl i) (Sum.inl i) + h.1.val (Sum.inl j) (Sum.inl j))) • spC i j := by
  apply Subtype.ext; let d : Fin n → ℚ := fun a => h.1.val (Sum.inl a) (Sum.inl a)
  change h.1.val * (spC i j).val - (spC i j).val * h.1.val = (-(d i + d j)) • (spC i j).val; rw [spCartan_val_eq_fromBlocks h.2]
  change Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) * Matrix.fromBlocks 0 0 (spSymSingle i j) 0 -
    Matrix.fromBlocks 0 0 (spSymSingle i j) 0 * Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) =
    (-(d i + d j)) • Matrix.fromBlocks 0 0 (spSymSingle i j) 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, spSymSingle]
  by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i); · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp; ring)
  · simp [h1]
private def spDualIdx (n : ℕ) : Fin n ⊕ SpRootIdx n → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)
  | Sum.inl i => (Sum.inl i, Sum.inl i) | Sum.inr (Sum.inl p) => (Sum.inl p.1.1, Sum.inl p.1.2)
  | Sum.inr (Sum.inr (Sum.inl p)) => (Sum.inl p.1.1, Sum.inr p.1.2) | Sum.inr (Sum.inr (Sum.inr p)) => (Sum.inr p.1.1, Sum.inl p.1.2)
private lemma spSymSingle_apply_le {n : ℕ} (p q : SpLeIdx n) : spSymSingle q.1.1 q.1.2 p.1.1 p.1.2 = if p = q then (1 : ℚ) else 0 := by
  simp only [spSymSingle, Matrix.of_apply]; by_cases hpq : p = q; · subst hpq; simp
  · rw [if_neg hpq, if_neg]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hpq (Subtype.ext (Prod.ext h1 h2))
    · have h1' : p.1.1 = q.1.1 := le_antisymm (p.2.trans (le_of_eq h2)) (q.2.trans (le_of_eq h1.symm))
      exact hpq (Subtype.ext (Prod.ext h1' (h2.trans (h1'.symm.trans h1))))
private lemma spDual_ortho {n : ℕ} (a b : Fin n ⊕ SpRootIdx n) :
    spEntryLin n (spDualIdx n a).1 (spDualIdx n a).2 (Sum.elim (spH (n := n)) (spRootVec n) b) = if a = b then (1 : ℚ) else 0 := by
  rcases a with i | (p | (p | p)) <;> rcases b with j | (q | (q | q)) <;> simp [spDualIdx, spH, spRootVec, spE, spB, spC, spMk, Matrix.single]
  · by_cases h : i = j <;> simp [h, eq_comm]
  · intro hi hj; exact absurd (hi.trans hj.symm) q.2
  · intro hi hj; exact absurd (hi.symm.trans hj) p.2
  · by_cases h : p = q; · subst h; simp
    · have hne : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ => h (Subtype.ext (Prod.ext h1.symm h2.symm)); simp [h, hne]
  · exact spSymSingle_apply_le p q
  · exact spSymSingle_apply_le p q

private lemma sp_decomp {n : ℕ} (M : Symplectic.sp (Fin n) ℚ) :
    M = (∑ i : Fin n, M.val (Sum.inl i) (Sum.inl i) • spH i) +
      ∑ k : SpRootIdx n, M.val (spDualIdx n (Sum.inr k)).1 (spDualIdx n (Sum.inr k)).2 • spRootVec n k := by
  obtain ⟨hDD, hBB, hCC⟩ := sp_entry_relations M
  have hcoeAdd : ∀ x y : Symplectic.sp (Fin n) ℚ, (x + y).val = x.val + y.val := fun _ _ => rfl
  have hdiagOff : ∀ (a b : Fin n), (∑ i : Fin n, M.val (Sum.inl i) (Sum.inl i) * Matrix.single i i (1 : ℚ) a b) +
      (∑ p : SpDiffIdx n, M.val (Sum.inl p.1.1) (Sum.inl p.1.2) * Matrix.single p.1.1 p.1.2 (1 : ℚ) a b) = M.val (Sum.inl a) (Sum.inl b) := fun a b => by
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a (fun i _ hia => by simp [Matrix.single, hia]) (fun h => absurd (Finset.mem_univ a) h),
        Finset.sum_eq_zero fun p _ => by simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) p.2]; simp [Matrix.single]
    · rw [Finset.sum_eq_zero fun i _ => by simp [Matrix.single]; intro h1 h2; exact absurd (h1.symm.trans h2) hab,
        Finset.sum_eq_single (⟨(a, b), hab⟩ : SpDiffIdx n)
          (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Subtype.ext (Prod.ext h1 h2)) hp) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
  have hleSum : ∀ (g : Fin n → Fin n → ℚ), (∀ a b, g a b = g b a) → ∀ a b : Fin n, ∑ p : SpLeIdx n, g p.1.1 p.1.2 * spSymSingle p.1.1 p.1.2 a b = g a b := fun g hg a b => by
    by_cases hab : a ≤ b
    · rw [Finset.sum_eq_single (⟨(a, b), hab⟩ : SpLeIdx n) (fun p _ hp => by have h0 := spSymSingle_apply_le ⟨(a, b), hab⟩ p; rw [if_neg (Ne.symm hp)] at h0; rw [h0, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [spSymSingle]
    · have hba : b ≤ a := le_of_not_ge hab
      rw [Finset.sum_eq_single (⟨(b, a), hba⟩ : SpLeIdx n) (fun p _ hp => by
        have h0 := spSymSingle_apply_le ⟨(b, a), hba⟩ p; rw [if_neg (Ne.symm hp)] at h0
        have hsym : spSymSingle p.1.1 p.1.2 a b = spSymSingle p.1.1 p.1.2 b a := by simpa using congrFun (congrFun (spSymSingle_transpose p.1.1 p.1.2) b) a
        rw [hsym, h0, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]; simp [spSymSingle, hg a b]
  apply Subtype.ext; ext (a | a) (b | b) <;>
    simp only [hcoeAdd, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, spDualIdx, spRootVec, spH, spE, spB, spC, spMk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · exact (hdiagOff a b).symm
  · exact (hleSum (fun x y => M.val (Sum.inl x) (Sum.inr y)) hBB a b).symm
  · exact (hleSum (fun x y => M.val (Sum.inr x) (Sum.inl y)) hCC a b).symm
  · rw [hDD a b, ← hdiagOff b a, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]; simp [mul_neg]

/-- Regular Cartan element `hReg = ∑ i, (i + 1) • H_i ∈ spCartan n` separating all `2 n²` roots. -/
def spRegularCartan (n : ℕ) : spCartan n :=
  ⟨∑ i : Fin n, ((i.val : ℚ) + 1) • spH i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
private lemma spRegularCartan_diag (n : ℕ) (a : Fin n) : (spRegularCartan n).1.val (Sum.inl a) (Sum.inl a) = (a.val : ℚ) + 1 := by
  simp only [spRegularCartan, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spH, spMk, Matrix.fromBlocks_apply₁₁]
  rw [Finset.sum_eq_single a (fun i _ hia => by simp [Matrix.single, hia]) (fun ha => absurd (Finset.mem_univ a) ha)]; simp [Matrix.single]
private lemma spRoot_regular_ne_zero (n : ℕ) (k : SpRootIdx n) : spRoot n k (spRegularCartan n) ≠ 0 := by
  rcases k with p | (p | p)
  · change (spRegularCartan n).1.val (Sum.inl p.1.1) (Sum.inl p.1.1) - (spRegularCartan n).1.val (Sum.inl p.1.2) (Sum.inl p.1.2) ≠ 0
    rw [spRegularCartan_diag, spRegularCartan_diag]; exact fun h => p.2 (Fin.ext (Nat.cast_injective (by linarith : (p.1.1.val : ℚ) = p.1.2.val)))
  · change (spRegularCartan n).1.val (Sum.inl p.1.1) (Sum.inl p.1.1) + (spRegularCartan n).1.val (Sum.inl p.1.2) (Sum.inl p.1.2) ≠ 0
    rw [spRegularCartan_diag, spRegularCartan_diag]; positivity
  · change -((spRegularCartan n).1.val (Sum.inl p.1.1) (Sum.inl p.1.1) + (spRegularCartan n).1.val (Sum.inl p.1.2) (Sum.inl p.1.2)) ≠ 0
    rw [spRegularCartan_diag, spRegularCartan_diag]; linarith [show (0 : ℚ) ≤ p.1.1.val from Nat.cast_nonneg _, show (0 : ℚ) ≤ p.1.2.val from Nat.cast_nonneg _]

/-- **Uniform Root-Space Decomposition of `C_n = Symplectic.sp (Fin n) ℚ` for ALL `n : ℕ`.** -/
def spRootSpaceDecomp (n : ℕ) : RootSpaceDecomp (Symplectic.sp (Fin n) ℚ) (SpRootIdx n) where
  H := spCartan n; H_abelian := spCartan_abelian; vec := spRootVec n; root := spRoot n
  root_ne_zero k hz := spRoot_regular_ne_zero n k (by simpa using LinearMap.congr_fun hz (spRegularCartan n))
  isRootVec k h := by rcases k with p | (p | p); exacts [spCartan_bracket_E h p.1.1 p.1.2, spCartan_bracket_B h p.1.1 p.1.2, spCartan_bracket_C h p.1.1 p.1.2]
  zero_weight_mem_H z hz := by
    let cH : Symplectic.sp (Fin n) ℚ := ∑ i : Fin n, z.val (Sum.inl i) (Sum.inl i) • spH i
    have hcH : cH ∈ spCartan n := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let cR : SpRootIdx n → ℚ := fun k => z.val (spDualIdx n (Sum.inr k)).1 (spDualIdx n (Sum.inr k)).2
    have hdec : z = cH + ∑ k : SpRootIdx n, cR k • spRootVec n k := sp_decomp z
    have hsum0 : ∑ k : SpRootIdx n, (cR k * spRoot n k (spRegularCartan n)) • spRootVec n k = 0 := by
      have h0 := hz (spRegularCartan n); rw [hdec, lie_add, spCartan_abelian (spRegularCartan n) ⟨cH, hcH⟩, zero_add, lie_sum] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun k _ => ?_; rw [lie_smul]; rcases k with p | (p | p)
      · rw [spRootVec, spCartan_bracket_E, smul_smul]; rfl
      · rw [spRootVec, spCartan_bracket_B, smul_smul]; rfl
      · rw [spRootVec, spCartan_bracket_C, smul_smul]; rfl
    have hcR : ∀ j : SpRootIdx n, cR j = 0 := fun j => by
      have hp := congrArg (spEntryLin n (spDualIdx n (Sum.inr j)).1 (spDualIdx n (Sum.inr j)).2) hsum0; rw [map_sum, map_zero] at hp
      have hterm : ∀ k : SpRootIdx n, spEntryLin n (spDualIdx n (Sum.inr j)).1 (spDualIdx n (Sum.inr j)).2
          ((cR k * spRoot n k (spRegularCartan n)) • spRootVec n k) = if j = k then cR k * spRoot n k (spRegularCartan n) else 0 := fun k => by
        rw [map_smul, smul_eq_mul]; have ho := spDual_ortho (n := n) (Sum.inr j) (Sum.inr k)
        change cR k * spRoot n k (spRegularCartan n) * spEntryLin n (spDualIdx n (Sum.inr j)).1 (spDualIdx n (Sum.inr j)).2 (Sum.elim (spH (n := n)) (spRootVec n) (Sum.inr k)) = _
        rw [ho]; by_cases hjk : j = k <;> simp [hjk]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp; exact (mul_eq_zero.mp hp).resolve_right (spRoot_regular_ne_zero n j)
    rw [hdec]; simpa [hcR] using hcH
  span_eq_top := by
    rw [eq_top_iff]; intro z _; rw [sp_decomp z]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
/-- Root-vector basis of `Symplectic.sp (Fin n) ℚ` indexed by `Fin n ⊕ SpRootIdx n`. -/
noncomputable def spBasis (n : ℕ) : Module.Basis (Fin n ⊕ SpRootIdx n) ℚ (Symplectic.sp (Fin n) ℚ) :=
  Module.Basis.mk (v := Sum.elim (spH (n := n)) (spRootVec n))
    (Fintype.linearIndependent_iff.mpr fun c hc a => by
      have hp := congrArg (spEntryLin n (spDualIdx n a).1 (spDualIdx n a).2) hc
      simp only [map_sum, map_smul, map_zero, spDual_ortho, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp; exact hp)
    (by rw [← (spRootSpaceDecomp n).span_eq_top]; exact sup_le (Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩) (Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨Sum.inr k, hk⟩))
private lemma spBasis_apply (n : ℕ) (a : Fin n ⊕ SpRootIdx n) : spBasis n a = Sum.elim (spH (n := n)) (spRootVec n) a := by simp [spBasis]
end SpRootSpaceDecomp

/-! ### 2. Uniform `[LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ)]` for ALL `n ≥ 1` -/
section SpIsKilling
private lemma spH_mem_cartan {n : ℕ} (i : Fin n) : spH i ∈ spCartan n := Submodule.subset_span ⟨i, rfl⟩
private lemma spH_diag {n : ℕ} (i a : Fin n) : (spH i).val (Sum.inl a) (Sum.inl a) = if a = i then (1 : ℚ) else 0 := by by_cases h : a = i <;> simp [spH, spMk, Matrix.single, h, Ne.symm]
private lemma spRoot_on_spH {n : ℕ} (k : SpRootIdx n) (a : Fin n) :
    spRoot n k ⟨spH a, spH_mem_cartan a⟩ = match k with
      | Sum.inl p => (if p.1.1 = a then (1 : ℚ) else 0) - (if p.1.2 = a then 1 else 0)
      | Sum.inr (Sum.inl p) => (if p.1.1 = a then (1 : ℚ) else 0) + (if p.1.2 = a then 1 else 0)
      | Sum.inr (Sum.inr p) => -((if p.1.1 = a then (1 : ℚ) else 0) + (if p.1.2 = a then 1 else 0)) := by rcases k with p | (p | p) <;> simp [spRoot, spH_diag]
private lemma sum_subtype_eq_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (g : α → ℚ) :
    ∑ p : {x : α // P x}, g p.1 = ∑ x : α, if P x then g x else 0 := by rw [← Finset.sum_filter]; exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) g).symm
private lemma sum_delta_quad {n : ℕ} (a b : Fin n) (s : ℚ) :
    ∑ i : Fin n, ∑ j : Fin n, ((if i = a then (1 : ℚ) else 0) + s * (if j = a then 1 else 0)) *
      ((if i = b then (1 : ℚ) else 0) + s * (if j = b then 1 else 0)) = (1 + s ^ 2) * (n : ℚ) * (if a = b then 1 else 0) + 2 * s := by
  let δ : Fin n → Fin n → ℚ := fun x y => if x = y then 1 else 0
  have hs1 : ∀ x : Fin n, ∑ j : Fin n, δ j x = 1 := fun x => by simp [δ]
  have hs2 : ∑ j : Fin n, δ j a * δ j b = δ a b := by simp [δ, mul_ite, mul_one, mul_zero]; by_cases h : a = b <;> simp [h, Ne.symm]
  have hinner : ∀ i : Fin n, ∑ j : Fin n, (δ i a + s * δ j a) * (δ i b + s * δ j b) = (n : ℚ) * (δ i a * δ i b) + s * δ i a + s * δ i b + s ^ 2 * δ a b := fun i => by
    have hexp : ∀ j : Fin n, (δ i a + s * δ j a) * (δ i b + s * δ j b) = δ i a * δ i b + s * δ i a * δ j b + s * δ i b * δ j a + s ^ 2 * (δ j a * δ j b) := fun j => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hs1, hs2, mul_one]
  change ∑ i : Fin n, ∑ j : Fin n, (δ i a + s * δ j a) * (δ i b + s * δ j b) = _
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs1, hs2, mul_one]; ring

/-- Exact Cartan Killing-Gram sum: `∑_{α ∈ Φ(C_n)} α(H_a) α(H_b) = (4 n + 4) δ_{a b}` for ALL `n`. -/
theorem sp_root_gram_sum (n : ℕ) (a b : Fin n) :
    ∑ k : SpRootIdx n, spRoot n k ⟨spH a, spH_mem_cartan a⟩ * spRoot n k ⟨spH b, spH_mem_cartan b⟩ = if a = b then (4 * (n : ℚ) + 4) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  let δ : Fin n → Fin n → ℚ := fun x y => if x = y then 1 else 0; let f : Fin n → Fin n → ℚ := fun i j => (δ i a + δ j a) * (δ i b + δ j b)
  have hD : ∑ p : SpDiffIdx n, spRoot n (Sum.inl p) ⟨spH a, spH_mem_cartan a⟩ * spRoot n (Sum.inl p) ⟨spH b, spH_mem_cartan b⟩ = (2 * (n : ℚ)) * δ a b - 2 := by
    simp only [spRoot_on_spH]; rw [sum_subtype_eq_ite (fun p : Fin n × Fin n => p.1 ≠ p.2) (fun p => (δ p.1 a - δ p.2 a) * (δ p.1 b - δ p.2 b))]
    have hEq : ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then (δ p.1 a - δ p.2 a) * (δ p.1 b - δ p.2 b) else 0) =
        ∑ p : Fin n × Fin n, (δ p.1 a + (-1) * δ p.2 a) * (δ p.1 b + (-1) * δ p.2 b) := Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]; ring
    rw [hEq, Fintype.sum_prod_type, sum_delta_quad a b (-1)]; ring
  have hLe2 : 2 * ∑ p : SpLeIdx n, f p.1.1 p.1.2 = (∑ i : Fin n, ∑ j : Fin n, f i j) + ∑ i : Fin n, f i i := by
    have h1 := sum_subtype_eq_ite (fun p : Fin n × Fin n => p.1 ≤ p.2) (fun p => f p.1 p.2)
    have h2 : ∑ p : SpLeIdx n, f p.1.1 p.1.2 = ∑ p : Fin n × Fin n, if p.2 ≤ p.1 then f p.1 p.2 else 0 := by
      rw [h1]; exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p => by
        change (if p.1 ≤ p.2 then f p.1 p.2 else 0) = if p.1 ≤ p.2 then f p.2 p.1 else 0
        by_cases h : p.1 ≤ p.2; · simp [h, f]; ring
        · simp [h]
    have hdiag : ∑ i : Fin n, f i i = ∑ p : Fin n × Fin n, if p.1 = p.2 then f p.1 p.2 else 0 := by rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by simp
    calc 2 * ∑ p : SpLeIdx n, f p.1.1 p.1.2 = (∑ p : SpLeIdx n, f p.1.1 p.1.2) + ∑ p : SpLeIdx n, f p.1.1 p.1.2 := two_mul _
      _ = (∑ p : Fin n × Fin n, if p.1 ≤ p.2 then f p.1 p.2 else 0) + ∑ p : Fin n × Fin n, if p.2 ≤ p.1 then f p.1 p.2 else 0 := congrArg₂ (· + ·) h1 h2
      _ = ∑ p : Fin n × Fin n, ((if p.1 ≤ p.2 then f p.1 p.2 else 0) + (if p.2 ≤ p.1 then f p.1 p.2 else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ p : Fin n × Fin n, (f p.1 p.2 + if p.1 = p.2 then f p.1 p.2 else 0) := Finset.sum_congr rfl fun p _ => by
          rcases lt_trichotomy p.1 p.2 with h | h | h; exacts [by simp [le_of_lt h, not_le_of_gt h, ne_of_lt h], by simp [h], by simp [le_of_lt h, not_le_of_gt h, ne_of_gt h]]
      _ = (∑ i : Fin n, ∑ j : Fin n, f i j) + ∑ i : Fin n, f i i := by rw [Finset.sum_add_distrib, Fintype.sum_prod_type, hdiag]
  have hAll : ∑ i : Fin n, ∑ j : Fin n, f i j = (2 * (n : ℚ)) * δ a b + 2 := by have h := sum_delta_quad a b 1; simp only [one_mul] at h; rw [h]; ring
  have hDiag : ∑ i : Fin n, f i i = 4 * δ a b := by
    have hfii : ∀ i : Fin n, f i i = 4 * (δ i a * δ i b) := fun i => by simp only [f]; ring
    simp only [hfii, ← Finset.mul_sum]; congr 1; simp [δ, mul_ite, mul_one, mul_zero]; by_cases h : a = b <;> simp [h, Ne.symm]
  have hPN : (∑ p : SpLeIdx n, spRoot n (Sum.inr (Sum.inl p)) ⟨spH a, spH_mem_cartan a⟩ * spRoot n (Sum.inr (Sum.inl p)) ⟨spH b, spH_mem_cartan b⟩) +
      (∑ p : SpLeIdx n, spRoot n (Sum.inr (Sum.inr p)) ⟨spH a, spH_mem_cartan a⟩ * spRoot n (Sum.inr (Sum.inr p)) ⟨spH b, spH_mem_cartan b⟩) =
      2 * ∑ p : SpLeIdx n, f p.1.1 p.1.2 := by simp only [spRoot_on_spH, neg_mul_neg, two_mul]; rfl
  rw [hD, hPN, hLe2, hAll, hDiag]; by_cases hab : a = b; · simp [δ, hab]; ring
  · simp [δ, hab]

private lemma sp_killingForm_H {n : ℕ} (a b : Fin n) : killingForm ℚ (Symplectic.sp (Fin n) ℚ) (spH a) (spH b) = if a = b then (4 * (n : ℚ) + 4) else 0 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (spBasis n), Matrix.trace, Fintype.sum_sum_type]
  have hL : ∑ i : Fin n, Matrix.diag (LinearMap.toMatrix (spBasis n) (spBasis n) (LieAlgebra.ad ℚ _ (spH a) ∘ₗ LieAlgebra.ad ℚ _ (spH b))) (Sum.inl i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, spBasis_apply, spCartan_abelian ⟨spH b, spH_mem_cartan b⟩ ⟨spH i, spH_mem_cartan i⟩]
  rw [hL, zero_add, ← sp_root_gram_sum n a b]; refine Finset.sum_congr rfl fun k _ => ?_
  have hact : (LieAlgebra.ad ℚ _ (spH a) ∘ₗ LieAlgebra.ad ℚ _ (spH b)) (spBasis n (Sum.inr k)) =
      (spRoot n k ⟨spH a, spH_mem_cartan a⟩ * spRoot n k ⟨spH b, spH_mem_cartan b⟩) • spBasis n (Sum.inr k) := by
    change ⁅spH a, ⁅spH b, spBasis n (Sum.inr k)⁆⁆ = _; rw [spBasis_apply, Sum.elim_inr]
    have h1 : ⁅spH b, spRootVec n k⁆ = spRoot n k ⟨spH b, spH_mem_cartan b⟩ • spRootVec n k := (spRootSpaceDecomp n).isRootVec k ⟨spH b, spH_mem_cartan b⟩
    have h2 : ⁅spH a, spRootVec n k⁆ = spRoot n k ⟨spH a, spH_mem_cartan a⟩ • spRootVec n k := (spRootSpaceDecomp n).isRootVec k ⟨spH a, spH_mem_cartan a⟩
    rw [h1, lie_smul, h2, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, (spBasis n).repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
private def spPair (n : ℕ) : SpRootIdx n → SpRootIdx n
  | Sum.inl p => Sum.inl ⟨(p.1.2, p.1.1), p.2.symm⟩ | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr p) | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl p)
private lemma spRoot_pair (n : ℕ) (k : SpRootIdx n) : spRoot n (spPair n k) = -spRoot n k := by ext h; rcases k with p | (p | p) <;> simp [spPair, spRoot]
private lemma spRoot_injective (n : ℕ) : Function.Injective (spRoot n) := by
  intro k₁ k₂ hk
  have hsum : ∀ k : SpRootIdx n, ∑ a : Fin n, spRoot n k ⟨spH a, spH_mem_cartan a⟩ = match k with | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => -2 := fun k => by
    rcases k with p | (p | p) <;> simp [spRoot_on_spH, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> norm_num
  have hS : ∑ a : Fin n, spRoot n k₁ ⟨spH a, spH_mem_cartan a⟩ = ∑ a : Fin n, spRoot n k₂ ⟨spH a, spH_mem_cartan a⟩ := Finset.sum_congr rfl fun a _ => by rw [hk]
  have hpos_inj : ∀ p q : SpLeIdx n, (∀ a : Fin n, (if p.1.1 = a then (1 : ℚ) else 0) + (if p.1.2 = a then 1 else 0) =
        (if q.1.1 = a then (1 : ℚ) else 0) + (if q.1.2 = a then 1 else 0)) → p = q := fun p q heq => by
    have hmem : ∀ x y z : Fin n, (if x = z then (1 : ℚ) else 0) + (if y = z then 1 else 0) ≥ 1 → x = z ∨ y = z := fun x y z hz => by by_contra h; push Not at h; simp [h.1, h.2] at hz; norm_num at hz
    have hp1 : q.1.1 = p.1.1 ∨ q.1.2 = p.1.1 := hmem _ _ _ (by rw [← heq p.1.1]; simp; split_ifs <;> norm_num)
    have hp2 : q.1.1 = p.1.2 ∨ q.1.2 = p.1.2 := hmem _ _ _ (by rw [← heq p.1.2]; simp; split_ifs <;> norm_num)
    have hq1 : p.1.1 = q.1.1 ∨ p.1.2 = q.1.1 := hmem _ _ _ (by rw [heq q.1.1]; simp; split_ifs <;> norm_num)
    have hq2 : p.1.1 = q.1.2 ∨ p.1.2 = q.1.2 := hmem _ _ _ (by rw [heq q.1.2]; simp; split_ifs <;> norm_num)
    apply Subtype.ext; apply Prod.ext
    · rcases hp1 with h | h <;> rcases hq1 with h' | h'; exacts [h.symm, h.symm, h', le_antisymm (p.2.trans (le_of_eq h')) (q.2.trans (le_of_eq h))]
    · rcases hp2 with h | h <;> rcases hq2 with h' | h'; exacts [le_antisymm ((le_of_eq h.symm).trans q.2) ((le_of_eq h'.symm).trans p.2), h', h.symm, h.symm]
  rcases k₁ with p | (p | p) <;> rcases k₂ with q | (q | q) <;> (try (rw [hsum, hsum] at hS; norm_num at hS))
  · congr 1; apply Subtype.ext
    have h1 := LinearMap.congr_fun hk ⟨spH p.1.1, spH_mem_cartan p.1.1⟩; have h2 := LinearMap.congr_fun hk ⟨spH p.1.2, spH_mem_cartan p.1.2⟩
    simp only [spRoot_on_spH, if_neg p.2.symm, if_neg p.2, ↓reduceIte] at h1 h2
    exact Prod.ext (by by_contra hne; simp [Ne.symm hne] at h1; split_ifs at h1 <;> norm_num at h1) (by by_contra hne; simp [Ne.symm hne] at h2; split_ifs at h2 <;> norm_num at h2)
  · congr 2; exact hpos_inj p q fun a => by simpa only [spRoot_on_spH] using LinearMap.congr_fun hk ⟨spH a, spH_mem_cartan a⟩
  · congr 2; exact hpos_inj p q fun a => by have ha := LinearMap.congr_fun hk ⟨spH a, spH_mem_cartan a⟩; simp only [spRoot_on_spH, neg_inj] at ha; exact ha
private lemma spE_bracket_opp {n : ℕ} {i j : Fin n} : ⁅spE i j, spE j i⁆ = spH i - spH j := by
  apply Subtype.ext; change (spE i j).val * (spE j i).val - (spE j i).val * (spE i j).val = (spH i).val - (spH j).val
  simp only [spE, spH, spMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_single_one, Matrix.single_mul_single_same, one_mul]; ext (a | a) (b | b) <;> simp; ring
private lemma spB_bracket_C {n : ℕ} (i j : Fin n) : ⁅spB i j, spC i j⁆ = if i = j then spH i else spH i + spH j := by
  apply Subtype.ext; change (spB i j).val * (spC i j).val - (spC i j).val * (spB i j).val = _
  have hsq : spSymSingle i j * spSymSingle i j = if i = j then Matrix.single i i 1 else Matrix.single i i 1 + Matrix.single j j 1 := by
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; have hs : spSymSingle i i = Matrix.single i i (1 : ℚ) := by ext a b; simp [spSymSingle, Matrix.single, eq_comm]
      rw [hs, Matrix.single_mul_single_same, one_mul]
    · rw [if_neg hij]
      have hs : spSymSingle i j = Matrix.single i j (1 : ℚ) + Matrix.single j i (1 : ℚ) := by
        ext a b; simp only [spSymSingle, Matrix.of_apply, Matrix.add_apply, Matrix.single]
        by_cases h1 : i = a ∧ j = b; · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
        · by_cases h2 : j = a ∧ i = b; · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm hij]
          · have h1' : ¬(a = i ∧ b = j) := fun ⟨x, y⟩ => h1 ⟨x.symm, y.symm⟩; have h2' : ¬(a = j ∧ b = i) := fun ⟨x, y⟩ => h2 ⟨x.symm, y.symm⟩
            simp [h1, h2, h1', h2']
      rw [hs, add_mul, mul_add, mul_add, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij), Matrix.single_mul_single_of_ne _ _ _ _ hij]; simp
  simp only [spB, spC, spMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hsq]
  split_ifs with hij; · simp only [spH, spMk, transpose_single_one]; ext (a | a) (b | b) <;> simp
  · simp only [spH, spMk, transpose_single_one]; ext (a | a) (b | b) <;> simp; ring
private noncomputable def spRootEquiv (n : ℕ) : SpRootIdx n ≃ Fin (Fintype.card (SpRootIdx n)) := Fintype.equivFin (SpRootIdx n)
private noncomputable def spRootSpaceDecompFin (n : ℕ) : RootSpaceDecomp (Symplectic.sp (Fin n) ℚ) (Fin (Fintype.card (SpRootIdx n))) where
  H := spCartan n; H_abelian := spCartan_abelian; zero_weight_mem_H := (spRootSpaceDecomp n).zero_weight_mem_H
  vec := fun k => spRootVec n ((spRootEquiv n).symm k); root := fun k => spRoot n ((spRootEquiv n).symm k)
  root_ne_zero := fun k => (spRootSpaceDecomp n).root_ne_zero ((spRootEquiv n).symm k)
  isRootVec := fun k => (spRootSpaceDecomp n).isRootVec ((spRootEquiv n).symm k)
  span_eq_top := by
    have hr : Set.range (fun k => spRootVec n ((spRootEquiv n).symm k)) = Set.range (spRootVec n) :=
      Set.ext fun x => ⟨fun ⟨k, hk⟩ => ⟨(spRootEquiv n).symm k, hk⟩, fun ⟨k, hk⟩ => ⟨spRootEquiv n k, by simpa using hk⟩⟩
    rw [hr]; exact (spRootSpaceDecomp n).span_eq_top
private noncomputable def spBasisFin (n : ℕ) : Module.Basis (Fin n ⊕ Fin (Fintype.card (SpRootIdx n))) ℚ (Symplectic.sp (Fin n) ℚ) :=
  (spBasis n).reindex (Equiv.sumCongr (Equiv.refl (Fin n)) (spRootEquiv n))

/-- **Uniform `[LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ)]` for ALL `n : ℕ`.** -/
instance sp_isKilling_all (n : ℕ) : LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ) := by
  have h4n : (4 * (n : ℚ) + 4) ≠ 0 := by positivity
  have hbH : ∀ i : Fin n, spBasisFin n (Sum.inl i) ∈ (spRootSpaceDecompFin n).H := fun i => by simp [spBasisFin, spBasis_apply, spRootSpaceDecompFin, spH_mem_cartan]
  have hbV : ∀ k, spBasisFin n (Sum.inr k) = (spRootSpaceDecompFin n).vec k := fun k => by simp [spBasisFin, spBasis_apply, spRootSpaceDecompFin]
  refine isKilling_of_rootBasis (spRootSpaceDecompFin n) (spBasisFin n) hbH hbV (fun k => spRootEquiv n (spPair n ((spRootEquiv n).symm k)))
    (fun k => by change spRoot n ((spRootEquiv n).symm (spRootEquiv n (spPair n ((spRootEquiv n).symm k)))) = -spRoot n ((spRootEquiv n).symm k); rw [Equiv.symm_apply_apply]; exact spRoot_pair n _)
    (fun k₁ k₂ hk => (spRootEquiv n).symm.injective (spRoot_injective n hk)) (fun c hc j => ?_) (fun k => ?_)
  · have h := hc j
    have hgram : ∀ i : Fin n, ∑ k : Fin (Fintype.card (SpRootIdx n)), (spRootSpaceDecompFin n).root k ⟨spBasisFin n (Sum.inl i), hbH i⟩ *
          (spRootSpaceDecompFin n).root k ⟨spBasisFin n (Sum.inl j), hbH j⟩ = if i = j then (4 * (n : ℚ) + 4) else 0 := fun i => by
      have hi : (⟨spBasisFin n (Sum.inl i), hbH i⟩ : spCartan n) = ⟨spH i, spH_mem_cartan i⟩ := Subtype.ext (by simp [spBasisFin, spBasis_apply])
      have hj : (⟨spBasisFin n (Sum.inl j), hbH j⟩ : spCartan n) = ⟨spH j, spH_mem_cartan j⟩ := Subtype.ext (by simp [spBasisFin, spBasis_apply])
      trans ∑ k : Fin (Fintype.card (SpRootIdx n)), spRoot n ((spRootEquiv n).symm k) ⟨spH i, spH_mem_cartan i⟩ * spRoot n ((spRootEquiv n).symm k) ⟨spH j, spH_mem_cartan j⟩
      · exact Finset.sum_congr rfl fun k _ => by simp only [spRootSpaceDecompFin, hi, hj]; rfl
      · exact (Fintype.sum_equiv (spRootEquiv n).symm _ _ fun _ => rfl).trans (sp_root_gram_sum n i j)
    simp only [hgram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h; exact (mul_eq_zero.mp h).resolve_right h4n
  · simp only [spRootSpaceDecompFin, Equiv.symm_apply_apply]; rcases (spRootEquiv n).symm k with p | (p | p)
    · refine ⟨⟨spH p.1.2, spH_mem_cartan p.1.2⟩, ?_⟩; change killingForm ℚ _ (spH p.1.2) ⁅spE p.1.2 p.1.1, spE p.1.1 p.1.2⁆ ≠ 0
      rw [spE_bracket_opp, map_sub, sp_killingForm_H, sp_killingForm_H, if_pos rfl, if_neg p.2.symm, sub_zero]; exact h4n
    · refine ⟨⟨spH p.1.1, spH_mem_cartan p.1.1⟩, ?_⟩; change killingForm ℚ _ (spH p.1.1) ⁅spC p.1.1 p.1.2, spB p.1.1 p.1.2⁆ ≠ 0
      rw [← lie_skew, map_neg, spB_bracket_C]; split_ifs with h
      · rw [sp_killingForm_H, if_pos rfl]; exact neg_ne_zero.mpr h4n
      · rw [map_add, sp_killingForm_H, sp_killingForm_H, if_pos rfl, if_neg h, add_zero]; exact neg_ne_zero.mpr h4n
    · refine ⟨⟨spH p.1.1, spH_mem_cartan p.1.1⟩, ?_⟩; change killingForm ℚ _ (spH p.1.1) ⁅spB p.1.1 p.1.2, spC p.1.1 p.1.2⁆ ≠ 0
      rw [spB_bracket_C]; split_ifs with h
      · rw [sp_killingForm_H, if_pos rfl]; exact h4n
      · rw [map_add, sp_killingForm_H, sp_killingForm_H, if_pos rfl, if_neg h, add_zero]; exact h4n
/-- **Headline Theorem 1 (`[LieAlgebra.IsKilling]` for ALL `C_n = Symplectic.sp (Fin n) ℚ`, `n ≥ 1`).** -/
theorem sp_isKilling (n : ℕ) (_hn : 1 ≤ n) : LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ) := sp_isKilling_all n
end SpIsKilling

/-! ### 3. Splitting Cartan Subalgebra & Exact `-1 ∈ W(C_n)` via `∏_{i : Fin n} s_{2 e_i}` -/
section SpWeylNegOne
/-- Diagonal Cartan `LieSubalgebra` of Mathlib's `Symplectic.sp (Fin n) ℚ` for all `n : ℕ`. -/
def spCartanLie (n : ℕ) : LieSubalgebra ℚ (Symplectic.sp (Fin n) ℚ) := cartanLieOfDecomp (spRootSpaceDecomp n)
instance spCartanLie_isTriangularizable (n : ℕ) : LieModule.IsTriangularizable ℚ (spCartanLie n) (Symplectic.sp (Fin n) ℚ) :=
  cartanLieOfDecomp_isTriangularizable (spRootSpaceDecomp n)
instance spCartanLie_isCartanSubalgebra (n : ℕ) : (spCartanLie n).IsCartanSubalgebra :=
  cartanLieOfDecomp_isCartan (spRootSpaceDecompFin n) (spBasisFin n)
    (fun i => by simp [spBasisFin, spBasis_apply, spRootSpaceDecompFin, spH_mem_cartan])
    (fun k => by simp [spBasisFin, spBasis_apply, spRootSpaceDecompFin]) (spRegularCartan n) (fun k => spRoot_regular_ne_zero n ((spRootEquiv n).symm k))
private def spCartanH {n : ℕ} (i : Fin n) : spCartanLie n := ⟨spH i, spH_mem_cartan i⟩
private lemma spCartanLie_eq_sum {n : ℕ} (h : spCartanLie n) : h = ∑ i : Fin n, h.1.val (Sum.inl i) (Sum.inl i) • spCartanH i := by
  apply Subtype.ext; have hdec := sp_decomp h.1
  have hzero : ∀ k : SpRootIdx n, h.1.val (spDualIdx n (Sum.inr k)).1 (spDualIdx n (Sum.inr k)).2 = 0 := fun k => by
    rw [spCartan_val_eq_fromBlocks h.2]; rcases k with p | (p | p) <;> simp [spDualIdx, Matrix.diagonal, p.2]
  simpa [hzero, spCartanH] using hdec
private lemma sp_long_root_triple {n : ℕ} (i : Fin n) : IsSl2Triple (spCartanH i : Symplectic.sp (Fin n) ℚ) (spB i i) (spC i i) where
  h_ne_zero hz := by have := congrArg (fun M : Symplectic.sp (Fin n) ℚ => M.val (Sum.inl i) (Sum.inl i)) hz; simp [spCartanH, spH_diag] at this
  lie_e_f := by simp [spCartanH, spB_bracket_C]
  lie_h_e_nsmul := by change ⁅spH i, spB i i⁆ = 2 • spB i i; have h := spCartan_bracket_B (spCartanH i) i i; simp only [spCartanH, spH_diag] at h; rw [h]; simp; module
  lie_h_f_nsmul := by change ⁅spH i, spC i i⁆ = -(2 • spC i i); have h := spCartan_bracket_C (spCartanH i) i i; simp only [spCartanH, spH_diag] at h; rw [h]; simp; module
private lemma weyl_orth_list_prod {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) {n : ℕ} (r : Fin n → ι) (hB : Fin n → N)
    (hs : ∀ i j : Fin n, (RootPairing.Equiv.reflection P (r i)).coweightMap (hB j) = if j = i then -hB j else hB j) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun i => RootPairing.Equiv.reflection P (r i)).prod ∈ P.weylGroup ∧
    ∀ j : Fin n, ((l.map fun i => RootPairing.Equiv.reflection P (r i)).prod).coweightMap (hB j) = if j ∈ l then -hB j else hB j := by
  induction l with
  | nil => exact ⟨by rw [List.map_nil, List.prod_nil]; exact Subgroup.one_mem _, fun j => by rw [List.map_nil, List.prod_nil]; simp⟩
  | cons i t ih =>
    obtain ⟨hit, ht⟩ := List.nodup_cons.mp hl; obtain ⟨hmem, hact⟩ := ih ht
    refine ⟨by rw [List.map_cons, List.prod_cons]; exact Subgroup.mul_mem _ (P.reflection_mem_weylGroup (r i)) hmem, fun j => ?_⟩
    rw [List.map_cons, List.prod_cons]
    change ((t.map fun i => RootPairing.Equiv.reflection P (r i)).prod).coweightMap ((RootPairing.Equiv.reflection P (r i)).coweightMap (hB j)) = _
    rw [hs i j]; by_cases hji : j = i
    · subst hji; rw [if_pos rfl, map_neg, hact j, if_neg hit, if_pos (List.mem_cons_self ..)]
    · rw [if_neg hji, hact j]; by_cases hjt : j ∈ t <;> simp [hji, hjt]

/-- **Exact `-1 ∈ W(C_n)` (Coweight Form) for ALL `n : ℕ`:** realized as `∏ i : Fin n, s_{2 e_i}` from the `n` orthogonal long-root reflections. -/
theorem sp_neg_one_in_weylGroup_coweight (n : ℕ) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (spCartanLie n)).weylGroup, ∀ h : spCartanLie n, w.coweightMap h = -h := by
  let P := LieAlgebra.IsKilling.rootSystem (spCartanLie n)
  have mkLongRoot : ∀ i : Fin n, ∃ r : (spCartanLie n).root, (∀ h : spCartanLie n, (r.1 : spCartanLie n → ℚ) h = 2 * h.1.val (Sum.inl i) (Sum.inl i)) ∧ P.coroot r = spCartanH i := fun i => by
    let α : spCartanLie n → ℚ := fun h => 2 * h.1.val (Sum.inl i) (Sum.inl i); have ht := sp_long_root_triple i
    have he : ∀ h : spCartanLie n, ⁅(h : Symplectic.sp (Fin n) ℚ), spB i i⁆ = α h • spB i i := fun h => by have hb := spCartan_bracket_B ⟨h.1, h.2⟩ i i; rwa [← two_mul] at hb
    have hf : ∀ h : spCartanLie n, ⁅(h : Symplectic.sp (Fin n) ℚ), spC i i⁆ = (-α h) • spC i i := fun h => by have hc := spCartan_bracket_C ⟨h.1, h.2⟩ i i; rwa [← two_mul] at hc
    have he_mem : spB i i ∈ LieAlgebra.rootSpace (spCartanLie n) α := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, he h]⟩
    have hf_mem : spC i i ∈ LieAlgebra.rootSpace (spCartanLie n) (-α) := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, Pi.neg_apply, hf h]⟩
    let wt : LieModule.Weight ℚ (spCartanLie n) (Symplectic.sp (Fin n) ℚ) := ⟨α, fun hbot => ht.e_ne_zero (by simpa [hbot] using he_mem)⟩
    have hwt_nz : wt.IsNonZero := fun hz => by have h0 : α (spCartanH i) = 0 := congrFun hz.eq (spCartanH i); simp [α, spCartanH, spH_diag] at h0
    exact ⟨⟨wt, by simpa [LieSubalgebra.root] using hwt_nz⟩, fun _ => rfl, Subtype.ext (ht.h_eq_coroot hwt_nz he_mem hf_mem).symm⟩
  choose r hr_val hr_cor using mkLongRoot
  have hs_act : ∀ i j : Fin n, (RootPairing.Equiv.reflection P (r i)).coweightMap (spCartanH j) = if j = i then -spCartanH j else spCartanH j := fun i j => by
    change P.coreflection (r i) (spCartanH j) = _; rw [RootPairing.coreflection_apply, hr_cor i]
    have hval : P.toLinearMap (P.root (r i)) (spCartanH j) = 2 * (if j = i then 1 else 0) := by
      change (r i).1 (spCartanH j) = _; rw [hr_val i, spCartanH, spH_diag]; by_cases hji : j = i <;> simp [hji, Ne.symm]
    rw [hval]; by_cases hji : j = i; · subst hji; simp [two_smul]
    · simp [hji]
  obtain ⟨hwW, hwAct⟩ := weyl_orth_list_prod P r spCartanH hs_act (List.finRange n) (List.nodup_finRange n)
  refine ⟨((List.finRange n).map fun i => RootPairing.Equiv.reflection P (r i)).prod, hwW, fun h => ?_⟩
  conv_lhs => rw [spCartanLie_eq_sum h]
  conv_rhs => rw [spCartanLie_eq_sum h]
  rw [map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, hwAct j, if_pos (List.mem_finRange j), smul_neg]

/-- **Headline Theorem 2 (Exact `-1 ∈ W(C_n)` on Weight Space `Module.Dual ℚ (spCartanLie n)` for ALL `n ≥ 1`).** -/
theorem sp_neg_one_in_weylGroup (n : ℕ) (_hn : 1 ≤ n) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (spCartanLie n)).weylGroup, ∀ α : Module.Dual ℚ (spCartanLie n), w • α = -α := by
  obtain ⟨w, hwW, hwNeg⟩ := sp_neg_one_in_weylGroup_coweight n; exact ⟨w, hwW, (rootSystem_coweightMap_eq_neg_iff (spCartanLie n) w).mp hwNeg⟩
end SpWeylNegOne

/-! ### 4. Unconditional All-Rep Cubic & Odd-Power Anomaly Freedom for ALL `C_n = sp(2n)` (`n ≥ 1`) -/
section SpAllRepsAnomalyFree
/-- **Headline Theorem 3 (`C_n = Symplectic.sp (Fin n) ℚ`, ALL `n ≥ 1` — Unconditional All-Rep Cubic Anomaly Freedom):**
For EVERY `n ≥ 1`, EVERY finite-dimensional `ρ : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V`
(ZERO hypotheses on `ρ`!) and ALL `x y z`: `repSymCubicTraceK ℚ ρ x y z = 0 ∧ Tr_V((ρ x)³) = 0`. -/
theorem sp_all_fin_dim_reps_anomaly_free (n : ℕ) (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Symplectic.sp (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Symplectic.sp (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  isKilling_neg_one_in_weyl_all_reps_anomaly_free (spCartanLie n) (sp_neg_one_in_weylGroup n hn) ρ
/-- **Headline Theorem 4 (All Higher Odd-Power Cartan Traces Vanish for ALL `C_n`, `n ≥ 1`):**
For EVERY `n ≥ 1`, EVERY finite-dimensional `ρ`, EVERY `k : ℕ`, and EVERY `h ∈ spCartanLie n`: `Tr_V((ρ h)^(2k+1)) = 0`. -/
theorem sp_all_fin_dim_reps_cartan_odd_pow_zero (n : ℕ) (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : spCartanLie n) :
    LinearMap.trace ℚ V ((ρ (h : Symplectic.sp (Fin n) ℚ)) ^ (2 * k + 1)) = 0 :=
  isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl (spCartanLie n) (sp_neg_one_in_weylGroup n hn) ρ k h
/-- Defining `2n`-dimensional representation of `Symplectic.sp (Fin n) ℚ` on `Fin n ⊕ Fin n → ℚ`. -/
def spStdRep (n : ℕ) : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin n ⊕ Fin n → ℚ) := matLieSubalgebraStdRep (Symplectic.sp (Fin n) ℚ)
/-- Non-vacuity witness 1: unconditional cubic anomaly freedom on `spStdRep n` for ALL `n ≥ 1`. -/
theorem sp_stdRep_unconditional_anomaly_free (n : ℕ) (hn : 1 ≤ n) :
    (∀ x y z : Symplectic.sp (Fin n) ℚ, repSymCubicTraceK ℚ (spStdRep n) x y z = 0) ∧
      (∀ x : Symplectic.sp (Fin n) ℚ, LinearMap.trace ℚ (Fin n ⊕ Fin n → ℚ) ((spStdRep n x) ^ 3) = 0) :=
  sp_all_fin_dim_reps_anomaly_free n hn (spStdRep n)
/-- Non-vacuity witness 2: unconditional cubic anomaly freedom on the adjoint rep for ALL `n ≥ 1`. -/
theorem sp_adjoint_unconditional_anomaly_free (n : ℕ) (hn : 1 ≤ n) :
    (∀ x y z : Symplectic.sp (Fin n) ℚ, repSymCubicTraceK ℚ (LieModule.toEnd ℚ (Symplectic.sp (Fin n) ℚ) (Symplectic.sp (Fin n) ℚ)) x y z = 0) ∧
      (∀ x : Symplectic.sp (Fin n) ℚ, LinearMap.trace ℚ (Symplectic.sp (Fin n) ℚ) ((LieModule.toEnd ℚ (Symplectic.sp (Fin n) ℚ) (Symplectic.sp (Fin n) ℚ) x) ^ 3) = 0) :=
  sp_all_fin_dim_reps_anomaly_free n hn (LieModule.toEnd ℚ (Symplectic.sp (Fin n) ℚ) (Symplectic.sp (Fin n) ℚ))
end SpAllRepsAnomalyFree

end EverythingIsALie.Lie.Anomalies