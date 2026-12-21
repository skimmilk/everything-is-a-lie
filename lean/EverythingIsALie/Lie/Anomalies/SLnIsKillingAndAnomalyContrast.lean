/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge
import EverythingIsALie.Lie.Anomalies.UniversalWhiteheadIsKilling
import EverythingIsALie.Lie.Anomalies.UniversalCartan3Cocycle
import EverythingIsALie.Lie.Representations.BargmannCentralExtensions

/-!
# Infinite Classical Family `A_n = SpecialLinear.sl (Fin (n+1)) ℚ` (`n ≥ 1`): Uniform `[IsKilling]`, Adjoint Anomaly Freedom & Exact Nonzero Defining-Rep Cubic Anomaly

Proves uniformly for ALL `m ≥ 2` (`A_{m-1} = LieAlgebra.SpecialLinear.sl (Fin m) ℚ`):
1. **Uniform Root-Space Decomposition & Root Basis (`§1`):** diagonal Cartan `slCartan m`,
   `slCartanGen m hm`, `m(m-1)` root vectors `slRootVec m`, `slRootSpaceDecomp m hm`, and `slBasis m hm`.
2. **Uniform `[LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ)]` (`§2`):** exact Cartan
   Killing form `κ(h₁, h₂) = 2 m ∑ i, (h₁)_{ii} (h₂)_{ii}`, sum-of-squares nondegeneracy
   (zero determinants), `sl_isKilling m hm`, and splitting Cartan `slCartanLie m hm`.
3. **Universal Corollaries (`§3`):** for every `m ≥ 2`, adjoint cubic anomaly vanishing
   (`sl_adjoint_rep_all_off_cartan_cubic_vanishes`), Chevalley restriction
   (`sl_chevalley_cubic_restriction_iff`), trivial center, `[sl_m, sl_m] = sl_m`,
   Whitehead `H¹ = H² = 0`, Bargmann `H²(sl_m, ℚ) = 0`, and `H³(sl_m, ℚ) ≠ 0`.
4. **Exact Nonzero Defining-Rep Cubic Anomaly for ALL `m ≥ 3` (`§4`):** `T_m = diag(1, …, 1, -(m-1))`
   yields `repSymCubicTrace (slStdRep m) T_m T_m T_m = -2(m-1)m(m-2)` (`-12, -48, -120` at `m = 3, 4, 5`),
   `sl_ge_three_stdRep_cubic_anomaly_nonzero`, and `sl_stdRep_anomaly_free_iff_eq_two` (`↔ m = 2`).
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Uniform Root-Space Decomposition & Root Basis for `SpecialLinear.sl (Fin m) ℚ` (`m ≥ 2`) -/
section SLRootSpaceDecomp

/-- Ordered off-diagonal index pairs `i ≠ j` indexing the `m (m - 1)` roots `e_i - e_j` of `sl_m`. -/
abbrev SLRootIdx (m : ℕ) := { p : Fin m × Fin m // p.1 ≠ p.2 }

/-- Diagonal traceless Cartan submodule `slCartan m ≤ SpecialLinear.sl (Fin m) ℚ`. -/
def slCartan (m : ℕ) : Submodule ℚ (SpecialLinear.sl (Fin m) ℚ) where
  carrier := { A | ∀ i j : Fin m, i ≠ j → A.val i j = 0 }
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ ha i j hij := by simp [ha i j hij]

/-- Simple diagonal Cartan basis element `E_{i,i} - E_{m-1,m-1}` for `i : Fin (m - 1)`. -/
def slCartanGen (m : ℕ) (hm : 2 ≤ m) (i : Fin (m - 1)) : SpecialLinear.sl (Fin m) ℚ :=
  SpecialLinear.singleSubSingle ⟨i.1, by omega⟩ ⟨m - 1, by omega⟩ (1 : ℚ)

/-- Off-diagonal root vector `E_{p.1, p.2}` (`p.1 ≠ p.2`) of weight `e_{p.1} - e_{p.2}`. -/
def slRootVec (m : ℕ) (p : SLRootIdx m) : SpecialLinear.sl (Fin m) ℚ :=
  SpecialLinear.single p.1.1 p.1.2 p.2 (1 : ℚ)

/-- Root functional `α_{i,j}(h) = h_{i,i} - h_{j,j}` on `slCartan m`. -/
def slRoot (m : ℕ) (p : SLRootIdx m) : slCartan m →ₗ[ℚ] ℚ where
  toFun h := h.1.val p.1.1 p.1.1 - h.1.val p.1.2 p.1.2
  map_add' h₁ h₂ := by change (h₁.1.val p.1.1 p.1.1 + h₂.1.val p.1.1 p.1.1) - (h₁.1.val p.1.2 p.1.2 + h₂.1.val p.1.2 p.1.2) = _; ring
  map_smul' c h := by simp only [RingHom.id_apply]; change c * h.1.val p.1.1 p.1.1 - c * h.1.val p.1.2 p.1.2 = _; ring

private def slEntryLin (m : ℕ) (r s : Fin m) : SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] ℚ :=
  ⟨⟨fun M => M.val r s, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private lemma sl_single_val {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : ℚ) :
    (SpecialLinear.single i j hij c).val = Matrix.single i j c := rfl
private lemma sl_singleSubSingle_val {m : ℕ} (i j : Fin m) (c : ℚ) :
    (SpecialLinear.singleSubSingle i j c).val = Matrix.single i i c - Matrix.single j j c := rfl
private lemma fin_sum_split_last {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℚ) :
    ∑ a : Fin m, f a = (∑ i : Fin (m - 1), f ⟨i.1, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rw [Fin.sum_univ_castSucc]; rfl
private lemma sl_trace_eq_zero {m : ℕ} (A : SpecialLinear.sl (Fin m) ℚ) : ∑ a : Fin m, A.val a a = 0 := by
  simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp A.2
private lemma matrix_single_diag_off {m : ℕ} (k a b : Fin m) (hab : a ≠ b) (c : ℚ) :
    Matrix.single k k c a b = 0 := by simp [Matrix.single]; intro h1 h2; exact absurd (h1.symm.trans h2) hab
private lemma sl_singleSubSingle_mem_cartan {m : ℕ} (i j : Fin m) (c : ℚ) :
    SpecialLinear.singleSubSingle i j c ∈ slCartan m := fun a b hab => by
  rw [sl_singleSubSingle_val, Matrix.sub_apply, matrix_single_diag_off _ _ _ hab, matrix_single_diag_off _ _ _ hab, sub_self]
private lemma slCartanGen_mem (m : ℕ) (hm : 2 ≤ m) (i : Fin (m - 1)) : slCartanGen m hm i ∈ slCartan m :=
  sl_singleSubSingle_mem_cartan _ _ _
private lemma slCartan_val_eq_diagonal {m : ℕ} (h : slCartan m) :
    h.1.val = Matrix.diagonal (fun a : Fin m => h.1.val a a) := by
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.diagonal, hab, h.2 a b hab]
private lemma slCartan_abelian {m : ℕ} (h₁ h₂ : slCartan m) :
    ⁅(h₁ : SpecialLinear.sl (Fin m) ℚ), (h₂ : SpecialLinear.sl (Fin m) ℚ)⁆ = 0 := by
  apply Subtype.ext; change h₁.1.val * h₂.1.val - h₂.1.val * h₁.1.val = 0
  rw [slCartan_val_eq_diagonal h₁, slCartan_val_eq_diagonal h₂, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, sub_eq_zero]; congr 1; funext a; ring
private lemma slCartan_bracket_rootVec {m : ℕ} (p : SLRootIdx m) (h : slCartan m) :
    ⁅(h : SpecialLinear.sl (Fin m) ℚ), slRootVec m p⁆ = slRoot m p h • slRootVec m p := by
  apply Subtype.ext
  change h.1.val * (slRootVec m p).val - (slRootVec m p).val * h.1.val =
    (h.1.val p.1.1 p.1.1 - h.1.val p.1.2 p.1.2) • (slRootVec m p).val
  rw [slCartan_val_eq_diagonal h, slRootVec, sl_single_val]; ext a b
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  by_cases ha : p.1.1 = a <;> by_cases hb : p.1.2 = b <;> simp [ha, hb]
private lemma slCartanGen_linComb_val (m : ℕ) (hm : 2 ≤ m) (c : Fin (m - 1) → ℚ) (a b : Fin m) :
    (∑ i : Fin (m - 1), c i • slCartanGen m hm i).val a b =
      if a = b then (if h : a.1 < m - 1 then c ⟨a.1, h⟩ else -∑ i : Fin (m - 1), c i) else 0 := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, slCartanGen, sl_singleSubSingle_val, Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]
    by_cases ha : a.1 < m - 1
    · rw [dif_pos ha]
      have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin (m - 1))]
      · simp [Matrix.single, hne]
      · intro i _ hia; have hine : (⟨i.1, by omega⟩ : Fin m) ≠ a := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
        simp [Matrix.single, hine, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg ha]
      have ha_eq : (⟨m - 1, by omega⟩ : Fin m) = a := Fin.ext (show m - 1 = a.1 by omega)
      have hterm : ∀ i : Fin (m - 1),
          c i * (Matrix.single (⟨i.1, by omega⟩ : Fin m) ⟨i.1, by omega⟩ (1 : ℚ) a a -
            Matrix.single (⟨m - 1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (1 : ℚ) a a) = -c i := fun i => by
        have hine : (⟨i.1, by omega⟩ : Fin m) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [Matrix.single, hine, ha_eq]
      simp only [hterm, Finset.sum_neg_distrib]
  · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by
      rw [matrix_single_diag_off _ _ _ hab, matrix_single_diag_off _ _ _ hab, sub_self, mul_zero]
private lemma sl_decomp (m : ℕ) (hm : 2 ≤ m) (A : SpecialLinear.sl (Fin m) ℚ) :
    A = (∑ i : Fin (m - 1), A.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ • slCartanGen m hm i) +
      ∑ p : SLRootIdx m, A.val p.1.1 p.1.2 • slRootVec m p := by
  apply Subtype.ext; ext a b
  rw [Submodule.coe_add, Matrix.add_apply, slCartanGen_linComb_val m hm]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, slRootVec, sl_single_val]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]
    have hR0 : ∑ p : SLRootIdx m, A.val p.1.1 p.1.2 * Matrix.single p.1.1 p.1.2 (1 : ℚ) a a = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) p.2
    rw [hR0, add_zero]
    by_cases ha : a.1 < m - 1
    · rw [dif_pos ha]
    · rw [dif_neg ha]; have ha_eq : a = ⟨m - 1, by omega⟩ := Fin.ext (show a.1 = m - 1 by omega)
      have htr := sl_trace_eq_zero A; rw [fin_sum_split_last (by omega : 1 ≤ m)] at htr; rw [ha_eq]; linarith
  · rw [if_neg hab, zero_add, Finset.sum_eq_single (⟨(a, b), hab⟩ : SLRootIdx m)]
    · simp [Matrix.single]
    · intro p _ hp; simp [Matrix.single]; intro h1 h2; exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Uniform Root-Space Decomposition of `A_{m-1} = SpecialLinear.sl (Fin m) ℚ` for ALL `m ≥ 2`.** -/
def slRootSpaceDecomp (m : ℕ) (hm : 2 ≤ m) : RootSpaceDecomp (SpecialLinear.sl (Fin m) ℚ) (SLRootIdx m) where
  H := slCartan m
  H_abelian := slCartan_abelian
  zero_weight_mem_H z hz i j hij := by
    let h : slCartan m := ⟨SpecialLinear.singleSubSingle i j (1 : ℚ), sl_singleSubSingle_mem_cartan i j 1⟩
    have h0 : (⁅(h : SpecialLinear.sl (Fin m) ℚ), z⁆).val i j = 0 := by rw [hz h]; rfl
    have hbr : (⁅(h : SpecialLinear.sl (Fin m) ℚ), z⁆).val i j = (h.1.val i i - h.1.val j j) * z.val i j := by
      rw [SpecialLinear.sl_bracket, slCartan_val_eq_diagonal h]; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    have hdiff : h.1.val i i - h.1.val j j = 2 := by
      change (SpecialLinear.singleSubSingle i j (1 : ℚ)).val i i - (SpecialLinear.singleSubSingle i j (1 : ℚ)).val j j = 2
      rw [sl_singleSubSingle_val]; simp [Matrix.single, hij, hij.symm]; norm_num
    rw [hbr, hdiff] at h0; linarith
  vec := slRootVec m
  root := slRoot m
  root_ne_zero p h0 := by
    let h : slCartan m := ⟨SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : ℚ), sl_singleSubSingle_mem_cartan _ _ _⟩
    have hv := LinearMap.congr_fun h0 h
    change (SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : ℚ)).val p.1.1 p.1.1 -
      (SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : ℚ)).val p.1.2 p.1.2 = 0 at hv
    rw [sl_singleSubSingle_val] at hv; simp [Matrix.single, p.2, p.2.symm] at hv
  isRootVec := slCartan_bracket_rootVec
  span_eq_top := by
    rw [eq_top_iff]; intro A _; rw [sl_decomp m hm A]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (slCartanGen_mem m hm i))
      (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

private def slDualIdx (m : ℕ) (hm : 2 ≤ m) : Fin (m - 1) ⊕ SLRootIdx m → Fin m × Fin m
  | Sum.inl i => (⟨i.1, by omega⟩, ⟨i.1, by omega⟩) | Sum.inr p => p.1
private lemma slDual_ortho (m : ℕ) (hm : 2 ≤ m) (a b : Fin (m - 1) ⊕ SLRootIdx m) :
    slEntryLin m (slDualIdx m hm a).1 (slDualIdx m hm a).2
      (Sum.elim (slCartanGen m hm) (slRootVec m) b) = if a = b then (1 : ℚ) else 0 := by
  rcases a with i | p <;> rcases b with j | q
  · have hi : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    change (SpecialLinear.singleSubSingle (⟨j.1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (1 : ℚ)).val
      ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ = if Sum.inl i = Sum.inl j then 1 else 0
    rw [sl_singleSubSingle_val, Matrix.sub_apply, Matrix.single]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · have hne : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => hij (Fin.ext (by simpa using (congrArg Fin.val h).symm))
      simp [hij, hne, hi]
  · change (SpecialLinear.single q.1.1 q.1.2 q.2 (1 : ℚ)).val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ = _
    rw [sl_single_val]; simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) q.2
  · change (SpecialLinear.singleSubSingle (⟨j.1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (1 : ℚ)).val p.1.1 p.1.2 = _
    rw [sl_singleSubSingle_val, Matrix.sub_apply, matrix_single_diag_off _ _ _ p.2, matrix_single_diag_off _ _ _ p.2]; simp
  · change (SpecialLinear.single q.1.1 q.1.2 q.2 (1 : ℚ)).val p.1.1 p.1.2 = if Sum.inr p = Sum.inr q then 1 else 0
    rw [sl_single_val]; by_cases hpq : p = q
    · subst hpq; simp [Matrix.single]
    · have hne : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ => hpq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [Matrix.single, hpq, hne]

/-- Dual-entry root basis of `SpecialLinear.sl (Fin m) ℚ` (`m - 1` Cartan + `m(m - 1)` root vectors). -/
noncomputable def slBasis (m : ℕ) (hm : 2 ≤ m) :
    Module.Basis (Fin (m - 1) ⊕ SLRootIdx m) ℚ (SpecialLinear.sl (Fin m) ℚ) :=
  Module.Basis.mk (v := Sum.elim (slCartanGen m hm) (slRootVec m))
    (Fintype.linearIndependent_iff.mpr fun c hc a => by
      have hp := congrArg (slEntryLin m (slDualIdx m hm a).1 (slDualIdx m hm a).2) hc
      simp only [map_sum, map_smul, map_zero, slDual_ortho, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp; exact hp)
    (fun A _ => by
      rw [sl_decomp m hm A]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr p, rfl⟩)))

private lemma slBasis_apply (m : ℕ) (hm : 2 ≤ m) (a : Fin (m - 1) ⊕ SLRootIdx m) :
    slBasis m hm a = Sum.elim (slCartanGen m hm) (slRootVec m) a := by simp [slBasis]
end SLRootSpaceDecomp

/-! ### 2. Exact Cartan Killing Form, Uniform `[LieAlgebra.IsKilling]` & Splitting Cartan for ALL `m ≥ 2` -/
section SLIsKilling

/-- Exact root-sum identity on `slCartan m`: `∑_{i ≠ j} (h₁_i - h₁_j)(h₂_i - h₂_j) = 2 m ∑_i h₁_i h₂_i`. -/
theorem sl_root_gram_sum (m : ℕ) (h₁ h₂ : slCartan m) :
    ∑ p : SLRootIdx m, slRoot m p h₁ * slRoot m p h₂ =
      (2 * (m : ℚ)) * ∑ a : Fin m, h₁.1.val a a * h₂.1.val a a := by
  let d₁ : Fin m → ℚ := fun a => h₁.1.val a a; let d₂ : Fin m → ℚ := fun a => h₂.1.val a a
  let f : Fin m × Fin m → ℚ := fun p => (d₁ p.1 - d₁ p.2) * (d₂ p.1 - d₂ p.2)
  have hsub : ∑ p : SLRootIdx m, f p.1 = ∑ p : Fin m × Fin m, f p :=
    calc ∑ p : SLRootIdx m, f p.1
        = ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2), f p :=
          (Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2) (fun _ => by simp) f).symm
      _ = ∑ p : Fin m × Fin m, f p := Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp; simp [f, hp]
  change ∑ p : SLRootIdx m, f p.1 = _; rw [hsub, Fintype.sum_prod_type]
  have htr₁ : ∑ a : Fin m, d₁ a = 0 := sl_trace_eq_zero h₁.1
  have htr₂ : ∑ a : Fin m, d₂ a = 0 := sl_trace_eq_zero h₂.1
  have hinner : ∀ i : Fin m, ∑ j : Fin m, f (i, j) = (m : ℚ) * (d₁ i * d₂ i) + ∑ j : Fin m, d₁ j * d₂ j := fun i => by
    have hexp : ∀ j : Fin m, f (i, j) = d₁ i * d₂ i - d₁ i * d₂ j - d₁ j * d₂ i + d₁ j * d₂ j := fun j => by simp only [f]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, htr₁, htr₂, mul_zero, zero_mul, sub_zero]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Exact Killing Form on `slCartan m`:** `κ(h₁, h₂) = 2 m ∑_i (h₁)_{ii} (h₂)_{ii}` for ALL `m ≥ 2`. -/
theorem sl_killingForm_cartan (m : ℕ) (hm : 2 ≤ m) (h₁ h₂ : slCartan m) :
    killingForm ℚ (SpecialLinear.sl (Fin m) ℚ) h₁.1 h₂.1 =
      (2 * (m : ℚ)) * ∑ a : Fin m, h₁.1.val a a * h₂.1.val a a := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (slBasis m hm), Matrix.trace, Fintype.sum_sum_type]
  have hL : ∑ i : Fin (m - 1), Matrix.diag (LinearMap.toMatrix (slBasis m hm) (slBasis m hm)
      (LieAlgebra.ad ℚ _ h₁.1 ∘ₗ LieAlgebra.ad ℚ _ h₂.1)) (Sum.inl i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, slBasis_apply,
      slCartan_abelian h₂ ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩]
  rw [hL, zero_add, ← sl_root_gram_sum m h₁ h₂]; refine Finset.sum_congr rfl fun p _ => ?_
  have hact : (LieAlgebra.ad ℚ _ h₁.1 ∘ₗ LieAlgebra.ad ℚ _ h₂.1) (slBasis m hm (Sum.inr p)) =
      (slRoot m p h₁ * slRoot m p h₂) • slBasis m hm (Sum.inr p) := by
    change ⁅h₁.1, ⁅h₂.1, slBasis m hm (Sum.inr p)⁆⁆ = _
    rw [slBasis_apply, Sum.elim_inr, slCartan_bracket_rootVec p h₂, lie_smul, slCartan_bracket_rootVec p h₁, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, (slBasis m hm).repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private def slPair (m : ℕ) (p : SLRootIdx m) : SLRootIdx m := ⟨(p.1.2, p.1.1), p.2.symm⟩
private lemma slRoot_injective (m : ℕ) : Function.Injective (slRoot m) := by
  intro p q hpq
  let h : slCartan m := ⟨SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : ℚ), sl_singleSubSingle_mem_cartan _ _ _⟩
  have hval : ∀ x : Fin m, h.1.val x x = (if p.1.1 = x then (1 : ℚ) else 0) - (if p.1.2 = x then 1 else 0) :=
    fun x => by change (SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : ℚ)).val x x = _; rw [sl_singleSubSingle_val]; simp [Matrix.single]
  have heq := LinearMap.congr_fun hpq h
  change h.1.val p.1.1 p.1.1 - h.1.val p.1.2 p.1.2 = h.1.val q.1.1 q.1.1 - h.1.val q.1.2 q.1.2 at heq
  have hL : h.1.val p.1.1 p.1.1 - h.1.val p.1.2 p.1.2 = 2 := by rw [hval, hval]; simp [p.2, p.2.symm]; norm_num
  rw [hL] at heq
  have hle1 : ∀ x : Fin m, h.1.val x x ≤ 1 := fun x => by rw [hval x]; split_ifs <;> norm_num
  have hge1 : ∀ x : Fin m, -1 ≤ h.1.val x x := fun x => by rw [hval x]; split_ifs <;> norm_num
  have hq1 : h.1.val q.1.1 q.1.1 = 1 := by linarith [hle1 q.1.1, hge1 q.1.2]
  have hq2 : h.1.val q.1.2 q.1.2 = -1 := by linarith [hle1 q.1.1, hge1 q.1.2]
  have h1 : p.1.1 = q.1.1 := by rw [hval] at hq1; by_contra hne; simp [hne] at hq1; split_ifs at hq1 <;> norm_num at hq1
  have h2 : p.1.2 = q.1.2 := by rw [hval] at hq2; by_contra hne; simp [hne] at hq2; split_ifs at hq2 <;> norm_num at hq2
  exact Subtype.ext (Prod.ext h1 h2)
private lemma slRootVec_bracket_opp {m : ℕ} (p : SLRootIdx m) :
    ⁅slRootVec m (slPair m p), slRootVec m p⁆ = SpecialLinear.singleSubSingle p.1.2 p.1.1 (1 : ℚ) := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket, sl_singleSubSingle_val, slRootVec, slRootVec,
    slPair, sl_single_val, sl_single_val, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
private noncomputable def slRootSpaceDecompFin (m : ℕ) (hm : 2 ≤ m) :
    RootSpaceDecomp (SpecialLinear.sl (Fin m) ℚ) (Fin (Fintype.card (SLRootIdx m))) :=
  let e := Fintype.equivFin (SLRootIdx m)
  { H := slCartan m, H_abelian := slCartan_abelian, zero_weight_mem_H := (slRootSpaceDecomp m hm).zero_weight_mem_H
    vec := fun k => slRootVec m (e.symm k), root := fun k => slRoot m (e.symm k)
    root_ne_zero := fun k => (slRootSpaceDecomp m hm).root_ne_zero (e.symm k)
    isRootVec := fun k => (slRootSpaceDecomp m hm).isRootVec (e.symm k)
    span_eq_top := by
      have hr : Set.range (fun k => slRootVec m (e.symm k)) = Set.range (slRootVec m) := by
        ext x; exact ⟨fun ⟨k, hk⟩ => ⟨e.symm k, hk⟩, fun ⟨k, hk⟩ => ⟨e k, by simpa using hk⟩⟩
      rw [hr]; exact (slRootSpaceDecomp m hm).span_eq_top }
private noncomputable def slBasisFin (m : ℕ) (hm : 2 ≤ m) :
    Module.Basis (Fin (m - 1) ⊕ Fin (Fintype.card (SLRootIdx m))) ℚ (SpecialLinear.sl (Fin m) ℚ) :=
  (slBasis m hm).reindex (Equiv.sumCongr (Equiv.refl (Fin (m - 1))) (Fintype.equivFin (SLRootIdx m)))

/-- **Headline Theorem 1 (Uniform `[LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ)]` for ALL `m ≥ 2`):**
Proves Killing nondegeneracy across the entire `A_{m-1}` family (`SU(2), SU(3), SU(4), SU(5), …`)
purely via sum-of-squares positivity on `slCartan m` and `isKilling_of_rootBasis` (zero determinants). -/
theorem sl_isKilling (m : ℕ) (hm : 2 ≤ m) : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ) := by
  let e := Fintype.equivFin (SLRootIdx m)
  have hbH : ∀ i : Fin (m - 1), slBasisFin m hm (Sum.inl i) ∈ (slRootSpaceDecompFin m hm).H := fun i => by
    simp [slBasisFin, slBasis_apply, slRootSpaceDecompFin, slCartanGen_mem]
  have hbV : ∀ k, slBasisFin m hm (Sum.inr k) = (slRootSpaceDecompFin m hm).vec k := fun k => by
    simp [slBasisFin, slBasis_apply, slRootSpaceDecompFin]
  refine isKilling_of_rootBasis (slRootSpaceDecompFin m hm) (slBasisFin m hm) hbH hbV
    (fun k => e (slPair m (e.symm k)))
    (fun k => LinearMap.ext fun h => by
      simp only [slRootSpaceDecompFin, e, Equiv.symm_apply_apply]
      change h.1.val (e.symm k).1.2 (e.symm k).1.2 - h.1.val (e.symm k).1.1 (e.symm k).1.1 =
        -(h.1.val (e.symm k).1.1 (e.symm k).1.1 - h.1.val (e.symm k).1.2 (e.symm k).1.2); ring)
    (fun k₁ k₂ hk => e.symm.injective (slRoot_injective m hk))
    (fun c hc j => ?_) (fun k => ?_)
  · let h : slCartan m := ⟨∑ i : Fin (m - 1), c i • slCartanGen m hm i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (slCartanGen_mem m hm i)⟩
    have hH_eq : ∀ i : Fin (m - 1), (⟨slBasisFin m hm (Sum.inl i), hbH i⟩ : slCartan m) =
        ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩ := fun i => Subtype.ext (by simp [slBasisFin, slBasis_apply])
    have hsq0 : ∑ p : SLRootIdx m, slRoot m p h * slRoot m p h = 0 := by
      have hlin : ∀ p : SLRootIdx m, slRoot m p h =
          ∑ i : Fin (m - 1), c i * slRoot m p ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩ := fun p => by
        have hEq : h = ∑ i : Fin (m - 1), c i • (⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩ : slCartan m) := Subtype.ext (by simp [h])
        rw [hEq, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      calc ∑ p : SLRootIdx m, slRoot m p h * slRoot m p h
          = ∑ p : SLRootIdx m, (∑ i : Fin (m - 1), c i * slRoot m p ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩) *
              (∑ l : Fin (m - 1), c l * slRoot m p ⟨slCartanGen m hm l, slCartanGen_mem m hm l⟩) := by simp_rw [hlin]
        _ = ∑ i : Fin (m - 1), c i * ∑ l : Fin (m - 1), c l *
              (∑ p : SLRootIdx m, slRoot m p ⟨slCartanGen m hm l, slCartanGen_mem m hm l⟩ *
                slRoot m p ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ i : Fin (m - 1), c i * 0 := by
            refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
            have hi := hc i; simp only [slRootSpaceDecompFin, hH_eq] at hi; rw [← hi]
            refine Finset.sum_congr rfl fun l _ => congrArg (c l * ·) ?_
            exact (Equiv.sum_comp e.symm (fun p : SLRootIdx m =>
              slRoot m p ⟨slCartanGen m hm l, slCartanGen_mem m hm l⟩ *
              slRoot m p ⟨slCartanGen m hm i, slCartanGen_mem m hm i⟩)).symm
        _ = 0 := by simp
    rw [sl_root_gram_sum] at hsq0
    have hdiag0 : ∑ a : Fin m, h.1.val a a * h.1.val a a = 0 := (mul_eq_zero.mp hsq0).resolve_left (by positivity)
    have ha0 : h.1.val ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ = 0 :=
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg _)).mp hdiag0 _ (Finset.mem_univ _))
    simpa [h, slCartanGen_linComb_val m hm, j.2] using ha0
  · set p : SLRootIdx m := e.symm k
    let h : slCartan m := ⟨SpecialLinear.singleSubSingle p.1.2 p.1.1 (1 : ℚ), sl_singleSubSingle_mem_cartan _ _ _⟩
    refine ⟨h, ?_⟩
    have hv1 : (slRootSpaceDecompFin m hm).vec (e (slPair m p)) = slRootVec m (slPair m p) := by simp [slRootSpaceDecompFin, e]
    have hv2 : (slRootSpaceDecompFin m hm).vec k = slRootVec m p := rfl
    rw [hv1, hv2, slRootVec_bracket_opp p]; change killingForm ℚ _ h.1 h.1 ≠ 0; rw [sl_killingForm_cartan m hm h h]
    have h1 : h.1.val p.1.2 p.1.2 = 1 := by
      change (SpecialLinear.singleSubSingle p.1.2 p.1.1 (1 : ℚ)).val p.1.2 p.1.2 = 1
      rw [sl_singleSubSingle_val]; simp [Matrix.single, p.2]
    have hsum_pos : (0 : ℚ) < ∑ a : Fin m, h.1.val a a * h.1.val a a :=
      lt_of_lt_of_le (by rw [h1]; norm_num) (Finset.single_le_sum (fun a _ => mul_self_nonneg (h.1.val a a)) (Finset.mem_univ p.1.2))
    exact ne_of_gt (mul_pos (by positivity : (0 : ℚ) < 2 * (m : ℚ)) hsum_pos)

/-- The diagonal Cartan `LieSubalgebra` of Mathlib's `SpecialLinear.sl (Fin m) ℚ`. -/
def slCartanLie (m : ℕ) (hm : 2 ≤ m) : LieSubalgebra ℚ (SpecialLinear.sl (Fin m) ℚ) :=
  cartanLieOfDecomp (slRootSpaceDecomp m hm)
theorem slCartanLie_isTriangularizable (m : ℕ) (hm : 2 ≤ m) :
    LieModule.IsTriangularizable ℚ (slCartanLie m hm) (SpecialLinear.sl (Fin m) ℚ) :=
  cartanLieOfDecomp_isTriangularizable (slRootSpaceDecomp m hm)
theorem slCartanLie_isCartanSubalgebra (m : ℕ) (hm : 2 ≤ m) : (slCartanLie m hm).IsCartanSubalgebra := by
  let hReg : (slRootSpaceDecompFin m hm).H :=
    ⟨∑ i : Fin (m - 1), ((i.1 : ℚ) + 1) • slCartanGen m hm i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (slCartanGen_mem m hm i)⟩
  have hdiag : ∀ a : Fin m, hReg.1.val a a =
      if a.1 < m - 1 then (a.1 : ℚ) + 1 else -∑ i : Fin (m - 1), ((i.1 : ℚ) + 1) := fun a => by
    simpa [hReg] using slCartanGen_linComb_val m hm (fun i => (i.1 : ℚ) + 1) a a
  have hneg : -∑ i : Fin (m - 1), ((i.1 : ℚ) + 1) ≤ 0 := neg_nonpos.mpr (Finset.sum_nonneg fun i _ => by positivity)
  exact cartanLieOfDecomp_isCartan (slRootSpaceDecompFin m hm) (slBasisFin m hm)
    (fun i => by simp [slBasisFin, slBasis_apply, slRootSpaceDecompFin, slCartanGen_mem])
    (fun k => by simp [slBasisFin, slBasis_apply, slRootSpaceDecompFin]) hReg fun k => by
      set p : SLRootIdx m := (Fintype.equivFin (SLRootIdx m)).symm k
      change hReg.1.val p.1.1 p.1.1 - hReg.1.val p.1.2 p.1.2 ≠ 0; rw [hdiag p.1.1, hdiag p.1.2]
      by_cases h1 : p.1.1.1 < m - 1 <;> by_cases h2 : p.1.2.1 < m - 1
      · simp only [if_pos h1, if_pos h2]
        intro h; exact p.2 (Fin.ext (Nat.cast_injective (by linarith : (p.1.1.1 : ℚ) = p.1.2.1)))
      · simp only [if_pos h1, if_neg h2]; linarith [show (0 : ℚ) ≤ p.1.1.1 from Nat.cast_nonneg _]
      · simp only [if_neg h1, if_pos h2]; linarith [show (0 : ℚ) ≤ p.1.2.1 from Nat.cast_nonneg _]
      · exact absurd (Fin.ext (by omega) : p.1.1 = p.1.2) p.2
end SLIsKilling

/-! ### 3. Universal Corollaries for ALL `SpecialLinear.sl (Fin m) ℚ` (`m ≥ 2`) -/
section SLUniversalConsequences

/-- **Headline Theorem 2 (Unconditional Adjoint Cubic Anomaly Freedom for ALL `sl_m`, `m ≥ 2`):** -/
theorem sl_adjoint_rep_all_off_cartan_cubic_vanishes (m : ℕ) (hm : 2 ≤ m) :
    (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTraceK ℚ (LieAlgebra.ad ℚ (SpecialLinear.sl (Fin m) ℚ)) x y z = 0) ∧
    (∀ x : SpecialLinear.sl (Fin m) ℚ, LinearMap.trace ℚ (SpecialLinear.sl (Fin m) ℚ) ((LieAlgebra.ad ℚ (SpecialLinear.sl (Fin m) ℚ) x) ^ 3) = 0) := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ) := sl_isKilling m hm
  exact isKilling_adjoint_rep_full_off_cartan_cubic_vanishes

/-- **Headline Theorem 3 (Uniform Chevalley Cubic Restriction for ALL `sl_m`, `m ≥ 2`):** -/
theorem sl_chevalley_cubic_restriction_iff (m : ℕ) (hm : 2 ≤ m)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (ρ : SpecialLinear.sl (Fin m) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ h ∈ slCartanLie m hm, LinearMap.trace ℚ V ((ρ h) ^ 3) = 0) ↔
      (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ) := sl_isKilling m hm
  have : (slCartanLie m hm).IsCartanSubalgebra := slCartanLie_isCartanSubalgebra m hm
  have : LieModule.IsTriangularizable ℚ (slCartanLie m hm) (SpecialLinear.sl (Fin m) ℚ) := slCartanLie_isTriangularizable m hm
  exact isKilling_repSymCubicTrace_eq_zero_iff_cartan (slCartanLie m hm) ρ

/-- **Universal Structure & Cohomology Package for ALL `sl (Fin m) ℚ` (`m ≥ 2`):**
Trivial center, `[sl_m, sl_m] = sl_m`, Whitehead `H¹(sl_m, sl_m) = H²(sl_m, sl_m) = 0`,
Bargmann `H²(sl_m, ℚ) = 0`, and non-trivial Cartan 3-cocycle `H³(sl_m, ℚ) ≠ 0`. -/
theorem sl_universal_structure_and_cohomology (m : ℕ) (hm : 2 ≤ m) :
    LieAlgebra.center ℚ (SpecialLinear.sl (Fin m) ℚ) = ⊥ ∧
    LieAlgebra.derivedSeries ℚ (SpecialLinear.sl (Fin m) ℚ) 1 = ⊤ ∧
    (∀ D : LieDerivation ℚ (SpecialLinear.sl (Fin m) ℚ) (SpecialLinear.sl (Fin m) ℚ), ∃! z, D = LieDerivation.ad ℚ (SpecialLinear.sl (Fin m) ℚ) z) ∧
    (∀ ω : SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin m) ℚ, IsCE2Cocycle ω → IsCE2Coboundary ω) ∧
    (∀ (β : SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] ℚ) [IsTriv2Cocycle β], IsTriv2Coboundary β) ∧
    (¬ ∃ β : SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin m) ℚ →ₗ[ℚ] ℚ,
      IsAlternatingBilin β ∧ ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := ℚ) x y z) := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ) := sl_isKilling m hm
  have : Nontrivial (SpecialLinear.sl (Fin m) ℚ) := ⟨⟨slCartanGen m hm ⟨0, by omega⟩, 0, fun h => by
    have hv : (slCartanGen m hm ⟨0, by omega⟩).val ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [h]; rfl
    have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
    rw [slCartanGen, sl_singleSubSingle_val] at hv; simp [Matrix.single, hne] at hv⟩⟩
  exact ⟨isKilling_lieCenter_eq_bot, isKilling_derivedSeries_one_eq_top,
    isKilling_whitehead_first_lemma_adjoint, isKilling_whitehead_second_lemma_adjoint,
    fun β _ => isKilling_H2_trivial_coeffs_eq_zero β, isKilling_cartan3Cocycle_not_coboundary⟩
end SLUniversalConsequences

/-! ### 4. Exact Nonzero Defining-Rep Cubic Anomaly for ALL `m ≥ 3` & Sharp `m = 2` Dichotomy -/
section SLDefiningRepAnomalyContrast

/-- Explicit traceless diagonal anomaly witness `T_m = diag(1, …, 1, -(m - 1)) ∈ sl (Fin m) ℚ`. -/
def slAnomalyGen (m : ℕ) (hm : 2 ≤ m) : SpecialLinear.sl (Fin m) ℚ :=
  ∑ i : Fin (m - 1), (1 : ℚ) • slCartanGen m hm i
private lemma slAnomalyGen_val (m : ℕ) (hm : 2 ≤ m) :
    (slAnomalyGen m hm).val =
      Matrix.diagonal (fun a : Fin m => if a.1 < m - 1 then (1 : ℚ) else -((m - 1 : ℕ) : ℚ)) := by
  ext a b; rw [slAnomalyGen, slCartanGen_linComb_val m hm]; by_cases hab : a = b <;> simp [Matrix.diagonal, hab]

/-- **Exact Closed Form for Defining-Rep Trace Cube:** `Tr((T_m)³) = -(m - 1) m (m - 2)` for ALL `m ≥ 2`. -/
theorem slStdRep_anomalyGen_trace_cube (m : ℕ) (hm : 2 ≤ m) :
    LinearMap.trace ℚ (Fin m → ℚ) ((slStdRep m (slAnomalyGen m hm)) ^ 3) = -((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) - 2) := by
  have hpow : (slStdRep m (slAnomalyGen m hm)) ^ 3 = Matrix.toLin' ((slAnomalyGen m hm).val ^ 3) := by
    simp only [slStdRep, pow_three, Matrix.toLin'_mul]; rfl
  rw [hpow, Matrix.trace_toLin'_eq, slAnomalyGen_val m hm, Matrix.diagonal_pow, Matrix.trace_diagonal,
    fin_sum_split_last (by omega : 1 ≤ m)]; simp only [Pi.pow_apply]
  have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsum : ∑ i : Fin (m - 1), (if i.1 < m - 1 then (1 : ℚ) else -((m - 1 : ℕ) : ℚ)) ^ 3 = ((m - 1 : ℕ) : ℚ) := by simp [Fin.is_lt]
  rw [hsum, if_neg (lt_irrefl (m - 1)), hcast]; ring

/-- **Exact Closed Form for Symmetrized Cubic Anomaly:**
`repSymCubicTrace (slStdRep m) T_m T_m T_m = -2 (m - 1) m (m - 2)` for ALL `m ≥ 2` (`-12, -48, -120` at `m = 3, 4, 5`). -/
theorem slStdRep_anomalyGen_symCubicTrace (m : ℕ) (hm : 2 ≤ m) :
    repSymCubicTrace (slStdRep m) (slAnomalyGen m hm) (slAnomalyGen m hm) (slAnomalyGen m hm) =
      -2 * ((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) - 2) := by
  rw [repSymCubicTrace_diag, slStdRep_anomalyGen_trace_cube m hm]; ring

/-- **Headline Theorem 4 (Exact Nonzero Defining-Rep Cubic Anomaly for ALL `m ≥ 3`, `A_{n≥2}`):** -/
theorem sl_ge_three_stdRep_cubic_anomaly_nonzero (m : ℕ) (hm : 3 ≤ m) :
    repSymCubicTrace (slStdRep m) (slAnomalyGen m (by omega)) (slAnomalyGen m (by omega)) (slAnomalyGen m (by omega)) ≠ 0 := by
  rw [slStdRep_anomalyGen_symCubicTrace m (by omega)]
  have hm3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)) (by linarith)

/-- **Headline Theorem 5 (Exact `A_n` Defining-Rep Anomaly Dichotomy):**
For ALL `m ≥ 2`, `slStdRep m` of Mathlib's `SpecialLinear.sl (Fin m) ℚ` is cubic-anomaly-free iff `m = 2`. -/
theorem sl_stdRep_anomaly_free_iff_eq_two (m : ℕ) (hm : 2 ≤ m) :
    (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTrace (slStdRep m) x y z = 0) ↔ m = 2 := by
  refine ⟨fun h0 => ?_, fun h2 => ?_⟩
  · by_contra hne; exact sl_ge_three_stdRep_cubic_anomaly_nonzero m (by omega)
      (h0 (slAnomalyGen m hm) (slAnomalyGen m hm) (slAnomalyGen m hm))
  · subst h2; exact sl2_std_rep_full_off_cartan_cubic_anomaly_vanishes.2

/-- **Adjoint vs. Defining-Rep Anomaly Contrast for ALL `m ≥ 3` (`SU(3), SU(4), SU(5), …`):** -/
theorem sl_ge_three_adjoint_vs_stdRep_contrast (m : ℕ) (hm : 3 ≤ m) :
    (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTraceK ℚ (LieAlgebra.ad ℚ (SpecialLinear.sl (Fin m) ℚ)) x y z = 0) ∧
    (∃ T : SpecialLinear.sl (Fin m) ℚ,
      repSymCubicTraceK ℚ (slStdRep m) T T T = -2 * ((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) - 2) ∧
      repSymCubicTraceK ℚ (slStdRep m) T T T ≠ 0) :=
  ⟨(sl_adjoint_rep_all_off_cartan_cubic_vanishes m (by omega)).1,
    ⟨slAnomalyGen m (by omega), slStdRep_anomalyGen_symCubicTrace m (by omega),
      sl_ge_three_stdRep_cubic_anomaly_nonzero m hm⟩⟩

theorem sl_stdRep_anomaly_values_3_4_5 :
    repSymCubicTrace (slStdRep 3) (slAnomalyGen 3 (by decide)) (slAnomalyGen 3 (by decide)) (slAnomalyGen 3 (by decide)) = -12 ∧
    repSymCubicTrace (slStdRep 4) (slAnomalyGen 4 (by decide)) (slAnomalyGen 4 (by decide)) (slAnomalyGen 4 (by decide)) = -48 ∧
    repSymCubicTrace (slStdRep 5) (slAnomalyGen 5 (by decide)) (slAnomalyGen 5 (by decide)) (slAnomalyGen 5 (by decide)) = -120 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [slStdRep_anomalyGen_symCubicTrace] <;> norm_num
end SLDefiningRepAnomalyContrast
end EverythingIsALie.Lie.Anomalies