/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Flavor-Symmetry Tensor Spaces for Dimension-6 SMEFT Wilson Coefficients

Establishes the general involution eigenspace dimension theorem and constructs the
foundational two-index and general four-index Wilson coefficient spaces as functions of
generation count `N_f : ℕ`:

1. `involution_herm_finrank`: for any finite index type `α` and involution `σ : α → α`
   with `F` fixed points, the CP-even real subspace has `finrank ℝ = (|α| + F)/2`, the
   CP-odd real subspace has `finrank ℝ = (|α| - F)/2`, and the Hermitian space has
   `finrank ℝ = |α|`.
2. `SymPair n`: canonical unordered pairs in `Fin n` with `2 * card (SymPair n) = n(n+1)`.
3. Concrete spaces with proved exact `Module.finrank ℝ`:
   - `ComplexMat2Space N_f`: `N_f²` CP-even, `N_f²` CP-odd, `2 N_f²` total;
   - `HermMat2Space N_f`: `N_f(N_f+1)/2` CP-even, `N_f(N_f-1)/2` CP-odd, `N_f²` total;
   - `ComplexTen4Space N_f`: `N_f⁴` CP-even, `N_f⁴` CP-odd, `2 N_f⁴` total;
   - `HermTen4Space N_f`: `N_f²(N_f²+1)/2` CP-even, `N_f²(N_f²-1)/2` CP-odd, `N_f⁴` total.
-/

namespace EverythingIsALie.Parameters
noncomputable section

/-! ## 1. General Involution Eigenspace & Hermitian Dimension Theorem -/

/-- Real functions invariant under an involution `σ` (CP-even real part). -/
def invEvenSubmodule {α : Type*} (σ : α → α) : Submodule ℝ (α → ℝ) where
  carrier := {f | ∀ a, f (σ a) = f a}
  add_mem' hf hg a := by simp [hf a, hg a]
  zero_mem' _ := rfl
  smul_mem' c _ hf a := by simp [hf a]

/-- Real functions anti-invariant under an involution `σ` (CP-odd imaginary part). -/
def invOddSubmodule {α : Type*} (σ : α → α) : Submodule ℝ (α → ℝ) where
  carrier := {f | ∀ a, f (σ a) = -f a}
  add_mem' hf hg a := by simp [hf a, hg a]; ring
  zero_mem' _ := by simp
  smul_mem' c _ hf a := by simp [hf a]

/-- Complex functions Hermitian under an involution `σ`: `f (σ a) = star (f a)`. -/
def hermSubmodule {α : Type*} (σ : α → α) : Submodule ℝ (α → ℂ) where
  carrier := {f | ∀ a, f (σ a) = star (f a)}
  add_mem' hf hg a := by simp [hf a, hg a]
  zero_mem' _ := by simp
  smul_mem' c _ hf a := by simp [hf a, Complex.real_smul]

/-- Every Hermitian tensor space splits over `ℝ` into its CP-even real part and CP-odd
imaginary part. -/
def hermEquivProd {α : Type*} (σ : α → α) :
    hermSubmodule σ ≃ₗ[ℝ] invEvenSubmodule σ × invOddSubmodule σ where
  toFun f :=
    (⟨fun a => (f.1 a).re, fun a => by simpa using congrArg Complex.re (f.2 a)⟩,
     ⟨fun a => (f.1 a).im, fun a => by simpa using congrArg Complex.im (f.2 a)⟩)
  invFun p :=
    ⟨fun a => (p.1.1 a : ℂ) + (p.2.1 a : ℂ) * Complex.I,
     fun a => by apply Complex.ext <;> simp [p.1.2 a, p.2.2 a]⟩
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' c f := Prod.ext
    (Subtype.ext (funext fun a => by simp [Complex.real_smul]))
    (Subtype.ext (funext fun a => by simp [Complex.real_smul]))
  left_inv f := Subtype.ext (funext fun a => Complex.re_add_im (f.1 a))
  right_inv p := Prod.ext
    (Subtype.ext (funext fun a => by simp))
    (Subtype.ext (funext fun a => by simp))

/-- Splitting `(α → ℂ)` into real and imaginary parts over `ℝ`. -/
def complexFunEquivRealProd (α : Type*) : (α → ℂ) ≃ₗ[ℝ] (α → ℝ) × (α → ℝ) where
  toFun f := (fun a => (f a).re, fun a => (f a).im)
  invFun p a := (p.1 a : ℂ) + (p.2 a : ℂ) * Complex.I
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' c f := Prod.ext (funext fun a => by simp [Complex.real_smul])
    (funext fun a => by simp [Complex.real_smul])
  left_inv f := funext fun a => Complex.re_add_im (f a)
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

private def invEvenEquivOrder {α : Type*} [LinearOrder α] {σ : α → α}
    (hσ : ∀ a, σ (σ a) = a) :
    invEvenSubmodule σ ≃ₗ[ℝ] ({a : α // a ≤ σ a} → ℝ) where
  toFun f x := f.1 x.1
  invFun g :=
    ⟨fun a => if h : a ≤ σ a then g ⟨a, h⟩ else g ⟨σ a, by rw [hσ]; exact le_of_not_ge h⟩,
     fun a => by
       by_cases h1 : a ≤ σ a
       · by_cases h2 : σ a ≤ σ (σ a)
         · have heq : σ a = a := le_antisymm (by rwa [hσ] at h2) h1
           simp only [dif_pos h1, dif_pos h2]
           congr 1; exact Subtype.ext heq
         · simp only [dif_pos h1, dif_neg h2]
           congr 1; exact Subtype.ext (hσ a)
       · have h2 : σ a ≤ σ (σ a) := by rw [hσ]; exact le_of_not_ge h1
         simp only [dif_neg h1, dif_pos h2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun a => by
    dsimp only; split_ifs with h
    · rfl
    · exact f.2 a
  right_inv g := funext fun ⟨a, ha⟩ => by simp [ha]

private def invOddEquivOrder {α : Type*} [LinearOrder α] {σ : α → α}
    (hσ : ∀ a, σ (σ a) = a) :
    invOddSubmodule σ ≃ₗ[ℝ] ({a : α // a < σ a} → ℝ) where
  toFun f x := f.1 x.1
  invFun g :=
    ⟨fun a => if h1 : a < σ a then g ⟨a, h1⟩
       else if h2 : σ a < a then -g ⟨σ a, by rw [hσ]; exact h2⟩ else 0,
     fun a => by
       rcases lt_trichotomy a (σ a) with h | h | h
       · have h' : ¬ σ a < σ (σ a) := by rw [hσ]; exact not_lt_of_gt h
         have h'' : σ (σ a) < σ a := by rw [hσ]; exact h
         simp only [dif_pos h, dif_neg h', dif_pos h'']
         congr 2; exact Subtype.ext (hσ a)
       · have h1 : ¬ a < σ a := by rw [← h]; exact lt_irrefl _
         have h2 : ¬ σ a < a := by rw [← h]; exact lt_irrefl _
         rw [← h]; simp [h1, h2]
       · have h1 : ¬ a < σ a := not_lt_of_gt h
         have h2 : σ a < σ (σ a) := by rw [hσ]; exact h
         simp [h1, h, h2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun a => by
    dsimp only; split_ifs with h1 h2
    · rfl
    · simp [f.2 a]
    · have heq : σ a = a := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have hfa := f.2 a; rw [heq] at hfa; linarith
  right_inv g := funext fun ⟨a, ha⟩ => by simp [ha]

private lemma inv_order_card_identities {α : Type*} [Fintype α] [LinearOrder α]
    {σ : α → α} (hσ : ∀ a, σ (σ a) = a) :
    (Finset.univ.filter fun a : α => σ a = a).card +
        2 * (Finset.univ.filter fun a : α => a < σ a).card = Fintype.card α ∧
      (Finset.univ.filter fun a : α => a ≤ σ a).card =
        (Finset.univ.filter fun a : α => σ a = a).card +
          (Finset.univ.filter fun a : α => a < σ a).card := by
  set sFix := Finset.univ.filter fun a : α => σ a = a
  set sLt := Finset.univ.filter fun a : α => a < σ a
  set sGt := Finset.univ.filter fun a : α => σ a < a
  set sLe := Finset.univ.filter fun a : α => a ≤ σ a
  have hGt : sGt.card = sLt.card :=
    Finset.card_bij (fun a _ => σ a)
      (fun a ha => by
        simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rwa [hσ])
      (fun a _ b _ h => by have := congrArg σ h; rwa [hσ, hσ] at this)
      (fun b hb => ⟨σ b, by
        simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [hσ], hσ b⟩)
  have hd1 : Disjoint sFix sLt := Finset.disjoint_left.mpr fun a h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact lt_irrefl _ e2
  have hd2 : Disjoint (sFix ∪ sLt) sGt := Finset.disjoint_left.mpr fun a h1 h2 => by
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rw [(Finset.mem_filter.mp h1).2] at e2; exact lt_irrefl _ e2
    · exact lt_asymm (Finset.mem_filter.mp h1).2 e2
  have hun : (sFix ∪ sLt) ∪ sGt = Finset.univ := by
    ext a; simp only [sFix, sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy a (σ a) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inr h
  have hle : sLe = sFix ∪ sLt := by
    ext a; simp only [sLe, sFix, sLt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, le_iff_lt_or_eq, eq_comm, or_comm]
  have htot := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hGt,
    Finset.card_univ] at htot
  exact ⟨by omega, by rw [hle, Finset.card_union_of_disjoint hd1]⟩

/-- Exact CP-even, CP-odd, and total real dimensions of any involutive Hermitian tensor space
over an arbitrary finite index type `α`. -/
theorem involution_herm_finrank {α : Type*} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : ∀ a, σ (σ a) = a) :
    let N := Fintype.card α
    let F := (Finset.univ.filter fun a : α => σ a = a).card
    Module.finrank ℝ (invEvenSubmodule σ) = (N + F) / 2 ∧
      Module.finrank ℝ (invOddSubmodule σ) = (N - F) / 2 ∧
      Module.finrank ℝ (hermSubmodule σ) = N ∧
      2 * Module.finrank ℝ (invEvenSubmodule σ) = N + F ∧
      2 * Module.finrank ℝ (invOddSubmodule σ) = N - F := by
  intro N F
  let e : α ≃ Fin N := Fintype.equivFin α
  let σ' : Fin N → Fin N := fun i => e (σ (e.symm i))
  have hσ' : ∀ i, σ' (σ' i) = i := fun i => by simp [σ', hσ]
  let eEven : invEvenSubmodule σ ≃ₗ[ℝ] invEvenSubmodule σ' :=
    { toFun := fun f => ⟨fun i => f.1 (e.symm i), fun i => by
        simp only [σ', Equiv.symm_apply_apply]; exact f.2 (e.symm i)⟩
      invFun := fun g => ⟨fun a => g.1 (e a), fun a => by
        have := g.2 (e a); simpa only [σ', Equiv.symm_apply_apply] using this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun a => by simp)
      right_inv := fun g => Subtype.ext (funext fun i => by simp) }
  let eOdd : invOddSubmodule σ ≃ₗ[ℝ] invOddSubmodule σ' :=
    { toFun := fun f => ⟨fun i => f.1 (e.symm i), fun i => by
        simp only [σ', Equiv.symm_apply_apply]; exact f.2 (e.symm i)⟩
      invFun := fun g => ⟨fun a => g.1 (e a), fun a => by
        have := g.2 (e a); simpa only [σ', Equiv.symm_apply_apply] using this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun a => by simp)
      right_inv := fun g => Subtype.ext (funext fun i => by simp) }
  have hFix : (Finset.univ.filter fun i : Fin N => σ' i = i).card = F :=
    Finset.card_bij (fun i _ => e.symm i)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ'] at hi ⊢
        exact e.injective (by simpa using hi))
      (fun _ _ _ _ h => e.symm.injective h)
      (fun a ha => ⟨e a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ'] at ha ⊢
        simp [ha], by simp⟩)
  have hIds := inv_order_card_identities hσ'
  rw [hFix, Fintype.card_fin] at hIds
  have hEv : Module.finrank ℝ (invEvenSubmodule σ) =
      (Finset.univ.filter fun i : Fin N => i ≤ σ' i).card := by
    rw [eEven.finrank_eq, (invEvenEquivOrder hσ').finrank_eq, Module.finrank_pi,
      Fintype.card_subtype]
  have hOd : Module.finrank ℝ (invOddSubmodule σ) =
      (Finset.univ.filter fun i : Fin N => i < σ' i).card := by
    rw [eOdd.finrank_eq, (invOddEquivOrder hσ').finrank_eq, Module.finrank_pi,
      Fintype.card_subtype]
  have hHerm : Module.finrank ℝ (hermSubmodule σ) =
      Module.finrank ℝ (invEvenSubmodule σ) + Module.finrank ℝ (invOddSubmodule σ) := by
    rw [(hermEquivProd σ).finrank_eq, Module.finrank_prod]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## 2. Unordered Pairs (`SymPair`) -/

/-- Canonical ordered pairs `(i, j)` with `i ≤ j` in `Fin n` (cardinality `n(n+1)/2`). -/
abbrev SymPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Canonical representative of an unordered pair `{i, j}` in `SymPair n`. -/
def mkSymPair {n : ℕ} (i j : Fin n) : SymPair n :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

lemma mkSymPair_comm {n : ℕ} (i j : Fin n) : mkSymPair i j = mkSymPair j i := by
  unfold mkSymPair
  rcases lt_trichotomy i j with h | rfl | h
  · simp [le_of_lt h, not_le_of_gt h]
  · simp
  · simp [le_of_lt h, not_le_of_gt h]

lemma mkSymPair_self_le {n : ℕ} (x : SymPair n) : mkSymPair x.1.1 x.1.2 = x := by
  rcases x with ⟨⟨i, j⟩, hij⟩; simp [mkSymPair, hij]

lemma mkSymPair_eq_iff {n : ℕ} {a b c d : Fin n} :
    mkSymPair a b = mkSymPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkSymPair
  split_ifs with h1 h2 h2 <;> constructor <;> intro h
  · exact Or.inl (Prod.mk.inj (congrArg Subtype.val h))
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have : a = b := le_antisymm h1 h2; subst this; rfl
  · have h' := Prod.mk.inj (congrArg Subtype.val h); exact Or.inr ⟨h'.1, h'.2⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h1 h2
    · rfl
  · have h' := Prod.mk.inj (congrArg Subtype.val h); exact Or.inr ⟨h'.2, h'.1⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h2 h1
    · rfl
  · have h' := Prod.mk.inj (congrArg Subtype.val h); exact Or.inl ⟨h'.2, h'.1⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (le_of_not_ge h1) h2

theorem card_symPair_mul_two (n : ℕ) : 2 * Fintype.card (SymPair n) = n * (n + 1) := by
  set sEq := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
  set sLt := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  set sGt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
  have hEq : sEq.card = n :=
    (Finset.card_bij (s := Finset.univ) (fun (a : Fin n) _ => (a, a))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
  have hLt : sLt.card = sGt.card :=
    Finset.card_bij (fun p _ => p.swap)
      (fun _ hp => by simpa [sLt, sGt] using hp)
      (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, by simpa [sLt, sGt] using hp, Prod.swap_swap p⟩)
  have hd1 : Disjoint sEq sLt := Finset.disjoint_left.mpr fun p h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact lt_irrefl _ e2
  have hd2 : Disjoint (sEq ∪ sLt) sGt := Finset.disjoint_left.mpr fun p h1 h2 => by
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rw [(Finset.mem_filter.mp h1).2] at e2; exact lt_irrefl _ e2
    · exact lt_asymm (Finset.mem_filter.mp h1).2 e2
  have hun : (sEq ∪ sLt) ∪ sGt = Finset.univ := by
    ext ⟨a, b⟩; simp only [sEq, sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hle : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) = sEq ∪ sLt := by
    ext ⟨a, b⟩; simp only [sEq, sLt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, le_iff_lt_or_eq, or_comm]
  have htot := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hLt, hEq,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [Fintype.card_subtype, hle, Finset.card_union_of_disjoint hd1, hEq]
  have hmul : n * (n + 1) = n * n + n := by ring
  omega

theorem card_symPair (n : ℕ) : Fintype.card (SymPair n) = n * (n + 1) / 2 := by
  have := card_symPair_mul_two n; omega

/-! ## 3. Basic Two-Index and Four-Index Flavor Tensor Spaces -/

/-- General complex `N_f × N_f` Wilson coefficient space (Classes 5, 6, and `Q_Hud`). -/
abbrev ComplexMat2Space (N_f : ℕ) := Fin N_f × Fin N_f → ℂ
abbrev ComplexMat2CPEven (N_f : ℕ) := Fin N_f × Fin N_f → ℝ
abbrev ComplexMat2CPOdd (N_f : ℕ) := Fin N_f × Fin N_f → ℝ

theorem finrank_complexMat2 (N_f : ℕ) :
    Module.finrank ℝ (ComplexMat2CPEven N_f) = N_f ^ 2 ∧
      Module.finrank ℝ (ComplexMat2CPOdd N_f) = N_f ^ 2 ∧
      Module.finrank ℝ (ComplexMat2Space N_f) = 2 * N_f ^ 2 := by
  have hC : Fintype.card (Fin N_f × Fin N_f) = N_f ^ 2 := by simp [sq]
  refine ⟨by rw [Module.finrank_pi, hC], by rw [Module.finrank_pi, hC], ?_⟩
  rw [(complexFunEquivRealProd (Fin N_f × Fin N_f)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, hC]; ring

/-- Hermitian `N_f × N_f` Wilson coefficient space (7 Hermitian operators of Class 7). -/
abbrev HermMat2Space (N_f : ℕ) := hermSubmodule (α := Fin N_f × Fin N_f) Prod.swap
abbrev HermMat2CPEven (N_f : ℕ) := invEvenSubmodule (α := Fin N_f × Fin N_f) Prod.swap
abbrev HermMat2CPOdd (N_f : ℕ) := invOddSubmodule (α := Fin N_f × Fin N_f) Prod.swap

theorem finrank_hermMat2 (N_f : ℕ) :
    Module.finrank ℝ (HermMat2CPEven N_f) = N_f * (N_f + 1) / 2 ∧
      Module.finrank ℝ (HermMat2CPOdd N_f) = N_f * (N_f - 1) / 2 ∧
      Module.finrank ℝ (HermMat2Space N_f) = N_f ^ 2 := by
  have h := involution_herm_finrank (α := Fin N_f × Fin N_f) (σ := Prod.swap)
    (fun p => Prod.swap_swap p)
  have hFix : (Finset.univ.filter fun p : Fin N_f × Fin N_f => p.swap = p).card = N_f :=
    (Finset.card_bij (s := Finset.univ) (fun (a : Fin N_f) _ => (a, a))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (Prod.mk.inj (Finset.mem_filter.mp hp).2).1.symm⟩)).symm.trans (by simp)
  dsimp only at h
  rw [hFix, Fintype.card_prod, Fintype.card_fin] at h
  have h1 : N_f * N_f + N_f = N_f * (N_f + 1) := by ring
  have h2 : N_f * N_f - N_f = N_f * (N_f - 1) := by
    cases N_f with | zero => simp | succ k => simp [Nat.mul_succ]
  exact ⟨by rw [h.1, h1], by rw [h.2.1, h2], by rw [h.2.2.1, sq]⟩

/-- General complex 4-index Wilson coefficient space (Class 8d–8e, `Q_duq`, `Q_duu`). -/
abbrev ComplexTen4Space (N_f : ℕ) := (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℂ
abbrev ComplexTen4CPEven (N_f : ℕ) := (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℝ
abbrev ComplexTen4CPOdd (N_f : ℕ) := (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℝ

theorem finrank_complexTen4 (N_f : ℕ) :
    Module.finrank ℝ (ComplexTen4CPEven N_f) = N_f ^ 4 ∧
      Module.finrank ℝ (ComplexTen4CPOdd N_f) = N_f ^ 4 ∧
      Module.finrank ℝ (ComplexTen4Space N_f) = 2 * N_f ^ 4 := by
  have hC : Fintype.card ((Fin N_f × Fin N_f) × (Fin N_f × Fin N_f)) = N_f ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  refine ⟨by rw [Module.finrank_pi, hC], by rw [Module.finrank_pi, hC], ?_⟩
  rw [(complexFunEquivRealProd _).finrank_eq, Module.finrank_prod, Module.finrank_pi, hC]; ring

/-- Involution `((p, r), (s, t)) ↦ ((r, p), (t, s))` for Hermitian 4-fermion operators. -/
def herm4Inv {N_f : ℕ} (x : (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f)) :
    (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) := (x.1.swap, x.2.swap)

abbrev HermTen4Space (N_f : ℕ) := hermSubmodule (herm4Inv (N_f := N_f))
abbrev HermTen4CPEven (N_f : ℕ) := invEvenSubmodule (herm4Inv (N_f := N_f))
abbrev HermTen4CPOdd (N_f : ℕ) := invOddSubmodule (herm4Inv (N_f := N_f))

theorem finrank_hermTen4 (N_f : ℕ) :
    Module.finrank ℝ (HermTen4CPEven N_f) = N_f ^ 2 * (N_f ^ 2 + 1) / 2 ∧
      Module.finrank ℝ (HermTen4CPOdd N_f) = N_f ^ 2 * (N_f ^ 2 - 1) / 2 ∧
      Module.finrank ℝ (HermTen4Space N_f) = N_f ^ 4 := by
  have h := involution_herm_finrank (σ := herm4Inv (N_f := N_f))
    (fun ⟨A, B⟩ => by simp [herm4Inv])
  have hFix : (Finset.univ.filter fun x : (Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) =>
      herm4Inv x = x).card = N_f ^ 2 :=
    (Finset.card_bij (s := Finset.univ)
      (fun (p : Fin N_f × Fin N_f) _ => ((p.1, p.1), (p.2, p.2)))
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [herm4Inv]⟩)
      (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
        (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun x hx => ⟨(x.1.1, x.2.1), Finset.mem_univ _, by
        have he := Prod.mk.inj (Finset.mem_filter.mp hx).2
        exact Prod.ext (Prod.ext rfl (Prod.mk.inj he.1).1.symm)
          (Prod.ext rfl (Prod.mk.inj he.2).1.symm)⟩)).symm.trans (by simp [sq])
  have hC : Fintype.card ((Fin N_f × Fin N_f) × (Fin N_f × Fin N_f)) = N_f ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  dsimp only at h
  rw [hFix, hC] at h
  have h1 : N_f ^ 4 + N_f ^ 2 = N_f ^ 2 * (N_f ^ 2 + 1) := by ring
  have h2 : N_f ^ 4 - N_f ^ 2 = N_f ^ 2 * (N_f ^ 2 - 1) := by
    cases hsq : N_f ^ 2 with
    | zero => simp [show N_f ^ 4 = (N_f ^ 2) ^ 2 by ring, hsq]
    | succ k =>
      have : N_f ^ 4 = (k + 1) * (k + 1) := by
        rw [show N_f ^ 4 = (N_f ^ 2) ^ 2 by ring, hsq, sq]
      rw [this]; simp [Nat.mul_succ]
  exact ⟨by rw [h.1, h1], by rw [h.2.1, h2], h.2.2.1⟩

end
end EverythingIsALie.Parameters
