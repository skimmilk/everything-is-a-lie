/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Mod-2 Simplicial Chains, Cochains, and Alexander–Whitney Cup and Cap Products

This module builds mod-2 simplicial chains and cochains on any simplicial set `S : SSet.{u}`
(specializing immediately to singular chains and cochains on `TopCat.toSSet.obj X`), proves an
explicit chain-complex isomorphism to Mathlib's `S.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))`,
and establishes the chain/cochain-level Alexander–Whitney cup product, cap product, Kronecker
adjointness, mod-2 Leibniz rules, associativity, unit, and naturality.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe u

/-! ### 1. Arithmetic Helpers in `ZMod 2` -/

lemma zmod2_neg_one : (-1 : ZMod 2) = 1 := by decide
lemma zmod2_neg_one_pow (k : ℕ) : (-1 : ZMod 2) ^ k = 1 := by rw [zmod2_neg_one, one_pow]
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by rw [sub_eq_add_neg, zmod2_neg_eq]

private lemma zmod2_cancel_mid (a b c : ZMod 2) : a + b = (a + c) + (c + b) := by
  rw [add_assoc, ← add_assoc c c b, zmod2_add_self, zero_add]

private lemma zmod2_cancel_right (a b : ZMod 2) : a = a + b + b := by
  rw [add_assoc, zmod2_add_self, add_zero]

/-! ### 2. Front and Back Face Maps in `SimplexCategory` -/

/-- Canonical isomorphism `⦋m⦌ ⟶ ⦋n⦌` in `SimplexCategory` induced by `m = n`. -/
def simplexCast {m n : ℕ} (h : m = n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨Fin.cast (congrArg (· + 1) h), fun _ _ hij => hij⟩

@[simp]
lemma simplexCast_refl (n : ℕ) : simplexCast (rfl : n = n) = 𝟙 ⦋n⦌ := by ext i; rfl

@[reassoc (attr := simp)]
lemma simplexCast_comp {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) :
    simplexCast h₁ ≫ simplexCast h₂ = simplexCast (h₁.trans h₂) := by ext i; rfl

/-- The front `p`-face morphism `⦋p⦌ ⟶ ⦋p + q⦌` sending `i ↦ i`. -/
def frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.1, by omega⟩, fun _ _ hij => hij⟩

/-- The back `q`-face morphism `⦋q⦌ ⟶ ⦋p + q⦌` sending `j ↦ p + j`. -/
def backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun j => ⟨p + j.1, by omega⟩, fun _ _ hij => Nat.add_le_add_left hij p⟩

private lemma val_succAbove {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

lemma frontFace_comp_frontFace (p q r : ℕ) :
    frontFace p q ≫ frontFace (p + q) r ≫ simplexCast (Nat.add_assoc p q r) =
      frontFace p (q + r) := by ext i; rfl

lemma backFace_comp_frontFace (p q r : ℕ) :
    backFace p q ≫ frontFace (p + q) r ≫ simplexCast (Nat.add_assoc p q r) =
      frontFace q r ≫ backFace p (q + r) := by ext j; rfl

lemma backFace_comp_cast (p q r : ℕ) :
    backFace (p + q) r ≫ simplexCast (Nat.add_assoc p q r) =
      backFace q r ≫ backFace p (q + r) := by
  ext k; change (p + q) + k.1 = p + (q + k.1); omega

lemma backFace_zero_left (q : ℕ) :
    backFace 0 q ≫ simplexCast (Nat.zero_add q) = 𝟙 ⦋q⦌ := by
  ext j; change 0 + j.1 = j.1; omega

lemma frontFace_zero_right (p : ℕ) : frontFace p 0 = 𝟙 ⦋p⦌ := by ext i; rfl

lemma frontFace_comp_δ_le (p q : ℕ) (i : Fin (p + 1)) :
    frontFace p q ≫ SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (p + q + 2)) =
      SimplexCategory.δ i.castSucc ≫ frontFace (p + 1) q ≫
        simplexCast (Nat.add_right_comm p 1 q) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((⟨i.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨k.1, by omega⟩ : ℕ) =
    (i.castSucc.succAbove k : ℕ); simp only [val_succAbove, Fin.val_castSucc]

lemma backFace_comp_δ_le (p q : ℕ) (i : Fin (p + 1)) :
    backFace p q ≫ SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (p + q + 2)) =
      backFace (p + 1) q ≫ simplexCast (Nat.add_right_comm p 1 q) := by
  ext l; have hl : l.1 < q + 1 := l.2
  change ((⟨i.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨p + l.1, by omega⟩ : ℕ) = (p + 1) + l.1
  simp only [val_succAbove]; split_ifs <;> omega

lemma frontFace_comp_δ_gt (p q : ℕ) (j : Fin (q + 1)) :
    frontFace p q ≫ SimplexCategory.δ (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) =
      frontFace p (q + 1) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨k.1, by omega⟩ : ℕ) = k.1
  simp only [val_succAbove]; split_ifs <;> omega

lemma backFace_comp_δ_gt (p q : ℕ) (j : Fin (q + 1)) :
    backFace p q ≫ SimplexCategory.δ (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) =
      SimplexCategory.δ j.succ ≫ backFace p (q + 1) := by
  ext l; have hl : l.1 < q + 1 := l.2
  change ((⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨p + l.1, by omega⟩ : ℕ) =
    p + (j.succ.succAbove l : ℕ); simp only [val_succAbove, Fin.val_succ]; split_ifs <;> omega

lemma δ_last_comp_frontFace (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫
      simplexCast (Nat.add_right_comm p 1 q) = frontFace p (q + 1) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((Fin.last (p + 1)).succAbove k : ℕ) = k.1
  simp only [val_succAbove, Fin.val_last]; split_ifs <;> omega

lemma backFace_eq_δ_zero_comp_backFace (p q : ℕ) :
    backFace (p + 1) q ≫ simplexCast (Nat.add_right_comm p 1 q) =
      SimplexCategory.δ 0 ≫ backFace p (q + 1) := by
  ext l; change (p + 1) + l.1 = p + ((0 : Fin (q + 2)).succAbove l : ℕ)
  simp only [val_succAbove, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]; omega

/-! ### 3. Mod-2 Simplicial Chains, Cochains, Boundary, Coboundary, and Kronecker Pairing -/

/-- Mod-2 simplicial `n`-chains on a simplicial set `S`. -/
abbrev Mod2Chain (S : SSet.{u}) (n : ℕ) : Type u := (S _⦋n⦌) →₀ ZMod 2

/-- Mod-2 simplicial `n`-cochains on a simplicial set `S`. -/
abbrev Mod2Cochain (S : SSet.{u}) (n : ℕ) : Type u := (S _⦋n⦌) → ZMod 2

/-- Basis `n`-chain corresponding to a single `n`-simplex `σ`. -/
noncomputable def simplexChain (S : SSet.{u}) {n : ℕ} (σ : S _⦋n⦌) : Mod2Chain S n :=
  Finsupp.single σ 1

private lemma map_simplexCast_comp (S : SSet.{u}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n)
    (σ : S _⦋n⦌) :
    S.map (simplexCast h₁).op (S.map (simplexCast h₂).op σ) =
      S.map (simplexCast (h₁.trans h₂)).op σ := by
  change (S.map (simplexCast h₂).op ≫ S.map (simplexCast h₁).op) σ = _
  rw [← S.map_comp, ← op_comp, simplexCast_comp]

private lemma map_simplexCast_refl (S : SSet.{u}) {n : ℕ} (σ : S _⦋n⦌) :
    S.map (simplexCast (rfl : n = n)).op σ = σ := by
  rw [simplexCast_refl, op_id, S.map_id]; rfl

/-- Linear equivalence of mod-2 chains induced by an equality of degrees `m = n`. -/
noncomputable def chainCast (S : SSet.{u}) {m n : ℕ} (h : m = n) :
    Mod2Chain S m ≃ₗ[ZMod 2] Mod2Chain S n :=
  { Finsupp.lmapDomain (ZMod 2) (ZMod 2) (S.map (simplexCast h.symm).op) with
    invFun := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (S.map (simplexCast h).op)
    left_inv := fun z => by
      change Finsupp.mapDomain (S.map (simplexCast h).op)
        (Finsupp.mapDomain (S.map (simplexCast h.symm).op) z) = z
      rw [← Finsupp.mapDomain_comp]
      have hcomp : S.map (simplexCast h).op ∘ S.map (simplexCast h.symm).op = id :=
        funext fun σ => (map_simplexCast_comp S h h.symm σ).trans (map_simplexCast_refl S σ)
      rw [hcomp, Finsupp.mapDomain_id]
    right_inv := fun z => by
      change Finsupp.mapDomain (S.map (simplexCast h.symm).op)
        (Finsupp.mapDomain (S.map (simplexCast h).op) z) = z
      rw [← Finsupp.mapDomain_comp]
      have hcomp : S.map (simplexCast h.symm).op ∘ S.map (simplexCast h).op = id :=
        funext fun σ => (map_simplexCast_comp S h.symm h σ).trans (map_simplexCast_refl S σ)
      rw [hcomp, Finsupp.mapDomain_id] }

@[simp]
lemma chainCast_single (S : SSet.{u}) {m n : ℕ} (h : m = n) (σ : S _⦋m⦌) (r : ZMod 2) :
    chainCast S h (Finsupp.single σ r) = Finsupp.single (S.map (simplexCast h.symm).op σ) r := by
  simp [chainCast, Finsupp.lmapDomain_apply]

@[simp]
lemma chainCast_refl (S : SSet.{u}) (n : ℕ) (z : Mod2Chain S n) :
    chainCast S (rfl : n = n) z = z := by
  change Finsupp.mapDomain (S.map (simplexCast (rfl : n = n)).op) z = z
  have hid : (S.map (simplexCast (rfl : n = n)).op : S _⦋n⦌ → S _⦋n⦌) = id :=
    funext (map_simplexCast_refl S)
  rw [hid, Finsupp.mapDomain_id]

lemma chainCast_trans (S : SSet.{u}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (z : Mod2Chain S k) :
    chainCast S h₂ (chainCast S h₁ z) = chainCast S (h₁.trans h₂) z := by
  refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => ?_
  simp only [chainCast_single, map_simplexCast_comp]

/-- Linear equivalence of mod-2 cochains induced by an equality of degrees `m = n`. -/
def cochainCast (S : SSet.{u}) {m n : ℕ} (h : m = n) :
    Mod2Cochain S m ≃ₗ[ZMod 2] Mod2Cochain S n where
  toFun α σ := α (S.map (simplexCast h).op σ)
  invFun α σ := α (S.map (simplexCast h.symm).op σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := by funext σ; dsimp; rw [map_simplexCast_comp, map_simplexCast_refl]
  right_inv α := by funext σ; dsimp; rw [map_simplexCast_comp, map_simplexCast_refl]

@[simp]
lemma cochainCast_apply (S : SSet.{u}) {m n : ℕ} (h : m = n) (α : Mod2Cochain S m) (σ : S _⦋n⦌) :
    cochainCast S h α σ = α (S.map (simplexCast h).op σ) := rfl

@[simp]
lemma cochainCast_refl (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) :
    cochainCast S (rfl : n = n) α = α := by
  funext σ; exact congrArg α (map_simplexCast_refl S σ)

lemma cochainCast_trans (S : SSet.{u}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n)
    (α : Mod2Cochain S k) :
    cochainCast S h₂ (cochainCast S h₁ α) = cochainCast S (h₁.trans h₂) α := by
  funext σ; simp only [cochainCast_apply, map_simplexCast_comp]

/-- Mod-2 simplicial boundary operator `∂ : C_{n+1}(S; 𝔽₂) →ₗ C_n(S; 𝔽₂)`. -/
noncomputable def boundary (S : SSet.{u}) (n : ℕ) :
    Mod2Chain S (n + 1) →ₗ[ZMod 2] Mod2Chain S n :=
  Finsupp.lsum (ZMod 2) fun σ => ∑ i : Fin (n + 2), Finsupp.lsingle (R := ZMod 2) (S.δ i σ)

@[simp]
lemma boundary_single (S : SSet.{u}) (n : ℕ) (σ : S _⦋n + 1⦌) (r : ZMod 2) :
    boundary S n (Finsupp.single σ r) = ∑ i : Fin (n + 2), Finsupp.single (S.δ i σ) r := by
  simp [boundary]

/-- Mod-2 simplicial coboundary operator `δ : C^n(S; 𝔽₂) →ₗ C^{n+1}(S; 𝔽₂)`. -/
def coboundary (S : SSet.{u}) (n : ℕ) :
    Mod2Cochain S n →ₗ[ZMod 2] Mod2Cochain S (n + 1) where
  toFun α σ := ∑ i : Fin (n + 2), α (S.δ i σ)
  map_add' _ _ := by funext σ; simp [Finset.sum_add_distrib]
  map_smul' r α := by funext σ; simp [Finset.mul_sum]

@[simp]
lemma coboundary_apply (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) (σ : S _⦋n + 1⦌) :
    coboundary S n α σ = ∑ i : Fin (n + 2), α (S.δ i σ) := rfl

/-- Kronecker evaluation pairing `⟨·, ·⟩ : C^n(S; 𝔽₂) →ₗ C_n(S; 𝔽₂) →ₗ 𝔽₂`. -/
noncomputable def kronecker (S : SSet.{u}) (n : ℕ) :
    Mod2Cochain S n →ₗ[ZMod 2] Mod2Chain S n →ₗ[ZMod 2] ZMod 2 where
  toFun α := Finsupp.lsum (ZMod 2) fun σ => LinearMap.mulLeft (ZMod 2) (α σ)
  map_add' _ _ := by ext σ; simp
  map_smul' _ _ := by ext σ; simp

@[simp]
lemma kronecker_single (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) (σ : S _⦋n⦌) (r : ZMod 2) :
    kronecker S n α (Finsupp.single σ r) = α σ * r := by simp [kronecker]

lemma kronecker_simplexChain (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) (σ : S _⦋n⦌) :
    kronecker S n α (simplexChain S σ) = α σ := by simp [simplexChain]

lemma kronecker_chainCast (S : SSet.{u}) {m n : ℕ} (h : m = n)
    (α : Mod2Cochain S n) (z : Mod2Chain S m) :
    kronecker S n α (chainCast S h z) = kronecker S m (cochainCast S h.symm α) z := by
  refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by simp

lemma eq_of_kronecker_eq (S : SSet.{u}) {n : ℕ} {z₁ z₂ : Mod2Chain S n}
    (h : ∀ α : Mod2Cochain S n, kronecker S n α z₁ = kronecker S n α z₂) : z₁ = z₂ := by
  classical
  ext σ
  have heval : ∀ z : Mod2Chain S n,
      kronecker S n (fun τ => if τ = σ then 1 else 0) z = z σ := fun z => by
    refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => ?_
    by_cases hτσ : τ = σ
    · subst hτσ; simp
    · simp [hτσ]
  have hσ := h (fun τ => if τ = σ then 1 else 0)
  rw [heval z₁, heval z₂] at hσ; exact hσ

lemma kronecker_coboundary (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) (z : Mod2Chain S (n + 1)) :
    kronecker S (n + 1) (coboundary S n α) z = kronecker S n α (boundary S n z) := by
  refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => ?_
  simp [Finset.sum_mul]

/-- Double face cancellation in `ZMod 2`: `δ (δ α) = 0`. -/
theorem coboundary_coboundary (S : SSet.{u}) (n : ℕ) (α : Mod2Cochain S n) :
    coboundary S (n + 1) (coboundary S n α) = 0 := by
  funext σ
  simp only [coboundary_apply, Pi.zero_apply]
  let g : Fin (n + 3) × Fin (n + 2) → ZMod 2 := fun p => α (S.δ p.2 (S.δ p.1 σ))
  change ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), g (j, i) = 0
  rw [← Fintype.sum_prod_type']
  let A := Finset.univ.filter fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1
  let B := Finset.univ.filter fun p : Fin (n + 3) × Fin (n + 2) => ¬ (p.1.1 ≤ p.2.1)
  have hsplit : ∑ p : Fin (n + 3) × Fin (n + 2), g p = (∑ p ∈ A, g p) + (∑ p ∈ B, g p) := by
    simpa [A, B] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1) g).symm
  rw [hsplit]
  have hbij : ∑ p ∈ A, g p = ∑ p ∈ B, g p := by
    refine Finset.sum_nbij
      (fun p => (p.2.succ, (⟨min p.1.1 (n + 1), by omega⟩ : Fin (n + 2)))) ?_ ?_ ?_ ?_
    · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_succ]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := Fin.succ_injective _ (Prod.mk.inj heq).1
      have h1 : p₁.1.1 = p₂.1.1 := by
        have hm := congrArg Fin.val (Prod.mk.inj heq).2; dsimp only at hm; omega
      exact Prod.ext (Fin.ext h1) h2
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      have hq' : q.2.1 < q.1.1 := Nat.lt_of_not_ge hq.2
      refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by show q.2.1 ≤ q.1.1 - 1; omega⟩
      · exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) (Fin.ext (by dsimp; omega))
    · intro p hp
      rw [Finset.mem_filter] at hp
      let j : Fin (n + 2) := ⟨min p.1.1 (n + 1), by omega⟩
      have hj_eq : j.castSucc = p.1 := Fin.ext (by show min p.1.1 (n + 1) = p.1.1; omega)
      have hji : j ≤ p.2 := by change min p.1.1 (n + 1) ≤ p.2.1; omega
      change α (S.δ p.2 (S.δ p.1 σ)) = α (S.δ j (S.δ p.2.succ σ))
      rw [← hj_eq]; congr 1
      have hδ := congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ => S.map f.op σ) (SimplexCategory.δ_comp_δ hji)
      simpa only [SimplicialObject.δ, op_comp, S.map_comp, types_comp_apply] using hδ.symm
  rw [hbij, zmod2_add_self]

/-- Fundamental chain identity `∂ (∂ z) = 0`. -/
theorem boundary_boundary (S : SSet.{u}) (n : ℕ) (z : Mod2Chain S (n + 2)) :
    boundary S n (boundary S (n + 1) z) = 0 := by
  refine eq_of_kronecker_eq S fun α => ?_
  rw [← kronecker_coboundary, ← kronecker_coboundary, coboundary_coboundary]; simp

/-- Pushforward of mod-2 chains along a morphism of simplicial sets `f : S₁ ⟶ S₂`. -/
noncomputable def chainMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) :
    Mod2Chain S₁ n →ₗ[ZMod 2] Mod2Chain S₂ n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (f.app (op ⦋n⦌))

@[simp]
lemma chainMap_single {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (σ : S₁ _⦋n⦌) (r : ZMod 2) :
    chainMap f n (Finsupp.single σ r) = Finsupp.single (f.app (op ⦋n⦌) σ) r := by
  simp [chainMap, Finsupp.lmapDomain_apply]

/-- Pullback of mod-2 cochains along a morphism of simplicial sets `f : S₁ ⟶ S₂`. -/
def cochainMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) :
    Mod2Cochain S₂ n →ₗ[ZMod 2] Mod2Cochain S₁ n where
  toFun α σ := α (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma cochainMap_apply {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (α : Mod2Cochain S₂ n)
    (σ : S₁ _⦋n⦌) : cochainMap f n α σ = α (f.app (op ⦋n⦌) σ) := rfl

lemma kronecker_chainMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ)
    (α : Mod2Cochain S₂ n) (z : Mod2Chain S₁ n) :
    kronecker S₂ n α (chainMap f n z) = kronecker S₁ n (cochainMap f n α) z := by
  refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by simp

lemma cochainMap_coboundary {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (α : Mod2Cochain S₂ n) :
    cochainMap f (n + 1) (coboundary S₂ n α) = coboundary S₁ n (cochainMap f n α) := by
  funext σ; simp only [cochainMap_apply, coboundary_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg α ?_
  exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) σ).symm

lemma chainMap_boundary {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (z : Mod2Chain S₁ (n + 1)) :
    chainMap f n (boundary S₁ n z) = boundary S₂ n (chainMap f (n + 1) z) := by
  refine eq_of_kronecker_eq S₂ fun α => ?_
  rw [kronecker_chainMap, ← kronecker_coboundary, ← kronecker_coboundary,
    kronecker_chainMap, cochainMap_coboundary]

/-! ### 4. Explicit Chain-Complex Isomorphism to Mathlib's `SSet.chainComplex` -/

/-- The concrete `Finsupp`-based mod-2 simplicial chain complex in `ModuleCat (ZMod 2)`. -/
noncomputable def mod2ChainComplex (S : SSet.{u}) : ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of (ZMod 2) (Mod2Chain S n))
    (fun n => ModuleCat.ofHom (boundary S n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun z => boundary_boundary S n z))

/-- Explicit chain-complex isomorphism between `mod2ChainComplex S` and Mathlib's
`S.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))`. -/
noncomputable def mod2ChainComplexIso (S : SSet.{0}) :
    mod2ChainComplex S ≅ S.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let isoN : ∀ n, ModuleCat.of (ZMod 2) (Mod2Chain S n) ≅ (S.chainComplex R).X n := fun n =>
    IsColimit.coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S _⦋n⦌))
      (S.isColimitChainComplexXCofan R n)
  let ιF : ∀ n (x : S _⦋n⦌), R ⟶ ModuleCat.of (ZMod 2) (Mod2Chain S n) := fun _ x =>
    ModuleCat.ofHom (Finsupp.lsingle x (R := ZMod 2) (M := R))
  HomologicalComplex.Hom.isoOfComponents isoN fun i j hij => by
    have hi : j + 1 = i := hij
    subst hi
    refine (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S _⦋j + 1⦌)).hom_ext fun k => ?_
    have hfac : ∀ n (x : S _⦋n⦌), ιF n x ≫ (isoN n).hom = S.ιChainComplex x := fun n x =>
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S _⦋n⦌))
        (S.isColimitChainComplexXCofan R n) ⟨x⟩
    dsimp only [mod2ChainComplex]; rw [ChainComplex.of_d]
    change ιF (j + 1) k.as ≫ (isoN (j + 1)).hom ≫ (S.chainComplex R).d (j + 1) j =
      ιF (j + 1) k.as ≫ ModuleCat.ofHom (boundary S j) ≫ (isoN j).hom
    have hL : ιF (j + 1) k.as ≫ (isoN (j + 1)).hom ≫ (S.chainComplex R).d (j + 1) j =
        ∑ r : Fin (j + 2), S.ιChainComplex (S.δ r k.as) := by
      rw [← Category.assoc, hfac (j + 1) k.as, SSet.ιChainComplex_d]
      refine Finset.sum_congr rfl fun r _ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change ((-1 : ℤ) ^ r.val) • (S.ιChainComplex (R := R) (S.δ r k.as)).hom x =
        (S.ιChainComplex (R := R) (S.δ r k.as)).hom x
      rcases Nat.even_or_odd r.val with h | h
      · rw [h.neg_one_pow, one_zsmul]
      · rw [h.neg_one_pow, neg_one_zsmul, ← neg_one_smul (ZMod 2), zmod2_neg_one, one_smul]
    have hR : ιF (j + 1) k.as ≫ ModuleCat.ofHom (boundary S j) ≫ (isoN j).hom =
        ∑ r : Fin (j + 2), S.ιChainComplex (S.δ r k.as) := by
      have hcomp : ιF (j + 1) k.as ≫ ModuleCat.ofHom (boundary S j) =
          ∑ r : Fin (j + 2), ιF j (S.δ r k.as) :=
        ModuleCat.hom_ext (LinearMap.ext fun x => by
          simp only [ιF, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_sum,
            LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply]
          exact boundary_single S j k.as x)
      rw [← Category.assoc, hcomp, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun r _ => hfac j (S.δ r k.as)
    exact hL.trans hR.symm

/-- Specialization of `mod2ChainComplexIso` to Mathlib's singular chain complex of a
topological space `X : TopCat.{0}`. -/
noncomputable def singularMod2ChainComplexIso (X : TopCat.{0}) :
    mod2ChainComplex (TopCat.toSSet.obj X) ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X :=
  mod2ChainComplexIso (TopCat.toSSet.obj X)

/-! ### 5. Alexander–Whitney Cup and Cap Products on Chains and Cochains -/

/-- Alexander–Whitney cup product on mod-2 simplicial cochains. -/
def cochainCup (S : SSet.{u}) {p q : ℕ} :
    Mod2Cochain S p →ₗ[ZMod 2] Mod2Cochain S q →ₗ[ZMod 2] Mod2Cochain S (p + q) :=
  LinearMap.mk₂ (ZMod 2)
    (fun α β σ => α (S.map (frontFace p q).op σ) * β (S.map (backFace p q).op σ))
    (fun _ _ _ => by funext σ; exact add_mul _ _ _)
    (fun _ _ _ => by funext σ; exact mul_assoc _ _ _)
    (fun _ _ _ => by funext σ; exact mul_add _ _ _)
    (fun _ _ _ => by funext σ; simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma cochainCup_apply (S : SSet.{u}) {p q : ℕ} (α : Mod2Cochain S p) (β : Mod2Cochain S q)
    (σ : S _⦋p + q⦌) :
    cochainCup S α β σ = α (S.map (frontFace p q).op σ) * β (S.map (backFace p q).op σ) := rfl

/-- Constant `1` mod-2 `0`-cochain. -/
def cochainOne (S : SSet.{u}) : Mod2Cochain S 0 := fun _ => 1

lemma coboundary_cochainOne (S : SSet.{u}) : coboundary S 0 (cochainOne S) = 0 := by
  funext σ; change ∑ i : Fin 2, (1 : ZMod 2) = 0; rw [Fin.sum_univ_two]; exact zmod2_add_self 1

lemma cochainCup_assoc (S : SSet.{u}) {p q r : ℕ}
    (α : Mod2Cochain S p) (β : Mod2Cochain S q) (γ : Mod2Cochain S r) :
    cochainCast S (Nat.add_assoc p q r) (cochainCup S (cochainCup S α β) γ) =
      cochainCup S α (cochainCup S β γ) := by
  funext σ; simp only [cochainCast_apply, cochainCup_apply]
  have h1 : S.map (frontFace p q).op (S.map (frontFace (p + q) r).op
      (S.map (simplexCast (Nat.add_assoc p q r)).op σ)) = S.map (frontFace p (q + r)).op σ := by
    rw [← frontFace_comp_frontFace p q r]; simp only [op_comp, S.map_comp, types_comp_apply]
  have h2 : S.map (backFace p q).op (S.map (frontFace (p + q) r).op
      (S.map (simplexCast (Nat.add_assoc p q r)).op σ)) =
      S.map (frontFace q r).op (S.map (backFace p (q + r)).op σ) := by
    have := congrArg (fun f : ⦋q⦌ ⟶ ⦋p + (q + r)⦌ => S.map f.op σ) (backFace_comp_frontFace p q r)
    simpa only [op_comp, S.map_comp, types_comp_apply] using this
  have h3 : S.map (backFace (p + q) r).op (S.map (simplexCast (Nat.add_assoc p q r)).op σ) =
      S.map (backFace q r).op (S.map (backFace p (q + r)).op σ) := by
    have := congrArg (fun f : ⦋r⦌ ⟶ ⦋p + (q + r)⦌ => S.map f.op σ) (backFace_comp_cast p q r)
    simpa only [op_comp, S.map_comp, types_comp_apply] using this
  rw [h1, h2, h3, mul_assoc]

lemma cochainCup_one_left (S : SSet.{u}) {q : ℕ} (β : Mod2Cochain S q) :
    cochainCast S (Nat.zero_add q) (cochainCup S (cochainOne S) β) = β := by
  funext σ; simp only [cochainCast_apply, cochainCup_apply, cochainOne, one_mul]; congr 1
  have := congrArg (fun f : ⦋q⦌ ⟶ ⦋q⦌ => S.map f.op σ) (backFace_zero_left q)
  simpa only [op_comp, S.map_comp, types_comp_apply, op_id, S.map_id, types_id_apply] using this

lemma cochainCup_one_right (S : SSet.{u}) {p : ℕ} (α : Mod2Cochain S p) :
    cochainCup S α (cochainOne S) = α := by
  funext σ; simp only [cochainCup_apply, cochainOne, mul_one, frontFace_zero_right, op_id]
  change α (S.map (𝟙 (op ⦋p⦌)) σ) = α σ; rw [S.map_id]; rfl

lemma cochainMap_cochainCup {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {p q : ℕ}
    (α : Mod2Cochain S₂ p) (β : Mod2Cochain S₂ q) :
    cochainMap f (p + q) (cochainCup S₂ α β) =
      cochainCup S₁ (cochainMap f p α) (cochainMap f q β) := by
  funext σ; simp only [cochainMap_apply, cochainCup_apply]
  have h1 := ConcreteCategory.congr_hom (f.naturality (frontFace p q).op) σ
  have h2 := ConcreteCategory.congr_hom (f.naturality (backFace p q).op) σ
  dsimp only [types_comp_apply] at h1 h2; rw [← h1, ← h2]

/-- Mod-2 Leibniz rule for the Alexander–Whitney cup product on cochains:
`δ (α ⌣ β) = (δ α) ⌣ β + α ⌣ (δ β)`. -/
theorem coboundary_cochainCup (S : SSet.{u}) {p q : ℕ}
    (α : Mod2Cochain S p) (β : Mod2Cochain S q) :
    coboundary S (p + q) (cochainCup S α β) =
      cochainCast S (Nat.add_right_comm p 1 q) (cochainCup S (coboundary S p α) β) +
        cochainCup S α (coboundary S q β) := by
  funext σ
  simp only [coboundary_apply, Pi.add_apply, cochainCast_apply, cochainCup_apply,
    Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 : (∑ i : Fin (p + 1),
      α (S.map (frontFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)) *
        β (S.map (backFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ))) =
      ∑ i : Fin (p + 1), α (S.δ i.castSucc (S.map (frontFace (p + 1) q).op
        (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ))) *
        β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e (Fin.castAdd (q + 1) i) = ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [he]
    have h1 := congrArg (fun f => S.map f.op σ) (frontFace_comp_δ_le p q i)
    have h2 := congrArg (fun f => S.map f.op σ) (backFace_comp_δ_le p q i)
    simp only [op_comp, S.map_comp, types_comp_apply] at h1 h2
    exact congrArg₂ (· * ·) (congrArg α h1) (congrArg β h2)
  have hS2 : (∑ j : Fin (q + 1),
      α (S.map (frontFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)) *
        β (S.map (backFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ))) =
      ∑ j : Fin (q + 1), α (S.map (frontFace p (q + 1)).op σ) *
        β (S.δ j.succ (S.map (backFace p (q + 1)).op σ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : e (Fin.natAdd (p + 1) j) = ⟨p + 1 + j.1, by omega⟩ := Fin.ext rfl
    rw [he]
    have h1 := congrArg (fun f => S.map f.op σ) (frontFace_comp_δ_gt p q j)
    have h2 := congrArg (fun f => S.map f.op σ) (backFace_comp_δ_gt p q j)
    simp only [op_comp, S.map_comp, types_comp_apply] at h1 h2
    exact congrArg₂ (· * ·) (congrArg α h1) (congrArg β h2)
  have hmid1 := congrArg (fun f => S.map f.op σ) (δ_last_comp_frontFace p q)
  have hmid2 := congrArg (fun f => S.map f.op σ) (backFace_eq_δ_zero_comp_backFace p q)
  simp only [op_comp, S.map_comp, types_comp_apply] at hmid1 hmid2
  have hmid : α (S.δ (Fin.last (p + 1)) (S.map (frontFace (p + 1) q).op
      (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ))) *
      β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) =
      α (S.map (frontFace p (q + 1)).op σ) * β (S.δ 0 (S.map (backFace p (q + 1)).op σ)) :=
    congrArg₂ (· * ·) (congrArg α hmid1) (congrArg β hmid2)
  rw [hS1, hS2, hmid]; exact zmod2_cancel_mid _ _ _

/-- Alexander–Whitney cap product `∩ : C_{p+q}(S; 𝔽₂) →ₗ C^q(S; 𝔽₂) →ₗ C_p(S; 𝔽₂)`,
defined on a simplex `σ` by `σ ∩ β = β(backFace σ) • frontFace σ`. -/
noncomputable def chainCap (S : SSet.{u}) {p q : ℕ} :
    Mod2Chain S (p + q) →ₗ[ZMod 2] Mod2Cochain S q →ₗ[ZMod 2] Mod2Chain S p :=
  LinearMap.flip
    { toFun := fun β => Finsupp.lsum (ZMod 2) fun σ =>
        β (S.map (backFace p q).op σ) •
          Finsupp.lsingle (R := ZMod 2) (S.map (frontFace p q).op σ)
      map_add' := fun _ _ => by ext σ; simp [add_smul, Finsupp.smul_single]
      map_smul' := fun _ _ => by ext σ; simp [mul_smul] }

@[simp]
lemma chainCap_single (S : SSet.{u}) {p q : ℕ} (σ : S _⦋p + q⦌) (r : ZMod 2)
    (β : Mod2Cochain S q) :
    chainCap S (Finsupp.single σ r) β =
      Finsupp.single (S.map (frontFace p q).op σ) (β (S.map (backFace p q).op σ) * r) := by
  simp [chainCap, Finsupp.smul_single]

lemma chainCap_simplexChain (S : SSet.{u}) {p q : ℕ} (σ : S _⦋p + q⦌) (β : Mod2Cochain S q) :
    chainCap S (simplexChain S σ) β =
      β (S.map (backFace p q).op σ) • simplexChain S (S.map (frontFace p q).op σ) := by
  simp [simplexChain, Finsupp.smul_single]

/-- Exact Kronecker–cup–cap adjointness on chains and cochains:
`⟨α, z ∩ β⟩ = ⟨α ⌣ β, z⟩`. -/
theorem kronecker_chainCap (S : SSet.{u}) {p q : ℕ}
    (α : Mod2Cochain S p) (z : Mod2Chain S (p + q)) (β : Mod2Cochain S q) :
    kronecker S p α (chainCap S z β) = kronecker S (p + q) (cochainCup S α β) z := by
  refine Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => ?_
  simp only [chainCap_single, kronecker_single, cochainCup_apply]; ring

/-- Exact mod-2 Leibniz boundary identity for the cap product:
`∂ (z ∩ α) = (∂ z) ∩ α + z ∩ (δ α)`. -/
theorem boundary_chainCap (S : SSet.{u}) {p q : ℕ}
    (z : Mod2Chain S (p + (q + 1))) (α : Mod2Cochain S q) :
    boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) z) α) =
      chainCap S (boundary S (p + q) z) α + chainCap S z (coboundary S q α) := by
  refine eq_of_kronecker_eq S fun γ => ?_
  rw [← kronecker_coboundary, kronecker_chainCap, kronecker_chainCast,
    map_add, kronecker_chainCap, kronecker_chainCap, ← kronecker_coboundary,
    coboundary_cochainCup, map_add, LinearMap.add_apply]
  exact zmod2_cancel_right _ _

/-- Associativity of the cap product on chains: `(z ∩ β) ∩ α = z ∩ (α ⌣ β)`. -/
theorem chainCap_assoc (S : SSet.{u}) {p q r : ℕ}
    (z : Mod2Chain S ((p + q) + r)) (β : Mod2Cochain S r) (α : Mod2Cochain S q) :
    chainCap S (chainCap S z β) α =
      chainCap S (chainCast S (Nat.add_assoc p q r) z) (cochainCup S α β) := by
  refine eq_of_kronecker_eq S fun γ => ?_
  rw [kronecker_chainCap, kronecker_chainCap, kronecker_chainCap, kronecker_chainCast,
    ← cochainCup_assoc, cochainCast_trans, cochainCast_refl]

/-- Right unit law for the cap product on chains: `z ∩ 1 = z`. -/
theorem chainCap_one (S : SSet.{u}) {p : ℕ} (z : Mod2Chain S (p + 0)) :
    chainCap S z (cochainOne S) = z := by
  refine eq_of_kronecker_eq S fun γ => ?_
  rw [kronecker_chainCap, cochainCup_one_right]; rfl

/-- Naturality of the cap product on chains: `f_* (z ∩ f^* α) = (f_* z) ∩ α`. -/
theorem chainMap_chainCap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {p q : ℕ}
    (z : Mod2Chain S₁ (p + q)) (α : Mod2Cochain S₂ q) :
    chainMap f p (chainCap S₁ z (cochainMap f q α)) =
      chainCap S₂ (chainMap f (p + q) z) α := by
  refine eq_of_kronecker_eq S₂ fun γ => ?_
  rw [kronecker_chainMap, kronecker_chainCap, kronecker_chainCap, kronecker_chainMap,
    cochainMap_cochainCup]

end SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
