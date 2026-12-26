/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology

/-!
# Integral Relative Singular Cohomology and Signed Alexander–Whitney Cup Product

This module builds integral singular and relative singular cohomology `IntCohomology S n` and
`IntRelCohomology S A n` on `SSet.{0}` and topological spaces with exact coboundary sign
`∑ i, (-1)^i * α (δ_i σ)`:

1. **Cochains, cohomology, and mod-2 reduction:** `IntCochain`, `intCoboundary`, `IntCohomology`,
   `IntRelCohomology`, `IntTopCohomology`, `IntTopRelCohomology`, and `reduceMod2` / `reduceMod2Rel`.
2. **Signed Alexander–Whitney cup product:** `intCup`, `intCupRelRight`, `intCupRelSup`,
   exact graded Leibniz rule (`intCoboundary_intCochainCup`), associativity, unit, naturality,
   and compatibility with `reduceMod2`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

/-! ### 1. Integral Simplicial Cochains, Cohomology, and Mod-2 Reduction -/

/-- Integral simplicial `n`-cochains on `S : SSet.{0}`. -/
abbrev IntCochain (S : SSet.{0}) (n : ℕ) : Type := (S _⦋n⦌) → ℤ

private lemma map_simplexCast_comp' (S : SSet.{0}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (σ : S _⦋n⦌) :
    S.map (simplexCast h₁).op (S.map (simplexCast h₂).op σ) = S.map (simplexCast (h₁.trans h₂)).op σ := by
  change (S.map (simplexCast h₂).op ≫ S.map (simplexCast h₁).op) σ = _
  rw [← S.map_comp, ← op_comp, simplexCast_comp]

private lemma map_simplexCast_refl' (S : SSet.{0}) {n : ℕ} (σ : S _⦋n⦌) :
    S.map (simplexCast (rfl : n = n)).op σ = σ := by rw [simplexCast_refl, op_id, S.map_id]; rfl

/-- Degree cast on integral cochains. -/
def intCochainCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : IntCochain S m ≃ₗ[ℤ] IntCochain S n where
  toFun α σ := α (S.map (simplexCast h).op σ)
  invFun α σ := α (S.map (simplexCast h.symm).op σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv α := funext fun σ => by dsimp; rw [map_simplexCast_comp', map_simplexCast_refl']
  right_inv α := funext fun σ => by dsimp; rw [map_simplexCast_comp', map_simplexCast_refl']

@[simp] lemma intCochainCast_refl (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    intCochainCast S (rfl : n = n) α = α := funext fun σ => congrArg α (map_simplexCast_refl' S σ)

lemma intCochainCast_trans (S : SSet.{0}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (α : IntCochain S k) :
    intCochainCast S h₂ (intCochainCast S h₁ α) = intCochainCast S (h₁.trans h₂) α :=
  funext fun σ => congrArg α (map_simplexCast_comp' S h₁ h₂ σ)

/-- Signed integral simplicial coboundary `δ α (σ) = ∑ i, (-1)^i * α (δ_i σ)`. -/
def intCoboundary (S : SSet.{0}) (n : ℕ) : IntCochain S n →ₗ[ℤ] IntCochain S (n + 1) where
  toFun α σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α (S.δ i σ)
  map_add' _ _ := funext fun σ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r α := funext fun σ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

@[simp] lemma intCoboundary_apply (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (σ : S _⦋n + 1⦌) :
    intCoboundary S n α σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α (S.δ i σ) := rfl

/-- `δ ∘ δ = 0` on integral cochains. -/
theorem intCoboundary_intCoboundary (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    intCoboundary S (n + 1) (intCoboundary S n α) = 0 := by
  funext σ; simp only [intCoboundary_apply, Pi.zero_apply]
  let g : Fin (n + 3) × Fin (n + 2) → ℤ := fun p => (-1 : ℤ) ^ (p.1.1 + p.2.1) * α (S.δ p.2 (S.δ p.1 σ))
  have hrew : (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 * ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 * α (S.δ i (S.δ j σ))) =
      ∑ p : Fin (n + 3) × Fin (n + 2), g p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [g]; rw [pow_add]; ring
  rw [hrew, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1) g]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1), g p =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.1.1 ≤ p.2.1), g p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun p => (p.2.succ, (⟨min p.1.1 (n + 1), by omega⟩ : Fin (n + 2)))) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h2 := Fin.succ_injective _ (Prod.mk.inj heq).1
      have h1 : p₁.1.1 = p₂.1.1 := by have hm := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at hm; omega
      exact Prod.ext (Fin.ext h1) h2
    · intro q hq; rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩),
        by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by change q.2.1 ≤ q.1.1 - 1; omega⟩,
        by apply Prod.ext <;> apply Fin.ext <;> simp <;> omega⟩
    · intro p hp; rw [Finset.mem_filter] at hp
      let j : Fin (n + 2) := ⟨min p.1.1 (n + 1), by omega⟩
      have hj : j.castSucc = p.1 := Fin.ext (by change min p.1.1 (n + 1) = p.1.1; omega)
      have hji : j ≤ p.2 := by change min p.1.1 (n + 1) ≤ p.2.1; omega
      dsimp only [g]
      have hδ : S.δ p.2 (S.δ p.1 σ) = S.δ j (S.δ p.2.succ σ) := by
        rw [← hj]
        exact congrFun (congrArg (fun φ => φ.hom) (S.δ_comp_δ (n := n) hji).symm) σ
      rw [hδ, ← neg_mul]; congr 1
      have hval : (p.2.succ : ℕ) + j.1 = p.1.1 + p.2.1 + 1 := by simp only [Fin.val_succ, j]; omega
      rw [hval, pow_succ]; ring
  rw [hbij, neg_add_cancel]

/-- Pullback of integral cochains along `f : S₁ ⟶ S₂`. -/
def intCochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : IntCochain S₂ n →ₗ[ℤ] IntCochain S₁ n where
  toFun α σ := α (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma intCochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : IntCochain S₂ n) :
    intCochainMap f (n + 1) (intCoboundary S₂ n α) = intCoboundary S₁ n (intCochainMap f n α) := by
  funext σ; simp only [intCochainMap, LinearMap.coe_mk, AddHom.coe_mk, intCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnat := congrFun (congrArg (fun φ => φ.hom) (f.naturality (SimplexCategory.δ i).op)) σ
  exact congrArg ((-1 : ℤ) ^ i.val * α ·) hnat.symm

/-- Integral cocycles, coboundaries, and absolute cohomology `H^n(S; ℤ)`. -/
def intCocycles (S : SSet.{0}) (n : ℕ) : Submodule ℤ (IntCochain S n) := LinearMap.ker (intCoboundary S n)
def intCoboundaries (S : SSet.{0}) (n : ℕ) : Submodule ℤ (intCocycles S n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range ((intCoboundary S k).codRestrict (intCocycles S (k + 1)) (intCoboundary_intCoboundary S k))
def IntCohomology (S : SSet.{0}) (n : ℕ) : Type := intCocycles S n ⧸ intCoboundaries S n
instance (S : SSet.{0}) (n : ℕ) : AddCommGroup (IntCohomology S n) := Submodule.Quotient.addCommGroup _
instance (S : SSet.{0}) (n : ℕ) : Module ℤ (IntCohomology S n) := Submodule.Quotient.module _
def intCohomologyMk (S : SSet.{0}) (n : ℕ) : intCocycles S n →ₗ[ℤ] IntCohomology S n := (intCoboundaries S n).mkQ
def intCohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : IntCohomology S m ≃ₗ[ℤ] IntCohomology S n := by subst h; exact LinearEquiv.refl ℤ _
def intCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : IntCohomology S₂ n →ₗ[ℤ] IntCohomology S₁ n :=
  Submodule.mapQ _ _ ((intCochainMap f n).restrict fun α hα => by
      change intCoboundary S₁ n (intCochainMap f n α) = 0
      rw [← intCochainMap_coboundary, show intCoboundary S₂ n α = 0 from hα, map_zero])
    (by cases n with
      | zero => simp [intCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨intCochainMap f k β, Subtype.ext (intCochainMap_coboundary f k β).symm⟩)

/-- Relative integral cochains, cocycles, coboundaries, and relative cohomology `H^n(S, A; ℤ)`. -/
def intRelCochains (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (IntCochain S n) := LinearMap.ker (intCochainMap A.ι n)
lemma intRelCochains_mem_iff (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} (α : IntCochain S n) :
    α ∈ intRelCochains S A n ↔ ∀ (σ : S _⦋n⦌), σ ∈ A.obj (op ⦋n⦌) → α σ = 0 :=
  ⟨fun h σ hσ => congrFun h ⟨σ, hσ⟩, fun h => funext fun ⟨σ, hσ⟩ => h σ hσ⟩
lemma intCoboundary_mem_relCochains (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} {α : IntCochain S n}
    (hα : α ∈ intRelCochains S A n) : intCoboundary S n α ∈ intRelCochains S A (n + 1) := by
  change intCochainMap A.ι (n + 1) (intCoboundary S n α) = 0
  rw [intCochainMap_coboundary, show intCochainMap A.ι n α = 0 from hα, map_zero]
def intRelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (IntCochain S n) := intRelCochains S A n ⊓ intCocycles S n
def intRelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (intRelCocycles S A n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range (((intCoboundary S k).comp (intRelCochains S A k).subtype).codRestrict
      (intRelCocycles S A (k + 1)) fun β => ⟨intCoboundary_mem_relCochains S A β.2, intCoboundary_intCoboundary S k β.1⟩)
def IntRelCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type := intRelCocycles S A n ⧸ intRelCoboundaries S A n
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (IntRelCohomology S A n) := Submodule.Quotient.addCommGroup _
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module ℤ (IntRelCohomology S A n) := Submodule.Quotient.module _
def intRelCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : intRelCocycles S A n →ₗ[ℤ] IntRelCohomology S A n := (intRelCoboundaries S A n).mkQ
def intRelCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) : IntRelCohomology S A m ≃ₗ[ℤ] IntRelCohomology S A n := by subst h; exact LinearEquiv.refl ℤ _
def intRelCohomologySubCast {S : SSet.{0}} {A B : S.Subcomplex} (h : A = B) (n : ℕ) : IntRelCohomology S A n ≃ₗ[ℤ] IntRelCohomology S B n := by subst h; exact LinearEquiv.refl ℤ _

def intRelCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    IntRelCohomology S₂ A₂ n →ₗ[ℤ] IntRelCohomology S₁ A₁ n :=
  Submodule.mapQ _ _ ((intCochainMap f n).restrict fun α hα =>
      ⟨(intRelCochains_mem_iff S₁ A₁ _).mpr fun σ hσ => (intRelCochains_mem_iff S₂ A₂ α).mp hα.1 _ (hf _ σ hσ),
        by change intCoboundary S₁ n (intCochainMap f n α) = 0
           rw [← intCochainMap_coboundary, show intCoboundary S₂ n α = 0 from hα.2, map_zero]⟩)
    (by cases n with
      | zero => simp [intRelCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨⟨intCochainMap f k β.1, (intRelCochains_mem_iff S₁ A₁ _).mpr fun σ hσ =>
          (intRelCochains_mem_iff S₂ A₂ β.1).mp β.2 _ (hf _ σ hσ)⟩, Subtype.ext (intCochainMap_coboundary f k β.1).symm⟩)

def intRelCohomologyOfLe {S : SSet.{0}} {A B : S.Subcomplex} (h : A ≤ B) (n : ℕ) :
    IntRelCohomology S B n →ₗ[ℤ] IntRelCohomology S A n :=
  intRelCohomologyMap (𝟙 S) (fun m _ hσ => h m hσ) n

def intRelCohomologyBotEquiv (S : SSet.{0}) (n : ℕ) : IntRelCohomology S ⊥ n ≃ₗ[ℤ] IntCohomology S n := by
  let eZ : intRelCocycles S ⊥ n ≃ₗ[ℤ] intCocycles S n :=
    { toFun := fun α => ⟨α.1, α.2.2⟩
      invFun := fun α => ⟨α.1, (intRelCochains_mem_iff S ⊥ _).mpr fun _ h => False.elim h, α.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Submodule.Quotient.equiv _ _ eZ ?_
  ext ⟨α, hα⟩; cases n with
  | zero => simp [intRelCoboundaries, intCoboundaries]
  | succ k =>
    simp only [Submodule.mem_map, intRelCoboundaries, intCoboundaries, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨β, rfl⟩, h⟩; exact ⟨β.1, Subtype.ext (congrArg Subtype.val h)⟩
    · rintro ⟨β, hβ⟩
      exact ⟨_, ⟨⟨β, (intRelCochains_mem_iff S ⊥ _).mpr fun _ h => False.elim h⟩, rfl⟩,
        Subtype.ext (congrArg Subtype.val hβ)⟩

/-- Integral singular cohomology `H^n(X; ℤ)` and relative cohomology `H^n(X, A; ℤ)` of spaces. -/
abbrev IntTopCohomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type := IntCohomology (topSSet X) n
abbrev IntTopRelCohomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  IntRelCohomology (topSSet X) (subspaceSubcomplex X A) n

def intTopCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    IntTopCohomology Y n →ₗ[ℤ] IntTopCohomology X n := intCohomologyMap (topSSetMap f) n

def intTopRelCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ) :
    IntTopRelCohomology Y B n →ₗ[ℤ] IntTopRelCohomology X A n :=
  intRelCohomologyMap (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) n

def intTopRelCohomologyEmptyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    IntTopRelCohomology X ∅ n ≃ₗ[ℤ] IntTopCohomology X n :=
  (intRelCohomologySubCast (by
    ext m σ; change Set.range ((TopCat.of X).toSSetObjEquiv m σ) ⊆ ∅ ↔ False
    exact ⟨fun h => h ⟨stdSimplexZeroVertex m.unop.len, rfl⟩, False.elim⟩) n).trans
    (intRelCohomologyBotEquiv (topSSet X) n)

/-- Mod-2 reduction of integral cochains `C^n(S; ℤ) →ₗ[ℤ] C^n(S; 𝔽₂)`. -/
def reduceMod2Cochain (S : SSet.{0}) (n : ℕ) : IntCochain S n →ₗ[ℤ] Mod2Cochain S n where
  toFun α σ := (α σ : ZMod 2)
  map_add' _ _ := funext fun _ => Int.cast_add _ _
  map_smul' r α := funext fun _ => by simp [zsmul_eq_mul]

lemma reduceMod2Cochain_coboundary (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) :
    reduceMod2Cochain S (n + 1) (intCoboundary S n α) = coboundary S n (reduceMod2Cochain S n α) := by
  funext σ; change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α (S.δ i σ) : ℤ) : ZMod 2) = _
  rw [Int.cast_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, zmod2_neg_one_pow, one_mul]; rfl

/-- Mod-2 reduction `H^n(S; ℤ) →ₗ[ℤ] H^n(S; 𝔽₂)`. -/
def reduceMod2 (S : SSet.{0}) (n : ℕ) : IntCohomology S n →ₗ[ℤ] Cohomology S n :=
  (QuotientAddGroup.lift (intCoboundaries S n).toAddSubgroup
    ({ toFun := fun α => cohomologyMk S n ⟨reduceMod2Cochain S n α.1, by
          change coboundary S n (reduceMod2Cochain S n α.1) = 0
          rw [← reduceMod2Cochain_coboundary, show intCoboundary S n α.1 = 0 from α.2, map_zero]⟩
       map_zero' := by
         change cohomologyMk S n ⟨reduceMod2Cochain S n 0, _⟩ = 0
         rw [show (⟨reduceMod2Cochain S n 0, _⟩ : cocycles S n) = 0 from Subtype.ext (map_zero _), map_zero]
       map_add' := fun _ _ => congrArg (cohomologyMk S n) (Subtype.ext (map_add _ _ _)) } :
      intCocycles S n →+ Cohomology S n)
    (by
      intro α hα; change cohomologyMk S n _ = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [show (⟨reduceMod2Cochain S 0 α.1, _⟩ : cocycles S 0) = 0 from Subtype.ext (by rw [h0]; exact map_zero _), map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨reduceMod2Cochain S k β,
          Subtype.ext ((reduceMod2Cochain_coboundary S k β).symm.trans (congrArg (reduceMod2Cochain S (k + 1)) (congrArg Subtype.val hβ)))⟩)).toIntLinearMap

/-- Mod-2 reduction `H^n(S, A; ℤ) →ₗ[ℤ] H^n(S, A; 𝔽₂)`. -/
def reduceMod2Rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntRelCohomology S A n →ₗ[ℤ] RelCohomology S A n :=
  (QuotientAddGroup.lift (intRelCoboundaries S A n).toAddSubgroup
    ({ toFun := fun α => relCohomologyMk S A n ⟨reduceMod2Cochain S n α.1,
          funext fun ⟨σ, hσ⟩ => by change ((α.1 σ : ℤ) : ZMod 2) = 0; rw [(intRelCochains_mem_iff S A α.1).mp α.2.1 σ hσ]; rfl,
          by change coboundary S n (reduceMod2Cochain S n α.1) = 0
             rw [← reduceMod2Cochain_coboundary, show intCoboundary S n α.1 = 0 from α.2.2, map_zero]⟩
       map_zero' := by
         refine (congrArg (relCohomologyMk S A n) (Subtype.ext (map_zero (reduceMod2Cochain S n)))).trans (map_zero _)
       map_add' := fun _ _ => congrArg (relCohomologyMk S A n) (Subtype.ext (map_add _ _ _)) } :
      intRelCocycles S A n →+ RelCohomology S A n)
    (by
      intro α hα; change relCohomologyMk S A n _ = 0
      cases n with
      | zero =>
        have h0 : α = 0 := hα
        exact (congrArg (relCohomologyMk S A 0) (Subtype.ext (by subst h0; exact map_zero _))).trans (map_zero _)
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨reduceMod2Cochain S k β.1, funext fun ⟨σ, hσ⟩ => by
          change ((β.1 σ : ℤ) : ZMod 2) = 0; rw [(intRelCochains_mem_iff S A β.1).mp β.2 σ hσ]; rfl⟩,
          Subtype.ext ((reduceMod2Cochain_coboundary S k β.1).symm.trans (congrArg (reduceMod2Cochain S (k + 1)) (congrArg Subtype.val hβ)))⟩)).toIntLinearMap

/-! ### 2. Signed Alexander–Whitney Cup Product and Graded Leibniz Rule -/

/-- Integral Alexander–Whitney cochain cup product. -/
def intCochainCup (S : SSet.{0}) {p q : ℕ} :
    IntCochain S p →ₗ[ℤ] IntCochain S q →ₗ[ℤ] IntCochain S (p + q) :=
  LinearMap.mk₂ ℤ (fun α β σ => α (S.map (frontFace p q).op σ) * β (S.map (backFace p q).op σ))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Constant `1` integral `0`-cochain. -/
def intCochainOne (S : SSet.{0}) : IntCochain S 0 := fun _ => 1

lemma intCoboundary_intCochainOne (S : SSet.{0}) : intCoboundary S 0 (intCochainOne S) = 0 := by
  funext σ; rw [intCoboundary_apply, Fin.sum_univ_two]; simp [intCochainOne]

/-- **Exact Graded Leibniz Rule:** `δ(α ⌣ β) = δα ⌣ β + (-1)^p • (α ⌣ δβ)`. -/
theorem intCoboundary_intCochainCup (S : SSet.{0}) {p q : ℕ} (α : IntCochain S p) (β : IntCochain S q) :
    intCoboundary S (p + q) (intCochainCup S α β) =
      intCochainCast S (Nat.add_right_comm p 1 q) (intCochainCup S (intCoboundary S p α) β) +
      (-1 : ℤ) ^ p • intCochainCup S α (intCoboundary S q β) := by
  funext σ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (τ : S _⦋l⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun u v τ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (τ : S _⦋m + 1⦌), S.δ i τ = S.map (SimplexCategory.δ i).op τ := fun _ _ => rfl
  change (∑ i : Fin (p + q + 2), (-1 : ℤ) ^ i.val *
      (α (S.map (frontFace p q).op (S.δ i σ)) * β (S.map (backFace p q).op (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val *
      α (S.δ i (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)))) *
      β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) +
    (-1 : ℤ) ^ p * (α (S.map (frontFace p (q + 1)).op σ) *
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val * β (S.δ j (S.map (backFace p (q + 1)).op σ)))
  simp only [Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 : (∑ i : Fin (p + 1), (-1 : ℤ) ^ ((e (Fin.castAdd (q + 1) i) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)) *
       β (S.map (backFace p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)))) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i.castSucc : ℕ) *
        α (S.δ i.castSucc (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ))) *
        β (S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e (Fin.castAdd (q + 1) i) = ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [he, hδ, hδ, hmap, hmap, hmap, hmap, hmap, Category.assoc, frontFace_comp_δ_le p q i,
      backFace_comp_δ_le p q i, Fin.val_castSucc, mul_assoc]
  have hS2 : (∑ j : Fin (q + 1), (-1 : ℤ) ^ ((e (Fin.natAdd (p + 1) j) : Fin (p + q + 2)) : ℕ) *
      (α (S.map (frontFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)) *
       β (S.map (backFace p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)))) =
      ∑ j : Fin (q + 1), (-1 : ℤ) ^ p *
        (α (S.map (frontFace p (q + 1)).op σ) *
          ((-1 : ℤ) ^ (j.succ : ℕ) * β (S.δ j.succ (S.map (backFace p (q + 1)).op σ)))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : e (Fin.natAdd (p + 1) j) = ⟨p + 1 + j.1, by omega⟩ := Fin.ext rfl
    rw [he, hδ, hδ, hmap, hmap, hmap, frontFace_comp_δ_gt p q j, backFace_comp_δ_gt p q j]
    simp only [Fin.val_succ]; rw [show p + 1 + j.1 = p + (j.1 + 1) by omega, pow_add]; ring
  have hmidF : S.δ (Fin.last (p + 1)) (S.map (frontFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ)) =
      S.map (frontFace p (q + 1)).op σ := by rw [hδ, hmap, hmap, Category.assoc, δ_last_comp_frontFace]
  have hmidB : S.map (backFace (p + 1) q).op (S.map (simplexCast (Nat.add_right_comm p 1 q)).op σ) =
      S.δ (0 : Fin (q + 2)) (S.map (backFace p (q + 1)).op σ) := by rw [hδ, hmap, hmap, backFace_eq_δ_zero_comp_backFace]
  rw [hS1, hS2, hmidF, hmidB, Fin.val_last, Fin.val_zero, pow_zero, one_mul, pow_succ]; ring

lemma intCochainCup_assoc (S : SSet.{0}) {p q r : ℕ} (α : IntCochain S p) (β : IntCochain S q) (γ : IntCochain S r) :
    intCochainCast S (Nat.add_assoc p q r) (intCochainCup S (intCochainCup S α β) γ) =
      intCochainCup S α (intCochainCup S β γ) := by
  funext σ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (τ : S _⦋l⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun u v τ => by rw [op_comp, Functor.map_comp]; rfl
  change α (S.map (frontFace p q).op (S.map (frontFace (p + q) r).op (S.map (simplexCast (Nat.add_assoc p q r)).op σ))) *
      β (S.map (backFace p q).op (S.map (frontFace (p + q) r).op (S.map (simplexCast (Nat.add_assoc p q r)).op σ))) *
      γ (S.map (backFace (p + q) r).op (S.map (simplexCast (Nat.add_assoc p q r)).op σ)) =
    α (S.map (frontFace p (q + r)).op σ) *
      (β (S.map (frontFace q r).op (S.map (backFace p (q + r)).op σ)) *
       γ (S.map (backFace q r).op (S.map (backFace p (q + r)).op σ)))
  rw [hmap, hmap, hmap, hmap, hmap, hmap, hmap, Category.assoc, Category.assoc,
    frontFace_comp_frontFace, backFace_comp_frontFace, backFace_comp_cast, mul_assoc]

lemma intCochainCup_one_left (S : SSet.{0}) {q : ℕ} (β : IntCochain S q) :
    intCochainCast S (Nat.zero_add q) (intCochainCup S (intCochainOne S) β) = β := by
  funext σ; change (1 : ℤ) * β (S.map (backFace 0 q).op (S.map (simplexCast (Nat.zero_add q)).op σ)) = β σ
  rw [one_mul, show S.map (backFace 0 q).op (S.map (simplexCast (Nat.zero_add q)).op σ) = σ by
    change (S.map (simplexCast (Nat.zero_add q)).op ≫ S.map (backFace 0 q).op) σ = σ
    rw [← S.map_comp, ← op_comp, backFace_zero_left, op_id, S.map_id]; rfl]

lemma intCochainCup_one_right (S : SSet.{0}) {p : ℕ} (α : IntCochain S p) :
    intCochainCup S α (intCochainOne S) = α := by
  funext σ; change α (S.map (frontFace p 0).op σ) * 1 = α σ
  rw [mul_one, frontFace_zero_right, op_id]; exact congrArg α (congrFun (congrArg (fun φ => φ.hom) (S.map_id (op ⦋p⦌))) σ)

lemma intCochainCup_mem_relCochains_sup (S : SSet.{0}) (A B : S.Subcomplex) {p q : ℕ}
    {α : IntCochain S p} {β : IntCochain S q}
    (hα : α ∈ intRelCochains S A p) (hβ : β ∈ intRelCochains S B q) :
    intCochainCup S α β ∈ intRelCochains S (A ⊔ B) (p + q) :=
  (intRelCochains_mem_iff S (A ⊔ B) _).mpr fun σ hσ => hσ.elim
    (fun hA => by change α _ * β _ = 0; rw [(intRelCochains_mem_iff S A α).mp hα _ (A.map _ hA), zero_mul])
    (fun hB => by change α _ * β _ = 0; rw [(intRelCochains_mem_iff S B β).mp hβ _ (B.map _ hB), mul_zero])

lemma intRelCohomologyCast_mk (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (z : intRelCocycles S A m) :
    intRelCohomologyCast S A h (intRelCohomologyMk S A m z) =
      intRelCohomologyMk S A n ⟨intCochainCast S h z.1,
        by subst h; simpa using z.2.1, by subst h; simpa using z.2.2⟩ := by
  subst h; exact congrArg (intRelCohomologyMk S A m) (Subtype.ext (intCochainCast_refl S m z.1).symm)

/-- Relative cup product `H^p(S, A; ℤ) →ₗ H^q(S, B; ℤ) →ₗ H^{p+q}(S, A ⊔ B; ℤ)`. -/
def intCupRelSup (S : SSet.{0}) (A B : S.Subcomplex) {p q : ℕ} :
    IntRelCohomology S A p →ₗ[ℤ] IntRelCohomology S B q →ₗ[ℤ] IntRelCohomology S (A ⊔ B) (p + q) :=
  let onCyc : intRelCocycles S A p →ₗ[ℤ] intRelCocycles S B q →ₗ[ℤ] IntRelCohomology S (A ⊔ B) (p + q) :=
    LinearMap.mk₂ ℤ (fun α β => intRelCohomologyMk S (A ⊔ B) (p + q)
      ⟨intCochainCup S α.1 β.1, intCochainCup_mem_relCochains_sup S A B α.2.1 β.2.1, by
        change intCoboundary S (p + q) (intCochainCup S α.1 β.1) = 0
        rw [intCoboundary_intCochainCup, show intCoboundary S p α.1 = 0 from α.2.2,
          show intCoboundary S q β.1 = 0 from β.2.2]; simp⟩)
      (fun _ _ _ => congrArg (intRelCohomologyMk S (A ⊔ B) (p + q)) (Subtype.ext (by simp [map_add])))
      (fun r α β => congrArg (intRelCohomologyMk S (A ⊔ B) (p + q)) (Subtype.ext (by
        change intCochainCup S (r • α.1) β.1 = r • intCochainCup S α.1 β.1; rw [LinearMap.map_smul₂])))
      (fun _ _ _ => congrArg (intRelCohomologyMk S (A ⊔ B) (p + q)) (Subtype.ext (by simp [map_add])))
      (fun r α β => congrArg (intRelCohomologyMk S (A ⊔ B) (p + q)) (Subtype.ext (by
        change intCochainCup S α.1 (r • β.1) = r • intCochainCup S α.1 β.1; rw [LinearMap.map_smul])))
  let onRight : intRelCocycles S A p →ₗ[ℤ] IntRelCohomology S B q →ₗ[ℤ] IntRelCohomology S (A ⊔ B) (p + q) :=
    { toFun := fun α => Submodule.liftQ _ (onCyc α) (by
        cases q with
        | zero => rintro _ rfl; simp
        | succ q' =>
          rintro _ ⟨η, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
          refine ⟨⟨(-1 : ℤ) ^ p • intCochainCup S α.1 η.1,
            Submodule.smul_mem _ _ (intCochainCup_mem_relCochains_sup S A B α.2.1 η.2)⟩, Subtype.ext ?_⟩
          change intCoboundary S (p + q') ((-1 : ℤ) ^ p • intCochainCup S α.1 η.1) = intCochainCup S α.1 (intCoboundary S q' η.1)
          rw [map_smul, intCoboundary_intCochainCup, show intCoboundary S p α.1 = 0 from α.2.2]
          simp only [map_zero, LinearMap.zero_apply, zero_add]
          rw [smul_smul, ← mul_pow]; norm_num)
      map_add' := fun α₁ α₂ => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change onCyc (α₁ + α₂) β = onCyc α₁ β + onCyc α₂ β; rw [map_add]; rfl
      map_smul' := fun r α => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change onCyc (r • α) β = r • onCyc α β; rw [map_smul]; rfl }
  Submodule.liftQ _ onRight (by
    cases p with
    | zero => rintro _ rfl; simp
    | succ p' =>
      rintro _ ⟨ξ, rfl⟩; refine LinearMap.ext fun y => Quotient.inductionOn' y fun β => ?_
      change intRelCohomologyMk S (A ⊔ B) ((p' + 1) + q) _ = 0
      let h := Nat.add_right_comm p' 1 q
      have hzero : intRelCohomologyCast S (A ⊔ B) h
          (intRelCohomologyMk S (A ⊔ B) ((p' + 1) + q)
            ⟨intCochainCup S (intCoboundary S p' ξ.1) β.1,
              intCochainCup_mem_relCochains_sup S A B (intCoboundary_mem_relCochains S A ξ.2) β.2.1,
              by change intCoboundary S ((p' + 1) + q) _ = 0
                 rw [intCoboundary_intCochainCup, intCoboundary_intCoboundary,
                   show intCoboundary S q β.1 = 0 from β.2.2]; simp⟩) = 0 := by
        rw [intRelCohomologyCast_mk]
        refine (Submodule.Quotient.mk_eq_zero _).mpr
          ⟨⟨intCochainCup S ξ.1 β.1, intCochainCup_mem_relCochains_sup S A B ξ.2 β.2.1⟩, Subtype.ext ?_⟩
        have hleib := intCoboundary_intCochainCup S ξ.1 β.1
        rw [show intCoboundary S q β.1 = 0 from β.2.2, map_zero, smul_zero, add_zero] at hleib
        exact hleib
      exact (intRelCohomologyCast S (A ⊔ B) h).injective (hzero.trans (map_zero _).symm))

/-- Unit `1 ∈ H^0(S; ℤ)`. -/
def intCohomologyOne (S : SSet.{0}) : IntCohomology S 0 :=
  intCohomologyMk S 0 ⟨intCochainOne S, intCoboundary_intCochainOne S⟩

/-- Absolute integral cup product `H^p(S; ℤ) →ₗ H^q(S; ℤ) →ₗ H^{p+q}(S; ℤ)`. -/
def intCup (S : SSet.{0}) {p q : ℕ} :
    IntCohomology S p →ₗ[ℤ] IntCohomology S q →ₗ[ℤ] IntCohomology S (p + q) :=
  LinearMap.mk₂ ℤ (fun x y => intRelCohomologyBotEquiv S (p + q)
      (intRelCohomologySubCast (bot_sup_eq ⊥) (p + q)
        (intCupRelSup S ⊥ ⊥ ((intRelCohomologyBotEquiv S p).symm x) ((intRelCohomologyBotEquiv S q).symm y))))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun r x y => by
      rw [LinearEquiv.map_smul, LinearMap.map_smul]
      change intRelCohomologyBotEquiv S (p + q) (intRelCohomologySubCast (bot_sup_eq ⊥) (p + q) (r • _)) = _
      rw [map_zsmul, map_zsmul]; rfl)
    (fun _ _ _ => by simp only [map_add])
    (fun r x y => by simp only [LinearEquiv.map_smul, LinearMap.map_smul])

/-- Mixed cup product `H^p(S; ℤ) →ₗ H^q(S, A; ℤ) →ₗ H^{p+q}(S, A; ℤ)`. -/
def intCupRelRight (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ} :
    IntCohomology S p →ₗ[ℤ] IntRelCohomology S A q →ₗ[ℤ] IntRelCohomology S A (p + q) :=
  LinearMap.mk₂ ℤ (fun x u => intRelCohomologySubCast (bot_sup_eq A) (p + q)
      (intCupRelSup S ⊥ A ((intRelCohomologyBotEquiv S p).symm x) u))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun r x u => by
      rw [LinearEquiv.map_smul, LinearMap.map_smul]
      change intRelCohomologySubCast (bot_sup_eq A) (p + q) (r • _) = _
      rw [map_zsmul]; rfl)
    (fun _ _ _ => by simp only [map_add])
    (fun r x u => by simp only [LinearEquiv.map_smul, LinearMap.map_smul])

lemma intRelCohomologySubCast_mk {S : SSet.{0}} {A B : S.Subcomplex} (h : A = B) {n : ℕ}
    (z : intRelCocycles S A n) :
    intRelCohomologySubCast h n (intRelCohomologyMk S A n z) =
      intRelCohomologyMk S B n ⟨z.1, h ▸ z.2.1, z.2.2⟩ := by subst h; rfl

lemma intCupRelSup_mk (S : SSet.{0}) (A B : S.Subcomplex) {p q : ℕ}
    (α : intRelCocycles S A p) (β : intRelCocycles S B q) :
    intCupRelSup S A B (intRelCohomologyMk S A p α) (intRelCohomologyMk S B q β) =
      intRelCohomologyMk S (A ⊔ B) (p + q) ⟨intCochainCup S α.1 β.1,
        intCochainCup_mem_relCochains_sup S A B α.2.1 β.2.1, by
        change intCoboundary S (p + q) (intCochainCup S α.1 β.1) = 0
        rw [intCoboundary_intCochainCup, show intCoboundary S p α.1 = 0 from α.2.2,
          show intCoboundary S q β.1 = 0 from β.2.2]; simp⟩ := rfl

lemma intCup_mk (S : SSet.{0}) {p q : ℕ} (α : intCocycles S p) (β : intCocycles S q) :
    intCup S (intCohomologyMk S p α) (intCohomologyMk S q β) =
      intCohomologyMk S (p + q) ⟨intCochainCup S α.1 β.1, by
        change intCoboundary S (p + q) (intCochainCup S α.1 β.1) = 0
        rw [intCoboundary_intCochainCup, show intCoboundary S p α.1 = 0 from α.2,
          show intCoboundary S q β.1 = 0 from β.2]; simp⟩ := by
  change intRelCohomologyBotEquiv S (p + q) (intRelCohomologySubCast (bot_sup_eq ⊥) (p + q)
    (intCupRelSup S ⊥ ⊥ (intRelCohomologyMk S ⊥ p _) (intRelCohomologyMk S ⊥ q _))) = _
  rw [intCupRelSup_mk, intRelCohomologySubCast_mk]; rfl

lemma intCupRelRight_mk (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (α : intCocycles S p) (β : intRelCocycles S A q) :
    intCupRelRight S A (intCohomologyMk S p α) (intRelCohomologyMk S A q β) =
      intRelCohomologyMk S A (p + q) ⟨intCochainCup S α.1 β.1,
        (intRelCochains_mem_iff S A _).mpr fun σ hσ => by
          change α.1 _ * β.1 _ = 0; rw [(intRelCochains_mem_iff S A β.1).mp β.2.1 _ (A.map _ hσ), mul_zero],
        by change intCoboundary S (p + q) (intCochainCup S α.1 β.1) = 0
           rw [intCoboundary_intCochainCup, show intCoboundary S p α.1 = 0 from α.2,
             show intCoboundary S q β.1 = 0 from β.2.2]; simp⟩ := by
  change intRelCohomologySubCast (bot_sup_eq A) (p + q)
    (intCupRelSup S ⊥ A (intRelCohomologyMk S ⊥ p _) (intRelCohomologyMk S A q β)) = _
  rw [intCupRelSup_mk, intRelCohomologySubCast_mk]; rfl

lemma reduceMod2_intCup (S : SSet.{0}) {p q : ℕ} (x : IntCohomology S p) (y : IntCohomology S q) :
    reduceMod2 S (p + q) (intCup S x y) = cup S (reduceMod2 S p x) (reduceMod2 S q y) :=
  Quotient.inductionOn₂' x y fun α β => by
    change reduceMod2 S (p + q) (intCup S (intCohomologyMk S p α) (intCohomologyMk S q β)) = _
    rw [intCup_mk]; exact congrArg (cohomologyMk S (p + q)) (Subtype.ext (funext fun _ => Int.cast_mul _ _))

lemma reduceMod2Rel_intCupRelRight (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (x : IntCohomology S p) (u : IntRelCohomology S A q) :
    reduceMod2Rel S A (p + q) (intCupRelRight S A x u) = cupRelRight S A (reduceMod2 S p x) (reduceMod2Rel S A q u) :=
  Quotient.inductionOn₂' x u fun α β => by
    change reduceMod2Rel S A (p + q) (intCupRelRight S A (intCohomologyMk S p α) (intRelCohomologyMk S A q β)) = _
    rw [intCupRelRight_mk]; exact congrArg (relCohomologyMk S A (p + q)) (Subtype.ext (funext fun _ => Int.cast_mul _ _))

lemma intCup_one_left (S : SSet.{0}) {q : ℕ} (y : IntCohomology S q) :
    intCohomologyCast S (Nat.zero_add q) (intCup S (intCohomologyOne S) y) = y :=
  Quotient.inductionOn' y fun β => by
    change intCohomologyCast S (Nat.zero_add q) (intCup S (intCohomologyMk S 0 _) (intCohomologyMk S q β)) =
      intCohomologyMk S q β
    rw [intCup_mk]
    have : ∀ {m n : ℕ} (heq : m = n) (z : intCocycles S m) (w : intCocycles S n),
        intCochainCast S heq z.1 = w.1 → intCohomologyCast S heq (intCohomologyMk S m z) = intCohomologyMk S n w := by
      rintro _ _ rfl _ _ hw; exact congrArg (intCohomologyMk S _) (Subtype.ext (by simpa using hw))
    exact this (Nat.zero_add q) _ β (intCochainCup_one_left S β.1)

lemma intCup_one_right (S : SSet.{0}) {p : ℕ} (x : IntCohomology S p) :
    intCup S x (intCohomologyOne S) = x :=
  Quotient.inductionOn' x fun α => by
    change intCup S (intCohomologyMk S p α) (intCohomologyMk S 0 _) = intCohomologyMk S p α
    rw [intCup_mk]; exact congrArg (intCohomologyMk S p) (Subtype.ext (intCochainCup_one_right S α.1))

lemma intCupRelRight_one (S : SSet.{0}) (A : S.Subcomplex) {q : ℕ} (u : IntRelCohomology S A q) :
    intCupRelRight S A (intCohomologyOne S) u = intRelCohomologyCast S A (Nat.zero_add q).symm u :=
  Quotient.inductionOn' u fun β => by
    change intCupRelRight S A (intCohomologyMk S 0 _) (intRelCohomologyMk S A q β) =
      intRelCohomologyCast S A (Nat.zero_add q).symm (intRelCohomologyMk S A q β)
    rw [intCupRelRight_mk]
    have : ∀ {m n : ℕ} (heq : m = n) (z : intRelCocycles S A m) (w : intRelCocycles S A n),
        intCochainCast S heq z.1 = w.1 → intRelCohomologyMk S A m z = intRelCohomologyCast S A heq.symm (intRelCohomologyMk S A n w) := by
      rintro _ _ rfl _ _ hw; exact congrArg (intRelCohomologyMk S A _) (Subtype.ext (by simpa using hw))
    exact this (Nat.zero_add q) _ β (intCochainCup_one_left S β.1)

lemma intCupRelSup_assoc (S : SSet.{0}) (A B C : S.Subcomplex) {p q r : ℕ}
    (x : IntRelCohomology S A p) (y : IntRelCohomology S B q) (z : IntRelCohomology S C r) :
    intRelCohomologyCast S ((A ⊔ B) ⊔ C) (Nat.add_assoc p q r) (intCupRelSup S (A ⊔ B) C (intCupRelSup S A B x y) z) =
      intRelCohomologySubCast (sup_assoc A B C).symm (p + (q + r)) (intCupRelSup S A (B ⊔ C) x (intCupRelSup S B C y z)) :=
  Quotient.inductionOn₃' x y z fun α β γ => by
    have hass := intCochainCup_assoc S α.1 β.1 γ.1
    have : ∀ {m n : ℕ} (heq : m = n) {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂)
        (u : intRelCocycles S D₁ m) (v : intRelCocycles S D₂ n),
        intCochainCast S heq u.1 = v.1 →
        intRelCohomologyCast S D₁ heq (intRelCohomologyMk S D₁ m u) =
          intRelCohomologySubCast hD.symm n (intRelCohomologyMk S D₂ n v) := by
      rintro _ _ rfl _ _ rfl _ _ huv; exact congrArg (intRelCohomologyMk S _ _) (Subtype.ext (by simpa using huv))
    exact this (Nat.add_assoc p q r) (sup_assoc A B C) _ _ hass

lemma intRelCohomologyMap_intCupRelRight {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex} (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    {p q : ℕ} (x : IntCohomology S₂ p) (u : IntRelCohomology S₂ A₂ q) :
    intRelCohomologyMap f hf (p + q) (intCupRelRight S₂ A₂ x u) =
      intCupRelRight S₁ A₁ (intCohomologyMap f p x) (intRelCohomologyMap f hf q u) :=
  Quotient.inductionOn₂' x u fun α β => by
    change intRelCohomologyMap f hf (p + q) (intCupRelRight S₂ A₂ (intCohomologyMk S₂ p α) (intRelCohomologyMk S₂ A₂ q β)) =
      intCupRelRight S₁ A₁ (intCohomologyMk S₁ p _) (intRelCohomologyMk S₁ A₁ q _)
    rw [intCupRelRight_mk, intCupRelRight_mk]
    refine congrArg (intRelCohomologyMk S₁ A₁ (p + q)) (Subtype.ext (funext fun σ => ?_))
    have hF := congrFun (congrArg (fun φ => φ.hom) (f.naturality (frontFace p q).op)) σ
    have hB := congrFun (congrArg (fun φ => φ.hom) (f.naturality (backFace p q).op)) σ
    exact congrArg₂ (· * ·) (congrArg α.1 hF.symm) (congrArg β.1 hB.symm)

lemma intRelCohomologyMap_intCupRelSup {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ B₁ : S₁.Subcomplex} {A₂ B₂ : S₂.Subcomplex}
    (hfA : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hfB : ∀ m (σ : S₁.obj m), σ ∈ B₁.obj m → f.app m σ ∈ B₂.obj m)
    {p q : ℕ} (x : IntRelCohomology S₂ A₂ p) (y : IntRelCohomology S₂ B₂ q) :
    intRelCohomologyMap f (A₁ := A₁ ⊔ B₁) (A₂ := A₂ ⊔ B₂)
        (fun m σ h => h.elim (fun h1 => Or.inl (hfA m σ h1)) (fun h2 => Or.inr (hfB m σ h2)))
        (p + q) (intCupRelSup S₂ A₂ B₂ x y) =
      intCupRelSup S₁ A₁ B₁ (intRelCohomologyMap f hfA p x) (intRelCohomologyMap f hfB q y) :=
  Quotient.inductionOn₂' x y fun α β => by
    refine congrArg (intRelCohomologyMk S₁ (A₁ ⊔ B₁) (p + q)) (Subtype.ext (funext fun σ => ?_))
    have hF := congrFun (congrArg (fun φ => φ.hom) (f.naturality (frontFace p q).op)) σ
    have hB := congrFun (congrArg (fun φ => φ.hom) (f.naturality (backFace p q).op)) σ
    exact congrArg₂ (· * ·) (congrArg α.1 hF.symm) (congrArg β.1 hB.symm)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
