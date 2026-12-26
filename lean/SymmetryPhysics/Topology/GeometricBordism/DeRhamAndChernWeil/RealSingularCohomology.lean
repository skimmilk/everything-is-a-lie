/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Sets.Opens
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralSmallChains

/-!
# Real Singular Cohomology and Affine-Closed Small-Chains Equivalence

Develops real-valued simplicial cohomology `RealCohomology S n` (`RealSingularCohomology X k :=
RealCohomology (topSSet X) k`) and proves the small-chains isomorphism uniformly for any
affine-closed subcomplex `S : (topSSet X).Subcomplex`:

1. **Real cochains, cohomology, and point/empty acyclicity:** `RealCochain`, `realCoboundary`,
   `RealCohomology`, `realCohomologyMap`, `realCohomologyMap_eq_of_homotopy`,
   `realSingularCohomology_punit_zero`, `realSingularCohomology_punit_succ_subsingleton`,
   and `realCohomology_empty_subsingleton`.
2. **Small-chains equivalence for `IsAffClosed` subcomplexes:** `IsAffClosed`, `subSmallSub`,
   and `smallSubIncl_bijective` via direct cochain evaluation of `intAffSd` and `intAffT`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism

open CategoryTheory Limits Opposite Simplicial TopologicalSpace
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains
open scoped BigOperators

/-! ### 1. Real Simplicial Cochains, Cohomology, and Point / Empty Acyclicity -/

/-- Real-valued simplicial `n`-cochains on `S : SSet.{0}`. -/
abbrev RealCochain (S : SSet.{0}) (n : ℕ) : Type := (S _⦋n⦌) → ℝ

/-- Signed real simplicial coboundary `(δ α) σ = ∑ i, (-1)^i * α (δ_i σ)`. -/
def realCoboundary (S : SSet.{0}) (n : ℕ) : RealCochain S n →ₗ[ℝ] RealCochain S (n + 1) where
  toFun α σ := ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * α (S.δ i σ)
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma realCoboundary_apply (S : SSet.{0}) (n : ℕ) (α : RealCochain S n) (σ : S _⦋n + 1⦌) :
    realCoboundary S n α σ = ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * α (S.δ i σ) := rfl

/-- `δ ∘ δ = 0` on real cochains. -/
theorem realCoboundary_realCoboundary (S : SSet.{0}) (n : ℕ) (α : RealCochain S n) :
    realCoboundary S (n + 1) (realCoboundary S n α) = 0 := by
  funext σ; simp only [realCoboundary_apply, Pi.zero_apply]
  let g : Fin (n + 3) × Fin (n + 2) → ℝ := fun p ↦ (-1 : ℝ) ^ (p.1.1 + p.2.1) * α (S.δ p.2 (S.δ p.1 σ))
  have hrew : (∑ j : Fin (n + 3), (-1 : ℝ) ^ j.1 * ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.1 * α (S.δ i (S.δ j σ))) =
      ∑ p : Fin (n + 3) × Fin (n + 2), g p := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; rw [pow_add]; ring
  rw [hrew, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (n + 3) × Fin (n + 2) ↦ p.1.1 ≤ p.2.1) g]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ p.1.1 ≤ p.2.1), g p =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ ¬ p.1.1 ≤ p.2.1), g p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun p ↦ (p.2.succ, (⟨min p.1.1 (n + 1), by omega⟩ : Fin (n + 2)))) ?_ ?_ ?_ ?_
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
        rw [← hj]; exact congrFun (congrArg (fun φ ↦ φ.hom) (S.δ_comp_δ (n := n) hji).symm) σ
      rw [hδ, ← neg_mul]; congr 1
      rw [show (p.2.succ : ℕ) + j.1 = p.1.1 + p.2.1 + 1 by simp only [Fin.val_succ, j]; omega, pow_succ]; ring
  rw [hbij, neg_add_cancel]

/-- Pullback of real cochains along `f : S₁ ⟶ S₂`. -/
def realCochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RealCochain S₂ n →ₗ[ℝ] RealCochain S₁ n where
  toFun α σ := α (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma realCochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : RealCochain S₂ n) :
    realCochainMap f (n + 1) (realCoboundary S₂ n α) = realCoboundary S₁ n (realCochainMap f n α) := by
  funext σ; simp only [realCochainMap, LinearMap.coe_mk, AddHom.coe_mk, realCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat := congrFun (congrArg (fun φ ↦ φ.hom) (f.naturality (SimplexCategory.δ i).op)) σ
  exact congrArg ((-1 : ℝ) ^ i.val * α ·) hnat.symm

def realCocycles (S : SSet.{0}) (n : ℕ) : Submodule ℝ (RealCochain S n) := LinearMap.ker (realCoboundary S n)

private def realCoboundaryToCocycles (S : SSet.{0}) (n : ℕ) : RealCochain S n →ₗ[ℝ] realCocycles S (n + 1) where
  toFun α := ⟨realCoboundary S n α, realCoboundary_realCoboundary S n α⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def realCoboundaries (S : SSet.{0}) (n : ℕ) : Submodule ℝ (realCocycles S n) :=
  match n with
  | 0 => ⊥
  | n + 1 => LinearMap.range (realCoboundaryToCocycles S n)

abbrev RealCohomology (S : SSet.{0}) (n : ℕ) : Type := realCocycles S n ⧸ realCoboundaries S n

def realCohomologyMk (S : SSet.{0}) {n : ℕ} (α : RealCochain S n) (hα : realCoboundary S n α = 0) :
    RealCohomology S n := Submodule.Quotient.mk ⟨α, hα⟩

/-- Induced map on real cohomology `f^* : H^n(S₂; ℝ) →ₗ[ℝ] H^n(S₁; ℝ)`. -/
def realCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RealCohomology S₂ n →ₗ[ℝ] RealCohomology S₁ n :=
  Submodule.mapQ (realCoboundaries S₂ n) (realCoboundaries S₁ n)
    { toFun := fun α ↦ ⟨realCochainMap f n α.1, by rw [realCocycles, LinearMap.mem_ker, ← realCochainMap_coboundary, α.2, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by cases n with
      | zero => simp [realCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨realCochainMap f k β, Subtype.ext (realCochainMap_coboundary f k β).symm⟩)

@[simp] lemma realCohomologyMap_mk {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {n : ℕ} (α : RealCochain S₂ n) (hα : realCoboundary S₂ n α = 0) :
    realCohomologyMap f n (realCohomologyMk S₂ α hα) =
      realCohomologyMk S₁ (realCochainMap f n α) (by rw [← realCochainMap_coboundary, hα, map_zero]) := rfl
lemma realCohomologyMap_id (S : SSet.{0}) (n : ℕ) : realCohomologyMap (𝟙 S) n = LinearMap.id := by ext _; rfl
lemma realCohomologyMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) :
    realCohomologyMap (f ≫ g) n = (realCohomologyMap f n).comp (realCohomologyMap g n) := by ext _; rfl

/-- Real singular cohomology `H^k_{sing}(X; ℝ)` of a topological space `X`. -/
abbrev RealSingularCohomology (X : Type) [TopologicalSpace X] (k : ℕ) : Type := RealCohomology (topSSet X) k

/-- Functorial pullback on real singular cohomology for `f : C(X, Y)`. -/
def realSingularMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ) :
    RealSingularCohomology Y k →ₗ[ℝ] RealSingularCohomology X k := realCohomologyMap (topSSetMap f) k

/-- Cochain-homotopic simplicial maps induce the same map on `RealCohomology`. -/
lemma realCohomologyMap_eq_of_homotopy {S₁ S₂ : SSet.{0}} {f g : S₁ ⟶ S₂}
    (K : ∀ n, RealCochain S₂ (n + 1) →ₗ[ℝ] RealCochain S₁ n)
    (h0 : ∀ α : RealCochain S₂ 0, realCochainMap f 0 α - realCochainMap g 0 α = K 0 (realCoboundary S₂ 0 α))
    (hsucc : ∀ (n : ℕ) (α : RealCochain S₂ (n + 1)),
      realCochainMap f (n + 1) α - realCochainMap g (n + 1) α =
        realCoboundary S₁ n (K n α) + K (n + 1) (realCoboundary S₂ (n + 1) α)) (n : ℕ) :
    realCohomologyMap f n = realCohomologyMap g n := by
  ext α; rw [← sub_eq_zero]; change (Submodule.Quotient.mk _ : RealCohomology S₁ n) = 0; rw [Submodule.Quotient.mk_eq_zero]
  cases n with
  | zero => rw [realCoboundaries, Submodule.mem_bot]; exact Subtype.ext (by
      change realCochainMap f 0 α.1 - realCochainMap g 0 α.1 = 0
      rw [h0 α.1, show realCoboundary S₂ 0 α.1 = 0 from α.2, map_zero])
  | succ m => exact ⟨K m α.1, Subtype.ext (by have h := hsucc m α.1; rw [show realCoboundary S₂ (m + 1) α.1 = 0 from α.2, map_zero, add_zero] at h; exact h.symm)⟩

private lemma sum_neg_one_pow_fin (m : ℕ) :
    (∑ i : Fin m, (-1 : ℝ) ^ i.val) = if Even m then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases hm : Even m
    · rw [if_pos hm, if_neg (by simpa [Nat.even_add_one] using hm), zero_add]; exact hm.neg_one_pow
    · rw [if_neg hm, if_pos (by simpa [Nat.even_add_one] using hm)]
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm; rw [hodd.neg_one_pow]; ring

/-- `H^0_{sing}(PUnit; ℝ) ≃ₗ[ℝ] ℝ`. -/
def realSingularCohomology_punit_zero : RealSingularCohomology PUnit 0 ≃ₗ[ℝ] ℝ :=
  let pt0 : (topSSet PUnit) _⦋0⦌ := ((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  have huniq : ∀ σ : (topSSet PUnit) _⦋0⦌, σ = pt0 := fun σ ↦ ((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t)
  LinearEquiv.ofBijective
    (Submodule.liftQ (realCoboundaries (topSSet PUnit) 0)
      { toFun := fun α ↦ α.1 pt0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (by simp [realCoboundaries]))
    ⟨fun a b h ↦ Quotient.inductionOn₂' a b (fun α β h' ↦ congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ by rw [huniq σ]; exact h'))) h,
     fun c ↦ ⟨realCohomologyMk (topSSet PUnit) (fun _ ↦ c) (funext fun σ ↦ by simp [realCoboundary_apply, Fin.sum_univ_two]), rfl⟩⟩

/-- `H^{k+1}_{sing}(PUnit; ℝ) = 0`. -/
theorem realSingularCohomology_punit_succ_subsingleton (k : ℕ) : Subsingleton (RealSingularCohomology PUnit (k + 1)) := by
  have huniq : ∀ {m : ℕ} (σ τ : (topSSet PUnit) _⦋m⦌), σ = τ := fun σ τ ↦ ((TopCat.of PUnit).toSSetObjEquiv (op ⦋_⦌)).injective (by ext t)
  refine ⟨fun a b ↦ ?_⟩; refine Quotient.inductionOn₂' a b fun α β ↦ ?_
  rw [← sub_eq_zero]; change (Submodule.Quotient.mk (α - β) : RealSingularCohomology PUnit (k + 1)) = 0
  rw [Submodule.Quotient.mk_eq_zero, realCoboundaries, LinearMap.mem_range]
  let pt : (topSSet PUnit) _⦋k + 1⦌ := ((TopCat.of PUnit).toSSetObjEquiv (op ⦋k + 1⦌)).symm ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let pt' : (topSSet PUnit) _⦋k + 2⦌ := ((TopCat.of PUnit).toSSetObjEquiv (op ⦋k + 2⦌)).symm ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  by_cases hk : Even k
  · refine ⟨0, Subtype.ext (funext fun σ ↦ ?_)⟩
    have h0 := congrFun (show realCoboundary (topSSet PUnit) (k + 1) (α.1 - β.1) = 0 from (α - β).2) pt'
    simp only [realCoboundary_apply, Pi.zero_apply] at h0
    have hconst : (∑ i : Fin (k + 3), (-1 : ℝ) ^ i.val * (α.1 - β.1) ((topSSet PUnit).δ i pt')) =
        (∑ i : Fin (k + 3), (-1 : ℝ) ^ i.val) * (α.1 - β.1) σ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [huniq ((topSSet PUnit).δ i pt') σ]
    rw [hconst, sum_neg_one_pow_fin, if_neg (by
      have : Even (k + 2) := hk.add even_two; simpa [Nat.even_add_one] using this), one_mul] at h0
    simpa [realCoboundaryToCocycles] using h0.symm
  · refine ⟨fun _ ↦ (α.1 - β.1) pt, Subtype.ext (funext fun σ ↦ ?_)⟩
    change ∑ i : Fin (k + 2), (-1 : ℝ) ^ i.val * (α.1 - β.1) pt = (α.1 - β.1) σ
    rw [← Finset.sum_mul, sum_neg_one_pow_fin, if_neg (by
      have : Odd k := Nat.not_even_iff_odd.mp hk; simpa [Nat.even_add_one] using Nat.not_even_iff_odd.mpr this),
      one_mul, huniq pt σ]

/-- Any simplicial set with no `n`-simplices has trivial `H^n(S; ℝ)`. -/
theorem realCohomology_empty_subsingleton {S : SSet.{0}} {n : ℕ} (h : IsEmpty (S _⦋n⦌)) :
    Subsingleton (RealCohomology S n) :=
  ⟨fun a b ↦ Quotient.inductionOn₂' a b (fun _ _ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ h.elim σ)))⟩

/-! ### 2. `IsAffClosed` Subcomplexes and Small-Chains Equivalence -/

/-- A subcomplex `S ⊆ topSSet X` is affine-closed if it is closed under `precompAff`. -/
def IsAffClosed (X : Type) [TopologicalSpace X] (S : (topSSet X).Subcomplex) : Prop :=
  ∀ {n m : ℕ} (σ : (topSSet X) _⦋n⦌), σ ∈ S.obj (op ⦋n⦌) → ∀ v : AffSimplex n m,
    precompAff (TopCat.of X) σ v ∈ S.obj (op ⦋m⦌)

lemma isAffClosed_top (X : Type) [TopologicalSpace X] : IsAffClosed X (⊤ : (topSSet X).Subcomplex) := fun _ _ _ ↦ trivial

/-- Subcomplex of `𝒰`-small simplices inside `S : (topSSet X).Subcomplex`. -/
def subSmallSub {X : Type} [TopologicalSpace X] (S : (topSSet X).Subcomplex) {ι : Type*}
    (𝒰 : ι → Set X) : (S : SSet.{0}).Subcomplex where
  obj m := fun σ : (S : SSet.{0}).obj m ↦ IsSmall (X := TopCat.of X) 𝒰 σ.1
  map f _ hσ := isSmall_map (X := TopCat.of X) 𝒰 f.unop hσ

section SmallCochains

variable {X : Type} [TopologicalSpace X] {S : (topSSet X).Subcomplex}

private def precompSub (hS : IsAffClosed X S) {n m : ℕ} (σ : (S : SSet.{0}) _⦋n⦌) (v : AffSimplex n m) : (S : SSet.{0}) _⦋m⦌ :=
  ⟨precompAff (TopCat.of X) σ.1 v, hS σ.1 σ.2 v⟩
private lemma precompSub_stdVertex (hS : IsAffClosed X S) {n : ℕ} (σ : (S : SSet.{0}) _⦋n⦌) :
    precompSub hS σ stdVertex = σ := Subtype.ext (precompAff_stdVertex (TopCat.of X) σ.1)
private lemma precompSub_comp (hS : IsAffClosed X S) {k n m : ℕ} (σ : (S : SSet.{0}) _⦋k⦌) (w : AffSimplex k n) (v : AffSimplex n m) :
    precompSub hS (precompSub hS σ w) v = precompSub hS σ (fun a ↦ affineSimplex w (v a)) :=
  Subtype.ext (precompAff_comp (TopCat.of X) σ.1 w v)

private def evalAffCochain (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋n⦌)
    (c : IntAffChain n m) : ℝ := c.sum fun v r ↦ (r : ℝ) * α (precompSub hS σ v)

private lemma evalAffCochain_add_α (hS : IsAffClosed X S) {n m : ℕ} (α₁ α₂ : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋n⦌) (c : IntAffChain n m) :
    evalAffCochain hS (α₁ + α₂) σ c = evalAffCochain hS α₁ σ c + evalAffCochain hS α₂ σ c := by
  simp only [evalAffCochain, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
private lemma evalAffCochain_sub_α (hS : IsAffClosed X S) {n m : ℕ} (α₁ α₂ : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋n⦌) (c : IntAffChain n m) :
    evalAffCochain hS (α₁ - α₂) σ c = evalAffCochain hS α₁ σ c - evalAffCochain hS α₂ σ c := by
  simp only [evalAffCochain, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
private lemma evalAffCochain_smul_α (hS : IsAffClosed X S) {n m : ℕ} (r : ℝ) (α : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋n⦌) (c : IntAffChain n m) :
    evalAffCochain hS (r • α) σ c = r * evalAffCochain hS α σ c := by
  simp only [evalAffCochain, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma evalAffCochain_add_c (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋n⦌)
    (c₁ c₂ : IntAffChain n m) : evalAffCochain hS α σ (c₁ + c₂) = evalAffCochain hS α σ c₁ + evalAffCochain hS α σ c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
private lemma evalAffCochain_smul_c (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋n⦌)
    (k : ℤ) (c : IntAffChain n m) : evalAffCochain hS α σ (k • c) = (k : ℝ) * evalAffCochain hS α σ c := by
  dsimp only [evalAffCochain]; rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    change ((k * c v : ℤ) : ℝ) * α (precompSub hS σ v) = (k : ℝ) * ((c v : ℝ) * α (precompSub hS σ v))
    rw [Int.cast_mul]; ring
private lemma evalAffCochain_eq_zero (hS : IsAffClosed X S) {n m : ℕ} {α : RealCochain (S : SSet.{0}) m}
    (σ : (S : SSet.{0}) _⦋n⦌) (c : IntAffChain n m) (h : ∀ v ∈ c.support, α (precompSub hS σ v) = 0) :
    evalAffCochain hS α σ c = 0 := Finset.sum_eq_zero fun v hv ↦ by dsimp only; rw [h v hv, mul_zero]
private lemma evalAffCochain_single (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋n⦌)
    (v : AffSimplex n m) : evalAffCochain hS α σ (Finsupp.single v (1 : ℤ)) = α (precompSub hS σ v) := by simp [evalAffCochain]
private lemma evalAffCochain_sum_c (hS : IsAffClosed X S) {n m : ℕ} {ι : Type*} (s : Finset ι) (α : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋n⦌) (f : ι → IntAffChain n m) :
    evalAffCochain hS α σ (∑ i ∈ s, f i) = ∑ i ∈ s, evalAffCochain hS α σ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [evalAffCochain]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, evalAffCochain_add_c, ih]
private lemma evalAffCochain_sub_c (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋n⦌)
    (c₁ c₂ : IntAffChain n m) : evalAffCochain hS α σ (c₁ - c₂) = evalAffCochain hS α σ c₁ - evalAffCochain hS α σ c₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℤ c₂, evalAffCochain_add_c, evalAffCochain_smul_c]; push_cast; ring
private lemma intAffChain_sum_support' {n m : ℕ} (c : IntAffChain n m) : c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ℤ) := by
  ext x; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]; split_ifs with h <;> [rfl; exact not_not.mp h]

private lemma evalAffCochain_intAffD (hS : IsAffClosed X S) {n m : ℕ} (α : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋n⦌) (c : IntAffChain n (m + 1)) :
    evalAffCochain hS (realCoboundary (S : SSet.{0}) m α) σ c = evalAffCochain hS α σ (intAffD c) := by
  conv_lhs => rw [intAffChain_sum_support' c]
  conv_rhs => rw [intAffChain_sum_support' c]
  rw [map_sum, evalAffCochain_sum_c, evalAffCochain_sum_c]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, evalAffCochain_smul_c, evalAffCochain_smul_c, evalAffCochain_single, intAffD_single, evalAffCochain_sum_c]
  congr 1; change ∑ i : Fin (m + 2), (-1 : ℝ) ^ i.val * α ((S : SSet.{0}).δ i (precompSub hS σ v)) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalAffCochain_smul_c, evalAffCochain_single]; push_cast; congr 1; refine congrArg α (Subtype.ext ?_)
  change (topSSet X).δ i (precompAff (TopCat.of X) σ.1 v) = precompAff (TopCat.of X) σ.1 (v ∘ i.succAbove)
  rw [← precompAff_faceVerts, precompAff_comp]; congr 1; funext a; simp [faceVerts]

private lemma evalAffCochain_intAffPush (hS : IsAffClosed X S) {k n m : ℕ} (α : RealCochain (S : SSet.{0}) m)
    (σ : (S : SSet.{0}) _⦋k⦌) (w : AffSimplex k n) (c : IntAffChain n m) :
    evalAffCochain hS α (precompSub hS σ w) c = evalAffCochain hS α σ (intAffPush w c) := by
  conv_lhs => rw [intAffChain_sum_support' c]
  conv_rhs => rw [intAffChain_sum_support' c]
  rw [map_sum, evalAffCochain_sum_c, evalAffCochain_sum_c]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, evalAffCochain_smul_c, evalAffCochain_smul_c, evalAffCochain_single, intAffPush_single, evalAffCochain_single, precompSub_comp]

private def sdCochain (hS : IsAffClosed X S) (k n : ℕ) (α : RealCochain (S : SSet.{0}) n) : RealCochain (S : SSet.{0}) n :=
  fun σ ↦ evalAffCochain hS α σ ((intAffSd n)^[k] (Finsupp.single stdVertex (1 : ℤ)))
private def sdStepT (hS : IsAffClosed X S) (n : ℕ) (α : RealCochain (S : SSet.{0}) (n + 1)) : RealCochain (S : SSet.{0}) n :=
  fun σ ↦ evalAffCochain hS α σ (intAffT n (Finsupp.single stdVertex (1 : ℤ)))
private def sdPowT (hS : IsAffClosed X S) (k n : ℕ) (α : RealCochain (S : SSet.{0}) (n + 1)) : RealCochain (S : SSet.{0}) n :=
  fun σ ↦ ∑ r ∈ Finset.range k, sdCochain hS r n (sdStepT hS n α) σ

private lemma sdCochain_zero (hS : IsAffClosed X S) (n : ℕ) (α : RealCochain (S : SSet.{0}) n) : sdCochain hS 0 n α = α := by
  funext σ; simp [sdCochain, evalAffCochain_single, precompSub_stdVertex]

private lemma sdCochain_succ (hS : IsAffClosed X S) (k n : ℕ) (α : RealCochain (S : SSet.{0}) n) :
    sdCochain hS (k + 1) n α = sdCochain hS k n (sdCochain hS 1 n α) := by
  funext σ; simp only [sdCochain, Function.iterate_succ_apply']
  set c := (intAffSd n)^[k] (Finsupp.single (stdVertex : AffSimplex n n) (1 : ℤ))
  conv_lhs => rw [intAffChain_sum_support' c, map_sum, evalAffCochain_sum_c]
  conv_rhs => rw [intAffChain_sum_support' c, evalAffCochain_sum_c]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, evalAffCochain_smul_c, evalAffCochain_smul_c, evalAffCochain_single]
  have hv : Finsupp.single v (1 : ℤ) = intAffPush v (Finsupp.single stdVertex (1 : ℤ)) := by simp
  rw [hv, ← intAffPush_intAffSd, ← evalAffCochain_intAffPush]; rfl

private lemma sdCochain_coboundary (hS : IsAffClosed X S) (k n : ℕ) (α : RealCochain (S : SSet.{0}) n) :
    sdCochain hS k (n + 1) (realCoboundary (S : SSet.{0}) n α) = realCoboundary (S : SSet.{0}) n (sdCochain hS k n α) := by
  have h1 : ∀ β : RealCochain (S : SSet.{0}) n, sdCochain hS 1 (n + 1) (realCoboundary (S : SSet.{0}) n β) =
      realCoboundary (S : SSet.{0}) n (sdCochain hS 1 n β) := fun β ↦ by
    funext σ; simp only [sdCochain, Function.iterate_one, evalAffCochain_intAffD, intAffD_intAffSd]
    rw [realCoboundary_apply, intAffD_single, map_sum, evalAffCochain_sum_c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, evalAffCochain_smul_c]; push_cast; congr 1
    have hδ : (S : SSet.{0}).δ i σ = precompSub hS σ (faceVerts i) := Subtype.ext (precompAff_faceVerts (TopCat.of X) σ.1 i).symm
    have hfv : (fun a ↦ affineSimplex (faceVerts i) (stdVertex a)) = (stdVertex ∘ i.succAbove : AffSimplex (n + 1) n) := by funext a; simp [faceVerts]
    dsimp only [sdCochain]; rw [hδ, evalAffCochain_intAffPush, Function.iterate_one, intAffPush_intAffSd, intAffPush_single, hfv]
  induction k generalizing α with
  | zero => rw [sdCochain_zero, sdCochain_zero]
  | succ k ih => rw [sdCochain_succ, h1, ih, ← sdCochain_succ]

private lemma sdStepT_homotopy_zero (hS : IsAffClosed X S) (α : RealCochain (S : SSet.{0}) 0) (σ : (S : SSet.{0}) _⦋0⦌) :
    sdStepT hS 0 (realCoboundary (S : SSet.{0}) 0 α) σ = α σ - sdCochain hS 1 0 α σ := by
  simp only [sdStepT, sdCochain, Function.iterate_one, evalAffCochain_intAffD, intAffD_intAffT_zero,
    evalAffCochain_sub_c, evalAffCochain_single, precompSub_stdVertex]

private lemma sdStepT_homotopy_succ (hS : IsAffClosed X S) (n : ℕ) (α : RealCochain (S : SSet.{0}) (n + 1)) (σ : (S : SSet.{0}) _⦋n + 1⦌) :
    sdStepT hS (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α) σ +
      realCoboundary (S : SSet.{0}) n (sdStepT hS n α) σ = α σ - sdCochain hS 1 (n + 1) α σ := by
  have hd : realCoboundary (S : SSet.{0}) n (sdStepT hS n α) σ =
      evalAffCochain hS α σ (intAffT n (intAffD (Finsupp.single stdVertex (1 : ℤ)))) := by
    rw [realCoboundary_apply, intAffD_single, map_sum, evalAffCochain_sum_c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, evalAffCochain_smul_c]; push_cast; congr 1
    have hδ : (S : SSet.{0}).δ i σ = precompSub hS σ (faceVerts i) := Subtype.ext (precompAff_faceVerts (TopCat.of X) σ.1 i).symm
    have hfv : (fun a ↦ affineSimplex (faceVerts i) (stdVertex a)) = (stdVertex ∘ i.succAbove : AffSimplex (n + 1) n) := by funext a; simp [faceVerts]
    dsimp only [sdStepT]; rw [hδ, evalAffCochain_intAffPush, intAffPush_intAffT, intAffPush_single, hfv]
  dsimp only [sdStepT]; rw [evalAffCochain_intAffD, hd, ← evalAffCochain_add_c, intAffD_intAffT_add_intAffT_intAffD,
    evalAffCochain_sub_c, evalAffCochain_single, precompSub_stdVertex]; rfl

private lemma sdPowT_homotopy_zero (hS : IsAffClosed X S) (k : ℕ) (α : RealCochain (S : SSet.{0}) 0) (σ : (S : SSet.{0}) _⦋0⦌) :
    sdPowT hS k 0 (realCoboundary (S : SSet.{0}) 0 α) σ = α σ - sdCochain hS k 0 α σ := by
  induction k with
  | zero => simp [sdPowT, sdCochain_zero]
  | succ k ih =>
    dsimp only [sdPowT] at ih ⊢; rw [Finset.sum_range_succ]
    have hsub : sdCochain hS k 0 (sdStepT hS 0 (realCoboundary (S : SSet.{0}) 0 α)) σ =
        sdCochain hS k 0 α σ - sdCochain hS (k + 1) 0 α σ := by
      rw [sdCochain_succ]; dsimp only [sdCochain]; rw [← evalAffCochain_sub_α hS]
      refine Finset.sum_congr rfl fun v _ ↦ by dsimp only; rw [sdStepT_homotopy_zero]; rfl
    linarith

private lemma sdPowT_homotopy_succ (hS : IsAffClosed X S) (k n : ℕ) (α : RealCochain (S : SSet.{0}) (n + 1)) (σ : (S : SSet.{0}) _⦋n + 1⦌) :
    sdPowT hS k (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α) σ +
      realCoboundary (S : SSet.{0}) n (sdPowT hS k n α) σ = α σ - sdCochain hS k (n + 1) α σ := by
  induction k with
  | zero => simp [sdPowT, sdCochain_zero]
  | succ k ih =>
    have h1 : sdPowT hS (k + 1) (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α) σ =
        sdPowT hS k (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α) σ +
          sdCochain hS k (n + 1) (sdStepT hS (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α)) σ := by
      simp only [sdPowT, Finset.sum_range_succ]
    have h2 : realCoboundary (S : SSet.{0}) n (sdPowT hS (k + 1) n α) σ =
        realCoboundary (S : SSet.{0}) n (sdPowT hS k n α) σ +
          sdCochain hS k (n + 1) (realCoboundary (S : SSet.{0}) n (sdStepT hS n α)) σ := by
      rw [sdCochain_coboundary]; simp only [realCoboundary_apply, sdPowT, Finset.sum_range_succ, mul_add, Finset.sum_add_distrib]
    have hstep : sdCochain hS k (n + 1) (sdStepT hS (n + 1) (realCoboundary (S : SSet.{0}) (n + 1) α)) σ +
        sdCochain hS k (n + 1) (realCoboundary (S : SSet.{0}) n (sdStepT hS n α)) σ =
        sdCochain hS k (n + 1) α σ - sdCochain hS (k + 1) (n + 1) α σ := by
      rw [sdCochain_succ]; dsimp only [sdCochain]; rw [← evalAffCochain_add_α hS, ← evalAffCochain_sub_α hS]
      refine Finset.sum_congr rfl fun v _ ↦ by
        change _ * (sdStepT hS (n + 1) (realCoboundary _ (n + 1) α) _ + realCoboundary _ n (sdStepT hS n α) _) = _ * (α _ - sdCochain hS 1 (n + 1) α _)
        rw [sdStepT_homotopy_succ]
    linarith

/-- **Small-Chains Equivalence for any `IsAffClosed` Subcomplex:** restricting `H^n(S; ℝ)` to
`𝒰`-small simplices in `S` is a bijection whenever `⋃ i, interior (𝒰 i) = Set.univ`. -/
theorem smallSubIncl_bijective (hS : IsAffClosed X S) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    Function.Bijective (realCohomologyMap (subSmallSub S 𝒰).ι n) := by
  classical
  have hsd_add : ∀ k m (α₁ α₂ : RealCochain (S : SSet.{0}) m) σ, sdCochain hS k m (α₁ + α₂) σ = sdCochain hS k m α₁ σ + sdCochain hS k m α₂ σ :=
    fun _ _ _ _ _ ↦ evalAffCochain_add_α hS _ _ _ _
  have hsd_smul : ∀ k m (c : ℝ) (α : RealCochain (S : SSet.{0}) m) σ, sdCochain hS k m (c • α) σ = c * sdCochain hS k m α σ :=
    fun _ _ _ _ _ ↦ evalAffCochain_smul_α hS _ _ _ _
  have hT_add : ∀ m (α₁ α₂ : RealCochain (S : SSet.{0}) (m + 1)), sdStepT hS m (α₁ + α₂) = sdStepT hS m α₁ + sdStepT hS m α₂ :=
    fun _ _ _ ↦ funext fun _ ↦ evalAffCochain_add_α hS _ _ _ _
  have hT_smul : ∀ m (c : ℝ) (α : RealCochain (S : SSet.{0}) (m + 1)), sdStepT hS m (c • α) = c • sdStepT hS m α :=
    fun _ _ _ ↦ funext fun _ ↦ evalAffCochain_smul_α hS _ _ _ _
  let H : ∀ m, RealCochain (S : SSet.{0}) (m + 1) →ₗ[ℝ] RealCochain (S : SSet.{0}) m := fun m ↦
    { toFun := fun α σ ↦ sdPowT hS (smallOrder 𝒰 h𝒰 σ.1) m α σ
      map_add' := fun α₁ α₂ ↦ funext fun σ ↦ by
        simp only [sdPowT, hT_add, hsd_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c α ↦ funext fun σ ↦ by
        simp only [sdPowT, hT_smul, hsd_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  let R : ∀ m, RealCochain (S : SSet.{0}) m →ₗ[ℝ] RealCochain (S : SSet.{0}) m := fun m ↦ match m with
    | 0 => LinearMap.id - (H 0).comp (realCoboundary (S : SSet.{0}) 0)
    | m + 1 => LinearMap.id - (realCoboundary (S : SSet.{0}) m).comp (H m) - (H (m + 1)).comp (realCoboundary (S : SSet.{0}) (m + 1))
  have hR_zero_of_small : ∀ {m : ℕ} (α : RealCochain (S : SSet.{0}) m),
      (∀ σ : (S : SSet.{0}) _⦋m⦌, IsSmall (X := TopCat.of X) 𝒰 σ.1 → α σ = 0) → R m α = 0 := fun {m} α hα ↦ by
    funext σ; set k := smallOrder (X := TopCat.of X) 𝒰 h𝒰 σ.1
    have hsd : sdCochain hS k m α σ = 0 := evalAffCochain_eq_zero hS σ _ fun v hv ↦
      hα _ (smallOrder_spec (X := TopCat.of X) 𝒰 h𝒰 σ.1 v (mem_sdSimplicesIter_of_mem_support_intAffSd_iter m k hv))
    cases m with
    | zero => change α σ - sdPowT hS k 0 (realCoboundary (S : SSet.{0}) 0 α) σ = 0; rw [sdPowT_homotopy_zero, hsd]; ring
    | succ m =>
      change α σ - realCoboundary (S : SSet.{0}) m (H m α) σ - sdPowT hS k (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α) σ = 0
      have hpow := sdPowT_homotopy_succ hS k m α σ
      have hdiff : realCoboundary (S : SSet.{0}) m (sdPowT hS k m α) σ - realCoboundary (S : SSet.{0}) m (H m α) σ = 0 := by
        simp only [realCoboundary_apply, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hle : smallOrder (X := TopCat.of X) 𝒰 h𝒰 ((S : SSet.{0}).δ j σ).1 ≤ k := smallOrder_face_le (X := TopCat.of X) 𝒰 h𝒰 σ.1 j
        have hsub : sdPowT hS k m α ((S : SSet.{0}).δ j σ) - H m α ((S : SSet.{0}).δ j σ) =
            ∑ r ∈ Finset.Ico (smallOrder (X := TopCat.of X) 𝒰 h𝒰 ((S : SSet.{0}).δ j σ).1) k,
              sdCochain hS r m (sdStepT hS m α) ((S : SSet.{0}).δ j σ) := by
          have hico : ∀ (a b : ℕ) (f : ℕ → ℝ), a ≤ b → (∑ r ∈ Finset.range b, f r) - (∑ r ∈ Finset.range a, f r) = ∑ r ∈ Finset.Ico a b, f r :=
            fun a b f h ↦ by induction h with
              | refl => simp
              | @step t ht ih => rw [Finset.sum_range_succ, Nat.Ico_succ_right_eq_insert_Ico ht, Finset.sum_insert (by simp)]; linarith
          exact hico _ _ _ hle
        rw [hsub, mul_eq_zero]; right; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hsm : IsSmallAt (X := TopCat.of X) 𝒰 ((S : SSet.{0}).δ j σ).1 r :=
          isSmallAt_mono (X := TopCat.of X) 𝒰 (smallOrder_spec (X := TopCat.of X) 𝒰 h𝒰 _) (Finset.mem_Ico.mp hr).1
        refine evalAffCochain_eq_zero hS _ _ fun v hv ↦ ?_
        have hsmv : IsSmall (X := TopCat.of X) 𝒰 (precompAff (TopCat.of X) ((S : SSet.{0}).δ j σ).1 v) :=
          hsm v (mem_sdSimplicesIter_of_mem_support_intAffSd_iter m r hv)
        exact evalAffCochain_eq_zero hS _ _ fun w _ ↦ hα _ (isSmall_precompAff (X := TopCat.of X) 𝒰 hsmv w)
      linarith
  have hR_on_small : ∀ {m : ℕ} (α : RealCochain (S : SSet.{0}) m) (σ : (S : SSet.{0}) _⦋m⦌),
      IsSmall (X := TopCat.of X) 𝒰 σ.1 → R m α σ = α σ := fun {m} α σ hσ ↦ by
    have hk0 : smallOrder (X := TopCat.of X) 𝒰 h𝒰 σ.1 = 0 := smallOrder_eq_zero_of_isSmall (X := TopCat.of X) 𝒰 h𝒰 hσ
    cases m with
    | zero => change α σ - sdPowT hS (smallOrder (X := TopCat.of X) 𝒰 h𝒰 σ.1) 0 _ σ = α σ; rw [hk0]; simp [sdPowT]
    | succ m =>
      change α σ - realCoboundary (S : SSet.{0}) m (H m α) σ - sdPowT hS (smallOrder (X := TopCat.of X) 𝒰 h𝒰 σ.1) (m + 1) _ σ = α σ
      have hd0 : realCoboundary (S : SSet.{0}) m (H m α) σ = 0 := by
        rw [realCoboundary_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : smallOrder (X := TopCat.of X) 𝒰 h𝒰 ((S : SSet.{0}).δ j σ).1 = 0 :=
          smallOrder_eq_zero_of_isSmall (X := TopCat.of X) 𝒰 h𝒰 (isSmall_map (X := TopCat.of X) 𝒰 (SimplexCategory.δ j) hσ)
        change (-1 : ℝ) ^ j.val * sdPowT hS (smallOrder (X := TopCat.of X) 𝒰 h𝒰 ((S : SSet.{0}).δ j σ).1) m α _ = 0; rw [hj]; simp [sdPowT]
      rw [hk0, hd0]; simp [sdPowT]
  have hR_comm : ∀ (m : ℕ) (α : RealCochain (S : SSet.{0}) m), realCoboundary (S : SSet.{0}) m (R m α) = R (m + 1) (realCoboundary (S : SSet.{0}) m α) := by
    intro m α; cases m with
    | zero =>
      change realCoboundary (S : SSet.{0}) 0 (α - H 0 (realCoboundary (S : SSet.{0}) 0 α)) =
        realCoboundary (S : SSet.{0}) 0 α - realCoboundary (S : SSet.{0}) 0 (H 0 (realCoboundary (S : SSet.{0}) 0 α)) -
          H 1 (realCoboundary (S : SSet.{0}) 1 (realCoboundary (S : SSet.{0}) 0 α))
      rw [map_sub, realCoboundary_realCoboundary, map_zero, sub_zero]
    | succ m =>
      change realCoboundary (S : SSet.{0}) (m + 1) (α - realCoboundary (S : SSet.{0}) m (H m α) - H (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α)) =
        realCoboundary (S : SSet.{0}) (m + 1) α - realCoboundary (S : SSet.{0}) (m + 1) (H (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α)) -
          H (m + 2) (realCoboundary (S : SSet.{0}) (m + 2) (realCoboundary (S : SSet.{0}) (m + 1) α))
      rw [map_sub, map_sub, realCoboundary_realCoboundary, realCoboundary_realCoboundary, map_zero, sub_zero, sub_zero]
  let ext0 : ∀ m, RealCochain (subSmallSub S 𝒰 : SSet.{0}) m → RealCochain (S : SSet.{0}) m :=
    fun _ β σ ↦ if h : IsSmall (X := TopCat.of X) 𝒰 σ.1 then β ⟨σ, h⟩ else 0
  have hR_ext_comm : ∀ (m : ℕ) (β : RealCochain (subSmallSub S 𝒰 : SSet.{0}) m),
      realCoboundary (S : SSet.{0}) m (R m (ext0 m β)) = R (m + 1) (ext0 (m + 1) (realCoboundary (subSmallSub S 𝒰 : SSet.{0}) m β)) := by
    intro m β; rw [hR_comm, ← sub_eq_zero, ← map_sub]
    refine hR_zero_of_small _ fun σ hσ ↦ ?_
    change realCoboundary (S : SSet.{0}) m (ext0 m β) σ - ext0 (m + 1) (realCoboundary (subSmallSub S 𝒰 : SSet.{0}) m β) σ = 0
    simp only [ext0, dif_pos hσ, realCoboundary_apply]
    have hsum : (∑ i : Fin (m + 2), (-1 : ℝ) ^ i.val * (if h : IsSmall (X := TopCat.of X) 𝒰 ((S : SSet.{0}).δ i σ).1 then β ⟨(S : SSet.{0}).δ i σ, h⟩ else 0)) =
        ∑ i : Fin (m + 2), (-1 : ℝ) ^ i.val * β ((subSmallSub S 𝒰 : SSet.{0}).δ i ⟨σ, hσ⟩) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : IsSmall (X := TopCat.of X) 𝒰 ((S : SSet.{0}).δ i σ).1 := isSmall_map (X := TopCat.of X) 𝒰 (SimplexCategory.δ i) hσ
        rw [dif_pos hi]; rfl
    rw [hsum]; exact sub_self _
  constructor
  · rw [injective_iff_map_eq_zero]; intro a ha; refine Quotient.inductionOn' a (fun α hα ↦ ?_) ha
    change (Submodule.Quotient.mk _ : RealCohomology (subSmallSub S 𝒰 : SSet.{0}) n) = 0 at hα
    rw [Submodule.Quotient.mk_eq_zero] at hα
    change (Submodule.Quotient.mk α : RealCohomology (S : SSet.{0}) n) = 0; rw [Submodule.Quotient.mk_eq_zero]
    cases n with
    | zero =>
      rw [realCoboundaries, Submodule.mem_bot] at hα ⊢
      have hsmall : ∀ σ : (S : SSet.{0}) _⦋0⦌, IsSmall (X := TopCat.of X) 𝒰 σ.1 → α.1 σ = 0 := fun σ hσ ↦ congrFun (congrArg Subtype.val hα) ⟨σ, hσ⟩
      have h0 := hR_zero_of_small α.1 hsmall
      change α.1 - H 0 (realCoboundary (S : SSet.{0}) 0 α.1) = 0 at h0
      rw [show realCoboundary (S : SSet.{0}) 0 α.1 = 0 from α.2, map_zero, sub_zero] at h0; exact Subtype.ext h0
    | succ m =>
      rcases hα with ⟨β, hβ⟩; have hβ' : realCoboundary (subSmallSub S 𝒰 : SSet.{0}) m β = realCochainMap (subSmallSub S 𝒰).ι (m + 1) α.1 := congrArg Subtype.val hβ
      have hdiff : R (m + 1) (α.1 - ext0 (m + 1) (realCochainMap (subSmallSub S 𝒰).ι (m + 1) α.1)) = 0 :=
        hR_zero_of_small _ fun σ hσ ↦ by
          change α.1 σ - (if h : IsSmall (X := TopCat.of X) 𝒰 σ.1 then α.1 σ else 0) = 0; rw [dif_pos hσ, sub_self]
      rw [map_sub, sub_eq_zero] at hdiff
      have hRα : R (m + 1) α.1 = α.1 - realCoboundary (S : SSet.{0}) m (H m α.1) := by
        change α.1 - realCoboundary (S : SSet.{0}) m (H m α.1) - H (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α.1) = _
        rw [show realCoboundary (S : SSet.{0}) (m + 1) α.1 = 0 from α.2, map_zero, sub_zero]
      refine ⟨R m (ext0 m β) + H m α.1, Subtype.ext ?_⟩
      change realCoboundary (S : SSet.{0}) m (R m (ext0 m β) + H m α.1) = α.1
      rw [map_add, hR_ext_comm, hβ', ← hdiff, hRα]; abel
  · intro b; refine Quotient.inductionOn' b fun β ↦ ?_
    refine ⟨realCohomologyMk (S : SSet.{0}) (R n (ext0 n β.1)) (by
      rw [hR_ext_comm, show realCoboundary _ n β.1 = 0 from β.2]
      exact hR_zero_of_small _ fun _ _ ↦ by dsimp only [ext0]; split_ifs; rfl), ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ by
      change R n (ext0 n β.1) σ.1 = β.1 σ; rw [hR_on_small _ _ σ.2]; dsimp only [ext0]; exact dif_pos σ.2))

/-- Non-vacuous sanity check: `H^0_{sing}(PUnit; ℝ)` is nontrivial while `H^1_{sing}(PUnit; ℝ) = 0`. -/
theorem realSingularCohomology_punit_sanity :
    Nontrivial (RealSingularCohomology PUnit 0) ∧ Subsingleton (RealSingularCohomology PUnit 1) :=
  ⟨realSingularCohomology_punit_zero.symm.injective.nontrivial, realSingularCohomology_punit_succ_subsingleton 0⟩

end SmallCochains

end SymmetryPhysics.Topology.GeometricBordism
