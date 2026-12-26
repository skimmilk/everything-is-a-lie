/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProduct

/-!
# Compactly Supported Mod-2 Cohomology and the Cap-Product Duality Map

This module builds the topological-pair interface on top of `Mod2CapProduct`, proves mod-2
Kronecker injectivity (universal coefficients over `𝔽₂`), introduces `ℤ`-graded singular
homology `ZHomology` to avoid natural-number subtraction degeneracies above dimension `d`,
defines compactly supported mod-2 cohomology `CompactCohomology U k` as a directed colimit
over compact subsets `K ⊆ U`, constructs the cap-product duality map `dualityMap`, identifies
`CompactCohomology Set.univ k ≃ₗ[𝔽₂] H^k(M; 𝔽₂)` for compact `M`, and verifies the setup
on the closed `0`-manifold `PUnit`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open scoped BigOperators

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Topological Pairs, Naturality of `relCapRel`, and Universal Coefficients -/

/-- Singular simplicial set of a topological space `X`. -/
noncomputable abbrev topSSet (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- Simplicial map induced by a continuous map `f : C(X, Y)`. -/
noncomputable abbrev topSSetMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : topSSet X ⟶ topSSet Y :=
  TopCat.toSSet.map (TopCat.ofHom f)

/-- Canonical `0`-th vertex of the standard topological `n`-simplex `Δ^n`. -/
noncomputable def stdSimplexZeroVertex (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun i => if i = 0 then 1 else 0,
    fun i => by dsimp only; split_ifs <;> norm_num,
    by simp⟩

/-- Subcomplex of singular simplices in `X` whose range is contained in `A : Set X`. -/
noncomputable def subspaceSubcomplex (X : Type) [TopologicalSpace X] (A : Set X) :
    (topSSet X).Subcomplex where
  obj m := { σ | Set.range ((TopCat.of X).toSSetObjEquiv m σ) ⊆ A }
  map {m n} f σ hσ := by
    rintro y ⟨t, rfl⟩
    exact hσ ⟨stdSimplex.map f.unop.toOrderHom t, rfl⟩

/-- Mod-2 singular homology `H_n(X; 𝔽₂)`. -/
abbrev topHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type := Homology (topSSet X) n
/-- Mod-2 singular cohomology `H^n(X; 𝔽₂)`. -/
abbrev topCohomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type := Cohomology (topSSet X) n
/-- Relative mod-2 singular homology `H_n(X, A; 𝔽₂)`. -/
abbrev topRelHomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  RelHomology (topSSet X) (subspaceSubcomplex X A) n
/-- Relative mod-2 singular cohomology `H^n(X, A; 𝔽₂)`. -/
abbrev topRelCohomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  RelCohomology (topSSet X) (subspaceSubcomplex X A) n

private lemma topSSetMap_mem_subspaceSubcomplex {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B)
    {m : SimplexCategoryᵒᵖ} {σ : (topSSet X).obj m}
    (hσ : σ ∈ (subspaceSubcomplex X A).obj m) :
    (topSSetMap f).app m σ ∈ (subspaceSubcomplex Y B).obj m := by
  rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)

/-- Induced morphism of subcomplexes for a continuous map of pairs `(X, A) → (Y, B)`. -/
noncomputable def subspaceSubcomplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ⟶
      ((subspaceSubcomplex Y B : (topSSet Y).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun σ => ⟨(topSSetMap f).app m σ.1,
    topSSetMap_mem_subspaceSubcomplex f hAB σ.2⟩
  naturality _ _ _ := rfl

lemma subspaceSubcomplexMap_ι {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) :
    subspaceSubcomplexMap f hAB ≫ (subspaceSubcomplex Y B).ι =
      (subspaceSubcomplex X A).ι ≫ topSSetMap f := rfl

lemma chainMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) (z : Mod2Chain S₁ n) :
    chainMap (f ≫ g) n z = chainMap g n (chainMap f n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp
lemma cochainMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ)
    (α : Mod2Cochain S₃ n) : cochainMap (f ≫ g) n α = cochainMap f n (cochainMap g n α) := rfl
lemma chainMap_id (S : SSet.{0}) (n : ℕ) (z : Mod2Chain S n) : chainMap (𝟙 S) n z = z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp

lemma chainMap_mem_subcomplexChains_pair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) {n : ℕ}
    {z : Mod2Chain (topSSet X) n} (hz : z ∈ subcomplexChains (topSSet X) (subspaceSubcomplex X A) n) :
    chainMap (topSSetMap f) n z ∈ subcomplexChains (topSSet Y) (subspaceSubcomplex Y B) n := by
  rcases hz with ⟨a, rfl⟩
  refine ⟨chainMap (subspaceSubcomplexMap f hAB) n a, ?_⟩
  rw [← chainMap_comp, ← chainMap_comp, subspaceSubcomplexMap_ι]

lemma cochainMap_mem_relCochains_pair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) {n : ℕ}
    {α : Mod2Cochain (topSSet Y) n} (hα : α ∈ relCochains (topSSet Y) (subspaceSubcomplex Y B) n) :
    cochainMap (topSSetMap f) n α ∈ relCochains (topSSet X) (subspaceSubcomplex X A) n := by
  change cochainMap (subspaceSubcomplex X A).ι n (cochainMap (topSSetMap f) n α) = 0
  rw [← cochainMap_comp, ← subspaceSubcomplexMap_ι f hAB, cochainMap_comp,
    show cochainMap (subspaceSubcomplex Y B).ι n α = 0 from hα, map_zero]

/-- Pushforward on relative mod-2 homology induced by a pair map `(X, A) → (Y, B)`. -/
noncomputable def topRelHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ) :
    topRelHomology X A n →ₗ[ZMod 2] topRelHomology Y B n :=
  Submodule.mapQ (relBoundaries (topSSet X) (subspaceSubcomplex X A) n)
    (relBoundaries (topSSet Y) (subspaceSubcomplex Y B) n)
    ((chainMap (topSSetMap f) n).restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k =>
        change boundary (topSSet Y) k (chainMap (topSSetMap f) (k + 1) z) ∈
          subcomplexChains (topSSet Y) (subspaceSubcomplex Y B) k
        rw [← chainMap_boundary]; exact chainMap_mem_subcomplexChains_pair f hAB hz)
    (sup_le
      (by rintro _ ⟨w, rfl⟩
          exact Submodule.mem_sup_left ⟨chainMap (topSSetMap f) (n + 1) w,
            Subtype.ext (chainMap_boundary (topSSetMap f) n w).symm⟩)
      (by rintro _ ⟨a, rfl⟩
          refine Submodule.mem_sup_right ⟨chainMap (subspaceSubcomplexMap f hAB) n a, Subtype.ext ?_⟩
          change chainMap (subspaceSubcomplex Y B).ι n (chainMap (subspaceSubcomplexMap f hAB) n a) =
            chainMap (topSSetMap f) n (chainMap (subspaceSubcomplex X A).ι n a)
          rw [← chainMap_comp, ← chainMap_comp, subspaceSubcomplexMap_ι]))

/-- Pullback on relative mod-2 cohomology induced by a pair map `(X, A) → (Y, B)`. -/
noncomputable def topRelCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ) :
    topRelCohomology Y B n →ₗ[ZMod 2] topRelCohomology X A n :=
  Submodule.mapQ (relCoboundaries (topSSet Y) (subspaceSubcomplex Y B) n)
    (relCoboundaries (topSSet X) (subspaceSubcomplex X A) n)
    ((cochainMap (topSSetMap f) n).restrict fun α hα =>
      ⟨cochainMap_mem_relCochains_pair f hAB hα.1, by
        change coboundary (topSSet X) n (cochainMap (topSSetMap f) n α) = 0
        rw [← cochainMap_coboundary, show coboundary (topSSet Y) n α = 0 from hα.2, map_zero]⟩)
    (by cases n with
      | zero => simp [relCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨⟨cochainMap (topSSetMap f) k β.1, cochainMap_mem_relCochains_pair f hAB β.2⟩,
          Subtype.ext (cochainMap_coboundary (topSSetMap f) k β.1).symm⟩)

lemma topRelCohomologyMap_id (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ)
    (α : topRelCohomology X A n) :
    topRelCohomologyMap (ContinuousMap.id X) (fun _ h => h) n α = α :=
  Quotient.inductionOn' α fun _ => rfl

lemma topRelCohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C_set : Set Z}
    (g : C(Y, Z)) (hBC : Set.MapsTo g B C_set) (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ)
    (α : topRelCohomology Z C_set n) :
    topRelCohomologyMap (g.comp f) (hBC.comp hAB) n α =
      topRelCohomologyMap f hAB n (topRelCohomologyMap g hBC n α) :=
  Quotient.inductionOn' α fun _ => rfl

/-- Exact naturality of the relative cap product `relCapRel` under pair maps `(X, A) → (Y, B)`:
`f_* (z ∩ f^* α) = (f_* z) ∩ α`. -/
theorem topRelCapRel_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) {p q : ℕ}
    (z : topRelHomology X A (p + q)) (α : topRelCohomology Y B q) :
    homologyMap (topSSetMap f) p
        (relCapRel (topSSet X) (subspaceSubcomplex X A) z (topRelCohomologyMap f hAB q α)) =
      relCapRel (topSSet Y) (subspaceSubcomplex Y B) (topRelHomologyMap f hAB (p + q) z) α := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' α fun α => ?_
  change homologyMk (topSSet Y) p _ = homologyMk (topSSet Y) p _
  congr 1; exact Subtype.ext (chainMap_chainCap (topSSetMap f) z.1 α.1)

private lemma empty_subcomplex_isEmpty (X : Type) [TopologicalSpace X] (n : ℕ) :
    IsEmpty (((subspaceSubcomplex X ∅ : (topSSet X).Subcomplex) : SSet.{0}) _⦋n⦌) :=
  ⟨fun ⟨_, hσ⟩ => hσ ⟨stdSimplexZeroVertex n, rfl⟩⟩

/-- For `A = ∅`, relative cohomology `H^n(X, ∅; 𝔽₂)` is canonically isomorphic to `H^n(X; 𝔽₂)`. -/
noncomputable def topRelCohomologyEmptyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    topRelCohomology X ∅ n ≃ₗ[ZMod 2] topCohomology X n := by
  have hrel : ∀ k, relCochains (topSSet X) (subspaceSubcomplex X ∅) k = ⊤ := fun k => by
    ext α; simp only [relCochains, LinearMap.mem_ker, Submodule.mem_top, iff_true]
    funext τ; exact (empty_subcomplex_isEmpty X k).elim τ
  have hcoc : relCocycles (topSSet X) (subspaceSubcomplex X ∅) n = cocycles (topSSet X) n := by
    simp [relCocycles, hrel n]
  let eZ : relCocycles (topSSet X) (subspaceSubcomplex X ∅) n ≃ₗ[ZMod 2] cocycles (topSSet X) n :=
    LinearEquiv.ofEq _ _ hcoc
  have hmap : Submodule.map eZ.toLinearMap
      (relCoboundaries (topSSet X) (subspaceSubcomplex X ∅) n) = coboundaries (topSSet X) n := by
    cases n with
    | zero => simp [relCoboundaries, coboundaries]
    | succ k =>
      ext ⟨α, hα⟩
      simp only [Submodule.mem_map, relCoboundaries, coboundaries, LinearMap.mem_range,
        Subtype.ext_iff]
      constructor
      · rintro ⟨_, ⟨⟨β, _⟩, h1⟩, h2⟩; exact ⟨β, h1.trans h2⟩
      · rintro ⟨β, hβ⟩
        have hβ' : β ∈ relCochains (topSSet X) (subspaceSubcomplex X ∅) k := by rw [hrel k]; trivial
        exact ⟨⟨coboundary (topSSet X) k β, by rw [hcoc]; exact coboundary_coboundary _ k β⟩,
          ⟨⟨β, hβ'⟩, rfl⟩, hβ⟩
  exact Submodule.Quotient.equiv _ _ eZ hmap

/-- For `A = ∅`, relative homology `H_n(X, ∅; 𝔽₂)` is canonically isomorphic to `H_n(X; 𝔽₂)`. -/
noncomputable def topRelHomologyEmptyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    topRelHomology X ∅ n ≃ₗ[ZMod 2] topHomology X n := by
  have hsub : ∀ k, subcomplexChains (topSSet X) (subspaceSubcomplex X ∅) k = ⊥ := fun k => by
    ext z; simp only [subcomplexChains, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨0, by rw [h, map_zero]⟩⟩
    have ha0 : a = 0 := by ext τ; exact (empty_subcomplex_isEmpty X k).elim τ
    rw [← ha, ha0, map_zero]
  have hcyc : relCycles (topSSet X) (subspaceSubcomplex X ∅) n = cycles (topSSet X) n := by
    cases n with
    | zero => rfl
    | succ k => ext z; simp [relCycles, cycles, hsub k]
  let eZ : relCycles (topSSet X) (subspaceSubcomplex X ∅) n ≃ₗ[ZMod 2] cycles (topSSet X) n :=
    LinearEquiv.ofEq _ _ hcyc
  have hmap : Submodule.map eZ.toLinearMap
      (relBoundaries (topSSet X) (subspaceSubcomplex X ∅) n) = boundaries (topSSet X) n := by
    ext ⟨z, hz⟩
    simp only [Submodule.mem_map, relBoundaries, boundaries, Submodule.mem_sup,
      LinearMap.mem_range, LinearMap.codRestrict_apply, Subtype.ext_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, h1⟩, _, ⟨a, h2⟩, h3⟩, h4⟩
      have ha0 : a = 0 := by ext τ; exact (empty_subcomplex_isEmpty X n).elim τ
      refine ⟨w, ?_⟩
      have hsum : boundary (topSSet X) n w + chainMap (subspaceSubcomplex X ∅).ι n a = z := by
        rw [h1, h2]; exact h3.trans h4
      simpa [ha0] using hsum
    · rintro ⟨w, hw⟩
      let bw : relCycles (topSSet X) (subspaceSubcomplex X ∅) n :=
        ⟨boundary (topSSet X) n w, boundary_mem_relCycles _ _ n w⟩
      exact ⟨bw, ⟨bw, ⟨w, rfl⟩, 0, ⟨0, by simp⟩, by simp⟩, hw⟩
  exact Submodule.Quotient.equiv _ _ eZ hmap

/-- Homeomorphism-induced linear equivalence on mod-2 singular homology. -/
noncomputable def topHomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) : topHomology X n ≃ₗ[ZMod 2] topHomology Y n :=
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eg : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  LinearEquiv.ofLinearMap (homologyMap (topSSetMap ef) n) (homologyMap (topSSetMap eg) n)
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
      change homologyMk _ n _ = homologyMk _ n z; congr 1; apply Subtype.ext
      change chainMap (topSSetMap ef) n (chainMap (topSSetMap eg) n z.1) = z.1
      rw [← chainMap_comp, ← TopCat.toSSet.map_comp]
      have hcomp : TopCat.ofHom eg ≫ TopCat.ofHom ef = 𝟙 (TopCat.of Y) := by
        ext y; exact e.apply_symm_apply y
      rw [hcomp, TopCat.toSSet.map_id, chainMap_id])
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
      change homologyMk _ n _ = homologyMk _ n z; congr 1; apply Subtype.ext
      change chainMap (topSSetMap eg) n (chainMap (topSSetMap ef) n z.1) = z.1
      rw [← chainMap_comp, ← TopCat.toSSet.map_comp]
      have hcomp : TopCat.ofHom ef ≫ TopCat.ofHom eg = 𝟙 (TopCat.of X) := by
        ext x; exact e.symm_apply_apply x
      rw [hcomp, TopCat.toSSet.map_id, chainMap_id])

/-- Homeomorphism-induced linear equivalence on mod-2 singular cohomology. -/
noncomputable def topCohomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) : topCohomology X n ≃ₗ[ZMod 2] topCohomology Y n :=
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eg : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  LinearEquiv.ofLinearMap (cohomologyMap (topSSetMap eg) n) (cohomologyMap (topSSetMap ef) n)
    (LinearMap.ext fun α => Quotient.inductionOn' α fun α => by
      change cohomologyMk _ n _ = cohomologyMk _ n α; congr 1; apply Subtype.ext
      change cochainMap (topSSetMap eg) n (cochainMap (topSSetMap ef) n α.1) = α.1
      rw [← cochainMap_comp, ← TopCat.toSSet.map_comp]
      have hcomp : TopCat.ofHom eg ≫ TopCat.ofHom ef = 𝟙 (TopCat.of Y) := by
        ext y; exact e.apply_symm_apply y
      rw [hcomp, TopCat.toSSet.map_id]; rfl)
    (LinearMap.ext fun α => Quotient.inductionOn' α fun α => by
      change cohomologyMk _ n _ = cohomologyMk _ n α; congr 1; apply Subtype.ext
      change cochainMap (topSSetMap ef) n (cochainMap (topSSetMap eg) n α.1) = α.1
      rw [← cochainMap_comp, ← TopCat.toSSet.map_comp]
      have hcomp : TopCat.ofHom ef ≫ TopCat.ofHom eg = 𝟙 (TopCat.of X) := by
        ext x; exact e.symm_apply_apply x
      rw [hcomp, TopCat.toSSet.map_id]; rfl)

/-! ### 2. Mod-2 Universal Coefficient Injectivity (`kronecker_injective`, `relKronecker_injective`) -/

/-- Universal Coefficient injectivity on absolute mod-2 cohomology: if `⟨x, z⟩ = 0` for all
`z ∈ H_n(S; 𝔽₂)`, then `x = 0`. -/
theorem kronecker_injective (S : SSet.{0}) (n : ℕ) :
    Function.Injective (homologyKronecker S n) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun α hα => ?_) hx
  have hvan : ∀ z : cycles S n, kronecker S n α.1 z.1 = 0 := fun z =>
    LinearMap.congr_fun hα (homologyMk S n z)
  cases n with
  | zero =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change α = 0; refine Subtype.ext (funext fun σ => ?_)
    simpa [kronecker_simplexChain] using hvan ⟨simplexChain S σ, trivial⟩
  | succ k =>
    let f : Mod2Chain S (k + 1) →ₗ[ZMod 2] ZMod 2 := kronecker S (k + 1) α.1
    have hker : LinearMap.ker (boundary S k) ≤ LinearMap.ker f := fun z hz => hvan ⟨z, hz⟩
    let ψ₀ : LinearMap.range (boundary S k) →ₗ[ZMod 2] ZMod 2 :=
      (Submodule.liftQ (LinearMap.ker (boundary S k)) f hker).comp
        (LinearMap.quotKerEquivRange (boundary S k)).symm.toLinearMap
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range (boundary S k))
    let ψ : Mod2Chain S k →ₗ[ZMod 2] ZMod 2 := ψ₀.comp (Submodule.projectionOnto _ _ hK)
    let β : Mod2Cochain S k := fun τ => ψ (simplexChain S τ)
    have hψ : ∀ w : Mod2Chain S k, kronecker S k β w = ψ w := fun w => by
      refine Finsupp.induction_linear w (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => ?_
      have hsingle : Finsupp.single τ r = r • simplexChain S τ := by
        simp [simplexChain, Finsupp.smul_single]
      rw [hsingle, map_smul, map_smul, kronecker_simplexChain, smul_eq_mul, mul_comm]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (funext fun σ => ?_)⟩
    change coboundary S k β σ = α.1 σ
    rw [← kronecker_simplexChain S (k + 1) (coboundary S k β) σ, kronecker_coboundary, hψ]
    have hmem : boundary S k (simplexChain S σ) ∈ LinearMap.range (boundary S k) := ⟨_, rfl⟩
    change ψ₀ (Submodule.projectionOnto _ _ hK (boundary S k (simplexChain S σ))) = _
    rw [Submodule.projectionOnto_apply_of_mem_left hK hmem]
    have hq : (LinearMap.quotKerEquivRange (boundary S k)).symm ⟨boundary S k (simplexChain S σ), hmem⟩ =
        Submodule.Quotient.mk (simplexChain S σ) := by
      apply (LinearMap.quotKerEquivRange (boundary S k)).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    simp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply,
      f, kronecker_simplexChain]

/-- Universal Coefficient injectivity on relative mod-2 cohomology: if `⟨x, z⟩ = 0` for all
`z ∈ H_n(S, A; 𝔽₂)`, then `x = 0`. -/
theorem relKronecker_injective (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Function.Injective (relKronecker S A n) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun α hα => ?_) hx
  have hvan : ∀ z : relCycles S A n, kronecker S n α.1 z.1 = 0 := fun z =>
    LinearMap.congr_fun hα (relHomologyMk S A n z)
  cases n with
  | zero =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change α = 0; refine Subtype.ext (funext fun σ => ?_)
    simpa [kronecker_simplexChain] using hvan ⟨simplexChain S σ, trivial⟩
  | succ k =>
    let q : Mod2Chain S k →ₗ[ZMod 2] (Mod2Chain S k ⧸ subcomplexChains S A k) :=
      (subcomplexChains S A k).mkQ
    let dbar : Mod2Chain S (k + 1) →ₗ[ZMod 2] (Mod2Chain S k ⧸ subcomplexChains S A k) :=
      q.comp (boundary S k)
    let f : Mod2Chain S (k + 1) →ₗ[ZMod 2] ZMod 2 := kronecker S (k + 1) α.1
    have hker : LinearMap.ker dbar ≤ LinearMap.ker f := fun z hz =>
      hvan ⟨z, (Submodule.Quotient.mk_eq_zero (subcomplexChains S A k)).mp hz⟩
    let ψ₀ : LinearMap.range dbar →ₗ[ZMod 2] ZMod 2 :=
      (Submodule.liftQ (LinearMap.ker dbar) f hker).comp
        (LinearMap.quotKerEquivRange dbar).symm.toLinearMap
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range dbar)
    let ψ : (Mod2Chain S k ⧸ subcomplexChains S A k) →ₗ[ZMod 2] ZMod 2 :=
      ψ₀.comp (Submodule.projectionOnto _ _ hK)
    let β : Mod2Cochain S k := fun τ => ψ (q (simplexChain S τ))
    have hψ : ∀ w : Mod2Chain S k, kronecker S k β w = ψ (q w) := fun w => by
      refine Finsupp.induction_linear w (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => ?_
      have hsingle : Finsupp.single τ r = r • simplexChain S τ := by
        simp [simplexChain, Finsupp.smul_single]
      rw [hsingle, map_smul, map_smul, map_smul, kronecker_simplexChain, smul_eq_mul, mul_comm]
    have hβ_rel : β ∈ relCochains S A k := by
      change cochainMap A.ι k β = 0; funext τ
      have hmem : simplexChain S (A.ι.app (op ⦋k⦌) τ) ∈ subcomplexChains S A k :=
        ⟨simplexChain (A : SSet.{0}) τ, by simp [simplexChain]⟩
      change ψ (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β, hβ_rel⟩, Subtype.ext (funext fun σ => ?_)⟩
    change coboundary S k β σ = α.1 σ
    rw [← kronecker_simplexChain S (k + 1) (coboundary S k β) σ, kronecker_coboundary, hψ]
    have hmem : dbar (simplexChain S σ) ∈ LinearMap.range dbar := ⟨_, rfl⟩
    change ψ₀ (Submodule.projectionOnto _ _ hK (dbar (simplexChain S σ))) = _
    rw [Submodule.projectionOnto_apply_of_mem_left hK hmem]
    have hq : (LinearMap.quotKerEquivRange dbar).symm ⟨dbar (simplexChain S σ), hmem⟩ =
        Submodule.Quotient.mk (simplexChain S σ) := by
      apply (LinearMap.quotKerEquivRange dbar).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    simp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply,
      f, kronecker_simplexChain]

/-! ### 3. `ℤ`-Graded Mod-2 Singular Homology -/

/-- `ℤ`-graded mod-2 singular homology: equals `H_n(X; 𝔽₂)` for `m = n ≥ 0` and `0` (`PUnit`)
for `m < 0`. This avoids `ℕ`-subtraction degeneracies when `k > d`. -/
def ZHomology (X : Type) [TopologicalSpace X] (m : ℤ) : Type :=
  match m with
  | Int.ofNat n => topHomology X n
  | Int.negSucc _ => PUnit

noncomputable instance (X : Type) [TopologicalSpace X] (m : ℤ) : AddCommGroup (ZHomology X m) :=
  match m with
  | Int.ofNat n => inferInstanceAs (AddCommGroup (topHomology X n))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)
noncomputable instance (X : Type) [TopologicalSpace X] (m : ℤ) : Module (ZMod 2) (ZHomology X m) :=
  match m with
  | Int.ofNat n => inferInstanceAs (Module (ZMod 2) (topHomology X n))
  | Int.negSucc _ => inferInstanceAs (Module (ZMod 2) PUnit)

/-- Functorial pushforward on `ℤ`-graded homology. -/
noncomputable def zHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℤ) : ZHomology X m →ₗ[ZMod 2] ZHomology Y m :=
  match m with
  | Int.ofNat n => homologyMap (topSSetMap f) n
  | Int.negSucc _ => 0

/-- Identification `ZHomology X (n : ℤ) ≃ₗ[ZMod 2] topHomology X n` for nonnegative degrees. -/
noncomputable def zHomologyOfNatEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZHomology X (n : ℤ) ≃ₗ[ZMod 2] topHomology X n :=
  LinearEquiv.refl (ZMod 2) _

lemma zHomologyNeg_subsingleton (X : Type) [TopologicalSpace X] (n : ℕ) :
    Subsingleton (ZHomology X (Int.negSucc n)) :=
  inferInstanceAs (Subsingleton PUnit)

/-! ### 4. Compactly Supported Mod-2 Cohomology `CompactCohomology U k` -/

/-- Compact subsets contained in a set `U : Set M`, ordered by inclusion. -/
abbrev CompactIn {M : Type} [TopologicalSpace M] (U : Set M) : Type :=
  { K : Set M // IsCompact K ∧ K ⊆ U }

instance {M : Type} [TopologicalSpace M] (U : Set M) : SemilatticeSup (CompactIn U) where
  sup K₁ K₂ := ⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, Set.union_subset K₁.2.2 K₂.2.2⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂

instance {M : Type} [TopologicalSpace M] (U : Set M) : OrderBot (CompactIn U) where
  bot := ⟨∅, isCompact_empty, Set.empty_subset U⟩
  bot_le _ := Set.empty_subset _
instance {M : Type} [TopologicalSpace M] (U : Set M) : Nonempty (CompactIn U) := ⟨⊥⟩
noncomputable instance {M : Type} [TopologicalSpace M] (U : Set M) : DecidableEq (CompactIn U) :=
  Classical.decEq _

/-- Complement `U \ K` viewed as a subset of the subtype `U`. -/
def uCompl {M : Type} [TopologicalSpace M] (U : Set M) (K : CompactIn U) : Set U :=
  Subtype.val ⁻¹' K.1ᶜ

lemma uCompl_mapsTo {M : Type} [TopologicalSpace M] (U : Set M) {K₁ K₂ : CompactIn U}
    (h : K₁ ≤ K₂) : Set.MapsTo (ContinuousMap.id U) (uCompl U K₂) (uCompl U K₁) :=
  fun _ hx hK => hx (h hK)

/-- Directed transition map `H^k(U, U \ K₁) →ₗ H^k(U, U \ K₂)` for `K₁ ≤ K₂`. -/
noncomputable def compactRes {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ)
    (K₁ K₂ : CompactIn U) (h : K₁ ≤ K₂) :
    topRelCohomology U (uCompl U K₁) k →ₗ[ZMod 2] topRelCohomology U (uCompl U K₂) k :=
  topRelCohomologyMap (ContinuousMap.id U) (uCompl_mapsTo U h) k

/-- Compactly supported mod-2 cohomology `H^k_c(U; 𝔽₂)` defined as the directed colimit over
compact `K ⊆ U` of `H^k(U, U \ K; 𝔽₂)`. -/
noncomputable abbrev CompactCohomology {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ) : Type :=
  Module.DirectLimit (fun K : CompactIn U => topRelCohomology U (uCompl U K) k) (compactRes U k)

/-- Canonical map `H^k(U, U \ K; 𝔽₂) →ₗ H^k_c(U; 𝔽₂)` into the directed colimit. -/
noncomputable def compactCohomologyOf {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ)
    (K : CompactIn U) :
    topRelCohomology U (uCompl U K) k →ₗ[ZMod 2] CompactCohomology U k :=
  Module.DirectLimit.of (ZMod 2) (CompactIn U)
    (fun K : CompactIn U => topRelCohomology U (uCompl U K) k) (compactRes U k) K

/-- Universal property lift out of `CompactCohomology U k`. -/
noncomputable def compactCohomologyLift {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ)
    {P : Type} [AddCommGroup P] [Module (ZMod 2) P]
    (g : ∀ K : CompactIn U, topRelCohomology U (uCompl U K) k →ₗ[ZMod 2] P)
    (hg : ∀ K₁ K₂ (h : K₁ ≤ K₂) x, g K₂ (compactRes U k K₁ K₂ h x) = g K₁ x) :
    CompactCohomology U k →ₗ[ZMod 2] P :=
  Module.DirectLimit.lift (ZMod 2) (CompactIn U)
    (fun K : CompactIn U => topRelCohomology U (uCompl U K) k) (compactRes U k) g hg

/-- For a compact space `M`, `Set.univ` is the top element of `CompactIn Set.univ`. -/
def univCompact (M : Type) [TopologicalSpace M] [CompactSpace M] : CompactIn (Set.univ : Set M) :=
  ⟨Set.univ, isCompact_univ, Set.Subset.rfl⟩

/-- For compact `M`, compactly supported cohomology `H^k_c(M; 𝔽₂)` is canonically isomorphic
to ordinary mod-2 cohomology `H^k(M; 𝔽₂)`. -/
noncomputable def compactCohomologyUnivEquiv (M : Type) [TopologicalSpace M] [CompactSpace M]
    (k : ℕ) : CompactCohomology (Set.univ : Set M) k ≃ₗ[ZMod 2] topCohomology M k := by
  let topK : CompactIn (Set.univ : Set M) := univCompact M
  have hle : ∀ K : CompactIn (Set.univ : Set M), K ≤ topK := fun _ _ _ => trivial
  let eLim : CompactCohomology (Set.univ : Set M) k ≃ₗ[ZMod 2]
      topRelCohomology (Set.univ : Set M) (uCompl Set.univ topK) k :=
    LinearEquiv.ofLinearMap
      (compactCohomologyLift Set.univ k (fun K => compactRes Set.univ k K topK (hle K))
        fun K₁ K₂ h x => by
          change topRelCohomologyMap _ _ k (topRelCohomologyMap _ _ k x) = _
          rw [← topRelCohomologyMap_comp]; rfl)
      (compactCohomologyOf Set.univ k topK)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, compactCohomologyLift,
          compactCohomologyOf, Module.DirectLimit.lift_of]
        exact topRelCohomologyMap_id _ _ k x)
      (Module.DirectLimit.hom_ext fun K => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, compactCohomologyLift,
          compactCohomologyOf, Module.DirectLimit.lift_of]
        exact Module.DirectLimit.of_f)
  have huEmpty : uCompl (Set.univ : Set M) topK = ∅ := by
    ext x; simp [uCompl, topK, univCompact]
  let eEmpty : topRelCohomology (Set.univ : Set M) (uCompl Set.univ topK) k ≃ₗ[ZMod 2]
      topCohomology (Set.univ : Set M) k :=
    (huEmpty.symm ▸ topRelCohomologyEmptyEquiv (Set.univ : Set M) k)
  exact eLim.trans (eEmpty.trans (topCohomologyEquivOfHomeomorph (Homeomorph.Set.univ M) k))

/-! ### 5. Local Orientation Systems and the Cap-Product Duality Map -/

/-- Inclusion `U ↪ V` for `U ⊆ V`. -/
def openIncl {M : Type} [TopologicalSpace M] {U V : Set M} (hUV : U ⊆ V) : C(U, V) :=
  ⟨fun x => ⟨x.1, hUV x.2⟩, continuous_subtype_val.subtype_mk _⟩

lemma uCompl_openIncl_mapsTo {M : Type} [TopologicalSpace M] {U V : Set M} (hUV : U ⊆ V)
    (K : CompactIn U) :
    Set.MapsTo (openIncl hUV) (uCompl U K) (uCompl V ⟨K.1, K.2.1, K.2.2.trans hUV⟩) :=
  fun _ hx => hx

/-- Compatible family of local mod-2 fundamental classes `μ_{U, K} ∈ H_d(U, U \ K; 𝔽₂)` for
open `U ⊆ M` and compact `K ⊆ U`. -/
structure Mod2OrientationSystem (M : Type) [TopologicalSpace M] (d : ℕ) where
  fundClass : ∀ (U : Set M), IsOpen U → ∀ (K : CompactIn U),
    topRelHomology U (uCompl U K) d
  compat_compact : ∀ (U : Set M) (hU : IsOpen U) (K₁ K₂ : CompactIn U) (h : K₁ ≤ K₂),
    topRelHomologyMap (ContinuousMap.id U) (uCompl_mapsTo U h) d (fundClass U hU K₂) =
      fundClass U hU K₁
  compat_open : ∀ (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (K : CompactIn U),
    topRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d (fundClass U hU K) =
      fundClass V hV ⟨K.1, K.2.1, K.2.2.trans hUV⟩
  fundClass_singleton_ne_zero : ∀ (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U),
    fundClass U hU ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩ ≠ 0

/-- Global fundamental class `[M] ∈ H_d(M; 𝔽₂)` extracted from an orientation system on
compact `M`. -/
noncomputable def globalFundClass {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) : topHomology M d :=
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by
    ext x; simp [uCompl, univCompact]
  topHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) d
    (topRelHomologyEmptyEquiv (Set.univ : Set M) d
      (huEmpty ▸ O.fundClass Set.univ isOpen_univ (univCompact M)))

/-- The cap-product duality map `D_U^k : H^k_c(U; 𝔽₂) →ₗ H_{d - k}(U; 𝔽₂)` sending
`[α ∈ H^k(U, U \ K)]` to `μ_{U, K} ∩ α` for `k ≤ d` and `0` for `k > d`. -/
noncomputable def dualityMap {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) (U : Set M) (hU : IsOpen U) (k : ℕ) :
    CompactCohomology U k →ₗ[ZMod 2] ZHomology U ((d : ℤ) - k) :=
  if hk : k ≤ d then
    let hInt : ((d : ℤ) - k) = ((d - k : ℕ) : ℤ) := by omega
    let eDeg : ZHomology U ((d : ℤ) - k) ≃ₗ[ZMod 2] topHomology U (d - k) :=
      hInt.symm ▸ zHomologyOfNatEquiv U (d - k)
    eDeg.symm.toLinearMap.comp <|
      compactCohomologyLift U k
        (fun K => relCapRel (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
            (Nat.sub_add_cancel hk).symm (O.fundClass U hU K)))
        (fun K₁ K₂ h α => by
          have hnat := topRelCapRel_natural (ContinuousMap.id U) (uCompl_mapsTo U h)
            (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K₂))
              (Nat.sub_add_cancel hk).symm (O.fundClass U hU K₂)) α
          have hid : homologyMap (topSSetMap (ContinuousMap.id U)) (d - k) = LinearMap.id :=
            LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
              change homologyMk _ _ _ = homologyMk _ _ z; congr 1; apply Subtype.ext
              have hid' : topSSetMap (ContinuousMap.id U) = 𝟙 (topSSet U) := TopCat.toSSet.map_id _
              change chainMap (topSSetMap (ContinuousMap.id U)) (d - k) z.1 = z.1
              rw [hid', chainMap_id]
          rw [hid, LinearMap.id_apply] at hnat
          dsimp only [compactRes]; rw [hnat]; congr 1
          have hcast : ∀ (m : ℕ) (heq : d = m) (z : topRelHomology U (uCompl U K₂) d),
              topRelHomologyMap (ContinuousMap.id U) (uCompl_mapsTo U h) m
                (relHomologyCast _ _ heq z) =
              relHomologyCast _ _ heq
                (topRelHomologyMap (ContinuousMap.id U) (uCompl_mapsTo U h) d z) := by
            rintro _ rfl z; rfl
          rw [hcast _ _ _, O.compat_compact U hU K₁ K₂ h])
  else 0

/-- On the empty open set `U = ∅`, `dualityMap` is unconditionally bijective for every `k`. -/
theorem dualityMap_empty_bijective {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) (k : ℕ) :
    Function.Bijective (dualityMap O ∅ isOpen_empty k) := by
  have hdom : Subsingleton (CompactCohomology (∅ : Set M) k) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨K₁, α₁, rfl⟩ := Module.DirectLimit.exists_of x
    obtain ⟨K₂, α₂, rfl⟩ := Module.DirectLimit.exists_of y
    have hsub : ∀ K : CompactIn (∅ : Set M),
        Subsingleton (topRelCohomology (∅ : Set M) (uCompl ∅ K) k) :=
      fun K => ⟨fun a b => Quotient.inductionOn' a fun a => Quotient.inductionOn' b fun b => by
        congr 1; apply Subtype.ext; funext σ
        exfalso; exact ((TopCat.of (∅ : Set M)).toSSetObjEquiv (.op ⦋k⦌) σ
          (stdSimplexZeroVertex k)).2⟩
    have hK : K₁ = K₂ := Subtype.ext (le_antisymm (K₁.2.2.trans (Set.empty_subset _))
      (K₂.2.2.trans (Set.empty_subset _)))
    subst hK; rw [Subsingleton.elim α₁ α₂]
  have hcod : Subsingleton (ZHomology (∅ : Set M) ((d : ℤ) - k)) := by
    cases h : ((d : ℤ) - k) with
    | ofNat n =>
      refine ⟨fun x y => Quotient.inductionOn' x fun x => Quotient.inductionOn' y fun y => ?_⟩
      congr 1; apply Subtype.ext; ext σ
      exfalso; exact ((TopCat.of (∅ : Set M)).toSSetObjEquiv (.op ⦋n⦌) σ
        (stdSimplexZeroVertex n)).2
    | negSucc n => exact zHomologyNeg_subsingleton _ n
  exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
