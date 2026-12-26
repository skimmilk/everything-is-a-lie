/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Singular Cochains, Singular Cohomology, and Homotopy Invariance

This module constructs singular cochains and singular cohomology `H^n(X; R)` (and in
particular mod-2 singular cohomology `H^n(X; ZMod 2)`) directly by dualizing Mathlib's
singular chain complex functor `AlgebraicTopology.singularChainComplexFunctor`.

## Main Definitions and Theorems

1. **Cochain complex and cohomology functors:** `singularChainComplex`, `dualFunctor`,
   `singularCochainComplexFunctor : TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{w} R) ℕ`,
   `singularCohomologyFunctor : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{w} R`, and their mod-2
   specializations `mod2SingularCochainComplex` and `mod2SingularCohomology`.
2. **Simplex-function description of cochains:** `cochainEquiv` identifies `C^n(X; R)`
   linearly with functions `(TopCat.toSSet.obj X) _⦋n⦌ → R`, matching coboundary
   (`cochainEquiv_d`, `cochainEquiv_d_mod2`) and pullback (`cochainEquiv_map`).
3. **Homotopy invariance:** `singularCochainHomotopy`,
   `singularCohomology_map_eq_of_homotopy`, and `singularCohomologyIsoOfHomotopyEquiv`,
   reusing Mathlib's `TopCat.Homotopy.singularChainComplexFunctorObjMap`.
4. **Totally disconnected spaces, `PUnit`, and `Bool`:**
   `isZero_singularCohomology_of_totallyDisconnectedSpace`,
   `singularCohomologyZeroEquivOfTotallyDisconnectedSpace`, `mod2CohomologyPUnitZeroEquiv`,
   `mod2CohomologyPUnit_subsingleton`, and `mod2CohomologyBoolZeroEquiv`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe w

/-! ### 1. Singular Cochain Complex and Cohomology Functors -/

/-- Mathlib's singular chain complex functor with coefficients in a commutative ring `R`. -/
noncomputable abbrev singularChainComplex (R : Type w) [CommRing R] :
    TopCat.{w} ⥤ ChainComplex (ModuleCat.{w} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{w} R)).obj (ModuleCat.of R R)

/-- Contravariant `R`-linear dual functor `M ↦ Hom_R(M, R)` on `ModuleCat.{w} R`. -/
noncomputable abbrev dualFunctor (R : Type w) [CommRing R] :
    (ModuleCat.{w} R)ᵒᵖ ⥤ ModuleCat.{w} R :=
  (linearYoneda R (ModuleCat.{w} R)).obj (ModuleCat.of R R)

/-- Singular cochain complex functor `X ↦ Hom_R(C_*(X; R), R)`. -/
noncomputable def singularCochainComplexFunctor (R : Type w) [CommRing R] :
    TopCat.{w}ᵒᵖ ⥤ CochainComplex (ModuleCat.{w} R) ℕ :=
  (singularChainComplex R).op ⋙
    HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ) ⋙
    (dualFunctor R).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Singular cohomology functor `H^n(-; R) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{w} R`. -/
noncomputable def singularCohomologyFunctor (R : Type w) [CommRing R] (n : ℕ) :
    TopCat.{w}ᵒᵖ ⥤ ModuleCat.{w} R :=
  singularCochainComplexFunctor R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) n

/-- Mod-2 singular cochain complex functor on `TopCat.{0}`. -/
noncomputable abbrev mod2SingularCochainComplex :
    TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularCochainComplexFunctor (ZMod 2)

/-- Mod-2 singular cohomology functor `H^n(-; ZMod 2)` on `TopCat.{0}`. -/
noncomputable abbrev mod2SingularCohomology (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2) :=
  singularCohomologyFunctor (ZMod 2) n

/-! ### 2. Concrete Simplex-Function Equivalence for Cochains -/

/-- Underlying `ModuleCat` morphism of a singular `n`-cochain. -/
noncomputable abbrev cochainToHom {X : TopCat.{w}} {R : Type w} [CommRing R] {n : ℕ}
    (c : ((singularCochainComplexFunctor R).obj (op X)).X n) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R :=
  c

/-- Evaluate a singular `n`-cochain on a singular `n`-simplex `σ : (TopCat.toSSet.obj X) _⦋n⦌`. -/
noncomputable def cochainEval (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ((singularCochainComplexFunctor R).obj (op X)).X n →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋n⦌ → R) where
  toFun c σ := ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainToHom c) 1
  map_add' c₁ c₂ := by
    funext σ
    let h₁ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := c₁
    let h₂ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := c₂
    change ((TopCat.toSSet.obj X).ιChainComplex σ ≫ (h₁ + h₂)) (1 : R) = _
    rw [Preadditive.comp_add]
    rfl
  map_smul' r c := by
    funext σ
    let h : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := c
    change ((TopCat.toSSet.obj X).ιChainComplex σ ≫ (r • h)) (1 : R) = _
    rw [Linear.comp_smul]
    rfl

/-- Construct a singular `n`-cochain from a function on singular `n`-simplices. -/
noncomputable def cochainOfFun (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n⦌ → R) →ₗ[R]
      ((singularCochainComplexFunctor R).obj (op X)).X n where
  toFun φ :=
    Sigma.desc fun σ : (TopCat.toSSet.obj X) _⦋n⦌ =>
      ModuleCat.ofHom (LinearMap.smulRight (LinearMap.id (R := R)) (φ σ))
  map_add' φ₁ φ₂ := by
    let g₁ : (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) ⟶ ModuleCat.of R R :=
      Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ₁ σ))
    let g₂ : (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) ⟶ ModuleCat.of R R :=
      Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ₂ σ))
    change (Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id ((φ₁ + φ₂) σ))) =
      g₁ + g₂
    apply Limits.Sigma.hom_ext
    intro σ
    rw [Preadditive.comp_add, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
    apply ModuleCat.hom_ext
    ext
    simp
  map_smul' r φ := by
    let g : (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) ⟶ ModuleCat.of R R :=
      Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ σ))
    change (Sigma.desc fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id ((r • φ) σ))) =
      r • g
    apply Limits.Sigma.hom_ext
    intro σ
    rw [Linear.comp_smul, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
    apply ModuleCat.hom_ext
    ext
    simp

/-- Canonical `R`-linear equivalence between singular `n`-cochains and functions on
`(TopCat.toSSet.obj X) _⦋n⦌`. -/
noncomputable def cochainEquiv (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ) :
    ((singularCochainComplexFunctor R).obj (op X)).X n ≃ₗ[R]
      ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
  LinearEquiv.ofLinearMap (cochainEval X R n) (cochainOfFun X R n)
    (by
      apply LinearMap.ext; intro φ; funext σ
      change (Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) σ ≫
        Sigma.desc fun τ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ τ))) (1 : R) =
        φ σ
      rw [Limits.Sigma.ι_desc]
      simp)
    (by
      apply LinearMap.ext; intro c
      let h : (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) ⟶ ModuleCat.of R R := c
      change (Sigma.desc fun σ =>
        ModuleCat.ofHom (LinearMap.smulRight LinearMap.id
          ((Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) σ ≫ h) 1))) = h
      apply Limits.Sigma.hom_ext
      intro σ
      rw [Limits.Sigma.ι_desc]
      apply ModuleCat.hom_ext
      ext
      simp)

@[simp]
lemma cochainEquiv_apply (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ)
    (c : ((singularCochainComplexFunctor R).obj (op X)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEquiv X R n c σ =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainToHom c) (1 : R) :=
  rfl

/-- Under `cochainEquiv`, the singular coboundary is the alternating face sum
`∑ i : Fin (n + 2), (-1)^i * c (δ_i σ)`. -/
theorem cochainEquiv_d (X : TopCat.{w}) (R : Type w) [CommRing R] (n : ℕ)
    (c : ((singularCochainComplexFunctor R).obj (op X)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    cochainEquiv X R (n + 1)
        (((singularCochainComplexFunctor R).obj (op X)).d n (n + 1) c) σ =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val *
        cochainEquiv X R n c ((TopCat.toSSet.obj X).δ i σ) := by
  let h : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := c
  change ((TopCat.toSSet.obj X).ιChainComplex σ ≫
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d (n + 1) n ≫ h)) (1 : R) = _
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- Under `cochainEquiv`, mod-2 singular coboundary has no signs. -/
theorem cochainEquiv_d_mod2 (X : TopCat.{0}) (n : ℕ)
    (c : (mod2SingularCochainComplex.obj (op X)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    cochainEquiv X (ZMod 2) (n + 1)
        ((mod2SingularCochainComplex.obj (op X)).d n (n + 1) c) σ =
      ∑ i : Fin (n + 2), cochainEquiv X (ZMod 2) n c ((TopCat.toSSet.obj X).δ i σ) := by
  rw [cochainEquiv_d]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow, one_mul]

/-- Under `cochainEquiv`, pullback along `f : X ⟶ Y` acts by precomposition with
`TopCat.toSSet.map f`. -/
theorem cochainEquiv_map {X Y : TopCat.{w}} (R : Type w) [CommRing R] (n : ℕ)
    (f : X ⟶ Y) (c : ((singularCochainComplexFunctor R).obj (op Y)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEquiv X R n (((singularCochainComplexFunctor R).map f.op).f n c) σ =
      cochainEquiv Y R n c ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) := by
  let h : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := c
  change ((TopCat.toSSet.obj X).ιChainComplex σ ≫
    ((SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n ≫ h)) (1 : R) = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

/-! ### 3. Homotopy Invariance via Mathlib's Chain Homotopy -/

/-- A homotopy `H : TopCat.Homotopy f g` induces a cochain homotopy between the
induced morphisms on singular cochain complexes, obtained directly by dualizing
Mathlib's `TopCat.Homotopy.singularChainComplexFunctorObjMap`. -/
noncomputable def singularCochainHomotopy (R : Type w) [CommRing R]
    {X Y : TopCat.{w}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    Homotopy ((singularCochainComplexFunctor R).map f.op)
      ((singularCochainComplexFunctor R).map g.op) :=
  (dualFunctor R).mapHomotopy (H.singularChainComplexFunctorObjMap (ModuleCat.of R R)).op

/-- Homotopic continuous maps induce identical morphisms on singular cohomology
`H^n(-; R)`. -/
theorem singularCohomology_map_eq_of_homotopy (R : Type w) [CommRing R] (n : ℕ)
    {X Y : TopCat.{w}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    (singularCohomologyFunctor R n).map f.op = (singularCohomologyFunctor R n).map g.op :=
  (singularCochainHomotopy R H).homologyMap_eq n

/-- `ContinuousMap.Homotopic` maps induce identical morphisms on singular cohomology. -/
theorem singularCohomology_map_eq_of_homotopic (R : Type w) [CommRing R] (n : ℕ)
    {X Y : TopCat.{w}} {f g : X ⟶ Y} (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyFunctor R n).map f.op = (singularCohomologyFunctor R n).map g.op :=
  h.elim (singularCohomology_map_eq_of_homotopy R n)

/-- A homotopy equivalence `e : ContinuousMap.HomotopyEquiv X Y` induces an isomorphism
on singular cohomology `H^n(Y; R) ≅ H^n(X; R)` in every degree `n`. -/
noncomputable def singularCohomologyIsoOfHomotopyEquiv (R : Type w) [CommRing R] (n : ℕ)
    {X Y : TopCat.{w}} (e : ContinuousMap.HomotopyEquiv X Y) :
    (singularCohomologyFunctor R n).obj (op Y) ≅ (singularCohomologyFunctor R n).obj (op X) where
  hom := (singularCohomologyFunctor R n).map (TopCat.ofHom e.toFun).op
  inv := (singularCohomologyFunctor R n).map (TopCat.ofHom e.invFun).op
  hom_inv_id := by
    rw [← Functor.map_comp, ← op_comp]
    have hcomp : TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun =
        TopCat.ofHom (e.toFun.comp e.invFun) := rfl
    have heq := singularCohomology_map_eq_of_homotopic R n
      (f := TopCat.ofHom (e.toFun.comp e.invFun)) (g := 𝟙 Y) e.right_inv
    rw [hcomp, heq, op_id]
    exact (singularCohomologyFunctor R n).map_id (op Y)
  inv_hom_id := by
    rw [← Functor.map_comp, ← op_comp]
    have hcomp : TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun =
        TopCat.ofHom (e.invFun.comp e.toFun) := rfl
    have heq := singularCohomology_map_eq_of_homotopic R n
      (f := TopCat.ofHom (e.invFun.comp e.toFun)) (g := 𝟙 X) e.left_inv
    rw [hcomp, heq, op_id]
    exact (singularCohomologyFunctor R n).map_id (op X)

/-! ### 4. Totally Disconnected Spaces, `PUnit`, and `Bool` -/

/-- Dualizing Mathlib's `singularChainComplexFunctorIsoOfTotallyDisconnectedSpace` and
`ChainComplex.alternatingConstHomotopyEquiv` yields a cochain homotopy equivalence between
`C^*(X; R)` and a complex concentrated in degree `0`. -/
noncomputable def singularCochainHomotopyEquivSingleOfTotallyDisconnected
    (R : Type w) [CommRing R] (X : TopCat.{w}) [TotallyDisconnectedSpace X] :
    HomotopyEquiv ((singularCochainComplexFunctor R).obj (op X))
      (((dualFunctor R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ)).obj
          (op ((ChainComplex.single₀ (ModuleCat.{w} R)).obj
            (∐ fun _ : X => ModuleCat.of R R))))) :=
  let hChain : HomotopyEquiv ((singularChainComplex R).obj X)
      ((ChainComplex.single₀ (ModuleCat.{w} R)).obj (∐ fun _ : X => ModuleCat.of R R)) :=
    (HomotopyEquiv.ofIso
      (AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
        (ModuleCat.{w} R) (ModuleCat.of R R) X)).trans
      (ChainComplex.alternatingConstHomotopyEquiv _)
  let hOp : HomotopyEquiv
      ((HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ)).obj
        (op ((singularChainComplex R).obj X)))
      ((HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ)).obj
        (op ((ChainComplex.single₀ (ModuleCat.{w} R)).obj
          (∐ fun _ : X => ModuleCat.of R R)))) :=
    { hom := (HomologicalComplex.opFunctor _ _).map hChain.inv.op
      inv := (HomologicalComplex.opFunctor _ _).map hChain.hom.op
      homotopyHomInvId := by
        rw [← Functor.map_comp, ← op_comp]
        exact hChain.homotopyHomInvId.op
      homotopyInvHomId := by
        rw [← Functor.map_comp, ← op_comp]
        exact hChain.homotopyInvHomId.op }
  (dualFunctor R).mapHomotopyEquiv hOp

/-- All positive-degree singular cohomology groups of a totally disconnected space vanish. -/
theorem isZero_singularCohomology_of_totallyDisconnectedSpace
    (R : Type w) [CommRing R] (X : TopCat.{w}) [TotallyDisconnectedSpace X]
    {n : ℕ} (hn : n ≠ 0) :
    IsZero ((singularCohomologyFunctor R n).obj (op X)) := by
  let C0 := ((dualFunctor R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ)).obj
      (op ((ChainComplex.single₀ (ModuleCat.{w} R)).obj
        (∐ fun _ : X => ModuleCat.of R R))))
  have hiso : (singularCohomologyFunctor R n).obj (op X) ≅ C0.homology n :=
    (singularCochainHomotopyEquivSingleOfTotallyDisconnected R X).toHomologyIso n
  have hzero : IsZero (C0.X n) := by
    have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{w} R)).obj
        (∐ fun _ : X => ModuleCat.of R R)).X n) := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ m => exact Limits.isZero_zero _
    exact (dualFunctor R).map_isZero hz.op
  have hhom : C0.homology n ≅ C0.X n :=
    (ShortComplex.HomologyData.ofZeros (C0.sc n)
      (hzero.eq_of_tgt _ _) (hzero.eq_of_src _ _)).left.homologyIso
  exact IsZero.of_iso hzero (hiso ≪≫ hhom)

/-- Positive-degree mod-2 singular cohomology of `PUnit` is a `Subsingleton`. -/
theorem mod2CohomologyPUnit_subsingleton (n : ℕ) :
    Subsingleton ((mod2SingularCohomology (n + 1)).obj (op (TopCat.of PUnit))) := by
  have hz := isZero_singularCohomology_of_totallyDisconnectedSpace
    (ZMod 2) (TopCat.of PUnit) (Nat.succ_ne_zero n)
  have hid : 𝟙 ((mod2SingularCohomology (n + 1)).obj (op (TopCat.of PUnit))) = 0 :=
    hz.eq_of_src _ _
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := congrArg (fun f => f x) hid
  have hy : y = 0 := congrArg (fun f => f y) hid
  rw [hx, hy]

/-- For any totally disconnected space `X`, `H^0(X; R) ≃ₗ[R] (X → R)`. -/
noncomputable def singularCohomologyZeroEquivOfTotallyDisconnectedSpace
    (R : Type w) [CommRing R] (X : TopCat.{w}) [TotallyDisconnectedSpace X] :
    ((singularCohomologyFunctor R 0).obj (op X)) ≃ₗ[R] (X → R) := by
  let e := singularCochainHomotopyEquivSingleOfTotallyDisconnected R X
  let C0 := ((dualFunctor R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((HomologicalComplex.opFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ)).obj
      (op ((ChainComplex.single₀ (ModuleCat.{w} R)).obj
        (∐ fun _ : X => ModuleCat.of R R))))
  have h1 : (singularCohomologyFunctor R 0).obj (op X) ≅ C0.homology 0 := e.toHomologyIso 0
  have h2 : C0.homology 0 ≅ C0.X 0 :=
    (ShortComplex.HomologyData.ofZeros (C0.sc 0)
      (by
        change C0.d ((ComplexShape.up ℕ).prev 0) 0 = 0
        exact C0.shape _ _ (by simp))
      (by
        have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
          (ComplexShape.up ℕ).next_eq' rfl
        have hzero : IsZero (C0.X ((ComplexShape.up ℕ).next 0)) := by
          rw [hnext]
          exact (dualFunctor R).map_isZero (Limits.isZero_zero _).op
        exact hzero.eq_of_tgt _ _)).left.homologyIso
  let eCat : (singularCohomologyFunctor R 0).obj (op X) ≅
      ModuleCat.of R ((∐ fun _ : X => ModuleCat.of R R) ⟶ ModuleCat.of R R) :=
    h1 ≪≫ h2
  let eLin : ((singularCohomologyFunctor R 0).obj (op X)) ≃ₗ[R]
      ((∐ fun _ : X => ModuleCat.of R R) ⟶ ModuleCat.of R R) :=
    eCat.toLinearEquiv
  let eFun : ((∐ fun _ : X => ModuleCat.of R R) ⟶ ModuleCat.of R R) ≃ₗ[R] (X → R) :=
    LinearEquiv.ofLinearMap
      { toFun := fun φ x => (Sigma.ι (fun _ : X => ModuleCat.of R R) x ≫ φ) (1 : R)
        map_add' := fun φ₁ φ₂ => by funext x; rw [Preadditive.comp_add]; rfl
        map_smul' := fun r φ => by funext x; rw [Linear.comp_smul]; rfl }
      { toFun := fun f =>
          Sigma.desc fun x : X => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (f x))
        map_add' := fun f₁ f₂ => by
          apply Limits.Sigma.hom_ext; intro x
          rw [Preadditive.comp_add, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
          apply ModuleCat.hom_ext; ext; simp
        map_smul' := fun r f => by
          apply Limits.Sigma.hom_ext; intro x
          rw [Linear.comp_smul, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
          apply ModuleCat.hom_ext; ext; simp }
      (by
        apply LinearMap.ext; intro f; funext x
        change (Sigma.ι (fun _ : X => ModuleCat.of R R) x ≫
          Sigma.desc fun y => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (f y))) 1 = f x
        rw [Limits.Sigma.ι_desc]
        simp)
      (by
        apply LinearMap.ext; intro φ
        apply Limits.Sigma.hom_ext; intro x
        change Sigma.ι (fun _ : X => ModuleCat.of R R) x ≫
          Sigma.desc (fun y => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id
            ((Sigma.ι (fun _ : X => ModuleCat.of R R) y ≫ φ) 1))) =
          Sigma.ι (fun _ : X => ModuleCat.of R R) x ≫ φ
        rw [Limits.Sigma.ι_desc]
        apply ModuleCat.hom_ext
        ext
        simp)
  exact eLin.trans eFun

/-- `H^0(PUnit; ZMod 2) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def mod2CohomologyPUnitZeroEquiv :
    ((mod2SingularCohomology 0).obj (op (TopCat.of PUnit))) ≃ₗ[ZMod 2] ZMod 2 :=
  (singularCohomologyZeroEquivOfTotallyDisconnectedSpace (ZMod 2) (TopCat.of PUnit)).trans
    { toFun := fun f => f PUnit.unit
      invFun := fun r _ => r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext x; rfl
      right_inv := fun _ => rfl }

/-- `H^0(Bool; ZMod 2) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2`. -/
noncomputable def mod2CohomologyBoolZeroEquiv :
    ((mod2SingularCohomology 0).obj (op (TopCat.of Bool))) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (singularCohomologyZeroEquivOfTotallyDisconnectedSpace (ZMod 2) (TopCat.of Bool)).trans
    { toFun := fun f => (f false, f true)
      invFun := fun p b => if b then p.2 else p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }

end SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
