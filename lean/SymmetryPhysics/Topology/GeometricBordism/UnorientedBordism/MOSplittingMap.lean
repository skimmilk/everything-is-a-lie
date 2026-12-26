/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.MOCohomologyFreeAModule
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PTCollapseEvaluation
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.AbsoluteCohomologyMV
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Simplicial Splitting Map `MO(k, N) → ∏ K(ℤ/2, k + |ν|)` and Stiefel–Whitney Numbers

Assembles the pointed simplicial splitting map from `Sing(MO(k, N))` into the finite product of
Eilenberg–MacLane Kan complexes indexed by non-dyadic monomials `ν` of degree `≤ M`, and links its
effect on cohomology and homotopy groups to `moBasisClass` and Stiefel–Whitney numbers:

1. **Fundamental class and pointed splitting map (`emFundRelClass`, `moComponentMap`,
   `moSplittingTarget`, `moSplittingTargetIsLimit`, `moSplittingTarget_kanPiEquiv`,
   `moSplittingMap`):** represents each non-dyadic basis class `moBasisClass k N ν` as a pointed
   simplicial map `topSSet (MO k N) ⟶ K(ℤ/2, k + |ν|)` and assembles the finite-product Kan
   complex `moSplittingTarget k M` and pointed map `moSplittingMap k N M`.
2. **Cohomology recovery (`moSplittingMap_pullback_emFundRelClass`,
   `moSplittingMap_pullback_emFundAbsClass`):** for every `ν : NonDyadicMonoLe M`, pulling back
   the fundamental class `ι_{k + |ν|}` along `moSplittingMap k N M ≫ moSplittingProj k M ν`
   recovers `moBasisClass k N ν.1`.
3. **Pontryagin–Thom collapse and Stiefel–Whitney numbers
   (`ptSphereCollapse_moSplitting_eval_eq_sum_swNumber`,
   `ptSphereCollapse_moSplitting_nullhomotopic_of_swNumber_zero`,
   `ptSphereCollapse_moSplitting_kanPi_eq_one_of_swNumber_zero`):** for any closed smooth
   `n`-manifold `M_man` embedded in `ℝ^{n+k}` (`n + k ≤ N`, `0 < n + k`), evaluating the
   `ν`-component (`|ν| = n`) of `moSplittingMap ∘ c_M` on `[S^{n+k}]` equals an explicit
   `𝔽₂`-linear combination of Stiefel–Whitney numbers of `M_man`. Consequently, if all
   Stiefel–Whitney numbers of `M_man` vanish, then every `|ν| = n` component is pointed
   simplicially nullhomotopic and `(moSplittingMap ∘ c_M)_*` is trivial on `π_{n+k}` of the
   entire product `moSplittingTarget k M`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology
open scoped Manifold ContDiff BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalBundleWhitney
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.WuTheorem

/-! ### 1. Pointed Singular Simplices and Fundamental Class of `K(ℤ/2, m)` -/

/-- The `0`-simplex of `topSSet X` determined by a point `x₀ : X`. -/
def topSSetPoint {X : Type} [TopologicalSpace X] (x₀ : X) : (topSSet X) _⦋0⦌ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => x₀, continuous_const⟩

lemma topSSetMap_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (topSSetMap f).app (op ⦋0⦌) (topSSetPoint x₀) = topSSetPoint (f x₀) := by
  apply ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).injective; ext t; rfl

lemma subspaceSubcomplex_singleton_eq_ofSimplex {X : Type} [TopologicalSpace X] (x₀ : X) :
    subspaceSubcomplex X ({x₀} : Set X) = SSet.Subcomplex.ofSimplex (topSSetPoint x₀) := by
  apply CategoryTheory.Subfunctor.ext; funext n
  rcases n with ⟨⟨d⟩⟩
  ext σ; rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨fun hσ => ⟨⦋d⦌.const ⦋0⦌ 0, ((TopCat.of X).toSSetObjEquiv (op ⦋d⦌)).injective <|
    by ext t; exact (Set.mem_singleton_iff.mp (hσ ⟨t, rfl⟩)).symm⟩, ?_⟩
  rintro ⟨φ, rfl⟩ _ ⟨t, rfl⟩; exact Set.mem_singleton_iff.mpr rfl

private lemma ofSimplex_comp_id_eq_const {S : SSet.{0}} (x₀ : S _⦋0⦌) :
    (SSet.Subcomplex.ofSimplex x₀).ι ≫ 𝟙 S = SSet.const x₀ := by
  ext ⟨⟨d⟩⟩ ⟨σ, hσ⟩
  obtain ⟨φ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).mp hσ
  have hφ : φ = ⦋d⦌.const ⦋0⦌ 0 := by
    ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom i).2)
  subst hφ; rfl

/-- Fundamental relative mod-2 cohomology class `ι_m ∈ H^m(K(ℤ/2, m), *; 𝔽₂)`. -/
def emFundRelClass (m : ℕ) :
    RelCohomology (simplicialEM (ZMod 2) m)
      (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) m)) m :=
  let α := simplicialEMHomEquivCocycles (ZMod 2) (simplicialEM (ZMod 2) m) m (𝟙 _)
  relCohomologyMk (simplicialEM (ZMod 2) m) (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) m)) m
    ⟨α.1,
      (relCochains_mem_iff _ _ _).mpr fun σ hσ =>
        congrFun ((simplicialEMHomEquivCocycles_comp_eq_zero_iff (ZMod 2)
          (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) m)) m (𝟙 _)).mp
          (ofSimplex_comp_id_eq_const (simplicialEMBase (ZMod 2) m))) ⟨σ, hσ⟩,
      by change Mod2CapProduct.coboundary _ m α.1 = 0; rw [← coboundary_zmod2_eq]; exact α.2⟩

/-- Fundamental absolute mod-2 cohomology class `ι_m ∈ H^m(K(ℤ/2, m); 𝔽₂)`. -/
def emFundAbsClass (m : ℕ) : Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) m) m :=
  relToAbs (simplicialEM (ZMod 2) m) (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) m)) m (emFundRelClass m)

/-! ### 2. Pointed Component Maps and Finite-Product Splitting Map -/

/-- Pointed simplicial map `Sing(MO(k, N)) ⟶ K(ℤ/2, k + |ν|)` representing `moBasisClass k N ν`. -/
def moComponentMap (k N : ℕ) (ν : NonDyadicIdx →₀ ℕ) :
    topSSet (MO k N) ⟶ simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν) :=
  let rep := Quotient.out (moBasisClass k N ν)
  representingMap (topSSet (MO k N)) ⟨rep.1, rep.2.2⟩

lemma moComponentMap_cocycles (k N : ℕ) (ν : NonDyadicIdx →₀ ℕ) :
    (simplicialEMHomEquivCocycles (ZMod 2) (topSSet (MO k N)) (k + nonDyadicMonoDeg ν)
      (moComponentMap k N ν)).1 = (Quotient.out (moBasisClass k N ν)).1 := by
  dsimp only [moComponentMap, representingMap]; rw [AddEquiv.apply_symm_apply]; rfl

lemma moComponentMap_subcomplex_comm (k N : ℕ) (ν : NonDyadicIdx →₀ ℕ) :
    (subspaceSubcomplex (MO k N) {moBasePoint k N}).ι ≫ moComponentMap k N ν =
      SSet.const (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν)) := by
  rw [simplicialEMHomEquivCocycles_comp_eq_zero_iff]
  funext ⟨σ, hσ⟩
  change (simplicialEMHomEquivCocycles (ZMod 2) (topSSet (MO k N)) _ (moComponentMap k N ν)).1 σ = 0
  rw [moComponentMap_cocycles]
  exact (relCochains_mem_iff _ _ _).mp (Quotient.out (moBasisClass k N ν)).2.1 σ hσ

lemma moComponentMap_base (k N : ℕ) (ν : NonDyadicIdx →₀ ℕ) :
    (moComponentMap k N ν).app (op ⦋0⦌) (topSSetPoint (moBasePoint k N)) =
      simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν) := by
  have hmem : topSSetPoint (moBasePoint k N) ∈ (subspaceSubcomplex (MO k N) {moBasePoint k N}).obj (op ⦋0⦌) :=
    fun _ ⟨_, ht⟩ => Set.mem_singleton_iff.mpr ht.symm
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.app (op ⦋0⦌)) (moComponentMap_subcomplex_comm k N ν))
    ⟨topSSetPoint (moBasePoint k N), hmem⟩

/-- Finite-product simplicial set `∏_{ν : NonDyadicMonoLe M} K(ℤ/2, k + |ν|)`. -/
def moSplittingTarget (k M : ℕ) : SSet.{0} where
  obj n := ∀ ν : NonDyadicMonoLe M, (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)).obj n
  map φ := TypeCat.ofHom fun x ν => (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)).map φ (x ν)
  map_id n := by
    ext x ν
    exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)).map_id n) (x ν)
  map_comp φ ψ := by
    ext x ν
    exact ConcreteCategory.congr_hom ((simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)).map_comp φ ψ) (x ν)

/-- Basepoint `0`-simplex of `moSplittingTarget k M`. -/
def moSplittingTargetBase (k M : ℕ) : (moSplittingTarget k M) _⦋0⦌ :=
  fun ν => simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)

/-- Coordinate projection `moSplittingTarget k M ⟶ K(ℤ/2, k + |ν|)`. -/
def moSplittingProj (k M : ℕ) (ν : NonDyadicMonoLe M) :
    moSplittingTarget k M ⟶ simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1) where
  app _ := TypeCat.ofHom fun x => x ν
  naturality _ _ _ := rfl

lemma moSplittingProj_base (k M : ℕ) (ν : NonDyadicMonoLe M) :
    (moSplittingProj k M ν).app (op ⦋0⦌) (moSplittingTargetBase k M) =
      simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1) := rfl

/-- Universal categorical product property of `moSplittingTarget k M`. -/
def moSplittingTargetIsLimit (k M : ℕ) :
    Limits.IsLimit (Limits.Fan.mk (moSplittingTarget k M) (moSplittingProj k M)) :=
  Limits.Fan.IsLimit.mk (Limits.Fan.mk (moSplittingTarget k M) (moSplittingProj k M))
    (fun s => { app := fun n => TypeCat.ofHom fun x ν => (s.proj ν).app n x
                naturality := fun _ _ φ => by
                  ext x; funext ν; exact ConcreteCategory.congr_hom ((s.proj ν).naturality φ) x })
    (fun _ _ => rfl)
    (fun s m hm => by
      ext n x; funext ν
      exact congrArg (fun u => u.app n x) (hm ν))

/-- `moSplittingTarget k M` is a Kan complex. -/
instance instKanComplexMOSplittingTarget (k M : ℕ) : SSet.KanComplex (moSplittingTarget k M) := by
  rw [SSet.KanComplex.iff]
  intro m i f hf
  have hcomp : ∀ ν : NonDyadicMonoLe M, ∃ φ : Δ[m + 1] ⟶ simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1),
      ∀ j hj, SSet.stdSimplex.δ j ≫ φ = f j hj ≫ moSplittingProj k M ν := fun ν => by
    have hcompat : SSet.horn.IsCompatible (fun j hj => f j hj ≫ moSplittingProj k M ν) := by
      obtain _ | m := m; · simp
      rw [SSet.horn.isCompatible_iff]; intro j l hj hl hjl
      rw [← Category.assoc, ← Category.assoc, hf j l hj hl hjl]
    exact (SSet.KanComplex.iff (Z := simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))).mp
      inferInstance _ hcompat
  choose φ hφ using hcomp
  refine ⟨{ app := fun n => TypeCat.ofHom fun σ ν => (φ ν).app n σ
            naturality := fun _ _ g => by
              ext σ; funext ν; exact ConcreteCategory.congr_hom ((φ ν).naturality g) σ },
    fun j hj => by
      ext n σ; funext ν
      exact congrArg (fun u => u.app n σ) (hφ ν j hj)⟩

/-- Product splitting of simplicial homotopy groups:
`π_m(∏_ν K(ℤ/2, k + |ν|)) ≃ ∏_ν π_m(K(ℤ/2, k + |ν|))`. -/
def moSplittingTarget_kanPiEquiv (k M m : ℕ) :
    kanPi (moSplittingTarget k M) (moSplittingTargetBase k M) m ≃
      (∀ ν : NonDyadicMonoLe M,
        kanPi (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
          (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) m) where
  toFun a ν := kanPiMap (moSplittingProj k M ν) rfl m a
  invFun f :=
    let s : ∀ ν : NonDyadicMonoLe M, (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1)).PtSimplex m
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) :=
      fun ν => Classical.choose (Quot.exists_rep (f ν))
    kanPiMk
      { map := { app := fun n => TypeCat.ofHom fun σ ν => (s ν).map.app n σ
                 naturality := fun _ _ φ => by
                   ext σ; funext ν; exact ConcreteCategory.congr_hom ((s ν).map.naturality φ) σ }
        comm := by
          ext ⟨⟨d⟩⟩ ⟨σ, hσ⟩; funext ν
          exact congrArg (fun u => u.app (op ⦋d⦌) ⟨σ, hσ⟩) (s ν).comm }
  left_inv a := Quot.inductionOn a fun t => by
    have hH : ∀ ν : NonDyadicMonoLe M,
        Nonempty (SSet.RelativeMorphism.Homotopy
          (Classical.choose (Quot.exists_rep (kanPiMap (moSplittingProj k M ν) rfl m (kanPiMk t))))
          (ptSimplexMap (moSplittingProj k M ν) rfl t)) := fun ν => by
      have hrep := Classical.choose_spec
        (Quot.exists_rep (kanPiMap (moSplittingProj k M ν) rfl m (kanPiMk t)))
      have hcoh := congrArg
        (simplicialEM_relRepresentability (ZMod 2) Δ[m] ∂Δ[m] (k + nonDyadicMonoDeg ν.1)) hrep
      exact (relSimplicialHomotopic_simplicialEM_iff (ZMod 2) ∂Δ[m]
        (k + nonDyadicMonoDeg ν.1) _ _).mpr (by
          have h' := QuotientAddGroup.eq.mp hcoh; rwa [neg_add_eq_sub] at h')
    let H := fun ν => Nonempty.some (hH ν)
    exact SSet.RelativeMorphism.Homotopy.eq
      { h := { app := fun n => TypeCat.ofHom fun p ν => (H ν).h.app n p
               naturality := fun _ _ φ => by
                 ext p; funext ν; exact ConcreteCategory.congr_hom ((H ν).h.naturality φ) p }
        h₀ := by ext n σ; funext ν; exact congrArg (fun u => u.app n σ) (H ν).h₀
        h₁ := by ext n σ; funext ν; exact congrArg (fun u => u.app n σ) (H ν).h₁
        rel := by ext n p; funext ν; exact congrArg (fun u => u.app n p) (H ν).rel }
  right_inv f := funext fun ν =>
    (congrArg kanPiMk (SSet.RelativeMorphism.ext rfl)).trans
      (Classical.choose_spec (Quot.exists_rep (f ν)))

/-- **Simplicial Splitting Map `MO(k, N) → ∏_{ν : NonDyadicMonoLe M} K(ℤ/2, k + |ν|)`:**
pointed morphism assembling the non-dyadic basis representatives `moComponentMap k N ν`. -/
def moSplittingMap (k N M : ℕ) : topSSet (MO k N) ⟶ moSplittingTarget k M where
  app n := TypeCat.ofHom fun σ ν => (moComponentMap k N ν.1).app n σ
  naturality _ _ φ := by
    ext σ; funext ν; exact ConcreteCategory.congr_hom ((moComponentMap k N ν.1).naturality φ) σ

lemma moSplittingMap_comp_proj (k N M : ℕ) (ν : NonDyadicMonoLe M) :
    moSplittingMap k N M ≫ moSplittingProj k M ν = moComponentMap k N ν.1 := rfl

lemma moSplittingMap_base (k N M : ℕ) :
    (moSplittingMap k N M).app (op ⦋0⦌) (topSSetPoint (moBasePoint k N)) = moSplittingTargetBase k M :=
  funext fun ν => moComponentMap_base k N ν.1

/-! ### 3. Cohomology Pullback Recovery (`(proj_ν ∘ moSplittingMap)^*(ι_{k+|ν|}) = moBasisClass`) -/

lemma moSplittingMap_proj_mapsTo_base (k N M : ℕ) (ν : NonDyadicMonoLe M)
    (n : Opposite SimplexCategory) (σ : (topSSet (MO k N)).obj n)
    (hσ : σ ∈ (subspaceSubcomplex (MO k N) {moBasePoint k N}).obj n) :
    (moSplittingMap k N M ≫ moSplittingProj k M ν).app n σ ∈
      (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1))).obj n := by
  have h := congrArg (fun u : (subspaceSubcomplex (MO k N) {moBasePoint k N} : SSet.{0}) ⟶
      simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1) => u.app n ⟨σ, hσ⟩)
    (moComponentMap_subcomplex_comm k N ν.1)
  change ((subspaceSubcomplex (MO k N) {moBasePoint k N}).ι ≫ moComponentMap k N ν.1).app n ⟨σ, hσ⟩ ∈
    (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1))).obj n
  rw [h]; rcases n with ⟨⟨d⟩⟩; rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]; exact ⟨⦋d⦌.const ⦋0⦌ 0, rfl⟩

/-- **Cohomology Recovery (Relative):** for every `ν : NonDyadicMonoLe M`, pulling back the
fundamental relative class `emFundRelClass (k + |ν|)` along `moSplittingMap k N M ≫ moSplittingProj k M ν`
recovers `moBasisClass k N ν.1`. -/
theorem moSplittingMap_pullback_emFundRelClass (k N M : ℕ) (ν : NonDyadicMonoLe M) :
    relCohomologyMap (A₁ := subspaceSubcomplex (MO k N) {moBasePoint k N})
      (A₂ := SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)))
      (moSplittingMap k N M ≫ moSplittingProj k M ν) (moSplittingMap_proj_mapsTo_base k N M ν)
      (k + nonDyadicMonoDeg ν.1) (emFundRelClass (k + nonDyadicMonoDeg ν.1)) =
      moBasisClass k N ν.1 := by
  have hcoch : (SimplicialEM.cochainMap (ZMod 2) (moComponentMap k N ν.1) (k + nonDyadicMonoDeg ν.1)
      (simplicialEMHomEquivCocycles (ZMod 2) (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (k + nonDyadicMonoDeg ν.1) (𝟙 _)).1) = (Quotient.out (moBasisClass k N ν.1)).1 := by
    have hnat := simplicialEMHomEquivCocycles_natural (ZMod 2) (k + nonDyadicMonoDeg ν.1)
      (moComponentMap k N ν.1) (𝟙 _)
    rw [Category.comp_id] at hnat
    exact hnat.symm.trans (moComponentMap_cocycles k N ν.1)
  rw [← Quotient.out_eq (moBasisClass k N ν.1)]
  change relCohomologyMk _ _ _ _ = relCohomologyMk _ _ _ _
  congr 1; exact Subtype.ext hcoch

/-- **Cohomology Recovery (Absolute):** pulling back `emFundAbsClass (k + |ν|)` along
`moSplittingMap k N M ≫ moSplittingProj k M ν` recovers `relToAbs (moBasisClass k N ν.1)`. -/
theorem moSplittingMap_pullback_emFundAbsClass (k N M : ℕ) (ν : NonDyadicMonoLe M) :
    Mod2CapProduct.cohomologyMap (moSplittingMap k N M ≫ moSplittingProj k M ν)
      (k + nonDyadicMonoDeg ν.1) (emFundAbsClass (k + nonDyadicMonoDeg ν.1)) =
      relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
        (k + nonDyadicMonoDeg ν.1) (moBasisClass k N ν.1) := by
  rw [← moSplittingMap_pullback_emFundRelClass k N M ν]
  change Mod2CapProduct.cohomologyMap _ _ (relToAbs _ _ _ (emFundRelClass _)) = _
  generalize emFundRelClass (k + nonDyadicMonoDeg ν.1) = z
  exact Quotient.inductionOn' z fun _ => rfl

/-! ### 4. Pontryagin–Thom Collapse Evaluation and Stiefel–Whitney Vanishing on `π_{n+k}` -/

private lemma pathConnected_cohomologyZero_eq_zero_or_one {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (y : topCohomology X 0) :
    y = 0 ∨ y = cohomologyOne (topSSet X) := by
  refine Quotient.inductionOn' y fun ⟨α, hα⟩ => ?_
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  have hconst : ∀ τ : (topSSet X) _⦋0⦌, α τ = α (topSSetPoint x₀) := fun τ => by
    have hτ : τ = topSSetPoint (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌) τ) (stdSimplex.vertex 0)) := by
      apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
      have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i => by
        rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
      rw [ht]; rfl
    rw [hτ]; exact cocycle_zero_const_of_pathConnected hα _ x₀
  have hval : α (topSSetPoint x₀) = 0 ∨ α (topSSetPoint x₀) = 1 := by
    generalize α (topSSetPoint x₀) = a; revert a; decide
  rcases hval with h0 | h1
  · left; apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [show (⟨α, hα⟩ : cocycles (topSSet X) 0) = 0 from Subtype.ext (funext fun τ => (hconst τ).trans h0)]
    exact Submodule.zero_mem _
  · right; change Submodule.Quotient.mk (⟨α, hα⟩ : cocycles (topSSet X) 0) = Submodule.Quotient.mk _
    congr 1; exact Subtype.ext (funext fun τ => (hconst τ).trans h1)

private lemma topCohomologyCast_injective {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) :
    Function.Injective (topCohomologyCast (X := X) h) := by
  subst h; intro x y hxy; exact hxy

/-- On any path-connected closed smooth `d`-manifold `X`, top-degree evaluation `evalM d X` is injective. -/
lemma evalM_injective_of_pathConnected (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [PathConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [BoundarylessManifold (𝓡 d) X] :
    Function.Injective (evalM d X) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine evalM_poincare_nondeg d X le_rfl x fun y => ?_
  have hsub : d - d = 0 := Nat.sub_self d
  rcases pathConnected_cohomologyZero_eq_zero_or_one (topCohomologyCast hsub y) with h0 | h1
  · have hy0 : y = 0 := topCohomologyCast_injective hsub (h0.trans (map_zero _).symm)
    rw [hy0, map_zero, map_zero, map_zero]
  · have hy1 : y = topCohomologyCast hsub.symm (cohomologyOne (topSSet X)) :=
      topCohomologyCast_injective hsub (h1.trans (by
        have hcc : ∀ {u v : ℕ} (h : u = v) (z : topCohomology X v),
            topCohomologyCast h (topCohomologyCast h.symm z) = z := by rintro _ _ rfl _; rfl
        exact (hcc hsub _).symm))
    have hcup : Mod2CapProduct.cohomologyCast (topSSet X) (Nat.add_sub_of_le (le_refl d))
        (Mod2CapProduct.cup (topSSet X) x y) = x := by
      have hcast : ∀ {a : ℕ} (ha : a = 0),
          Mod2CapProduct.cohomologyCast (topSSet X) (show d + a = d by omega)
            (Mod2CapProduct.cup (topSSet X) x (topCohomologyCast ha.symm (cohomologyOne (topSSet X)))) = x := by
        rintro _ rfl; exact cup_one_right (topSSet X) x
      rw [hy1]; exact hcast hsub
    rw [hcup, hx]

private lemma pathConnectedSpace_smoothSphere {d : ℕ} (hd : 0 < d) :
    PathConnectedSpace (SmoothSphere d) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hr (0 : EuclideanSpace ℝ (Fin (d + 1))) zero_le_one)

private lemma relNullhomotopic_of_emFundAbsClass_eq_zero {X : Type} [TopologicalSpace X] (x₀ : X)
    {m : ℕ} (hm : 0 < m) (f : topSSet X ⟶ simplicialEM (ZMod 2) m)
    (hf : f.app (op ⦋0⦌) (topSSetPoint x₀) = simplicialEMBase (ZMod 2) m)
    (habs0 : Mod2CapProduct.cohomologyMap f m (emFundAbsClass m) = 0) :
    Nonempty (SSet.RelativeMorphism.Homotopy
      (SSet.RelativeMorphism.ofSimplex₀ f (topSSetPoint x₀) (simplicialEMBase (ZMod 2) m) hf)
      (SSet.RelativeMorphism.ofSimplex₀ (SSet.const (simplicialEMBase (ZMod 2) m))
        (topSSetPoint x₀) (simplicialEMBase (ZMod 2) m) rfl)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hf_sub : ∀ (d : Opposite SimplexCategory) (σ : (topSSet X).obj d),
      σ ∈ (subspaceSubcomplex X {x₀}).obj d →
      f.app d σ ∈ (SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (m' + 1))).obj d := by
    intro d σ hσ; rw [subspaceSubcomplex_singleton_eq_ofSimplex] at hσ
    obtain ⟨φ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).mp hσ
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨φ, (congrArg ((simplicialEM (ZMod 2) (m' + 1)).map φ.op) hf.symm).trans
      (ConcreteCategory.congr_hom (f.naturality φ.op) (topSSetPoint x₀)).symm⟩
  have hrel0 : relCohomologyMap (A₁ := subspaceSubcomplex X {x₀})
      (A₂ := SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (m' + 1)))
      f hf_sub (m' + 1) (emFundRelClass (m' + 1)) = 0 := by
    apply (relToAbsPointEquiv X x₀ m').injective; rw [map_zero]
    have hrelAbs : relToAbs _ _ _ (relCohomologyMap f hf_sub (m' + 1) (emFundRelClass (m' + 1))) =
        Mod2CapProduct.cohomologyMap f (m' + 1) (emFundAbsClass (m' + 1)) := by
      change relToAbs _ _ _ (relCohomologyMap f hf_sub _ (emFundRelClass _)) =
        Mod2CapProduct.cohomologyMap f _ (relToAbs _ _ _ (emFundRelClass _))
      generalize emFundRelClass (m' + 1) = z; exact Quotient.inductionOn' z fun _ => rfl
    exact hrelAbs.trans habs0
  refine (relSimplicialHomotopic_simplicialEM_iff (ZMod 2)
    (SSet.Subcomplex.ofSimplex (topSSetPoint x₀)) (m' + 1) _ _).mpr ?_
  have hzero_coc : simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1)
      (SSet.const (simplicialEMBase (ZMod 2) (m' + 1))) = 0 := Subtype.ext (funext fun _ => rfl)
  have hsub_eq : (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1)
        (SSet.const (simplicialEMBase (ZMod 2) (m' + 1)))).1 -
      (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1) f).1 =
      (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1) f).1 := by
    rw [hzero_coc]; change 0 - _ = _; rw [zero_sub]; funext σ; exact Mod2CapProduct.zmod2_neg_eq _
  have hf_coc : (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1) f).1 =
      SimplicialEM.cochainMap (ZMod 2) f (m' + 1)
        (simplicialEMHomEquivCocycles (ZMod 2) (simplicialEM (ZMod 2) (m' + 1)) (m' + 1) (𝟙 _)).1 := by
    have hnat := simplicialEMHomEquivCocycles_natural (ZMod 2) (m' + 1) f (𝟙 _)
    rw [Category.comp_id] at hnat; exact hnat
  rcases (Submodule.Quotient.mk_eq_zero _).mp hrel0 with ⟨⟨β, hβA⟩, hβeq⟩
  refine ⟨⟨β, funext fun ⟨σ, hσ⟩ => (relCochains_mem_iff _ _ _).mp hβA σ
      (by rw [subspaceSubcomplex_singleton_eq_ofSimplex]; exact hσ)⟩, Subtype.ext ?_⟩
  change SimplicialEM.coboundary (ZMod 2) (topSSet X) m' β =
    (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1)
      (SSet.const (simplicialEMBase (ZMod 2) (m' + 1)))).1 -
    (simplicialEMHomEquivCocycles (ZMod 2) (topSSet X) (m' + 1) f).1
  rw [coboundary_zmod2_eq]
  exact (congrArg Subtype.val hβeq).trans (hf_coc.symm.trans hsub_eq.symm)

section CollapseToSplitting

variable {k N M n : ℕ} {M_man : Type} [TopologicalSpace M_man] [T2Space M_man] [CompactSpace M_man]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M_man] [IsManifold (𝓡 n) ∞ M_man]
  [BoundarylessManifold (𝓡 n) M_man]
  {e : M_man → EuclideanSpace ℝ (Fin (n + k))}
  {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {himm : ∀ x : M_man, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

omit [BoundarylessManifold (𝓡 n) M_man] in
lemma ptSphereCollapse_moSplitting_base
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M).app (op ⦋0⦌)
      (topSSetPoint (smoothSphereBasepoint (n + k))) = moSplittingTargetBase k M := by
  change (moSplittingMap k N M).app (op ⦋0⦌)
    ((topSSetMap (ptSphereCollapse T hN).toContinuousMap).app (op ⦋0⦌)
      (topSSetPoint (smoothSphereBasepoint (n + k)))) = _
  rw [topSSetMap_point, (ptSphereCollapse T hN).map_base]; exact moSplittingMap_base k N M

omit [BoundarylessManifold (𝓡 n) M_man] in
lemma ptSphereCollapse_moSplitting_proj_base
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ν : NonDyadicMonoLe M) :
    (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν).app (op ⦋0⦌)
      (topSSetPoint (smoothSphereBasepoint (n + k))) =
      simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1) := by
  change (moComponentMap k N ν.1).app (op ⦋0⦌)
    ((topSSetMap (ptSphereCollapse T hN).toContinuousMap).app (op ⦋0⦌)
      (topSSetPoint (smoothSphereBasepoint (n + k)))) = _
  rw [topSSetMap_point, (ptSphereCollapse T hN).map_base]; exact moComponentMap_base k N ν.1

/-- **Pontryagin–Thom Collapse Evaluation through `moSplittingMap`:**
for any closed smooth `n`-manifold `M_man` embedded in `ℝ^{n+k}` (`n + k ≤ N`) and any
`ν : NonDyadicMonoLe M` of degree `n`, evaluating the `ν`-component of `moSplittingMap ∘ c_M` on
`[S^{n+k}]` equals `∑ f ∈ (normalToTangentPoly n k (moBasisPoly k ν.1).1).support, swNumber n M_man (swPartitionOfExp f)`. -/
theorem ptSphereCollapse_moSplitting_eval_eq_sum_swNumber
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ν : NonDyadicMonoLe M) (hν : nonDyadicMonoDeg ν.1 = n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    evalM (n + k) (SmoothSphere (n + k))
      (topCohomologyCast (by omega : k + nonDyadicMonoDeg ν.1 = n + k)
        (Mod2CapProduct.cohomologyMap
          (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
          (k + nonDyadicMonoDeg ν.1) (emFundAbsClass (k + nonDyadicMonoDeg ν.1)))) =
      ∑ f ∈ (normalToTangentPoly n k (moBasisPoly k ν.1).1).support, swNumber n M_man (swPartitionOfExp f) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let cM := ptSphereCollapse T hN
  let P_ν : swPolyDeg k n := ⟨(moBasisPoly k ν.1).1, fun d hd => ((moBasisPoly k ν.1).2 d hd).trans hν⟩
  have hcomp : Mod2CapProduct.cohomologyMap
        (topSSetMap cM.toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
        (k + nonDyadicMonoDeg ν.1) (emFundAbsClass (k + nonDyadicMonoDeg ν.1)) =
      Mod2CapProduct.cohomologyMap (topSSetMap cM.toContinuousMap) (k + nonDyadicMonoDeg ν.1)
        (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
          (k + nonDyadicMonoDeg ν.1) (moBasisClass k N ν.1)) := by
    rw [← moSplittingMap_pullback_emFundAbsClass k N M ν]
    generalize emFundAbsClass (k + nonDyadicMonoDeg ν.1) = z
    exact Quotient.inductionOn' z fun _ => rfl
  have hbasis : relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
      (by omega : k + nonDyadicMonoDeg ν.1 = n + k) (moBasisClass k N ν.1) =
      thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n (swPolyMapDeg k N n P_ν) := by
    have haux : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (Q₁ : thomSWPolyDeg k d₁) (Q₂ : swPolyDeg k d₂), Q₁.1 = Q₂.1 →
        relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
          (by omega : k + d₁ = d₂ + k)
          (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N})
            (Nat.add_comm d₁ k) (moThomIso k N d₁ (swDegToGrassmann k N d₁ Q₁))) =
          thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) d₂ (swPolyMapDeg k N d₂ Q₂) := by
      rintro _ _ rfl Q₁ Q₂ hQ
      have hrel : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : topRelCohomology (MO k N) {moBasePoint k N} a),
          relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) h2
            (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) h1 z) =
            relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) (h1.trans h2) z := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hrel]; change moThomIso k N _ (swDegToGrassmann k N _ Q₁) = moThomIso k N _ (swPolyMapDeg k N _ Q₂)
      congr 1; exact congrArg (swPolyMapDeg k N _) (Subtype.ext hQ)
    exact haux hν (moBasisPoly k ν.1) P_ν rfl
  have hcast : ∀ {a b : ℕ} (hab : a = b) (z : topRelCohomology (MO k N) {moBasePoint k N} a),
      topCohomologyCast hab (Mod2CapProduct.cohomologyMap (topSSetMap cM.toContinuousMap) a
        (relToAbs (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) a z)) =
      relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) b
        (topRelCohomologyMap cM.toContinuousMap (by rintro _ rfl; exact cM.map_base) b
          (relCohomologyCast (topSSet (MO k N)) (subspaceSubcomplex (MO k N) {moBasePoint k N}) hab z)) := by
    rintro _ _ rfl z; exact Quotient.inductionOn' z fun _ => rfl
  rw [hcomp, hcast (by omega) (moBasisClass k N ν.1), hbasis]
  exact ptSphereCollapse_swPoly_eval_eq_sum_swNumber T hN P_ν

/-- **Pointed Simplicial Nullhomotopy of Degree-`n` Components:**
if `0 < n + k` and all Stiefel–Whitney numbers of `M_man` vanish, then for every `ν : NonDyadicMonoLe M`
with `|ν| = n`, the composite `topSSetMap c_M ≫ moSplittingMap k N M ≫ moSplittingProj k M ν` is
pointed simplicially homotopic to the constant basepoint map rel `{smoothSphereBasepoint (n + k)}`. -/
theorem ptSphereCollapse_moSplitting_nullhomotopic_of_swNumber_zero
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (hpos : 0 < n + k) (ν : NonDyadicMonoLe M) (hν : nonDyadicMonoDeg ν.1 = n)
    (hsw : ∀ I : List ℕ, I.sum = n → swNumber n M_man I = 0) :
    Nonempty (SSet.RelativeMorphism.Homotopy
      (SSet.RelativeMorphism.ofSimplex₀
        (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
        (topSSetPoint (smoothSphereBasepoint (n + k)))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (ptSphereCollapse_moSplitting_proj_base T hN ν))
      (SSet.RelativeMorphism.ofSimplex₀ (SSet.const (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)))
        (topSSetPoint (smoothSphereBasepoint (n + k)))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) rfl)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have : PathConnectedSpace (SmoothSphere (n + k)) := pathConnectedSpace_smoothSphere hpos
  let P_ν : swPolyDeg k n := ⟨(moBasisPoly k ν.1).1, fun d hd => ((moBasisPoly k ν.1).2 d hd).trans hν⟩
  have hev0 : evalM (n + k) (SmoothSphere (n + k))
      (topCohomologyCast (by omega : k + nonDyadicMonoDeg ν.1 = n + k)
        (Mod2CapProduct.cohomologyMap
          (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
          (k + nonDyadicMonoDeg ν.1) (emFundAbsClass (k + nonDyadicMonoDeg ν.1)))) = 0 := by
    rw [ptSphereCollapse_moSplitting_eval_eq_sum_swNumber T hN ν hν]
    exact Finset.sum_eq_zero fun g hg =>
      hsw (swPartitionOfExp g) ((swPartitionOfExp_sum g).trans (normalToTangentPoly_weightedHomog P_ν g hg))
  have habs0 : Mod2CapProduct.cohomologyMap
        (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
        (k + nonDyadicMonoDeg ν.1) (emFundAbsClass (k + nonDyadicMonoDeg ν.1)) = 0 :=
    topCohomologyCast_injective (by omega : k + nonDyadicMonoDeg ν.1 = n + k) <|
      ((evalM_injective_of_pathConnected (n + k) (SmoothSphere (n + k))) (hev0.trans (map_zero _).symm)).trans
        (map_zero _).symm
  exact relNullhomotopic_of_emFundAbsClass_eq_zero (smoothSphereBasepoint (n + k)) (by omega)
    (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
    (ptSphereCollapse_moSplitting_proj_base T hN ν) habs0

/-- **Homotopy-Group Vanishing on Every Coordinate of `moSplittingTarget k M`:**
if `0 < n + k` and all Stiefel–Whitney numbers of `M_man` vanish, then for EVERY `ν : NonDyadicMonoLe M`
(both `|ν| = n` and `|ν| ≠ n`), the induced map on `π_{n+k}` of `topSSetMap c_M ≫ moSplittingMap ≫ moSplittingProj ν`
is trivial. -/
theorem ptSphereCollapse_moSplitting_component_kanPi_eq_const_of_swNumber_zero
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (hpos : 0 < n + k) (ν : NonDyadicMonoLe M)
    (hsw : ∀ I : List ℕ, I.sum = n → swNumber n M_man I = 0)
    (a : kanPi (topSSet (SmoothSphere (n + k))) (topSSetPoint (smoothSphereBasepoint (n + k))) (n + k)) :
    kanPiMap (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M ≫ moSplittingProj k M ν)
      (ptSphereCollapse_moSplitting_proj_base T hN ν) (n + k) a = kanPiMk SSet.RelativeMorphism.const := by
  by_cases hν : nonDyadicMonoDeg ν.1 = n
  · obtain ⟨H⟩ := ptSphereCollapse_moSplitting_nullhomotopic_of_swNumber_zero T hN hpos ν hν hsw
    have heq := congrFun (kanPiMap_eq_of_relHomotopy
      (ptSphereCollapse_moSplitting_proj_base T hN ν) rfl H (n + k)) a
    exact heq.trans (Quot.inductionOn a fun _ => congrArg kanPiMk (SSet.RelativeMorphism.ext (by ext ⟨⟨d⟩⟩ _; rfl)))
  · have hsub : Subsingleton (kanPi (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) (n + k)) :=
      simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) (n + k) (k + nonDyadicMonoDeg ν.1) (by omega)
    exact @Subsingleton.elim _ hsub _ _

/-- **Main Splitting Vanishing Theorem on `π_{n+k}`:**
if `0 < n + k` and all Stiefel–Whitney numbers of `M_man` vanish, then
`(moSplittingMap k N M ∘ c_M)_* : π_{n+k}(S^{n+k}) → π_{n+k}(∏_{ν : NonDyadicMonoLe M} K(ℤ/2, k + |ν|))`
is identically trivial (`= 1`). -/
theorem ptSphereCollapse_moSplitting_kanPi_eq_one_of_swNumber_zero
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (hpos : 0 < n + k)
    (hsw : ∀ I : List ℕ, I.sum = n → swNumber n M_man I = 0)
    (a : kanPi (topSSet (SmoothSphere (n + k))) (topSSetPoint (smoothSphereBasepoint (n + k))) (n + k)) :
    kanPiMap (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M)
      (ptSphereCollapse_moSplitting_base T hN) (n + k) a = kanPiMk SSet.RelativeMorphism.const := by
  apply (moSplittingTarget_kanPiEquiv k M (n + k)).injective
  funext ν
  change kanPiMap (moSplittingProj k M ν) rfl (n + k)
      (kanPiMap (topSSetMap (ptSphereCollapse T hN).toContinuousMap ≫ moSplittingMap k N M)
        (ptSphereCollapse_moSplitting_base T hN) (n + k) a) =
    kanPiMap (moSplittingProj k M ν) rfl (n + k) (kanPiMk SSet.RelativeMorphism.const)
  rw [← kanPiMap_comp]
  exact (ptSphereCollapse_moSplitting_component_kanPi_eq_const_of_swNumber_zero T hN hpos ν hsw a).trans
    (congrArg kanPiMk (SSet.RelativeMorphism.ext (by ext ⟨⟨d⟩⟩ _; rfl)))

end CollapseToSplitting

/-! ### 5. Concrete Non-Vacuous Sanity Check (`MO(2, 5)`, Cutoff `M = 0`) -/

/-- Non-vacuous witness: for `MO(2, 5)` with cutoff `M = 0`, `moSplittingMap 2 5 0` is pointed and
pulls back the fundamental class `emFundRelClass 2` along the `ν = 0` projection to the nonzero
basis class `moBasisClass 2 5 0`. -/
theorem moSplittingMap_sanity :
    let ν0 : NonDyadicMonoLe 0 := ⟨0, le_rfl⟩
    (moSplittingMap 2 5 0).app (op ⦋0⦌) (topSSetPoint (moBasePoint 2 5)) = moSplittingTargetBase 2 0 ∧
    relCohomologyMap (A₁ := subspaceSubcomplex (MO 2 5) {moBasePoint 2 5})
      (A₂ := SSet.Subcomplex.ofSimplex (simplicialEMBase (ZMod 2) (2 + nonDyadicMonoDeg ν0.1)))
      (moSplittingMap 2 5 0 ≫ moSplittingProj 2 0 ν0) (moSplittingMap_proj_mapsTo_base 2 5 0 ν0)
      (2 + nonDyadicMonoDeg ν0.1) (emFundRelClass (2 + nonDyadicMonoDeg ν0.1)) ≠ 0 := by
  refine ⟨moSplittingMap_base 2 5 0, ?_⟩
  rw [moSplittingMap_pullback_emFundRelClass 2 5 0 ⟨0, le_rfl⟩]
  exact moCohomologyFreeAModule_sanity.2.1

end SymmetryPhysics.Topology.GeometricBordism
