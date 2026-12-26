/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy Invariance, Contractibility, and Punctured Euclidean Retractions for Mod-2 Homology

This module builds directly on Mathlib's `AlgebraicTopology.singularHomologyFunctor` with
coefficients in `ZMod 2` (`𝔽₂`) to establish:

1. **Mod-2 singular homology and homotopy invariance in `TopCat`:** homotopy equivalences and
   homeomorphisms induce linear equivalences on `H_k(-; 𝔽₂)`, with explicit computations for
   `PUnit` and `Bool` via Mathlib's totally disconnected space homology theorems.
2. **Contractibility of star-shaped and convex subsets of `ℝ^d`:** every star-shaped or convex
   nonempty subset of `EuclideanSpace ℝ (Fin d)` — including `ℝ^d`, open balls, closed balls,
   the closed half-space `ℝ^d_+`, and the punctured half-space `ℝ^d_+ \ {0}` for `d ≥ 1` — is
   contractible, hence satisfies `H_0 ≃ₗ[𝔽₂] 𝔽₂` and `H_k = 0` for `k ≥ 1`.
3. **Punctured Euclidean space and `S^0`:** `ℝ^d \ {0}` admits a radial deformation retraction
   onto the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, and `S^0 ≃ₜ Bool` yields
   `H_0(S^0; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂ × 𝔽₂` and `H_k(S^0; 𝔽₂) = 0` for `k ≥ 1`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Metric Topology

namespace SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Mod-2 Singular Homology and Homotopy Invariance -/

/-- The field `𝔽₂ = ZMod 2`. -/
abbrev F2 : Type := ZMod 2

/-- `𝔽₂` as an object of `ModuleCat.{0} F2`. -/
abbrev F2Obj : ModuleCat.{0} F2 := ModuleCat.of F2 F2

/-- The `k`-th mod-2 singular homology functor `TopCat.{0} ⥤ ModuleCat.{0} F2`. -/
abbrev HMod2 (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} F2 :=
  (singularHomologyFunctor (ModuleCat.{0} F2) k).obj F2Obj

/-- Convert an isomorphism in `ModuleCat.{0} F2` to a `LinearEquiv`. -/
def isoToLinearEquiv {M N : ModuleCat.{0} F2} (e : M ≅ N) : M ≃ₗ[F2] N :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by ext x; exact ConcreteCategory.congr_hom e.inv_hom_id x)
    (by ext x; exact ConcreteCategory.congr_hom e.hom_inv_id x)

/-- Convert a homeomorphism to an isomorphism in `TopCat.{0}`. -/
def homeomorphToTopCatIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopCat.of X ≅ TopCat.of Y where
  hom := TopCat.ofHom ⟨e, e.continuous⟩
  inv := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Inclusion `U ∩ V ↪ U` in `TopCat`. -/
def interInclLeft {X : Type} [TopologicalSpace X] (U V : Set X) :
    TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Inclusion `U ∩ V ↪ V` in `TopCat`. -/
def interInclRight {X : Type} [TopologicalSpace X] (U V : Set X) :
    TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Subspace inclusion `A ↪ X` in `TopCat`. -/
def subspaceIncl {X : Type} [TopologicalSpace X] (A : Set X) :
    TopCat.of ↥A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Homotopic morphisms in `TopCat` induce identical maps on `HMod2`. -/
lemma HMod2_map_eq_of_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (k : ℕ) :
    (HMod2 k).map f = (HMod2 k).map g :=
  H.congr_homologyMap_singularChainComplexFunctor F2Obj k

/-- A homotopy equivalence in `TopCat` induces an isomorphism on `HMod2 k`. -/
def HMod2IsoOfHomotopyEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : TopCat.Homotopy (f ≫ g) (𝟙 X)) (hgf : TopCat.Homotopy (g ≫ f) (𝟙 Y)) (k : ℕ) :
    (HMod2 k).obj X ≅ (HMod2 k).obj Y where
  hom := (HMod2 k).map f
  inv := (HMod2 k).map g
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, HMod2_map_eq_of_homotopy hfg k,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, HMod2_map_eq_of_homotopy hgf k,
      CategoryTheory.Functor.map_id]

/-- A homeomorphism induces a linear equivalence on `HMod2 k`. -/
def HMod2EquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) :
    (HMod2 k).obj (TopCat.of X) ≃ₗ[F2] (HMod2 k).obj (TopCat.of Y) :=
  isoToLinearEquiv ((HMod2 k).mapIso (homeomorphToTopCatIso e))

private def punitCoprodIso : (∐ fun _ : TopCat.of PUnit => F2Obj) ≅ F2Obj := by
  let c : Cocone (Discrete.functor fun _ : TopCat.of PUnit => F2Obj) :=
    { pt := F2Obj
      ι := { app := fun _ => 𝟙 F2Obj
             naturality := fun ⟨_⟩ ⟨_⟩ _ => by simp } }
  have hc : IsColimit c :=
    { desc := fun s => s.ι.app ⟨PUnit.unit⟩
      fac := fun s ⟨⟨⟩⟩ => by simp [c]
      uniq := fun s m hm => by simpa [c] using hm ⟨PUnit.unit⟩ }
  exact IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc

private def boolCoprodIso :
    (∐ fun _ : TopCat.of Bool => F2Obj) ≅ ModuleCat.of F2 (F2 × F2) := by
  let c : Cocone (Discrete.functor fun _ : TopCat.of Bool => F2Obj) :=
    { pt := ModuleCat.of F2 (F2 × F2)
      ι :=
        { app := fun j => match j.as with
            | false => ModuleCat.ofHom (LinearMap.inl F2 F2 F2)
            | true => ModuleCat.ofHom (LinearMap.inr F2 F2 F2)
          naturality := fun ⟨i⟩ ⟨j⟩ f => by
            cases Discrete.eq_of_hom f; simp } }
  have hc : IsColimit c :=
    { desc := fun s =>
        ModuleCat.ofHom (LinearMap.coprod (s.ι.app ⟨false⟩).hom (s.ι.app ⟨true⟩).hom)
      fac := fun s ⟨b⟩ => by
        cases b <;> apply ModuleCat.hom_ext <;> refine LinearMap.ext fun x => ?_ <;> simp [c]
      uniq := fun s m hm => by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun p => ?_
        rcases p with ⟨a, b⟩
        let f0 : F2Obj ⟶ s.pt := s.ι.app ⟨false⟩
        let f1 : F2Obj ⟶ s.pt := s.ι.app ⟨true⟩
        have h0 : m (a, 0) = f0 a := ConcreteCategory.congr_hom (hm ⟨false⟩) a
        have h1 : m (0, b) = f1 b := ConcreteCategory.congr_hom (hm ⟨true⟩) b
        have hsplit : (a, b) = (a, (0 : F2)) + ((0 : F2), b) := by simp
        change m (a, b) = f0 a + f1 b
        rw [hsplit, map_add, h0, h1] }
  exact IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc

/-- `H_0(pt; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
def HMod2ZeroPUnitEquiv : (HMod2 0).obj (TopCat.of PUnit) ≃ₗ[F2] F2 :=
  isoToLinearEquiv
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} F2) F2Obj
      (TopCat.of PUnit) ≪≫ punitCoprodIso)

/-- `H_k(pt; 𝔽₂) = 0` for `k ≠ 0`. -/
lemma HMod2SubsingletonPUnit {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of PUnit)) := by
  have hz : IsZero ((HMod2 k).obj (TopCat.of PUnit)) :=
    (singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace (ModuleCat.{0} F2) k F2Obj
      (TopCat.of PUnit) hk).isZero_homology
  refine ⟨fun a b => ?_⟩
  have h0 : 𝟙 ((HMod2 k).obj (TopCat.of PUnit)) = 0 := hz.eq_of_src _ _
  calc a = (𝟙 ((HMod2 k).obj (TopCat.of PUnit))) a := rfl
    _ = (0 : (HMod2 k).obj (TopCat.of PUnit) ⟶ _) a := by rw [h0]
    _ = (0 : (HMod2 k).obj (TopCat.of PUnit) ⟶ _) b := rfl
    _ = (𝟙 ((HMod2 k).obj (TopCat.of PUnit))) b := by rw [h0]
    _ = b := rfl

/-- `H_0(Bool; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂ × 𝔽₂`. -/
def HMod2ZeroBoolEquiv : (HMod2 0).obj (TopCat.of Bool) ≃ₗ[F2] F2 × F2 :=
  isoToLinearEquiv
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} F2) F2Obj
      (TopCat.of Bool) ≪≫ boolCoprodIso)

/-- `H_k(Bool; 𝔽₂) = 0` for `k ≠ 0`. -/
lemma HMod2SubsingletonBool {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of Bool)) := by
  have hz : IsZero ((HMod2 k).obj (TopCat.of Bool)) :=
    (singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace (ModuleCat.{0} F2) k F2Obj
      (TopCat.of Bool) hk).isZero_homology
  refine ⟨fun a b => ?_⟩
  have h0 : 𝟙 ((HMod2 k).obj (TopCat.of Bool)) = 0 := hz.eq_of_src _ _
  calc a = (𝟙 ((HMod2 k).obj (TopCat.of Bool))) a := rfl
    _ = (0 : (HMod2 k).obj (TopCat.of Bool) ⟶ _) a := by rw [h0]
    _ = (0 : (HMod2 k).obj (TopCat.of Bool) ⟶ _) b := rfl
    _ = (𝟙 ((HMod2 k).obj (TopCat.of Bool))) b := by rw [h0]
    _ = b := rfl

/-! ### 2. Contractibility and Star-Shaped / Convex Subsets of `ℝ^d` -/

/-- A space `X` is contractible if `𝟙 X` is homotopic in `TopCat` to a constant map. -/
def IsContractible (X : Type) [TopologicalSpace X] : Prop :=
  ∃ x₀ : X, Nonempty (TopCat.Homotopy (𝟙 (TopCat.of X))
    (TopCat.ofHom (ContinuousMap.const X x₀)))

/-- The unique terminal morphism `X ⟶ PUnit` in `TopCat`. -/
def toPUnit (X : Type) [TopologicalSpace X] : TopCat.of X ⟶ TopCat.of PUnit :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

lemma IsContractible.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hY : IsContractible Y) : IsContractible X := by
  rcases hY with ⟨y₀, ⟨H⟩⟩
  refine ⟨e.symm y₀, ⟨?_⟩⟩
  refine
    { toFun := fun p => e.symm (H (p.1, e p.2))
      continuous_toFun :=
        e.symm.continuous.comp (H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }

/-- For a contractible space `X`, the terminal map `X ⟶ PUnit` induces an isomorphism on `H_k`. -/
lemma isIso_HMod2_toPUnit_of_contractible {X : Type} [TopologicalSpace X]
    (hX : IsContractible X) (k : ℕ) :
    IsIso ((HMod2 k).map (toPUnit X)) := by
  rcases hX with ⟨x₀, ⟨H⟩⟩
  let p : TopCat.of PUnit ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const PUnit x₀)
  have h1 : TopCat.Homotopy (toPUnit X ≫ p) (𝟙 (TopCat.of X)) := H.symm
  have h2 : TopCat.Homotopy (p ≫ toPUnit X) (𝟙 (TopCat.of PUnit)) :=
    TopCat.Homotopy.refl (𝟙 (TopCat.of PUnit))
  exact (HMod2IsoOfHomotopyEquiv (toPUnit X) p h1 h2 k).isIso_hom

/-- Every contractible space has `H_0(X; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
def HMod2ZeroEquivOfContractible {X : Type} [TopologicalSpace X] (hX : IsContractible X) :
    (HMod2 0).obj (TopCat.of X) ≃ₗ[F2] F2 :=
  haveI := isIso_HMod2_toPUnit_of_contractible hX 0
  (isoToLinearEquiv (asIso ((HMod2 0).map (toPUnit X)))).trans HMod2ZeroPUnitEquiv

/-- Every contractible space has `H_k(X; 𝔽₂) = 0` for `k ≠ 0`. -/
lemma HMod2SubsingletonOfContractible {X : Type} [TopologicalSpace X]
    (hX : IsContractible X) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of X)) := by
  have := isIso_HMod2_toPUnit_of_contractible hX k
  exact (isoToLinearEquiv (asIso ((HMod2 k).map (toPUnit X)))).toEquiv.subsingleton_congr.mpr
    (HMod2SubsingletonPUnit hk)

/-- Any continuous map between contractible spaces induces an isomorphism on `HMod2 k`. -/
lemma isIso_HMod2_map_of_contractible {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsContractible X) (hY : IsContractible Y) (f : TopCat.of X ⟶ TopCat.of Y) (k : ℕ) :
    IsIso ((HMod2 k).map f) := by
  have := isIso_HMod2_toPUnit_of_contractible hX k
  have := isIso_HMod2_toPUnit_of_contractible hY k
  have hcomp : f ≫ toPUnit Y = toPUnit X := by ext
  have hmap : (HMod2 k).map f ≫ (HMod2 k).map (toPUnit Y) = (HMod2 k).map (toPUnit X) := by
    rw [← CategoryTheory.Functor.map_comp, hcomp]
  have : IsIso ((HMod2 k).map f ≫ (HMod2 k).map (toPUnit Y)) := by rw [hmap]; infer_instance
  exact IsIso.of_isIso_comp_right ((HMod2 k).map f) ((HMod2 k).map (toPUnit Y))

/-- Any continuous map from a nonempty space to a contractible space is surjective on `H_0`. -/
lemma surjective_HMod2_zero_of_nonempty_contractible {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (hY : IsContractible Y)
    (f : TopCat.of X ⟶ TopCat.of Y) :
    Function.Surjective ((HMod2 0).map f) := by
  have := isIso_HMod2_toPUnit_of_contractible hY 0
  let p : TopCat.of PUnit ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const PUnit x₀)
  have hcomp : p ≫ f ≫ toPUnit Y = 𝟙 (TopCat.of PUnit) := by ext
  have hmap : (HMod2 0).map p ≫ (HMod2 0).map f ≫ (HMod2 0).map (toPUnit Y) =
      𝟙 ((HMod2 0).obj (TopCat.of PUnit)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp,
      CategoryTheory.Functor.map_id]
  intro y
  refine ⟨((HMod2 0).map p) (((HMod2 0).map (toPUnit Y)) y), ?_⟩
  have hty_inj : Function.Injective ((HMod2 0).map (toPUnit Y)) :=
    (isoToLinearEquiv (asIso ((HMod2 0).map (toPUnit Y)))).injective
  apply hty_inj
  exact ConcreteCategory.congr_hom hmap (((HMod2 0).map (toPUnit Y)) y)

/-- Any nonempty space has nontrivial `H_0(X; 𝔽₂)`. -/
lemma nontrivial_HMod2_zero_of_nonempty {X : Type} [TopologicalSpace X] (x₀ : X) :
    ∃ z : (HMod2 0).obj (TopCat.of X), z ≠ 0 := by
  have hsurj : Function.Surjective ((HMod2 0).map (toPUnit X)) :=
    surjective_HMod2_zero_of_nonempty_contractible x₀
      ⟨PUnit.unit, ⟨TopCat.Homotopy.refl _⟩⟩ (toPUnit X)
  rcases hsurj (HMod2ZeroPUnitEquiv.symm 1) with ⟨z, hz⟩
  refine ⟨z, fun h0 => ?_⟩
  rw [h0, map_zero] at hz
  have h1 : (0 : F2) = 1 := by
    simpa using congrArg HMod2ZeroPUnitEquiv hz
  exact zero_ne_one h1

/-- Any star-shaped subset of `EuclideanSpace ℝ (Fin d)` is contractible. -/
lemma starShaped_isContractible {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ S)
    (hstar : ∀ x ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • x₀ ∈ S) :
    IsContractible ↥S := by
  refine ⟨⟨x₀, hx₀⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p =>
        ⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin d)) + (p.1 : ℝ) • x₀,
          hstar p.2.1 p.2.2 p.1.1 ⟨p.1.2.1, p.1.2.2⟩⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _
      map_zero_left := fun x => by ext i; simp
      map_one_left := fun x => by ext i; simp }

/-- Any convex nonempty subset of `EuclideanSpace ℝ (Fin d)` is contractible. -/
lemma convex_isContractible {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ S) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ S) :
    IsContractible ↥S :=
  starShaped_isContractible hx₀ fun _ hx t ht =>
    hconv hx hx₀ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- `ℝ^d` is contractible. -/
lemma euclidean_isContractible (d : ℕ) : IsContractible (EuclideanSpace ℝ (Fin d)) :=
  IsContractible.of_homeomorph (Homeomorph.Set.univ _).symm
    (convex_isContractible convex_univ (mem_univ (0 : EuclideanSpace ℝ (Fin d))))

/-- Open balls in `ℝ^d` are contractible. -/
lemma ball_isContractible {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsContractible ↥(Metric.ball c r) :=
  convex_isContractible (convex_ball c r) (Metric.mem_ball_self hr)

/-- Closed balls in `ℝ^d` are contractible. -/
lemma closedBall_isContractible {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    IsContractible ↥(Metric.closedBall c r) :=
  convex_isContractible (convex_closedBall c r) (Metric.mem_closedBall_self hr)

/-- The closed half-space `ℝ^d_+ = {x ∈ ℝ^d | 0 ≤ x 0}` for `d ≥ 1`. -/
def halfSpaceSet (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ x 0}

/-- The punctured half-space `ℝ^d_+ \ {0}` for `d ≥ 1`. -/
def puncturedHalfSpaceSet (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  halfSpaceSet d \ {0}

/-- `ℝ^d_+` is contractible. -/
lemma halfSpace_isContractible (d : ℕ) [NeZero d] : IsContractible ↥(halfSpaceSet d) := by
  refine convex_isContractible (x₀ := 0) (fun x hx y hy a b ha hb _ => ?_) (by simp [halfSpaceSet])
  show 0 ≤ (a • x + b • y) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- `ℝ^d_+ \ {0}` is star-shaped at `e_0` and hence contractible for `d ≥ 1`. -/
lemma puncturedHalfSpace_isContractible (d : ℕ) [NeZero d] :
    IsContractible ↥(puncturedHalfSpaceSet d) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ puncturedHalfSpaceSet d := by
    refine ⟨by simp [halfSpaceSet, e₀], fun h => ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v 0) h
    simp [e₀] at h0
  refine starShaped_isContractible he₀_mem fun x hx t ht => ?_
  have hx0 : 0 ≤ x 0 := hx.1
  have hxne : x ≠ 0 := hx.2
  have hcoord : ((1 - t) • x + t • e₀) 0 = (1 - t) * x 0 + t := by simp [e₀]
  refine ⟨?_, fun hzero => ?_⟩
  · show 0 ≤ ((1 - t) • x + t • e₀) 0
    rw [hcoord]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx0) ht.1
  · rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp at hzero; exact hxne hzero
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v 0) hzero
      rw [hcoord] at h0
      simp only [PiLp.zero_apply] at h0
      have hge : t ≤ (1 - t) * x 0 + t :=
        le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) hx0)
      linarith

/-! ### 3. Punctured Euclidean Space `ℝ^d \ {0}` and `S^0` -/

/-- Punctured Euclidean space `ℝ^d \ {0}`. -/
def puncturedEuclid (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := ({0} : Set _)ᶜ

/-- The unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The `n`-sphere `S^n ⊆ ℝ^{n+1}`. -/
abbrev Sphere (n : ℕ) : Type := ↥(unitSphere (n + 1))

/-- Radial deformation retraction from `ℝ^d \ {0}` onto `Metric.sphere 0 1` inducing an
isomorphism on `HMod2 k`. -/
def HMod2PuncturedEuclidIsoSphere (d k : ℕ) :
    (HMod2 k).obj (TopCat.of ↥(puncturedEuclid d)) ≅
      (HMod2 k).obj (TopCat.of ↥(unitSphere d)) := by
  let incl : TopCat.of ↥(unitSphere d) ⟶ TopCat.of ↥(puncturedEuclid d) :=
    TopCat.ofHom
      { toFun := fun x => ⟨x.1, fun h => by
          have hx : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
          rw [h, norm_zero] at hx; norm_num at hx⟩
        continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let retr : TopCat.of ↥(puncturedEuclid d) ⟶ TopCat.of ↥(unitSphere d) :=
    TopCat.ofHom
      { toFun := fun x => ⟨(‖x.1‖⁻¹) • x.1, by
          have hne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
          simp [unitSphere, norm_smul, inv_mul_cancel₀ hne]⟩
        continuous_toFun := continuous_induced_rng.mpr
          (((continuous_norm.comp continuous_subtype_val).inv₀
            (fun x => norm_ne_zero_iff.mpr x.2)).smul continuous_subtype_val) }
  have h1 : TopCat.Homotopy (retr ≫ incl) (𝟙 (TopCat.of ↥(puncturedEuclid d))) := by
    refine TopCat.Homotopy.symm
      { toFun := fun p =>
          ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1, fun h => by
            have hnpos : 0 < ‖p.2.1‖ := norm_pos_iff.mpr p.2.2
            have hcoeff : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹ := by
              rcases eq_or_lt_of_le p.1.2.1 with ht | ht
              · rw [← ht]; norm_num
              · linarith [sub_nonneg.mpr p.1.2.2, mul_pos ht (inv_pos.mpr hnpos)]
            rcases smul_eq_zero.mp h with hc | hx
            · linarith
            · exact p.2.2 hx⟩
        continuous_toFun := continuous_induced_rng.mpr
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
                (fun p => norm_ne_zero_iff.mpr p.2.2)))).smul
            (continuous_subtype_val.comp continuous_snd))
        map_zero_left := fun x => by ext i; simp
        map_one_left := fun x => by ext i; simp [incl, retr] }
  have h2 : TopCat.Homotopy (incl ≫ retr) (𝟙 (TopCat.of ↥(unitSphere d))) := by
    have heq : incl ≫ retr = 𝟙 (TopCat.of ↥(unitSphere d)) := by
      ext x i
      have hx : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
      simp [incl, retr, hx]
    rw [heq]; exact TopCat.Homotopy.refl _
  exact HMod2IsoOfHomotopyEquiv retr incl h1 h2 k

/-- Explicit homeomorphism `S^0 ≃ₜ Bool`. -/
def sphereZeroHomeomorphBool : Sphere 0 ≃ₜ Bool where
  toFun x := decide (0 < x.1 0)
  invFun b := if b then ⟨EuclideanSpace.single 0 1, by simp [unitSphere]⟩
              else ⟨EuclideanSpace.single 0 (-1), by simp [unitSphere]⟩
  left_inv x := by
    have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
    have hsq : (x.1 0) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa using this
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · ext i; fin_cases i; simp [hpos]
    · ext i; fin_cases i; simp [hneg]; norm_num
  right_inv b := by cases b <;> simp
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : (fun x : Sphere 0 => decide (0 < x.1 0)) ⁻¹' {false} =
          {x : Sphere 0 | x.1 0 < 0} := by
        ext x
        have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
        have hsq : (x.1 0) ^ 2 = 1 := by
          have := congrArg (· ^ 2) hnorm
          rw [EuclideanSpace.norm_sq_eq] at this
          simpa using this
        have hne : x.1 0 ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
        simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_ofPred_eq]
        exact ⟨fun h => lt_of_le_of_ne h hne, fun h => le_of_lt h⟩
      rw [hpre]
      exact isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
        continuous_const
    · have hpre : (fun x : Sphere 0 => decide (0 < x.1 0)) ⁻¹' {true} =
          {x : Sphere 0 | 0 < x.1 0} := by ext x; simp
      rw [hpre]
      exact isOpen_lt continuous_const
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_of_discreteTopology

/-- Unconditional computation `H_0(S^0; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂ × 𝔽₂`. -/
def HMod2ZeroSphereZeroEquiv : (HMod2 0).obj (TopCat.of (Sphere 0)) ≃ₗ[F2] F2 × F2 :=
  (HMod2EquivOfHomeomorph sphereZeroHomeomorphBool 0).trans HMod2ZeroBoolEquiv

/-- Unconditional computation `H_k(S^0; 𝔽₂) = 0` for `k ≥ 1`. -/
lemma HMod2SubsingletonSphereZero {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of (Sphere 0))) :=
  (HMod2EquivOfHomeomorph sphereZeroHomeomorphBool k).toEquiv.subsingleton_congr.mpr
    (HMod2SubsingletonBool hk)

end SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
