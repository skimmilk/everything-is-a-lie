/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodCartan
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCupProduct

/-!
# Topological Steenrod Squares on Mathlib's Mod-2 Singular Cohomology

This module bridges the simplicial cup-`i` / Steenrod square construction
(`SteenrodCupI`, `SteenrodSquares`, `SteenrodCartan`) directly onto Mathlib's simplicial
sets `SSet`, singular simplicial sets `TopCat.toSSet`, and mod-2 singular cohomology
`SingularCohomology.mod2SingularCohomology`.

## Main Definitions and Theorems

1. **Simplicial-set and singular bridge:**
   - `ofSSet : SSet.{u} → SimplicialFaceComplex.{u}` and `ofSSetHom`,
   - `singularFaceComplex (X : TopCat.{u}) := ofSSet (TopCat.toSSet.obj X)` and
     `singularFaceComplexMap`,
   - `ofSSet_restrictFace`: face restriction on `ofSSet X` equals `X.map` along the
     corresponding morphism in `SimplexCategory`.
2. **Cohomology equivalence and cup-product unification:**
   - `singularCohomologyEquiv (X : TopCat.{0}) (n : ℕ) : Cohomology (singularFaceComplex X) n ≃ₗ[ZMod 2] (SingularCohomology.mod2SingularCohomology n).obj (op X)`,
   - `singularCohomologyEquiv_cup`: under `singularCohomologyEquiv`,
     `SteenrodSquares.cohomologyCup` equals `SingularCohomology.cup`,
   - `singularCohomologyEquiv_map`: naturality under continuous maps `f : X ⟶ Y`.
3. **Topological Steenrod squares `topSq` on `mod2SingularCohomology`:**
   - `mod2SingularCohomology_cup_comm`: graded commutativity of `SingularCohomology.cup`
     on mod-2 singular cohomology,
   - `topSq X n k : H^n(X; ZMod 2) →ₗ[ZMod 2] H^{n+k}(X; ZMod 2)`,
   - `topSq_zero` (`Sq^0 = id`), `topSq_self_eq_cup` (`Sq^n x = x ⌣ x`),
     `topSq_of_gt` (`Sq^k = 0` for `k > n`), `topSq_natural` (naturality under continuous
     maps), `topSq_homotopy_invariant`, and `topSq_cup_cartan` (the topological Cartan
     formula `Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y`).
4. **Non-vacuous topological sanity check on `TopCat.of Bool`:**
   - `bool_topSq_checks` verifying `Sq^0`, `Sq^1`, cup-square, and non-vanishing on the
     orthogonal idempotents `boolIdemFalse`, `boolIdemTrue` in `H^0(Bool; ZMod 2)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

universe u

/-! ## 1. Canonical Bridge from Mathlib's `SSet` and `TopCat.toSSet` -/

/-- Forget degeneracies to view any Mathlib simplicial set `X : SSet.{u}` as a
`SimplicialFaceComplex.{u}`. -/
abbrev ofSSet (X : SSet.{u}) : SimplicialFaceComplex.{u} where
  simplex n := X _⦋n⦌
  face i σ := X.δ i σ
  face_face _ _ σ hij := X.δ_comp_δ_apply hij σ

/-- A morphism of Mathlib simplicial sets induces a `SimplicialMap`. -/
def ofSSetHom {X Y : SSet.{u}} (f : X ⟶ Y) : SimplicialMap (ofSSet X) (ofSSet Y) where
  toFun := fun {n} σ => f.app (op ⦋n⦌) σ
  map_face i σ := congrArg (fun g => g σ) (f.naturality (SimplexCategory.δ i).op)

/-- The singular `SimplicialFaceComplex` of a topological space `X : TopCat.{u}`,
built directly from Mathlib's `TopCat.toSSet`. -/
noncomputable abbrev singularFaceComplex (X : TopCat.{u}) : SimplicialFaceComplex.{u} :=
  ofSSet (TopCat.toSSet.obj X)

/-- A continuous map `f : X ⟶ Y` in `TopCat.{u}` induces a `SimplicialMap` on singular
face complexes. -/
noncomputable def singularFaceComplexMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    SimplicialMap (singularFaceComplex X) (singularFaceComplex Y) :=
  ofSSetHom (TopCat.toSSet.map f)

/-- On `ofSSet X`, order-embedding face restriction agrees identically with `X.map` along
the corresponding `SimplexCategory` morphism. -/
theorem ofSSet_restrictFace (X : SSet.{u}) :
    ∀ {p m : ℕ} (e : Fin (p + 1) ↪o Fin (m + 1)) (σ : X _⦋m⦌),
      (ofSSet X).restrictFace e σ = X.map (SimplexCategory.mkHom e.toOrderHom).op σ := by
  intro p m e σ
  have hle : p ≤ m := le_of_orderEmb e
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero =>
    have he : e = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl e
    subst he
    rw [SimplicialFaceComplex.restrictFace_refl]
    have hid : SimplexCategory.mkHom
        (OrderEmbedding.toOrderHom (RelEmbedding.refl (· ≤ ·) : Fin (p + 1) ↪o Fin (p + 1))) = 𝟙 ⦋p⦌ := by
      ext i; rfl
    rw [hid, op_id]
    exact (congrArg (fun g => g σ) (X.map_id (op ⦋p⦌))).symm
  | succ d ih =>
    let k := maxMissing e
    let e' := factorThroughSuccAbove e k (maxMissing_not_mem e)
    have hfac : e'.trans k.succAboveOrderEmb = e :=
      factorThroughSuccAbove_trans e k (maxMissing_not_mem e)
    rw [← hfac, SimplicialFaceComplex.restrictFace_trans, SimplicialFaceComplex.restrictFace_succAbove]
    change (ofSSet X).restrictFace e' (X.δ k σ) = _
    rw [ih e' (X.δ k σ)]
    have hcomp : SimplexCategory.mkHom
        (OrderEmbedding.toOrderHom (e'.trans k.succAboveOrderEmb : Fin (p + 1) ↪o Fin (p + (d + 1) + 1))) =
        SimplexCategory.mkHom e'.toOrderHom ≫ SimplexCategory.δ k := by
      ext i; rfl
    rw [hcomp, op_comp, CategoryTheory.Functor.map_comp]; rfl

private lemma ofSSet_restrictFace_front (X : SSet.{u}) (p q : ℕ) (σ : X _⦋p + q⦌) :
    (ofSSet X).restrictFace (frontFaceEmb p q) σ = X.map (frontHom p q).op σ := by
  rw [ofSSet_restrictFace]; rfl

private lemma ofSSet_restrictFace_back (X : SSet.{u}) (p q : ℕ) (σ : X _⦋p + q⦌) :
    (ofSSet X).restrictFace (backFaceEmb p q) σ = X.map (backHom p q).op σ := by
  rw [ofSSet_restrictFace]; rfl

/-! ## 2. Canonical Cohomology Equivalence and Cup-Product Unification -/

private lemma cochainEquiv_coboundary (X : TopCat.{0}) (n : ℕ)
    (c : (mod2SingularCochainComplex.obj (op X)).X n) :
    cochainEquiv X (ZMod 2) (n + 1) ((mod2SingularCochainComplex.obj (op X)).d n (n + 1) c) =
      coboundary (singularFaceComplex X) n (cochainEquiv X (ZMod 2) n c) := by
  funext σ
  rw [cochainEquiv_d_mod2, coboundary_apply]

/-- `ZMod 2`-linear equivalence between cocycles in `mod2SingularCochainComplex` and
`Cocycle (singularFaceComplex X) n`. -/
noncomputable def singularCocycleEquiv (X : TopCat.{0}) (n : ℕ) :
    cocycleKer X (ZMod 2) n ≃ₗ[ZMod 2] Cocycle (singularFaceComplex X) n :=
  LinearEquiv.ofLinearMap
    { toFun := fun z => ⟨cochainEquiv X (ZMod 2) n z.1, by
        change coboundary (singularFaceComplex X) n (cochainEquiv X (ZMod 2) n z.1) = 0
        rw [← cochainEquiv_coboundary,
          show (mod2SingularCochainComplex.obj (op X)).d n (n + 1) z.1 = 0 from z.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    { toFun := fun z => ⟨(cochainEquiv X (ZMod 2) n).symm z.1, by
        rw [LinearMap.mem_ker]
        apply (cochainEquiv X (ZMod 2) (n + 1)).injective
        rw [map_zero, cochainEquiv_coboundary, LinearEquiv.apply_symm_apply]
        exact z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by ext ⟨z, hz⟩; simp)
    (by ext ⟨z, hz⟩; simp)

private lemma singularCocycleEquiv_map_coboundary (X : TopCat.{0}) (n : ℕ) :
    Submodule.map (singularCocycleEquiv X n : cocycleKer X (ZMod 2) n →ₗ[ZMod 2]
        Cocycle (singularFaceComplex X) n)
      (LinearMap.range (cochainSc X (ZMod 2) n).moduleCatToCycles) =
      CoboundaryInCocycle (singularFaceComplex X) n := by
  ext ⟨a, ha⟩
  simp only [Submodule.mem_map, LinearMap.mem_range]
  cases n with
  | zero =>
    constructor
    · rintro ⟨z, ⟨b, hb⟩, hza⟩
      have hd0 : (mod2SingularCochainComplex.obj (op X)).d 0 0 = 0 :=
        (mod2SingularCochainComplex.obj (op X)).shape 0 0 (by simp)
      have hz0 : z.1 = 0 := by
        have h := congrArg Subtype.val hb
        change (mod2SingularCochainComplex.obj (op X)).d 0 0 b = z.1 at h
        rw [hd0] at h; exact h.symm
      have ha0 : a = 0 := by
        have := congrArg Subtype.val hza
        change cochainEquiv X (ZMod 2) 0 z.1 = a at this
        rw [hz0, map_zero] at this; exact this.symm
      exact ha0
    · intro ha0
      change a = 0 at ha0
      refine ⟨0, ⟨0, Subtype.ext (map_zero _)⟩, Subtype.ext ?_⟩
      change cochainEquiv X (ZMod 2) 0 0 = a
      rw [map_zero, ha0]
  | succ m =>
    constructor
    · rintro ⟨z, ⟨b, hb⟩, hza⟩
      refine ⟨cochainEquiv X (ZMod 2) m b, ?_⟩
      rw [← cochainEquiv_coboundary]
      have h1 : (mod2SingularCochainComplex.obj (op X)).d m (m + 1) b = z.1 :=
        congrArg Subtype.val hb
      have h2 : cochainEquiv X (ZMod 2) (m + 1) z.1 = a := congrArg Subtype.val hza
      rw [h1, h2]; rfl
    · rintro ⟨b, hb⟩
      let b' := (cochainEquiv X (ZMod 2) m).symm b
      let z' : cocycleKer X (ZMod 2) (m + 1) :=
        ⟨(mod2SingularCochainComplex.obj (op X)).d m (m + 1) b', by
          rw [LinearMap.mem_ker]
          exact congrArg (fun g => g b')
            ((mod2SingularCochainComplex.obj (op X)).d_comp_d m (m + 1) (m + 2))⟩
      refine ⟨z', ⟨b', rfl⟩, Subtype.ext ?_⟩
      change cochainEquiv X (ZMod 2) (m + 1)
        ((mod2SingularCochainComplex.obj (op X)).d m (m + 1) b') = a
      rw [cochainEquiv_coboundary, LinearEquiv.apply_symm_apply, hb]; rfl

/-- Canonical `ZMod 2`-linear equivalence identifying the simplicial mod-2 cohomology of
`singularFaceComplex X` with Mathlib's `mod2SingularCohomology n` of `X`. -/
noncomputable def singularCohomologyEquiv (X : TopCat.{0}) (n : ℕ) :
    Cohomology (singularFaceComplex X) n ≃ₗ[ZMod 2]
      (mod2SingularCohomology n).obj (op X) :=
  ((Submodule.Quotient.equiv
      (LinearMap.range (cochainSc X (ZMod 2) n).moduleCatToCycles)
      (CoboundaryInCocycle (singularFaceComplex X) n)
      (singularCocycleEquiv X n)
      (singularCocycleEquiv_map_coboundary X n)).symm).trans
    (cohomologyQuotEquiv X (ZMod 2) n).symm

lemma singularCohomologyEquiv_class (X : TopCat.{0}) (n : ℕ)
    (a : Cochain (singularFaceComplex X) n) (ha : coboundary (singularFaceComplex X) n a = 0) :
    singularCohomologyEquiv X n (cohomologyClass a ha) =
      cohomologyMk X (ZMod 2) n ((singularCocycleEquiv X n).symm ⟨a, ha⟩) := rfl

lemma singularCohomologyEquiv_symm_mk (X : TopCat.{0}) (n : ℕ)
    (z : cocycleKer X (ZMod 2) n) :
    (singularCohomologyEquiv X n).symm (cohomologyMk X (ZMod 2) n z) =
      cohomologyClass (cochainEquiv X (ZMod 2) n z.1)
        (show coboundary (singularFaceComplex X) n (cochainEquiv X (ZMod 2) n z.1) = 0 from
          (singularCocycleEquiv X n z).2) := by
  apply (singularCohomologyEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply, singularCohomologyEquiv_class]
  congr 1
  exact ((singularCocycleEquiv X n).symm_apply_apply z).symm

/-- Degree-cast compatibility for `singularCohomologyEquiv`. -/
theorem singularCohomologyEquiv_cast (X : TopCat.{0}) {m n : ℕ} (h : m = n)
    (x : Cohomology (singularFaceComplex X) m) :
    singularCohomologyEquiv X n (SteenrodSquares.cohomologyCast h x) =
      SingularCohomology.cohomologyCast X (ZMod 2) h (singularCohomologyEquiv X m x) := by
  subst h; rfl

/-- **Cup-product unification:** under `singularCohomologyEquiv`, the simplicial cup
product `SteenrodSquares.cohomologyCup` agrees identically with Mathlib-based
`SingularCohomology.cup`. -/
theorem singularCohomologyEquiv_cup (X : TopCat.{0}) (p q : ℕ)
    (x : Cohomology (singularFaceComplex X) p)
    (y : Cohomology (singularFaceComplex X) q) :
    singularCohomologyEquiv X (p + q) (cohomologyCup (singularFaceComplex X) p q x y) =
      SingularCohomology.cup (singularCohomologyEquiv X p x) (singularCohomologyEquiv X q y) := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨b, hb⟩ => ?_
  have ha0 : coboundary (singularFaceComplex X) p a = 0 := ha
  have hb0 : coboundary (singularFaceComplex X) q b = 0 := hb
  change singularCohomologyEquiv X (p + q)
      (cohomologyCup (singularFaceComplex X) p q (cohomologyClass a ha0) (cohomologyClass b hb0)) =
    SingularCohomology.cup (singularCohomologyEquiv X p (cohomologyClass a ha0))
      (singularCohomologyEquiv X q (cohomologyClass b hb0))
  rw [cohomologyCup_class, singularCohomologyEquiv_class, singularCohomologyEquiv_class,
    singularCohomologyEquiv_class, cup_cohomologyMk]
  congr 1
  apply Subtype.ext
  apply (cochainEquiv X (ZMod 2) (p + q)).injective
  funext σ
  change cochainEquiv X (ZMod 2) (p + q) ((cochainEquiv X (ZMod 2) (p + q)).symm
      (cupIAt (singularFaceComplex X) p q 0 (p + q) a b)) σ =
    cochainEquiv X (ZMod 2) (p + q)
      (cochainCup ((cochainEquiv X (ZMod 2) p).symm a) ((cochainEquiv X (ZMod 2) q).symm b)) σ
  rw [LinearEquiv.apply_symm_apply, cochainEquiv_cochainCup, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  have hcup : cupIAt (singularFaceComplex X) p q 0 (p + q) a b σ =
      awCup (singularFaceComplex X) a b σ :=
    congrFun (cupI_zero_eq_awCup (singularFaceComplex X) a b) σ
  rw [hcup, awCup, ofSSet_restrictFace_front, ofSSet_restrictFace_back]

private lemma prev_up_nat' (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.up ℕ).prev_eq_self 0 (by simp)
  | succ m => exact (ComplexShape.up ℕ).prev_eq' rfl

private lemma next_up_nat' (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

private lemma map_cohomologyMk_mod2 {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (z : cocycleKer Y (ZMod 2) n) :
    ((mod2SingularCohomology n).map f.op) (cohomologyMk Y (ZMod 2) n z) =
      cohomologyMk X (ZMod 2) n ⟨(mod2SingularCochainComplex.map f.op).f n z.1, by
        rw [LinearMap.mem_ker]
        have hcomm := congrArg (fun g => g z.1)
          ((mod2SingularCochainComplex.map f.op).comm n (n + 1))
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
        change (mod2SingularCochainComplex.obj (op X)).d n (n + 1)
          ((mod2SingularCochainComplex.map f.op).f n z.1) = 0
        rw [hcomm]
        change (mod2SingularCochainComplex.map f.op).f (n + 1)
          ((mod2SingularCochainComplex.obj (op Y)).d n (n + 1) z.1) = 0
        rw [show (mod2SingularCochainComplex.obj (op Y)).d n (n + 1) z.1 = 0 from z.2,
          map_zero]⟩ := by
  let ψ := mod2SingularCochainComplex.map f.op
  let hz' : ψ.f n z.1 ∈ cocycleKer X (ZMod 2) n := by
    rw [LinearMap.mem_ker]
    have hcomm := congrArg (fun g => g z.1) (ψ.comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    change (mod2SingularCochainComplex.obj (op X)).d n (n + 1) (ψ.f n z.1) = 0
    rw [hcomm]
    change ψ.f (n + 1) ((mod2SingularCochainComplex.obj (op Y)).d n (n + 1) z.1) = 0
    rw [show (mod2SingularCochainComplex.obj (op Y)).d n (n + 1) z.1 = 0 from z.2, map_zero]
  let S₁ := cochainSc Y (ZMod 2) n
  let S₂ := cochainSc X (ZMod 2) n
  let φ : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℕ)
      (n - 1) n (n + 1)).map ψ
  have hnatIso : (mod2SingularCohomology n).map f.op ≫ (cohomologyQuotIso X (ZMod 2) n).hom =
      (cohomologyQuotIso Y (ZMod 2) n).hom ≫
        (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom) := by
    have hnat := congrArg (ShortComplex.homologyFunctor (ModuleCat.{0} (ZMod 2))).map
      ((HomologicalComplex.natIsoSc' (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℕ) (n - 1) n (n + 1)
        (prev_up_nat' n) (next_up_nat' n)).hom.naturality ψ)
    simp only [CategoryTheory.Functor.map_comp] at hnat
    change (mod2SingularCohomology n).map f.op ≫
      (ShortComplex.homologyMapIso _).hom ≫ S₂.moduleCatHomologyIso.hom =
      ((ShortComplex.homologyMapIso _).hom ≫ S₁.moduleCatHomologyIso.hom) ≫
        (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
    exact congrArg (· ≫ S₂.moduleCatHomologyIso.hom) hnat
  apply (cohomologyQuotEquiv X (ZMod 2) n).injective
  have hstep := congrArg (fun g => g (cohomologyMk Y (ZMod 2) n z)) hnatIso
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hstep
  change cohomologyQuotEquiv X (ZMod 2) n
      (((mod2SingularCohomology n).map f.op) (cohomologyMk Y (ZMod 2) n z)) =
    S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
      (S₁.moduleCatHomologyIso.inv (cohomologyQuotEquiv Y (ZMod 2) n (cohomologyMk Y (ZMod 2) n z)))) at hstep
  rw [hstep, cohomologyMk, cohomologyMk, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let zK : S₁.moduleCatLeftHomologyData.K := z
  have h1 := S₁.moduleCatCyclesIso_inv_π_apply zK
  have hnat := congrArg (fun g => g (S₁.moduleCatCyclesIso.inv zK)) (ShortComplex.homologyπ_naturality φ)
  have h2 := S₂.π_moduleCatCyclesIso_hom_apply (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))
  have hcyc : S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK)) =
      (⟨ψ.f n z.1, hz'⟩ : S₂.moduleCatLeftHomologyData.K) := by
    apply Subtype.ext
    have hi := S₂.moduleCatCyclesIso_hom_i_apply (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))
    have hci := congrArg (fun g => g (S₁.moduleCatCyclesIso.inv zK)) (ShortComplex.cyclesMap_i φ)
    have hi1 := S₁.moduleCatCyclesIso_inv_iCycles_apply zK
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci
    change (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK))).1 =
      S₂.iCycles (ShortComplex.cyclesMap φ (S₁.moduleCatCyclesIso.inv zK)) at hi
    rw [hi, hci, hi1]; rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  change S₂.moduleCatHomologyIso.hom (ShortComplex.homologyMap φ
    (S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π zK))) = _
  rw [← h1, hnat, h2, hcyc]; rfl

/-- Naturality of `singularCohomologyEquiv` under continuous maps `f : X ⟶ Y`. -/
theorem singularCohomologyEquiv_map {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (x : Cohomology (singularFaceComplex Y) n) :
    ((mod2SingularCohomology n).map f.op) (singularCohomologyEquiv Y n x) =
      singularCohomologyEquiv X n (cohomologyMap (singularFaceComplexMap f) n x) := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  have ha0 : coboundary (singularFaceComplex Y) n a = 0 := ha
  change ((mod2SingularCohomology n).map f.op) (singularCohomologyEquiv Y n (cohomologyClass a ha0)) =
    singularCohomologyEquiv X n (cohomologyMap (singularFaceComplexMap f) n (cohomologyClass a ha0))
  rw [singularCohomologyEquiv_class, map_cohomologyMk_mod2, cohomologyMap_class,
    singularCohomologyEquiv_class]
  congr 1; apply Subtype.ext
  apply (cochainEquiv X (ZMod 2) n).injective; funext σ
  change cochainEquiv X (ZMod 2) n
      ((mod2SingularCochainComplex.map f.op).f n ((cochainEquiv Y (ZMod 2) n).symm a)) σ =
    cochainEquiv X (ZMod 2) n ((cochainEquiv X (ZMod 2) n).symm
      (SimplicialOrderFaces.pullback (singularFaceComplexMap f) n a)) σ
  rw [cochainEquiv_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [SimplicialOrderFaces.pullback, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-! ## 3. Topological Steenrod Squares on Mathlib's `mod2SingularCohomology` -/

/-- Graded commutativity of the mod-2 singular cup product on any topological space `X`. -/
theorem mod2SingularCohomology_cup_comm (X : TopCat.{0}) (p q : ℕ)
    (x : (mod2SingularCohomology p).obj (op X))
    (y : (mod2SingularCohomology q).obj (op X)) :
    SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_comm p q) (SingularCohomology.cup x y) =
      SingularCohomology.cup y x := by
  let x' := (singularCohomologyEquiv X p).symm x
  let y' := (singularCohomologyEquiv X q).symm y
  have hx : x = singularCohomologyEquiv X p x' := ((singularCohomologyEquiv X p).apply_symm_apply x).symm
  have hy : y = singularCohomologyEquiv X q y' := ((singularCohomologyEquiv X q).apply_symm_apply y).symm
  rw [hx, hy, ← singularCohomologyEquiv_cup, ← singularCohomologyEquiv_cup,
    ← singularCohomologyEquiv_cast, cohomologyCup_comm, SteenrodSquares.cohomologyCast_trans,
    SteenrodSquares.cohomologyCast_rfl]

/-- Topological Steenrod squares `Sq^k : H^n(X; ZMod 2) →ₗ[ZMod 2] H^{n+k}(X; ZMod 2)`
acting directly on Mathlib's mod-2 singular cohomology functor `mod2SingularCohomology`. -/
noncomputable def topSq (X : TopCat.{0}) (n k : ℕ) :
    (mod2SingularCohomology n).obj (op X) →ₗ[ZMod 2]
      (mod2SingularCohomology (n + k)).obj (op X) :=
  ((singularCohomologyEquiv X (n + k) : _ →ₗ[ZMod 2] _).comp
    (SteenrodSquares.sq (singularFaceComplex X) n k)).comp
    ((singularCohomologyEquiv X n).symm : _ →ₗ[ZMod 2] _)

/-- `Sq^0 = id` on mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_zero (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X n 0 x = x := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, sq_zero]
  exact (singularCohomologyEquiv X n).apply_symm_apply x

/-- `Sq^n x = x ⌣ x` in degree `n` on mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_self_eq_cup (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X n n x = SingularCohomology.cup x x := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, sq_self_eq_cup,
    singularCohomologyEquiv_cup, LinearEquiv.apply_symm_apply]

/-- `Sq^k x = 0` whenever `k > n` on mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_of_gt (X : TopCat.{0}) {n k : ℕ} (h : n < k)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X n k x = 0 := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, sq_of_gt _ h, map_zero]

/-- Naturality of topological Steenrod squares under continuous maps `f : X ⟶ Y`. -/
theorem topSq_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n k : ℕ)
    (x : (mod2SingularCohomology n).obj (op Y)) :
    ((mod2SingularCohomology (n + k)).map f.op) (topSq Y n k x) =
      topSq X n k (((mod2SingularCohomology n).map f.op) x) := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, singularCohomologyEquiv_map,
    cohomologyMap_sq]
  congr 2
  apply (singularCohomologyEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply, ← singularCohomologyEquiv_map, LinearEquiv.apply_symm_apply]

/-- **The Topological Cartan Formula** on Mathlib's mod-2 singular cohomology of any
topological space `X : TopCat.{0}`:
`Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y`. -/
theorem topSq_cup_cartan (X : TopCat.{0}) (p q k : ℕ)
    (x : (mod2SingularCohomology p).obj (op X))
    (y : (mod2SingularCohomology q).obj (op X)) :
    topSq X (p + q) k (SingularCohomology.cup x y) =
      ∑ r : Fin (k + 1),
        SingularCohomology.cohomologyCast X (ZMod 2)
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (SingularCohomology.cup (topSq X p r.val x) (topSq X q (k - r.val) y)) := by
  let x' := (singularCohomologyEquiv X p).symm x
  let y' := (singularCohomologyEquiv X q).symm y
  have hx : x = singularCohomologyEquiv X p x' := ((singularCohomologyEquiv X p).apply_symm_apply x).symm
  have hy : y = singularCohomologyEquiv X q y' := ((singularCohomologyEquiv X q).apply_symm_apply y).symm
  rw [hx, hy, ← singularCohomologyEquiv_cup]
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [sq_cup_cartan, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [singularCohomologyEquiv_cast, singularCohomologyEquiv_cup]

/-! ## 4. Non-Vacuity Check on the Topological Space `TopCat.of Bool` -/

/-- Non-vacuous topological check of `topSq`, cup-square, vanishing above degree, and
the Cartan formula on the nontrivial orthogonal idempotents in `H^0(Bool; ZMod 2)`. -/
theorem bool_topSq_checks :
    topSq (TopCat.of Bool) 0 0 boolIdemFalse = boolIdemFalse ∧
    topSq (TopCat.of Bool) 0 0 boolIdemFalse = SingularCohomology.cup boolIdemFalse boolIdemFalse ∧
    topSq (TopCat.of Bool) 0 0 boolIdemFalse ≠ 0 ∧
    topSq (TopCat.of Bool) 0 1 boolIdemFalse = 0 ∧
    topSq (TopCat.of Bool) (0 + 0) 0 (SingularCohomology.cup boolIdemFalse boolIdemTrue) =
      SingularCohomology.cup (topSq (TopCat.of Bool) 0 0 boolIdemFalse)
        (topSq (TopCat.of Bool) 0 0 boolIdemTrue) := by
  refine ⟨topSq_zero _ 0 _, topSq_self_eq_cup _ 0 _, ?_, topSq_of_gt _ Nat.zero_lt_one _, ?_⟩
  · rw [topSq_zero]; exact boolIdem_nontrivial.2.1
  · have h := topSq_cup_cartan (TopCat.of Bool) 0 0 0 boolIdemFalse boolIdemTrue
    rw [Fin.sum_univ_one] at h
    exact h

end SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
