/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LocalEuclideanHomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeHomotopy
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularSubdivision

/-!
# Unconditional Mod-2 Excision, Mayer–Vietoris, and Local Euclidean Homology

This module bridges the concrete `Mod2Homology` / `Mod2RelHomology` interface with
Mathlib's `HomologicalComplex.homology`, `SingularSubdivision`, and `LocalEuclideanHomology`,
obtaining:

1. **Natural bridges:** `chainComplexGradedHomologyEquiv`, `mod2HomologyEquivHMod2`,
   `mod2RelChainComplex`, `mod2RelChainComplexIsoCokernel`, and `mod2RelHomologyEquivCokernel`.
2. **Unconditional excision on `Mod2RelHomology`:** `mod2RelHomology_excision` and
   `mod2RelHomology_excision_open`.
3. **Unconditional Mayer–Vietoris and pair LES data:**
   `mayerVietorisDataOfOpenCover` and `pairLESDataOfPair`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits HomologicalComplex
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Natural Bridges to `HomologicalComplex.homology` -/

private lemma down_prev_eq (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)

private lemma down_next_eq (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero => exact (ComplexShape.down ℕ).next_eq_self 0 (by simp)
  | succ n => exact (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)

private lemma mem_ker_sc'_iff {M : ℕ → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (d : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (C : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ)
    (eX : ∀ n, M n ≃ₗ[ZMod 2] (C.X n : Type))
    (hd : ∀ n x, (C.d (n + 1) n).hom (eX (n + 1) x) = eX n (d n x)) (k : ℕ) (x : M k) :
    x ∈ gradedCycles d k ↔ eX k x ∈ LinearMap.ker (C.sc' (k + 1) k (k - 1)).g.hom := by
  cases k with
  | zero =>
    change x ∈ gradedCycles d 0 ↔ (C.d 0 0).hom (eX 0 x) = 0
    rw [C.shape 0 0 (by simp)]; exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.mem_top⟩
  | succ n =>
    change d n x = 0 ↔ (C.d (n + 1) n).hom (eX (n + 1) x) = 0
    rw [hd n x, map_eq_zero_iff _ (eX n).injective]

/-- Canonical `ZMod 2`-linear equivalence identifying the concrete graded homology of a
`ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ` with Mathlib's `C.homology k`. -/
def chainComplexGradedHomologyEquiv {M : ℕ → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (d : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (C : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ)
    (eX : ∀ n, M n ≃ₗ[ZMod 2] (C.X n : Type))
    (hd : ∀ n x, (C.d (n + 1) n).hom (eX (n + 1) x) = eX n (d n x)) (k : ℕ) :
    GradedHomology d k ≃ₗ[ZMod 2] C.homology k := by
  let S := C.sc' (k + 1) k (k - 1)
  let eZ : gradedCycles d k ≃ₗ[ZMod 2] LinearMap.ker S.g.hom :=
    { toFun := fun z ↦ ⟨eX k z.1, (mem_ker_sc'_iff d C eX hd k z.1).mp z.2⟩
      invFun := fun y ↦ ⟨(eX k).symm y.1, (mem_ker_sc'_iff d C eX hd k _).mpr <| by
        let y' : (C.X k : Type) := y.1
        change eX k ((eX k).symm y') ∈ LinearMap.ker S.g.hom
        rw [(eX k).apply_symm_apply y']; exact y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun z ↦ Subtype.ext ((eX k).symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext ((eX k).apply_symm_apply y.1) }
  have hB : gradedBoundariesInCycles d k =
      (LinearMap.range S.moduleCatToCycles).comap eZ.toLinearMap := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨x, hx⟩; refine ⟨eX (k + 1) x, Subtype.ext ?_⟩
      change (C.d (k + 1) k).hom (eX (k + 1) x) = eX k z
      rw [hd k x]; exact congrArg (eX k) hx
    · rintro ⟨y, hy⟩
      let y' : (C.X (k + 1) : Type) := y
      refine ⟨(eX (k + 1)).symm y', (eX k).injective ?_⟩
      have hy' : (C.d (k + 1) k).hom y' = eX k z := congrArg Subtype.val hy
      change eX k (d k ((eX (k + 1)).symm y')) = eX k z
      rw [← hd k, (eX (k + 1)).apply_symm_apply]; exact hy'
  let eQ : GradedHomology d k ≃ₗ[ZMod 2] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    LinearEquiv.ofLinearMap (Submodule.mapQ _ _ eZ.toLinearMap (by rw [hB]))
      (Submodule.mapQ _ _ eZ.symm.toLinearMap (fun y hy ↦ by rw [hB, Submodule.mem_comap]; simpa using hy))
      (by ext y; exact congrArg (Submodule.mkQ _) (eZ.apply_symm_apply y))
      (by ext z; exact congrArg (Submodule.mkQ _) (eZ.symm_apply_apply z))
  exact eQ.trans ((isoToLinearEquiv S.moduleCatHomologyIso.symm).trans
    (isoToLinearEquiv (C.homologyIsoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).symm))

lemma chainComplexGradedHomologyEquiv_natural
    {M N : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module (ZMod 2) (N n)]
    (dM : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (dN : ∀ n, N (n + 1) →ₗ[ZMod 2] N n)
    {C D : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (eC : ∀ n, M n ≃ₗ[ZMod 2] (C.X n : Type)) (eD : ∀ n, N n ≃ₗ[ZMod 2] (D.X n : Type))
    (hdC : ∀ n x, (C.d (n + 1) n).hom (eC (n + 1) x) = eC n (dM n x))
    (hdD : ∀ n x, (D.d (n + 1) n).hom (eD (n + 1) x) = eD n (dN n x))
    (f : ∀ n, M n →ₗ[ZMod 2] N n) (φ : C ⟶ D)
    (hf : ∀ n x, (φ.f n).hom (eC n x) = eD n (f n x)) (k : ℕ)
    (z : gradedCycles dM k) (hz' : f k z.1 ∈ gradedCycles dN k) :
    (HomologicalComplex.homologyMap φ k).hom
        (chainComplexGradedHomologyEquiv dM C eC hdC k (gradedHomologyMk dM k z)) =
      chainComplexGradedHomologyEquiv dN D eD hdD k (gradedHomologyMk dN k ⟨f k z.1, hz'⟩) := by
  let S := C.sc' (k + 1) k (k - 1); let T := D.sc' (k + 1) k (k - 1)
  let ψ : S ⟶ T := (HomologicalComplex.shortComplexFunctor' _ _ (k + 1) k (k - 1)).map φ
  let zC : S.moduleCatLeftHomologyData.K := ⟨eC k z.1, (mem_ker_sc'_iff dM C eC hdC k z.1).mp z.2⟩
  let zD : T.moduleCatLeftHomologyData.K :=
    ⟨eD k (f k z.1), (mem_ker_sc'_iff dN D eD hdD k (f k z.1)).mp hz'⟩
  have hcyc : (ShortComplex.cyclesMap ψ).hom (S.moduleCatCyclesIso.inv.hom zC) =
      T.moduleCatCyclesIso.inv.hom zD := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i ψ)) (S.moduleCatCyclesIso.inv.hom zC)
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) zC
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom T.moduleCatCyclesIso_inv_iCycles) zD
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2 h3
    change T.iCycles.hom ((ShortComplex.cyclesMap ψ).hom (S.moduleCatCyclesIso.inv.hom zC)) = T.iCycles.hom (T.moduleCatCyclesIso.inv.hom zD)
    rw [h1, h2, h3]; exact hf k z.1
  have hπC := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π) zC
  have hπD := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom T.moduleCatCyclesIso_inv_π) zD
  have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality ψ)) (S.moduleCatCyclesIso.inv.hom zC)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπC hπD hnat
  have hsc' : (ShortComplex.homologyMap ψ).hom (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom zC)) =
      T.moduleCatHomologyIso.inv.hom (T.moduleCatLeftHomologyData.π.hom zD) := by rw [← hπC, ← hπD, hnat, hcyc]
  have h1 : (C.isoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv ≫
      (HomologicalComplex.shortComplexFunctor _ _ k).map φ =
      ψ ≫ (D.isoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv := by
    apply ShortComplex.hom_ext <;> simp [ψ, HomologicalComplex.isoSc']
  have hiso : (C.homologyIsoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv ≫
      HomologicalComplex.homologyMap φ k =
      ShortComplex.homologyMap ψ ≫ (D.homologyIsoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv := by
    change ShortComplex.homologyMap (C.isoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ k).map φ) =
      ShortComplex.homologyMap ψ ≫ ShortComplex.homologyMap (D.isoSc' (k + 1) k (k - 1) (down_prev_eq k) (down_next_eq k)).inv
    rw [← ShortComplex.homologyMap_comp, h1, ShortComplex.homologyMap_comp]
  have hfinal := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hiso)
    (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom zC))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hfinal; rw [hsc'] at hfinal; exact hfinal

/-- Natural equivalence `Mod2Homology X k ≃ₗ[ZMod 2] (HMod2 k).obj (TopCat.of X)`. -/
def mod2HomologyEquivHMod2 (X : Type) [TopologicalSpace X] (k : ℕ) :
    Mod2Homology X k ≃ₗ[ZMod 2] (HMod2 k).obj (TopCat.of X) :=
  chainComplexGradedHomologyEquiv (boundary X) (mod2ChainComplex X)
    (fun n ↦ LinearEquiv.refl (ZMod 2) (Mod2Chain X n)) (fun _ _ ↦ rfl) k

lemma mod2HomologyEquivHMod2_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (x : Mod2Homology X k) :
    ((HMod2 k).map (TopCat.ofHom f)).hom (mod2HomologyEquivHMod2 X k x) =
      mod2HomologyEquivHMod2 Y k (homologyMap f k x) := by
  obtain ⟨z, rfl⟩ := homologyMk_surjective X k x
  exact chainComplexGradedHomologyEquiv_natural (boundary X) (boundary Y)
    (fun n ↦ LinearEquiv.refl (ZMod 2) (Mod2Chain X n))
    (fun n ↦ LinearEquiv.refl (ZMod 2) (Mod2Chain Y n))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (chainMap f)
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Z2Cat).map
      (TopCat.ofHom f))
    (fun _ _ ↦ rfl) k z (chainMap_mem_cycles f z.2)

/-- The concrete relative chain complex `C_*(X, A; 𝔽₂)` as an object of `ChainComplex`. -/
def mod2RelChainComplex (X : Type) [TopologicalSpace X] (A : Set X) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of (ZMod 2) (Mod2RelChain X A n))
    (fun n ↦ ModuleCat.ofHom (relBoundary X A n))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext (relBoundary_relBoundary X A n)))

lemma mod2RelChainComplex_d (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    ((mod2RelChainComplex X A).d (n + 1) n).hom = relBoundary X A n := by
  dsimp only [mod2RelChainComplex]; rw [ChainComplex.of_d]; rfl

private def mod2RelChainObjEquiv (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Mod2RelChain X A n ≃ₗ[ZMod 2] ((mod2RelChainComplex X A).X n : Type) where
  toFun := id; invFun := id; map_add' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  map_smul' r x := by
    change r • x = r • x; fin_cases r
    · exact (zero_smul _ x).trans (zero_smul _ x).symm
    · exact (one_smul _ x).trans (one_smul _ x).symm

/-- Quotient chain map `singularChainComplex (TopCat.of X) ⟶ mod2RelChainComplex X A`. -/
def mod2RelChainComplexπ (X : Type) [TopologicalSpace X] (A : Set X) :
    singularChainComplex (TopCat.of X) ⟶ mod2RelChainComplex X A where
  f n := ModuleCat.ofHom (relChainMk X A n)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ ?_
    change ((mod2RelChainComplex X A).d (n + 1) n).hom (relChainMk X A (n + 1) c) =
      relChainMk X A n (((singularChainComplex (TopCat.of X)).d (n + 1) n).hom c)
    rw [mod2RelChainComplex_d]; exact relBoundary_mk X A n c

/-- Chain map on `mod2RelChainComplex` induced by a `PairMap`. -/
def mod2RelChainComplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : PairMap X A Y B) :
    mod2RelChainComplex X A ⟶ mod2RelChainComplex Y B where
  f n := ModuleCat.ofHom (relChainMap f n)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ ?_
    change ((mod2RelChainComplex Y B).d (n + 1) n).hom (relChainMap f (n + 1) c) =
      relChainMap f n (((mod2RelChainComplex X A).d (n + 1) n).hom c)
    rw [mod2RelChainComplex_d, mod2RelChainComplex_d]; exact relBoundary_relChainMap f n c

/-- Canonical isomorphism `mod2RelChainComplex X A ≅ relChainComplex (TopCat.of X) A`. -/
def mod2RelChainComplexIsoCokernel (X : Type) [TopologicalSpace X] (A : Set X) :
    mod2RelChainComplex X A ≅ relChainComplex (TopCat.of X) A := by
  let iA : singularChainComplex (TopCat.of A) ⟶ singularChainComplex (TopCat.of X) :=
    singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)
  have hzero : ∀ n, subspaceChains X A n ≤ LinearMap.ker ((cokernel.π iA).f n).hom := by
    intro n; rintro _ ⟨a, rfl⟩
    have hc : (iA ≫ cokernel.π iA).f n = 0 := by rw [cokernel.condition]; rfl
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) a
  let toCok : mod2RelChainComplex X A ⟶ relChainComplex (TopCat.of X) A :=
    { f := fun n ↦ ModuleCat.ofHom (Submodule.liftQ (subspaceChains X A n)
        ((cokernel.π iA).f n).hom (hzero n))
      comm' := fun m n hmn ↦ by
        change n + 1 = m at hmn; subst hmn
        apply ModuleCat.hom_ext; refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
        have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((cokernel.π iA).comm (n + 1) n)) c
        change ((relChainComplex (TopCat.of X) A).d (n + 1) n).hom (((cokernel.π iA).f (n + 1)).hom c) =
          (subspaceChains X A n).liftQ ((cokernel.π iA).f n).hom (hzero n)
            (((mod2RelChainComplex X A).d (n + 1) n).hom (relChainMk X A (n + 1) c))
        rw [mod2RelChainComplex_d]
        exact hc.trans (congrArg ((subspaceChains X A n).liftQ ((cokernel.π iA).f n).hom (hzero n))
          (relBoundary_mk X A n c).symm) }
  let fromCok : relChainComplex (TopCat.of X) A ⟶ mod2RelChainComplex X A :=
    cokernel.desc iA (mod2RelChainComplexπ X A)
      (HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩)
  refine ⟨toCok, fromCok, ?_, ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
      Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
    have hdesc : cokernel.π iA ≫ fromCok = mod2RelChainComplexπ X A := cokernel.π_desc _ _ _
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f n) hdesc)) c
  · rw [← cancel_epi (cokernel.π iA)]
    dsimp only [fromCok]; rw [cokernel.π_desc_assoc, Category.comp_id]
    exact HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Canonical equivalence `Mod2RelHomology X A k ≃ₗ[ZMod 2] (mod2RelChainComplex X A).homology k`. -/
def mod2RelHomologyEquivComplexHomology (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Mod2RelHomology X A k ≃ₗ[ZMod 2] (mod2RelChainComplex X A).homology k :=
  chainComplexGradedHomologyEquiv (relBoundary X A) (mod2RelChainComplex X A)
    (mod2RelChainObjEquiv X A) (fun n x ↦ by rw [mod2RelChainComplex_d]; rfl) k

/-- Natural equivalence `Mod2RelHomology X A k ≃ₗ[ZMod 2] (relChainComplex (TopCat.of X) A).homology k`. -/
def mod2RelHomologyEquivCokernel (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Mod2RelHomology X A k ≃ₗ[ZMod 2] (relChainComplex (TopCat.of X) A).homology k :=
  (mod2RelHomologyEquivComplexHomology X A k).trans
    (isoToLinearEquiv ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (mod2RelChainComplexIsoCokernel X A)))

lemma mod2RelHomologyEquivComplexHomology_natural
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : PairMap X A Y B) (k : ℕ) (x : Mod2RelHomology X A k) :
    (HomologicalComplex.homologyMap (mod2RelChainComplexMap f) k).hom
        (mod2RelHomologyEquivComplexHomology X A k x) =
      mod2RelHomologyEquivComplexHomology Y B k (relHomologyMap f k x) := by
  obtain ⟨z, rfl⟩ := relHomologyMk_surjective X A k x
  change (HomologicalComplex.homologyMap (mod2RelChainComplexMap f) k).hom
      (mod2RelHomologyEquivComplexHomology X A k (relHomologyMk X A k z)) =
    mod2RelHomologyEquivComplexHomology Y B k
      (relHomologyMk Y B k ⟨relChainMap f k z.1, relChainMap_mem_relCycles f z.2⟩)
  exact chainComplexGradedHomologyEquiv_natural (relBoundary X A) (relBoundary Y B)
    (mod2RelChainObjEquiv X A) (mod2RelChainObjEquiv Y B)
    (fun n c ↦ by rw [mod2RelChainComplex_d]; rfl)
    (fun n c ↦ by rw [mod2RelChainComplex_d]; rfl)
    (relChainMap f) (mod2RelChainComplexMap f) (fun _ _ ↦ rfl) k z
    (relChainMap_mem_relCycles f z.2)

/-! ### 2. Unconditional Homological Excision on `Mod2RelHomology` -/

/-- The excision inclusion pair map `(X \ Z, A \ Z) ↪ (X, A)`. -/
def excisionPairMap {X : Type} [TopologicalSpace X] (A Z : Set X) :
    PairMap ↥(Zᶜ : Set X) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A) X A :=
  ⟨subspaceInclusion (Zᶜ : Set X), fun _ hx ↦ hx⟩

private lemma excisionHomotopyEquiv_hom_comm {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) :
    (mod2RelChainComplexIsoCokernel ↥(Zᶜ : Set X) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A)).hom ≫
        (excisionHomotopyEquiv (X := TopCat.of X) hZA).hom =
      mod2RelChainComplexMap (excisionPairMap A Z) ≫
        (mod2RelChainComplexIsoCokernel X A).hom := by
  let AZ : Set ↥(Zᶜ : Set X) := (Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A
  let 𝒰 := pairCover (X := TopCat.of X) A (Zᶜ : Set X)
  let iA' := pairLeftIncl (X := TopCat.of X) A (Zᶜ : Set X)
  let iZc := pairRightIncl (X := TopCat.of X) A (Zᶜ : Set X)
  have h1 : cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of ↥(Zᶜ : Set X)) AZ)) ≫
      (excisionHomotopyEquiv (X := TopCat.of X) hZA).hom =
      singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) (Zᶜ : Set X)) ≫
        cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)) := by
    have hstep1 : cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of ↥(Zᶜ : Set X)) AZ)) ≫
        (excisionSmallIso (X := TopCat.of X) A Z).hom = iZc ≫ cokernel.π iA' := cokernel.π_desc _ _ _
    have hiA : iA' ≫ smallChainsIncl (TopCat.of X) 𝒰 =
        singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A) :=
      HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ by
        rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
          SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
    have hstep2 : cokernel.π iA' ≫ cokernel.desc iA'
        (smallChainsIncl (TopCat.of X) 𝒰 ≫ cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)))
        (by rw [← Category.assoc, hiA, cokernel.condition]) =
        smallChainsIncl (TopCat.of X) 𝒰 ≫ cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)) :=
      cokernel.π_desc _ _ _
    have hhom : (excisionHomotopyEquiv (X := TopCat.of X) hZA).hom =
        (excisionSmallIso (X := TopCat.of X) A Z).hom ≫ cokernel.desc iA'
          (smallChainsIncl (TopCat.of X) 𝒰 ≫ cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)))
          (by rw [← Category.assoc, hiA, cokernel.condition]) := rfl
    rw [hhom, ← Category.assoc, hstep1, Category.assoc, hstep2, ← Category.assoc]
    congr 1; refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
      SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  have hπ₁ : mod2RelChainComplexπ ↥(Zᶜ : Set X) AZ ≫ (mod2RelChainComplexIsoCokernel ↥(Zᶜ : Set X) AZ).hom =
      cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of ↥(Zᶜ : Set X)) AZ)) :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  have hπ₂ : mod2RelChainComplexπ X A ≫ (mod2RelChainComplexIsoCokernel X A).hom =
      cokernel.π (singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) A)) :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  have hπm : mod2RelChainComplexπ ↥(Zᶜ : Set X) AZ ≫ mod2RelChainComplexMap (excisionPairMap A Z) =
      singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) (Zᶜ : Set X)) ≫ mod2RelChainComplexπ X A :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  have hcomp : mod2RelChainComplexπ ↥(Zᶜ : Set X) AZ ≫
      (mod2RelChainComplexIsoCokernel ↥(Zᶜ : Set X) AZ).hom ≫ (excisionHomotopyEquiv (X := TopCat.of X) hZA).hom =
      mod2RelChainComplexπ ↥(Zᶜ : Set X) AZ ≫
        mod2RelChainComplexMap (excisionPairMap A Z) ≫ (mod2RelChainComplexIsoCokernel X A).hom := by
    rw [← Category.assoc, hπ₁, h1, ← hπ₂, ← Category.assoc, ← hπm, Category.assoc]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
    Submodule.linearMap_qext _ (LinearMap.ext fun c ↦
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f n) hcomp)) c)

/-- **Unconditional Mod-2 Homological Excision:** If `closure Z ⊆ interior A`, the pair
inclusion `(X \ Z, A \ Z) ↪ (X, A)` induces an isomorphism on `Mod2RelHomology`. -/
def mod2RelHomology_excision {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (k : ℕ) :
    Mod2RelHomology ↥(Zᶜ : Set X) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A) k ≃ₗ[ZMod 2]
      Mod2RelHomology X A k :=
  LinearEquiv.ofBijective (relHomologyMap (excisionPairMap A Z) k) (by
    let e₁ := mod2RelHomologyEquivCokernel ↥(Zᶜ : Set X) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A) k
    let e₂ := mod2RelHomologyEquivCokernel X A k
    let eExc := isoToLinearEquiv (excisionHomologyIso (X := TopCat.of X) hZA k)
    have hcomm : ∀ x, e₂ (relHomologyMap (excisionPairMap A Z) k x) = eExc (e₁ x) := fun x ↦ by
      have hnat := mod2RelHomologyEquivComplexHomology_natural (excisionPairMap A Z) k x
      have hmap := congrArg (fun φ : mod2RelChainComplex ↥(Zᶜ : Set X) _ ⟶
          relChainComplex (TopCat.of X) A ↦ (HomologicalComplex.homologyMap φ k).hom
            (mod2RelHomologyEquivComplexHomology _ _ k x)) (excisionHomotopyEquiv_hom_comm hZA)
      simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply] at hmap
      change (HomologicalComplex.homologyMap (mod2RelChainComplexIsoCokernel X A).hom k).hom
        (mod2RelHomologyEquivComplexHomology X A k (relHomologyMap (excisionPairMap A Z) k x)) = _
      rw [← hnat, ← hmap]; rfl
    have heq : (relHomologyMap (excisionPairMap A Z) k : _ → _) = e₂.symm ∘ eExc ∘ e₁ := by
      ext x; apply e₂.injective; simpa using hcomm x
    rw [heq]; exact e₂.symm.bijective.comp (eExc.bijective.comp e₁.bijective))

@[simp] lemma mod2RelHomology_excision_apply {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (k : ℕ)
    (x : Mod2RelHomology ↥(Zᶜ : Set X) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A) k) :
    mod2RelHomology_excision hZA k x = relHomologyMap (excisionPairMap A Z) k x := rfl

private def complComplPairMap {X : Type} [TopologicalSpace X] (U A : Set X) :
    PairMap ↥U ((Subtype.val : ↥U → X) ⁻¹' A)
      ↥((Uᶜ)ᶜ : Set X) ((Subtype.val : ↥((Uᶜ)ᶜ : Set X) → X) ⁻¹' A) :=
  ⟨⟨fun x ↦ ⟨x.1, by simp [x.2]⟩, continuous_subtype_val.subtype_mk (fun x ↦ by simp [x.2])⟩,
    fun _ hx ↦ hx⟩

private def complComplPairMapInv {X : Type} [TopologicalSpace X] (U A : Set X) :
    PairMap ↥((Uᶜ)ᶜ : Set X) ((Subtype.val : ↥((Uᶜ)ᶜ : Set X) → X) ⁻¹' A)
      ↥U ((Subtype.val : ↥U → X) ⁻¹' A) :=
  ⟨⟨fun x ↦ ⟨x.1, by simpa using x.2⟩, continuous_subtype_val.subtype_mk (fun x ↦ by simpa using x.2)⟩,
    fun _ hx ↦ hx⟩

/-- Open-neighborhood form of excision: if `U` is open with `Uᶜ ⊆ interior A`, then
`(U, U ∩ A) ↪ (X, A)` induces an isomorphism on `Mod2RelHomology`. -/
def mod2RelHomology_excision_open {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (k : ℕ) :
    Mod2RelHomology ↥U ((Subtype.val : ↥U → X) ⁻¹' A) k ≃ₗ[ZMod 2] Mod2RelHomology X A k := by
  have hcl : closure (Uᶜ : Set X) ⊆ interior A := by rwa [hU.isClosed_compl.closure_eq]
  let isoU : Mod2RelHomology ↥U ((Subtype.val : ↥U → X) ⁻¹' A) k ≃ₗ[ZMod 2]
      Mod2RelHomology ↥((Uᶜ)ᶜ : Set X) ((Subtype.val : ↥((Uᶜ)ᶜ : Set X) → X) ⁻¹' A) k :=
    LinearEquiv.ofLinearMap (relHomologyMap (complComplPairMap U A) k)
      (relHomologyMap (complComplPairMapInv U A) k)
      (by rw [← relHomologyMap_comp]; exact relHomologyMap_id _ _ k)
      (by rw [← relHomologyMap_comp]; exact relHomologyMap_id _ _ k)
  exact isoU.trans (mod2RelHomology_excision hcl k)

@[simp] lemma mod2RelHomology_excision_open_apply {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (k : ℕ)
    (x : Mod2RelHomology ↥U ((Subtype.val : ↥U → X) ⁻¹' A) k) :
    mod2RelHomology_excision_open hU hUA k x =
      relHomologyMap ⟨subspaceInclusion U, fun _ hx ↦ hx⟩ k x := by
  change relHomologyMap (excisionPairMap A Uᶜ) k (relHomologyMap (complComplPairMap U A) k x) = _
  rw [← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl

/-! ### 3. Unconditional Mayer–Vietoris Data and Local Euclidean Homology -/

lemma mod2_neg_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x := by
  have h2 : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  rw [two_smul] at h2; exact neg_eq_iff_add_eq_zero.mpr h2

def singularHomologyIsoHMod2 (X : Type) [TopologicalSpace X] (k : ℕ) :
    (singularChainComplex (TopCat.of X)).homology k ≅ (HMod2 k).obj (TopCat.of X) :=
  eqToIso rfl

def homologyBiprodIsoProd {A B : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (k : ℕ) :
    (A ⊞ B).homology k ≅ ModuleCat.of (ZMod 2) (A.homology k × B.homology k) where
  hom := ModuleCat.ofHom <| LinearMap.prod
    (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) k).hom
    (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) k).hom
  inv := ModuleCat.ofHom <| LinearMap.coprod
    (HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) k).hom
    (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) k).hom
  hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    have htot := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ (HomologicalComplex.homologyMap φ k).hom x)
      (biprod.total (X := A) (Y := B))
    rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at htot
    exact htot
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
    have hff := congrArg (fun φ : A ⟶ A ↦ (HomologicalComplex.homologyMap φ k).hom a) (biprod.inl_fst (X := A) (Y := B))
    have hrf := congrArg (fun φ : B ⟶ A ↦ (HomologicalComplex.homologyMap φ k).hom b) (biprod.inr_fst (X := A) (Y := B))
    have hfs := congrArg (fun φ : A ⟶ B ↦ (HomologicalComplex.homologyMap φ k).hom a) (biprod.inl_snd (X := A) (Y := B))
    have hrs := congrArg (fun φ : B ⟶ B ↦ (HomologicalComplex.homologyMap φ k).hom b) (biprod.inr_snd (X := A) (Y := B))
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id,
      HomologicalComplex.homologyMap_zero, ModuleCat.hom_comp, ModuleCat.hom_id,
      ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at hff hrf hfs hrs
    exact Prod.ext
      (by change (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) k).hom
            ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) k).hom a +
             (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) k).hom b) = a
          rw [map_add, hff, hrf, add_zero])
      (by change (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) k).hom
            ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) k).hom a +
             (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) k).hom b) = b
          rw [map_add, hfs, hrs, zero_add])

private def mvProdIso {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    (singularChainComplex (TopCat.of U) ⊞ singularChainComplex (TopCat.of V)).homology k ≅
      ModuleCat.of F2 ((HMod2 k).obj (TopCat.of ↥U) × (HMod2 k).obj (TopCat.of ↥V)) :=
  (homologyBiprodIsoProd k).trans (eqToIso rfl)

private lemma mv_hf {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).f k ≫
      (mvProdIso U V k).hom = (singularHomologyIsoHMod2 ↥(U ∩ V) k).hom ≫ mvIncl U V k := by
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  let iUV_U : TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of ↥U := interInclLeft U V
  let iUV_V : TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of ↥V := interInclRight U V
  have h1 := congrArg (fun φ : singularChainComplex (TopCat.of ↥(U ∩ V)) ⟶
      singularChainComplex (TopCat.of ↥U) ↦ (HomologicalComplex.homologyMap φ k).hom x)
    (biprod.lift_fst (singularChainMap iUV_U) (singularChainMap iUV_V))
  have h2 := congrArg (fun φ : singularChainComplex (TopCat.of ↥(U ∩ V)) ⟶
      singularChainComplex (TopCat.of ↥V) ↦ (HomologicalComplex.homologyMap φ k).hom x)
    (biprod.lift_snd (singularChainMap iUV_U) (singularChainMap iUV_V))
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  exact Prod.ext h1 (by change _ = -(((HMod2 k).map iUV_V).hom x); rw [mod2_neg_eq]; exact h2)

private lemma mv_hg {X : Type} [TopologicalSpace X] {U V : Set X}
    (hCov : (⋃ b : Bool, interior (pairCover (X := TopCat.of X) U V b)) = Set.univ) (k : ℕ) :
    (mvProdIso U V k).inv ≫
      HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k ≫
      (smallChainsHomologyIso (TopCat.of X) (pairCover U V) hCov k).hom ≫
      (singularHomologyIsoHMod2 X k).hom = mvSum U V k := by
  let CU := singularChainComplex (TopCat.of U); let CV := singularChainComplex (TopCat.of V)
  have hl : (biprod.inl : CU ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g ≫
      smallChainsIncl (TopCat.of X) (pairCover U V) = singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) U) := by
    rw [← Category.assoc, show (biprod.inl : CU ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g =
      pairLeftIncl (X := TopCat.of X) U V from biprod.inl_desc _ _]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  have hr : (biprod.inr : CV ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g ≫
      smallChainsIncl (TopCat.of X) (pairCover U V) = singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) V) := by
    rw [← Category.assoc, show (biprod.inr : CV ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g =
      pairRightIncl (X := TopCat.of X) U V from biprod.inr_desc _ _]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  apply ModuleCat.hom_ext; refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
  let a' : CU.homology k := a; let b' : CV.homology k := b
  have h1 := congrArg (fun φ : CU ⟶ singularChainComplex (TopCat.of X) ↦ (HomologicalComplex.homologyMap φ k).hom a') hl
  have h2 := congrArg (fun φ : CV ⟶ singularChainComplex (TopCat.of X) ↦ (HomologicalComplex.homologyMap φ k).hom b') hr
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  have hL : ((mvProdIso U V k).inv ≫ HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k ≫
      (smallChainsHomologyIso (TopCat.of X) (pairCover U V) hCov k).hom ≫ (singularHomologyIsoHMod2 X k).hom).hom (a, b) =
      (HomologicalComplex.homologyMap (smallChainsIncl (TopCat.of X) (pairCover U V)) k).hom
        ((HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k).hom
          ((HomologicalComplex.homologyMap (biprod.inl : CU ⟶ CU ⊞ CV) k).hom a' +
           (HomologicalComplex.homologyMap (biprod.inr : CV ⟶ CU ⊞ CV) k).hom b')) := rfl
  rw [hL, map_add, map_add]; exact congrArg₂ (· + ·) h1 h2

/-- Unconditional `LocalEuclideanHomology.MayerVietorisData` for any open cover `U ∪ V = Set.univ`. -/
def mayerVietorisDataOfOpenCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) : MayerVietorisData U V := by
  have hCov : (⋃ b : Bool, interior (pairCover (X := TopCat.of X) U V b)) = Set.univ :=
    pairCover_interior_eq_univ (X := TopCat.of X) (U := U) (V := V)
      (by rw [hU.interior_eq, hV.interior_eq, hUV])
  have hSE := mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V
  let eProd (k : ℕ) := mvProdIso U V k
  let eSmall (k : ℕ) :=
    (smallChainsHomologyIso (TopCat.of X) (pairCover U V) hCov k).trans (singularHomologyIsoHMod2 X k)
  let eInter (k : ℕ) := singularHomologyIsoHMod2 ↥(U ∩ V : Set X) k
  have hrel (k : ℕ) : (ComplexShape.down ℕ).Rel (k + 1) k := rfl
  have hg' : ∀ k, (eProd k).inv ≫ HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k ≫
      (eSmall k).hom = mvSum U V k := fun k ↦ mv_hg hCov k
  have hgf : ∀ k, (eProd k).hom ≫ mvSum U V k =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k ≫ (eSmall k).hom :=
    fun k ↦ by rw [← hg' k, Iso.hom_inv_id_assoc]
  have hδ : ∀ k, (eSmall (k + 1)).hom ≫ ((eSmall (k + 1)).inv ≫ hSE.δ (k + 1) k (hrel k) ≫ (eInter k).hom) =
      hSE.δ (k + 1) k (hrel k) ≫ (eInter k).hom := fun k ↦
    Iso.hom_inv_id_assoc (eSmall (k + 1)) (hSE.δ (k + 1) k (hrel k) ≫ (eInter k).hom)
  refine
    { isOpen_U := hU, isOpen_V := hV, union_eq_univ := hUV
      connecting := fun k ↦ (eSmall (k + 1)).inv ≫ hSE.δ (k + 1) k (hrel k) ≫ (eInter k).hom
      mvSum_comp_connecting := fun k ↦ by
        rw [← hg' (k + 1), Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
          hSE.comp_δ_assoc (k + 1) k (hrel k), zero_comp, comp_zero]
      connecting_comp_mvIncl := fun k ↦ by
        rw [Category.assoc, Category.assoc, ← mv_hf U V k,
          hSE.δ_comp_assoc (k + 1) k (hrel k), zero_comp, comp_zero]
      surj_mvSum_zero := by
        rw [← hg' 0, ← ModuleCat.epi_iff_surjective]; have := hSE.epi_g
        have : Epi (HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g 0) :=
          HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
        infer_instance
      exact_at_prod := fun k ↦ ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
        (S₂ := ShortComplex.mk _ _ _) (eInter k) (eProd k) (eSmall k) (mv_hf U V k).symm (hgf k)) (hSE.homology_exact₂ k)
      exact_at_X := fun k ↦ ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
        (S₂ := ShortComplex.mk _ _ _) (eProd (k + 1)) (eSmall (k + 1)) (eInter k) (hgf (k + 1)) (hδ k))
        (hSE.homology_exact₃ (k + 1) k (hrel k))
      exact_at_inter := fun k ↦ ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
        (S₂ := ShortComplex.mk _ _ _) (eSmall (k + 1)) (eInter k) (eProd k) (hδ k) (mv_hf U V k).symm)
        (hSE.homology_exact₁ (k + 1) k (hrel k)) }

/-- Unconditional `LocalEuclideanHomology.PairLESData` from `Mod2RelativeHomology`. -/
def pairLESDataOfPair (X : Type) [TopologicalSpace X] (A : Set X) : PairLESData X A where
  relHomology k := ModuleCat.of (ZMod 2) (Mod2RelHomology X A k)
  relMap k := ModuleCat.ofHom ((quotHomologyMap X A k).comp (mod2HomologyEquivHMod2 X k).symm.toLinearMap)
  connecting k := ModuleCat.ofHom ((mod2HomologyEquivHMod2 A k).toLinearMap.comp (relBoundaryMap X A k))
  incl_comp_relMap k := ModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
    have hnat := mod2HomologyEquivHMod2_natural (subspaceInclusion A) k ((mod2HomologyEquivHMod2 A k).symm a)
    simp only [LinearEquiv.apply_symm_apply] at hnat
    change quotHomologyMap X A k ((mod2HomologyEquivHMod2 X k).symm
      (((HMod2 k).map (TopCat.ofHom (subspaceInclusion A))).hom a)) = 0
    rw [hnat, LinearEquiv.symm_apply_apply]
    exact LinearMap.mem_ker.mp ((exact_incl_quot_homology X A k) ▸ ⟨_, rfl⟩)
  relMap_comp_connecting k := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change mod2HomologyEquivHMod2 A k (relBoundaryMap X A k (quotHomologyMap X A (k + 1) _)) = 0
    rw [LinearMap.mem_ker.mp ((exact_quot_relBoundary_homology X A k) ▸ ⟨_, rfl⟩), map_zero]
  connecting_comp_incl k := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    change ((HMod2 k).map (TopCat.ofHom (subspaceInclusion A))).hom
      (mod2HomologyEquivHMod2 A k (relBoundaryMap X A k z)) = 0
    rw [mod2HomologyEquivHMod2_natural,
      LinearMap.mem_ker.mp ((exact_relBoundary_incl_homology X A k) ▸ ⟨z, rfl⟩), map_zero]
  surj_relMap_zero := (quotHomologyMap_zero_surjective X A).comp (mod2HomologyEquivHMod2 X 0).symm.surjective
  exact_at_X k := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext x
    change (∃ a, ((HMod2 k).map (TopCat.ofHom (subspaceInclusion A))).hom a = x) ↔
      quotHomologyMap X A k ((mod2HomologyEquivHMod2 X k).symm x) = 0
    rw [← LinearMap.mem_ker, ← exact_incl_quot_homology X A k]
    constructor
    · rintro ⟨a, rfl⟩; refine ⟨(mod2HomologyEquivHMod2 A k).symm a, (mod2HomologyEquivHMod2 X k).injective ?_⟩
      dsimp only [inclHomologyMap]; rw [LinearEquiv.apply_symm_apply, ← mod2HomologyEquivHMod2_natural]; simp
    · rintro ⟨a, ha⟩; refine ⟨mod2HomologyEquivHMod2 A k a, ?_⟩
      dsimp only [inclHomologyMap] at ha; rw [mod2HomologyEquivHMod2_natural]
      exact (mod2HomologyEquivHMod2 X k).symm.injective (by simpa using ha)
  exact_at_rel k := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext z
    change (∃ x, quotHomologyMap X A (k + 1) ((mod2HomologyEquivHMod2 X (k + 1)).symm x) = z) ↔
      mod2HomologyEquivHMod2 A k (relBoundaryMap X A k z) = 0
    rw [map_eq_zero_iff _ (mod2HomologyEquivHMod2 A k).injective,
      ← LinearMap.mem_ker, ← exact_quot_relBoundary_homology X A k]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩, fun ⟨y, hy⟩ ↦ ⟨mod2HomologyEquivHMod2 X (k + 1) y, by simpa using hy⟩⟩
  exact_at_A k := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext a
    change (∃ z, mod2HomologyEquivHMod2 A k (relBoundaryMap X A k z) = a) ↔
      ((HMod2 k).map (TopCat.ofHom (subspaceInclusion A))).hom a = 0
    have h1 : ((HMod2 k).map (TopCat.ofHom (subspaceInclusion A))).hom a = 0 ↔
        inclHomologyMap X A k ((mod2HomologyEquivHMod2 A k).symm a) = 0 := by
      have hnat := mod2HomologyEquivHMod2_natural (subspaceInclusion A) k ((mod2HomologyEquivHMod2 A k).symm a)
      simp only [LinearEquiv.apply_symm_apply] at hnat
      rw [hnat, map_eq_zero_iff _ (mod2HomologyEquivHMod2 X k).injective]; rfl
    rw [h1, ← LinearMap.mem_ker, ← exact_relBoundary_incl_homology X A k]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, LinearEquiv.symm_apply_apply]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz, LinearEquiv.apply_symm_apply]⟩⟩

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
