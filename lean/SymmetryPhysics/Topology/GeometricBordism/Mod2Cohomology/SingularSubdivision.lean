/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SmallChains

/-!
# Mod-2 Singular Excision and Mayer–Vietoris

Building on barycentric subdivision (`BarycentricSubdivision`) and the small-chains
strong deformation retract (`SmallChains`), this module proves:
1. **Excision:** For any topological space `X` and subsets `Z, A : Set X` with
   `closure Z ⊆ interior A`, the inclusion `(X \ Z, A \ Z) ↪ (X, A)` induces an explicit
   chain homotopy equivalence `excisionHomotopyEquiv` on relative mod-2 singular chain
   complexes, yielding both homological excision (`excisionHomologyIso`) and dual
   cohomological excision (`excisionCohomologyIso`).
2. **Mayer–Vietoris:** For any cover `{U, V}` of `X` with `interior U ∪ interior V = Set.univ`,
   the short complex `0 → C_*(U ∩ V) → C_*(U) ⊞ C_*(V) → smallChains X {U, V} → 0` admits
   an explicit degreewise splitting (`mayerVietorisDegreeSplitting`), proving exactness of
   both the chain-level Mayer–Vietoris short exact sequence (`mayerVietorisShortComplex_shortExact`),
   its long exact sequence in homology via `HomologicalComplex.HomologySequence`, and the
   dual cohomological Mayer–Vietoris short exact sequence
   (`mayerVietorisCochainShortComplex_shortExact`).
3. **Concrete sanity check:** Verification of small-chains equivalence, excision, and
   Mayer–Vietoris on `ℝ` covered by `(-∞, 1)` and `(0, ∞)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

open CategoryTheory Limits Simplicial
open scoped BigOperators

/-! ### 1. Relative Chain Complexes and Subspace Simplex Lifting -/

/-- Continuous inclusion of a subspace `A : Set X` into `X`. -/
def subspaceIncl {X : TopCat.{0}} (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Relative mod-2 singular chain complex `C_*(X, A; 𝔽₂) := C_*(X) / C_*(A)`. -/
noncomputable abbrev relChainComplex (X : TopCat.{0}) (A : Set X) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  cokernel (singularChainMap (subspaceIncl A))

/-- Degreewise universal property of a cokernel in `ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ`. -/
noncomputable def cokernelDescDeg {A B : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (f : A ⟶ B) {n : ℕ} {T : ModuleCat.{0} (ZMod 2)} (g : B.X n ⟶ T) (hg : f.f n ≫ g = 0) :
    (cokernel f).X n ⟶ T :=
  (PreservesCokernel.iso (HomologicalComplex.eval _ _ n) f).hom ≫
    cokernel.desc ((HomologicalComplex.eval _ _ n).map f) g hg

@[simp] lemma cokernelπ_f_cokernelDescDeg {A B : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (f : A ⟶ B) {n : ℕ} {T : ModuleCat.{0} (ZMod 2)} (g : B.X n ⟶ T) (hg : f.f n ≫ g = 0) :
    (cokernel.π f).f n ≫ cokernelDescDeg f g hg = g := by
  have hπ := PreservesCokernel.π_iso_hom
    (HomologicalComplex.eval (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) n) f
  change ((HomologicalComplex.eval (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) n).map
      (cokernel.π f)) ≫
    (PreservesCokernel.iso
      (HomologicalComplex.eval (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) n) f).hom ≫
    cokernel.desc ((HomologicalComplex.eval _ _ n).map f) g hg = g
  rw [← Category.assoc, hπ]
  exact cokernel.π_desc ((HomologicalComplex.eval _ _ n).map f) g hg

instance epi_cokernelπ_f {A B : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (f : A ⟶ B) (n : ℕ) :
    Epi ((cokernel.π f).f n) :=
  inferInstanceAs (Epi ((HomologicalComplex.eval _ _ n).map (cokernel.π f)))

/-- Lift a singular simplex in `X` whose range lies in a subspace `S : Set X` to `TopCat.of S`. -/
noncomputable def liftSimplexToSubspace {X : TopCat.{0}} {S : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (hσ : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ S) :
    (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌ :=
  ((TopCat.of S).toSSetObjEquiv (.op ⦋n⦌)).symm
    ⟨fun t => ⟨X.toSSetObjEquiv (.op ⦋n⦌) σ t, hσ ⟨t, rfl⟩⟩,
      Continuous.subtype_mk (X.toSSetObjEquiv (.op ⦋n⦌) σ).continuous _⟩

lemma map_subspaceIncl_lift {X : TopCat.{0}} {S : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (hσ : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ S) :
    (TopCat.toSSet.map (subspaceIncl S)).app (.op ⦋n⦌) (liftSimplexToSubspace σ hσ) = σ := by
  apply (X.toSSetObjEquiv (.op ⦋n⦌)).injective; ext t; rfl

lemma liftSimplexToSubspace_map_subspaceIncl {X : TopCat.{0}} {S : Set X} {n : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌)
    (hτ : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
      ((TopCat.toSSet.map (subspaceIncl S)).app (.op ⦋n⦌) τ)) ⊆ S) :
    liftSimplexToSubspace ((TopCat.toSSet.map (subspaceIncl S)).app (.op ⦋n⦌) τ) hτ = τ := by
  apply ((TopCat.of S).toSSetObjEquiv (.op ⦋n⦌)).injective; ext t; rfl

lemma liftSimplexToSubspace_δ {X : TopCat.{0}} {S : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (hσ : Set.range (X.toSSetObjEquiv (.op ⦋n + 1⦌) σ) ⊆ S)
    (j : Fin (n + 2))
    (hδ : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) ((TopCat.toSSet.obj X).δ j σ)) ⊆ S) :
    (TopCat.toSSet.obj (TopCat.of S)).δ j (liftSimplexToSubspace σ hσ) =
      liftSimplexToSubspace ((TopCat.toSSet.obj X).δ j σ) hδ := by
  apply ((TopCat.of S).toSSetObjEquiv (.op ⦋n⦌)).injective; ext t; rfl

/-! ### 2. Mod-2 Excision (Chain Homotopy Equivalence, Homology, and Dual Cohomology) -/

/-- Two-set cover `{U, V}` indexed by `Bool`. -/
def pairCover {X : TopCat.{0}} (U V : Set X) : Bool → Set X :=
  fun b => if b then U else V

lemma pairCover_interior_eq_univ {X : TopCat.{0}} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) :
    (⋃ b : Bool, interior (pairCover U V b)) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Bool.exists_bool, pairCover,
    Bool.false_eq_true, ↓reduceIte]
  have hx : x ∈ interior U ∪ interior V := by rw [hUV]; trivial
  exact hx.symm

lemma excisionCover_interior_eq_univ {X : TopCat.{0}} {A Z : Set X}
    (hZA : closure Z ⊆ interior A) :
    (⋃ b : Bool, interior (pairCover A (Zᶜ : Set X) b)) = Set.univ := by
  refine pairCover_interior_eq_univ ?_
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, interior_compl, Set.mem_compl_iff]
  exact (em (x ∈ closure Z)).elim (fun h => Or.inl (hZA h)) Or.inr

/-- Inclusion `C_*(U) ⟶ smallChains X (pairCover U V)`. -/
noncomputable abbrev pairLeftIncl {X : TopCat.{0}} (U V : Set X) :
    singularChainComplex (TopCat.of U) ⟶ smallChains X (pairCover U V) :=
  SSet.chainComplexMap (X := TopCat.toSSet.obj (TopCat.of U)) (Y := smallSSet X (pairCover U V))
    { app := fun m => TypeCat.ofHom fun τ =>
        ⟨(TopCat.toSSet.map (subspaceIncl U)).app m τ,
          ⟨true, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of U).toSSetObjEquiv m τ t).2⟩⟩
      naturality := fun _ _ _ => by ext τ; rfl } Mod2

/-- Inclusion `C_*(V) ⟶ smallChains X (pairCover U V)`. -/
noncomputable abbrev pairRightIncl {X : TopCat.{0}} (U V : Set X) :
    singularChainComplex (TopCat.of V) ⟶ smallChains X (pairCover U V) :=
  SSet.chainComplexMap (X := TopCat.toSSet.obj (TopCat.of V)) (Y := smallSSet X (pairCover U V))
    { app := fun m => TypeCat.ofHom fun τ =>
        ⟨(TopCat.toSSet.map (subspaceIncl V)).app m τ,
          ⟨false, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of V).toSSetObjEquiv m τ t).2⟩⟩
      naturality := fun _ _ _ => by ext τ; rfl } Mod2

/-- Algebraic isomorphism `C_*(X \ Z, A \ Z) ≅ smallChains X {A, X \ Z} / C_*(A)`. -/
noncomputable def excisionSmallIso {X : TopCat.{0}} (A Z : Set X) :
    relChainComplex (TopCat.of (Zᶜ : Set X)) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A) ≅
      cokernel (pairLeftIncl A (Zᶜ : Set X)) := by
  classical
  let 𝒰 := pairCover A (Zᶜ : Set X)
  let AZ : Set (TopCat.of (Zᶜ : Set X)) := (Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A
  let iA' := pairLeftIncl A (Zᶜ : Set X)
  let iZc := pairRightIncl A (Zᶜ : Set X)
  have hcompat : singularChainMap (subspaceIncl AZ) ≫ iZc ≫ cokernel.π iA' = 0 := by
    let inclAZA : TopCat.of AZ ⟶ TopCat.of A :=
      TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hfac : singularChainMap (subspaceIncl AZ) ≫ iZc = singularChainMap inclAZA ≫ iA' := by
      refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
        SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, ← Category.assoc,
        SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
      congr 1
    rw [← Category.assoc, hfac, Category.assoc, cokernel.condition, comp_zero]
  let φ : relChainComplex (TopCat.of (Zᶜ : Set X)) AZ ⟶ cokernel iA' :=
    cokernel.desc _ (iZc ≫ cokernel.π iA') hcompat
  let ψ0 : smallChains X 𝒰 ⟶ relChainComplex (TopCat.of (Zᶜ : Set X)) AZ :=
    { f := fun n => descChain fun σ =>
        if hA : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ A then 0
        else
          have hZ : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ Zᶜ := by
            rcases σ.2 with ⟨b, hb⟩; cases b with
            | true => exact absurd hb hA
            | false => exact hb
          (TopCat.toSSet.obj (TopCat.of (Zᶜ : Set X))).ιChainComplex (liftSimplexToSubspace σ.1 hZ) ≫
            (cokernel.π (singularChainMap (subspaceIncl AZ))).f n
      comm' := fun m n hmn => by
        change n + 1 = m at hmn; subst hmn
        refine SSet.chainComplex_hom_ext fun σ => ?_
        rw [← Category.assoc, ι_descChain, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
        by_cases hA : Set.range (X.toSSetObjEquiv (.op ⦋n + 1⦌) σ.1) ⊆ A
        · rw [dif_pos hA, zero_comp]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, ι_descChain]
          have hAj : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) ((smallSSet X 𝒰).δ j σ).1) ⊆ A := by
            rintro x ⟨t, rfl⟩; exact hA ⟨stdSimplex.map j.succAbove t, rfl⟩
          rw [dif_pos hAj]
        · have hZ : Set.range (X.toSSetObjEquiv (.op ⦋n + 1⦌) σ.1) ⊆ Zᶜ := by
            rcases σ.2 with ⟨b, hb⟩; cases b with
            | true => exact absurd hb hA
            | false => exact hb
          rw [dif_neg hA, Category.assoc]
          have hπcomm : (cokernel.π (singularChainMap (subspaceIncl AZ))).f (n + 1) ≫
              (relChainComplex (TopCat.of (Zᶜ : Set X)) AZ).d (n + 1) n =
              (singularChainComplex (TopCat.of (Zᶜ : Set X))).d (n + 1) n ≫
                (cokernel.π (singularChainMap (subspaceIncl AZ))).f n :=
            (cokernel.π (singularChainMap (subspaceIncl AZ))).comm (n + 1) n
          rw [hπcomm, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow,
            Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, ι_descChain]
          have hZj : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) ((smallSSet X 𝒰).δ j σ).1) ⊆ Zᶜ := by
            rintro x ⟨t, rfl⟩; exact hZ ⟨stdSimplex.map j.succAbove t, rfl⟩
          by_cases hAj : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) ((smallSSet X 𝒰).δ j σ).1) ⊆ A
          · rw [dif_pos hAj, liftSimplexToSubspace_δ σ.1 hZ j hZj]
            have hAZj : Set.range ((TopCat.of (Zᶜ : Set X)).toSSetObjEquiv (.op ⦋n⦌)
                (liftSimplexToSubspace ((TopCat.toSSet.obj X).δ j σ.1) hZj)) ⊆ AZ := by
              rintro ⟨x, hx⟩ ⟨t, ht⟩
              have ht' : X.toSSetObjEquiv (.op ⦋n⦌) ((TopCat.toSSet.obj X).δ j σ.1) t = x :=
                congrArg Subtype.val ht
              show x ∈ A; rw [← ht']; exact hAj ⟨t, rfl⟩
            let τ := liftSimplexToSubspace (X := TopCat.of (Zᶜ : Set X)) (S := AZ)
              (liftSimplexToSubspace ((TopCat.toSSet.obj X).δ j σ.1) hZj) hAZj
            have hτ : (TopCat.toSSet.map (subspaceIncl AZ)).app (.op ⦋n⦌) τ =
                liftSimplexToSubspace ((TopCat.toSSet.obj X).δ j σ.1) hZj :=
              map_subspaceIncl_lift _ hAZj
            rw [← hτ, ← SSet.ι_chainComplexMap_f, Category.assoc]
            have hcond : (singularChainMap (subspaceIncl AZ) ≫
                cokernel.π (singularChainMap (subspaceIncl AZ))).f n = 0 := by
              rw [cokernel.condition]; rfl
            rw [← HomologicalComplex.comp_f, hcond, comp_zero]
          · rw [dif_neg hAj, liftSimplexToSubspace_δ σ.1 hZ j hZj]; rfl }
  have hψ0 : iA' ≫ ψ0 = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
      HomologicalComplex.zero_f, comp_zero]
    change (smallSSet X 𝒰).ιChainComplex _ ≫ descChain _ = 0
    rw [ι_descChain, dif_pos (by rintro _ ⟨t, rfl⟩; exact ((TopCat.of A).toSSetObjEquiv (.op ⦋n⦌) τ t).2)]
  let ψ : cokernel iA' ⟶ relChainComplex (TopCat.of (Zᶜ : Set X)) AZ := cokernel.desc iA' ψ0 hψ0
  refine ⟨φ, ψ, ?_, ?_⟩
  · rw [← cancel_epi (cokernel.π (singularChainMap (subspaceIncl AZ)))]
    rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
    change (smallSSet X 𝒰).ιChainComplex _ ≫ descChain _ = _
    rw [ι_descChain]
    change (if hA : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
        ((TopCat.toSSet.map (subspaceIncl (Zᶜ : Set X))).app (.op ⦋n⦌) τ)) ⊆ A then 0
      else (TopCat.toSSet.obj (TopCat.of (Zᶜ : Set X))).ιChainComplex
        (liftSimplexToSubspace ((TopCat.toSSet.map (subspaceIncl (Zᶜ : Set X))).app (.op ⦋n⦌) τ) _) ≫
        (cokernel.π (singularChainMap (subspaceIncl AZ))).f n) = _
    by_cases hA : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
        ((TopCat.toSSet.map (subspaceIncl (Zᶜ : Set X))).app (.op ⦋n⦌) τ)) ⊆ A
    · rw [dif_pos hA]
      have hAZ : Set.range ((TopCat.of (Zᶜ : Set X)).toSSetObjEquiv (.op ⦋n⦌) τ) ⊆ AZ := by
        rintro ⟨x, hx⟩ ⟨t, ht⟩
        have ht' : X.toSSetObjEquiv (.op ⦋n⦌)
            ((TopCat.toSSet.map (subspaceIncl (Zᶜ : Set X))).app (.op ⦋n⦌) τ) t = x :=
          congrArg Subtype.val ht
        show x ∈ A; rw [← ht']; exact hA ⟨t, rfl⟩
      rw [← map_subspaceIncl_lift τ hAZ, ← SSet.ι_chainComplexMap_f, Category.assoc]
      have hcond : (singularChainMap (subspaceIncl AZ) ≫
          cokernel.π (singularChainMap (subspaceIncl AZ))).f n = 0 := by rw [cokernel.condition]; rfl
      rw [← HomologicalComplex.comp_f, hcond, comp_zero]
    · rw [dif_neg hA, liftSimplexToSubspace_map_subspaceIncl]
  · rw [← cancel_epi (cokernel.π iA')]
    rw [cokernel.π_desc_assoc, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun σ => ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    change ((smallSSet X 𝒰).ιChainComplex σ ≫ descChain _) ≫ φ.f n = _
    rw [ι_descChain]
    by_cases hA : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ A
    · rw [dif_pos hA, zero_comp]
      have hcond : (iA' ≫ cokernel.π iA').f n = 0 := by rw [cokernel.condition]; rfl
      have hzero := congrArg
        ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (liftSimplexToSubspace σ.1 hA) ≫ ·) hcond
      rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero] at hzero
      convert hzero.symm
      exact (Subtype.ext (map_subspaceIncl_lift σ.1 hA)).symm
    · rw [dif_neg hA, Category.assoc]
      have hdesc : (cokernel.π (singularChainMap (subspaceIncl AZ)) ≫ φ).f n =
          (iZc ≫ cokernel.π iA').f n := by rw [cokernel.π_desc]
      rw [← HomologicalComplex.comp_f, hdesc, HomologicalComplex.comp_f, ← Category.assoc,
        SSet.ι_chainComplexMap_f]
      congr 2

/-- **Mod-2 Excision Chain Homotopy Equivalence:** If `closure Z ⊆ interior A`, then
`C_*(X \ Z, A \ Z; 𝔽₂) ≃ C_*(X, A; 𝔽₂)`. -/
noncomputable def excisionHomotopyEquiv {X : TopCat.{0}} {A Z : Set X}
    (hZA : closure Z ⊆ interior A) :
    HomotopyEquiv (relChainComplex (TopCat.of (Zᶜ : Set X))
        ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A))
      (relChainComplex X A) := by
  let 𝒰 := pairCover A (Zᶜ : Set X)
  have h𝒰 := excisionCover_interior_eq_univ hZA
  let iA' := pairLeftIncl A (Zᶜ : Set X)
  have hiA : iA' ≫ smallChainsIncl X 𝒰 = singularChainMap (subspaceIncl A) := by
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
      SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  let qHom : cokernel iA' ⟶ relChainComplex X A :=
    cokernel.desc iA' (smallChainsIncl X 𝒰 ≫ cokernel.π _)
      (by rw [← Category.assoc, hiA, cokernel.condition])
  have hretA : singularChainMap (subspaceIncl A) ≫ smallRetract X 𝒰 h𝒰 = iA' := by
    rw [← hiA, Category.assoc, incl_comp_smallRetract, Category.comp_id]
  let qInv : relChainComplex X A ⟶ cokernel iA' :=
    cokernel.desc _ (smallRetract X 𝒰 h𝒰 ≫ cokernel.π iA')
      (by rw [← Category.assoc, hretA, cokernel.condition])
  have hq1 : qHom ≫ qInv = 𝟙 (cokernel iA') := by
    rw [← cancel_epi (cokernel.π iA'), cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      ← Category.assoc, incl_comp_smallRetract, Category.id_comp, Category.comp_id]
  have hDA : ∀ i j, (singularChainMap (subspaceIncl A)).f i ≫
      (smallRetractFullHomotopy X 𝒰 h𝒰).hom i j = 0 := by
    intro i j
    refine SSet.chainComplex_hom_ext fun τ => ?_
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
    by_cases h : j = i + 1
    · subst h
      change (TopCat.toSSet.obj X).ιChainComplex _ ≫ smallHomotopyRaw X 𝒰 h𝒰 i (i + 1) = 0
      rw [ι_smallHomotopyRaw_succ, smallOrder_eq_zero_of_isSmall 𝒰 h𝒰
        ⟨true, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of A).toSSetObjEquiv (.op ⦋i⦌) τ t).2⟩,
        sdPowHomotopy_hom_zero, comp_zero]
    · simp [smallRetractFullHomotopy, smallHomotopyRaw, h]
  let qHomRaw : ∀ i j : ℕ, (relChainComplex X A).X i ⟶ (relChainComplex X A).X j :=
    fun i j => cokernelDescDeg (singularChainMap (subspaceIncl A))
      ((smallRetractFullHomotopy X 𝒰 h𝒰).hom i j ≫
        (cokernel.π (singularChainMap (subspaceIncl A))).f j)
      (by rw [← Category.assoc, hDA i j, zero_comp])
  let qH : Homotopy (𝟙 (relChainComplex X A)) (qInv ≫ qHom) :=
    { hom := qHomRaw
      zero := fun i j hij => by
        rw [← cancel_epi ((cokernel.π (singularChainMap (subspaceIncl A))).f i),
          cokernelπ_f_cokernelDescDeg, (smallRetractFullHomotopy X 𝒰 h𝒰).zero i j hij,
          zero_comp, comp_zero]
      comm := fun i => by
        rw [← cancel_epi ((cokernel.π (singularChainMap (subspaceIncl A))).f i)]
        have hπ := congrArg (· ≫ (cokernel.π (singularChainMap (subspaceIncl A))).f i)
          ((smallRetractFullHomotopy X 𝒰 h𝒰).comm i)
        simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id,
          Preadditive.add_comp, Preadditive.comp_add] at hπ ⊢
        have hcomp : (cokernel.π (singularChainMap (subspaceIncl A))).f i ≫ (qInv ≫ qHom).f i =
            (smallRetractFull X 𝒰 h𝒰).f i ≫ (cokernel.π (singularChainMap (subspaceIncl A))).f i := by
          have h1 : cokernel.π (singularChainMap (subspaceIncl A)) ≫ qInv ≫ qHom =
              smallRetractFull X 𝒰 h𝒰 ≫ cokernel.π (singularChainMap (subspaceIncl A)) := by
            rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
              ← Category.assoc, smallRetract_comp_incl]
          exact congrArg (fun f => f.f i) h1
        rw [hcomp]
        have hdnext : (cokernel.π (singularChainMap (subspaceIncl A))).f i ≫ dNext i qHomRaw =
            dNext i (smallRetractFullHomotopy X 𝒰 h𝒰).hom ≫
              (cokernel.π (singularChainMap (subspaceIncl A))).f i := by
          cases i with
          | zero => rw [dNext_eq_zero _ 0 (by simp), dNext_eq_zero _ 0 (by simp), comp_zero, zero_comp]
          | succ m =>
            rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
              dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
              ← Category.assoc, (cokernel.π (singularChainMap (subspaceIncl A))).comm (m + 1) m,
              Category.assoc, cokernelπ_f_cokernelDescDeg, Category.assoc]
        have hprev : (cokernel.π (singularChainMap (subspaceIncl A))).f i ≫ prevD i qHomRaw =
            prevD i (smallRetractFullHomotopy X 𝒰 h𝒰).hom ≫
              (cokernel.π (singularChainMap (subspaceIncl A))).f i := by
          rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
            prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
            ← Category.assoc, cokernelπ_f_cokernelDescDeg, Category.assoc,
            (cokernel.π (singularChainMap (subspaceIncl A))).comm (i + 1) i, Category.assoc]
        rw [hdnext, hprev, ← hπ] }
  exact (HomotopyEquiv.ofIso (excisionSmallIso A Z)).trans
    ⟨qHom, qInv, Homotopy.ofEq hq1, qH.symm⟩

/-- **Mod-2 Homological Excision:** `H_n(X \ Z, A \ Z; 𝔽₂) ≅ H_n(X, A; 𝔽₂)` when `closure Z ⊆ interior A`. -/
noncomputable def excisionHomologyIso {X : TopCat.{0}} {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) :
    (relChainComplex (TopCat.of (Zᶜ : Set X)) ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A)).homology n ≅
      (relChainComplex X A).homology n :=
  (excisionHomotopyEquiv hZA).toHomologyIso n

/-- **Mod-2 Cohomological Excision:** `H^n(X, A; 𝔽₂) ≅ H^n(X \ Z, A \ Z; 𝔽₂)` when `closure Z ⊆ interior A`. -/
noncomputable def excisionCohomologyIso {X : TopCat.{0}} {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) :
    (mod2CochainComplex (relChainComplex X A)).homology n ≅
      (mod2CochainComplex (relChainComplex (TopCat.of (Zᶜ : Set X))
        ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' A))).homology n :=
  (mod2CochainHomotopyEquiv (excisionHomotopyEquiv hZA)).toHomologyIso n

/-! ### 3. Mayer–Vietoris Short Exact Sequence (Homology and Dual Cohomology) -/

/-- The Mayer–Vietoris short complex
`C_*(U ∩ V) ⟶ C_*(U) ⊞ C_*(V) ⟶ smallChains X {U, V}`. -/
noncomputable abbrev mayerVietorisShortComplex {X : TopCat.{0}} (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
  let iUV_U : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let iUV_V : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
    TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  ShortComplex.mk
    (biprod.lift (singularChainMap iUV_U) (singularChainMap iUV_V))
    (biprod.desc (pairLeftIncl U V) (pairRightIncl U V))
    (by
      rw [biprod.lift_desc]
      have heq : singularChainMap iUV_U ≫ pairLeftIncl U V =
          singularChainMap iUV_V ≫ pairRightIncl U V := by
        refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun τ => ?_
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
          SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, ← Category.assoc,
          SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
        congr 1
      rw [heq]; refine HomologicalComplex.hom_ext _ _ fun n => mod2_add_self _)

/-- Degreewise splitting of the Mayer–Vietoris short complex over `ZMod 2`. -/
noncomputable def mayerVietorisDegreeSplitting {X : TopCat.{0}} (U V : Set X) (n : ℕ) :
    ((mayerVietorisShortComplex U V).map (HomologicalComplex.eval _ _ n)).Splitting := by
  classical
  let CU := singularChainComplex (TopCat.of U)
  let CV := singularChainComplex (TopCat.of V)
  let inlN : CU.X n ⟶ (CU ⊞ CV).X n := (biprod.inl : CU ⟶ CU ⊞ CV).f n
  let inrN : CV.X n ⟶ (CU ⊞ CV).X n := (biprod.inr : CV ⟶ CU ⊞ CV).f n
  let fstN : (CU ⊞ CV).X n ⟶ CU.X n := (biprod.fst : CU ⊞ CV ⟶ CU).f n
  let sndN : (CU ⊞ CV).X n ⟶ CV.X n := (biprod.snd : CU ⊞ CV ⟶ CV).f n
  have htot : fstN ≫ inlN + sndN ≫ inrN = 𝟙 ((CU ⊞ CV).X n) :=
    congrArg (fun f => f.f n) (biprod.total (X := CU) (Y := CV))
  have hinl_snd : inlN ≫ sndN = 0 := congrArg (fun f => f.f n) (biprod.inl_snd (X := CU) (Y := CV))
  have hinr_snd : inrN ≫ sndN = 𝟙 (CV.X n) :=
    congrArg (fun f => f.f n) (biprod.inr_snd (X := CU) (Y := CV))
  let rV : CV.X n ⟶ (singularChainComplex (TopCat.of (U ∩ V : Set X))).X n :=
    descChain fun τ =>
      if hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
          ((TopCat.toSSet.map (subspaceIncl V)).app (.op ⦋n⦌) τ)) ⊆ U then
        (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))).ιChainComplex
          (liftSimplexToSubspace ((TopCat.toSSet.map (subspaceIncl V)).app (.op ⦋n⦌) τ)
            (fun x hx => ⟨hU hx, by
              rcases hx with ⟨t, rfl⟩; exact ((TopCat.of V).toSSetObjEquiv (.op ⦋n⦌) τ t).2⟩))
      else 0
  let r : ((mayerVietorisShortComplex U V).X₂).X n ⟶ ((mayerVietorisShortComplex U V).X₁).X n :=
    sndN ≫ rV
  let s : ((mayerVietorisShortComplex U V).X₃).X n ⟶ ((mayerVietorisShortComplex U V).X₂).X n :=
    descChain fun σ =>
      if hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ U then
        (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace σ.1 hU) ≫ inlN
      else
        have hV : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ V := by
          rcases σ.2 with ⟨b, hb⟩
          cases b with
          | true => exact absurd hb hU
          | false => exact hb
        (TopCat.toSSet.obj (TopCat.of V)).ιChainComplex (liftSimplexToSubspace σ.1 hV) ≫ inrN
  have hfr : (mayerVietorisShortComplex U V).f.f n ≫ r =
      𝟙 ((mayerVietorisShortComplex U V).X₁.X n) := by
    refine SSet.chainComplex_hom_ext fun τ => ?_
    have hfsnd : (mayerVietorisShortComplex U V).f.f n ≫ sndN =
        (singularChainMap (TopCat.ofHom ⟨fun x : (U ∩ V : Set X) => ⟨x.1, x.2.2⟩,
          continuous_subtype_val.subtype_mk _⟩)).f n :=
      HomologicalComplex.congr_hom (biprod.lift_snd _ _) n
    dsimp only [r, rV]
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
      Category.assoc _ ((mayerVietorisShortComplex U V).f.f n), hfsnd, SSet.ι_chainComplexMap_f,
      ι_descChain, dif_pos (by rintro _ ⟨t, rfl⟩; exact ((TopCat.of (U ∩ V : Set X)).toSSetObjEquiv (.op ⦋n⦌) τ t).2.1)]
    congr 1
  have hsg : s ≫ (mayerVietorisShortComplex U V).g.f n =
      𝟙 ((mayerVietorisShortComplex U V).X₃.X n) := by
    refine SSet.chainComplex_hom_ext fun σ => ?_
    have hinl_g : inlN ≫ (mayerVietorisShortComplex U V).g.f n = (pairLeftIncl U V).f n :=
      HomologicalComplex.congr_hom (biprod.inl_desc _ _) n
    have hinr_g : inrN ≫ (mayerVietorisShortComplex U V).g.f n = (pairRightIncl U V).f n :=
      HomologicalComplex.congr_hom (biprod.inr_desc _ _) n
    dsimp only [s]; rw [Category.comp_id, ← Category.assoc, ι_descChain]
    by_cases hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ U
    · rw [dif_pos hU, Category.assoc, hinl_g, SSet.ι_chainComplexMap_f]; congr 1
    · rw [dif_neg hU, Category.assoc, hinr_g, SSet.ι_chainComplexMap_f]; congr 1
  have hid : r ≫ (mayerVietorisShortComplex U V).f.f n +
      (mayerVietorisShortComplex U V).g.f n ≫ s = 𝟙 ((CU ⊞ CV).X n) := by
    have hinl_g : inlN ≫ (mayerVietorisShortComplex U V).g.f n = (pairLeftIncl U V).f n :=
      HomologicalComplex.congr_hom (biprod.inl_desc _ _) n
    have hinr_g : inrN ≫ (mayerVietorisShortComplex U V).g.f n = (pairRightIncl U V).f n :=
      HomologicalComplex.congr_hom (biprod.inr_desc _ _) n
    have hffst : (mayerVietorisShortComplex U V).f.f n ≫ fstN =
        (singularChainMap (TopCat.ofHom ⟨fun x : (U ∩ V : Set X) => ⟨x.1, x.2.1⟩,
          continuous_subtype_val.subtype_mk _⟩)).f n :=
      HomologicalComplex.congr_hom (biprod.lift_fst _ _) n
    have hfsnd : (mayerVietorisShortComplex U V).f.f n ≫ sndN =
        (singularChainMap (TopCat.ofHom ⟨fun x : (U ∩ V : Set X) => ⟨x.1, x.2.2⟩,
          continuous_subtype_val.subtype_mk _⟩)).f n :=
      HomologicalComplex.congr_hom (biprod.lift_snd _ _) n
    let Φ : (CU ⊞ CV).X n ⟶ (CU ⊞ CV).X n :=
      r ≫ (mayerVietorisShortComplex U V).f.f n + (mayerVietorisShortComplex U V).g.f n ≫ s
    have hl : inlN ≫ Φ = inlN := by
      change inlN ≫ (r ≫ (mayerVietorisShortComplex U V).f.f n +
        (mayerVietorisShortComplex U V).g.f n ≫ s) = inlN
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hinl_snd, zero_comp, zero_comp,
        zero_add, ← Category.assoc, hinl_g]
      refine SSet.chainComplex_hom_ext fun τ => ?_
      rw [← Category.assoc, SSet.ι_chainComplexMap_f]; dsimp only [s]; rw [ι_descChain]
      change (if hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
          ((TopCat.toSSet.map (subspaceIncl U)).app (.op ⦋n⦌) τ)) ⊆ U then
        (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace _ hU) ≫ inlN
        else _) = _
      rw [dif_pos (by rintro _ ⟨t, rfl⟩; exact ((TopCat.of U).toSSetObjEquiv (.op ⦋n⦌) τ t).2)]
      congr 2
    have hr : inrN ≫ Φ = inrN := by
      change inrN ≫ (r ≫ (mayerVietorisShortComplex U V).f.f n +
        (mayerVietorisShortComplex U V).g.f n ≫ s) = inrN
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hinr_snd, Category.id_comp,
        ← Category.assoc, hinr_g]
      refine SSet.chainComplex_hom_ext fun τ => ?_
      rw [Preadditive.comp_add, ← Category.assoc]; dsimp only [rV]
      rw [ι_descChain, ← Category.assoc, SSet.ι_chainComplexMap_f]; dsimp only [s]; rw [ι_descChain]
      change (if hU : _ then _ else 0) ≫ _ +
        (if hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
          ((TopCat.toSSet.map (subspaceIncl V)).app (.op ⦋n⦌) τ)) ⊆ U then
          (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace _ hU) ≫ inlN
        else (TopCat.toSSet.obj (TopCat.of V)).ιChainComplex (liftSimplexToSubspace _ _) ≫ inrN) = _
      by_cases hU : Set.range (X.toSSetObjEquiv (.op ⦋n⦌)
          ((TopCat.toSSet.map (subspaceIncl V)).app (.op ⦋n⦌) τ)) ⊆ U
      · rw [dif_pos hU, dif_pos hU]
        let τUV : (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))) _⦋n⦌ :=
          liftSimplexToSubspace ((TopCat.toSSet.map (subspaceIncl V)).app (.op ⦋n⦌) τ)
            (fun x hx => ⟨hU hx, by
              rcases hx with ⟨t, rfl⟩; exact ((TopCat.of V).toSSetObjEquiv (.op ⦋n⦌) τ t).2⟩)
        have hlift : (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))).ιChainComplex τUV ≫
            (mayerVietorisShortComplex U V).f.f n =
            (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace _ hU) ≫ inlN +
            (TopCat.toSSet.obj (TopCat.of V)).ιChainComplex τ ≫ inrN := by
          rw [← Category.comp_id (_ ≫ (mayerVietorisShortComplex U V).f.f n), ← htot,
            Preadditive.comp_add]
          congr 1
          · rw [← Category.assoc, Category.assoc _ ((mayerVietorisShortComplex U V).f.f n),
              hffst, SSet.ι_chainComplexMap_f]; congr 2
          · rw [← Category.assoc, Category.assoc _ ((mayerVietorisShortComplex U V).f.f n),
              hfsnd, SSet.ι_chainComplexMap_f]; congr 2
        rw [show (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))).ιChainComplex _ ≫
            (mayerVietorisShortComplex U V).f.f n = _ from hlift]
        calc _ = ((TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace _ hU) ≫ inlN +
              (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex (liftSimplexToSubspace _ hU) ≫ inlN) +
              (TopCat.toSSet.obj (TopCat.of V)).ιChainComplex τ ≫ inrN := by abel
          _ = _ := by rw [mod2_add_self, zero_add]
      · rw [dif_neg hU, dif_neg hU, zero_comp, zero_add]; congr 2
    calc Φ = (fstN ≫ inlN + sndN ≫ inrN) ≫ Φ := by rw [htot, Category.id_comp]
      _ = fstN ≫ (inlN ≫ Φ) + sndN ≫ (inrN ≫ Φ) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = 𝟙 _ := by rw [hl, hr, htot]
  exact ⟨r, s, hfr, hsg, hid⟩

/-- **Mayer–Vietoris Short Exact Sequence** on mod-2 singular chain complexes. -/
theorem mayerVietorisShortComplex_shortExact {X : TopCat.{0}} (U V : Set X) :
    (mayerVietorisShortComplex U V).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (mayerVietorisDegreeSplitting U V n).shortExact

/-- **Mayer–Vietoris Connecting Homomorphism** `δ : H_{n+1}(X; 𝔽₂) ⟶ H_n(U ∩ V; 𝔽₂)`. -/
noncomputable def mayerVietorisConnectingHom {X : TopCat.{0}} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (singularChainComplex X).homology (n + 1) ⟶
      (singularChainComplex (TopCat.of (U ∩ V : Set X))).homology n :=
  (smallChainsHomologyIso X (pairCover U V) (pairCover_interior_eq_univ hUV) (n + 1)).inv ≫
    (mayerVietorisShortComplex_shortExact U V).δ (n + 1) n rfl

/-- **Dual Cohomological Mayer–Vietoris Short Exact Sequence**
`0 → C^*_{U+V}(X) → C^*(U) ⊞ C^*(V) → C^*(U ∩ V) → 0`. -/
noncomputable def mayerVietorisCochainShortComplex {X : TopCat.{0}} (U V : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
  ShortComplex.mk (mod2CochainMap (mayerVietorisShortComplex U V).g)
    (mod2CochainMap (mayerVietorisShortComplex U V).f)
    (HomologicalComplex.hom_ext _ _ fun n => by
      change mod2DualHom ((mayerVietorisShortComplex U V).g.f n) ≫
        mod2DualHom ((mayerVietorisShortComplex U V).f.f n) = 0
      rw [mod2DualHom_comp, ← HomologicalComplex.comp_f, (mayerVietorisShortComplex U V).zero,
        HomologicalComplex.zero_f, mod2DualHom_zero])

/-- Exactness of the dual cohomological Mayer–Vietoris short exact sequence. -/
theorem mayerVietorisCochainShortComplex_shortExact {X : TopCat.{0}} (U V : Set X) :
    (mayerVietorisCochainShortComplex U V).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  let S := (mayerVietorisShortComplex U V).map (HomologicalComplex.eval _ _ n)
  let sp : S.Splitting := mayerVietorisDegreeSplitting U V n
  exact ShortComplex.Splitting.shortExact
    { r := mod2DualHom sp.s
      s := mod2DualHom sp.r
      f_r := by change mod2DualHom S.g ≫ mod2DualHom sp.s = mod2DualHom (𝟙 S.X₃); rw [mod2DualHom_comp, sp.s_g]
      s_g := by change mod2DualHom sp.r ≫ mod2DualHom S.f = mod2DualHom (𝟙 S.X₁); rw [mod2DualHom_comp, sp.f_r]
      id := by
        change mod2DualHom sp.s ≫ mod2DualHom S.g + mod2DualHom S.f ≫ mod2DualHom sp.r = mod2DualHom (𝟙 S.X₂)
        rw [mod2DualHom_comp, mod2DualHom_comp, ← mod2DualHom_add, add_comm, sp.id] }

/-! ### 4. Concrete Sanity Checks on `ℝ` -/

/-- Concrete verification of small-chains equivalence, excision, and Mayer–Vietoris
(both homological and dual cohomological) on `ℝ` covered by `(-∞, 1)` and `(0, ∞)`. -/
theorem real_openCover_mayerVietoris_and_excision :
    let X : TopCat.{0} := TopCat.of ℝ
    let U : Set X := Set.Iio (1 : ℝ)
    let V : Set X := Set.Ioi (0 : ℝ)
    let Z : Set X := Set.Iic (0 : ℝ)
    (interior U ∪ interior V = Set.univ) ∧
    (closure Z ⊆ interior U) ∧
    (mayerVietorisShortComplex U V).ShortExact ∧
    (mayerVietorisCochainShortComplex U V).ShortExact ∧
    Nonempty (HomotopyEquiv (smallChains X (pairCover U V)) (singularChainComplex X)) ∧
    Nonempty (HomotopyEquiv (relChainComplex (TopCat.of (Zᶜ : Set X))
      ((Subtype.val : (Zᶜ : Set X) → X) ⁻¹' U)) (relChainComplex X U)) := by
  have hUV : interior (Set.Iio (1 : ℝ)) ∪ interior (Set.Ioi (0 : ℝ)) = Set.univ := by
    rw [isOpen_Iio.interior_eq, isOpen_Ioi.interior_eq]
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact (lt_or_ge x 1).elim Or.inl fun h => Or.inr (by linarith)
  have hZU : closure (Set.Iic (0 : ℝ)) ⊆ interior (Set.Iio (1 : ℝ)) := by
    rw [isClosed_Iic.closure_eq, isOpen_Iio.interior_eq]
    intro x hx; simp only [Set.mem_Iic] at hx; simp only [Set.mem_Iio]; linarith
  exact ⟨hUV, hZU, mayerVietorisShortComplex_shortExact _ _,
    mayerVietorisCochainShortComplex_shortExact _ _,
    ⟨smallChainsIncl_homotopyEquiv (TopCat.of ℝ) (pairCover _ _) (pairCover_interior_eq_univ hUV)⟩,
    ⟨excisionHomotopyEquiv hZU⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
