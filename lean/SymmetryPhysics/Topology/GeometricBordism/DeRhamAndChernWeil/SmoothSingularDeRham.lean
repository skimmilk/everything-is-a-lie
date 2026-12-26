/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ConvexPrism

/-!
# Smooth Singular Cohomology, Comparison Morphisms, and Convex Base Cases

This file constructs the natural comparison morphisms linking de Rham cohomology, smooth singular
cohomology, and real singular cohomology, proves their compatibility with Mayer–Vietoris long exact
sequences, and establishes bijectivity on every convex open subset of `ℝ^N`:

1. **Smooth singular cohomology & comparison maps:** `SmoothSingularCohomology`,
   `deRhamToSmoothCochain`, `smoothDeRhamInt`, `realToSmoothSing`, and smooth functoriality
   (`smoothDeRhamInt_natural`, `realToSmoothSing_natural`).
2. **Mayer–Vietoris compatibility:** `smoothMvRestr`, `smoothMvDiff`, `smoothMvDelta`,
   `realMvRestr`, `realMvDiff`, `realMvDelta`, exactness, and commutativity of `smoothDeRhamInt`
   and `realToSmoothSing` with all Mayer–Vietoris maps.
3. **Convex base cases:** `smoothDeRhamInt_convex_bijective` and `realToSmoothSing_convex_bijective`
   for every convex open `U : Opens (EuclideanSpace ℝ (Fin N))`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Smooth Singular Cohomology and Comparison Morphisms -/

section ComparisonMaps

variable {d d' : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N]

/-- Smooth singular cohomology `H^k_{sm}(M; ℝ)` defined via smooth singular simplices. -/
abbrev SmoothSingularCohomology (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) : Type :=
  RealCohomology (smoothSSet d M : SSet.{0}) k

/-- Cochain map `Ω^k(M) →ₗ[ℝ] C^k_{sm}(M; ℝ)` sending `η` to `σ ↦ ∫_σ η`. -/
def deRhamToSmoothCochain (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    DiffForm (𝓡 d) M k →ₗ[ℝ] RealCochain (smoothSSet d M : SSet.{0}) k where
  toFun η σ := integrateOverSimplex η σ
  map_add' η₁ η₂ := funext fun σ ↦ integrateOverSimplex_add η₁ η₂ σ
  map_smul' c η := funext fun σ ↦ integrateOverSimplex_smul c η σ

lemma deRhamToSmoothCochain_extDeriv {k : ℕ} (η : DiffForm (𝓡 d) M k) :
    deRhamToSmoothCochain d M (k + 1) (GeometricBordism.extDeriv η) =
      realCoboundary (smoothSSet d M : SSet.{0}) k (deRhamToSmoothCochain d M k η) :=
  funext fun σ ↦ simplex_stokes η σ

lemma deRhamToSmoothCochain_pullback {k : ℕ} (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f)
    (η : DiffForm (𝓡 d') N k) :
    deRhamToSmoothCochain d M k (pullbackForm f hf η) =
      realCochainMap (smoothSSetMap f hf) k (deRhamToSmoothCochain d' N k η) :=
  funext fun σ ↦ integrateOverSimplex_pullbackForm f hf η σ

/-- Integration homomorphism `H^k_{dR}(M) →ₗ[ℝ] H^k_{sm}(M; ℝ)` induced by `deRhamToSmoothCochain`. -/
def smoothDeRhamInt (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    DeRhamCohomology (𝓡 d) M k →ₗ[ℝ] SmoothSingularCohomology d M k :=
  Submodule.liftQ (exactForms (𝓡 d) M k)
    { toFun := fun η ↦ realCohomologyMk (smoothSSet d M : SSet.{0}) (deRhamToSmoothCochain d M k η.1) (by
        rw [← deRhamToSmoothCochain_extDeriv, show GeometricBordism.extDeriv η.1 = 0 from η.2, map_zero])
      map_add' := fun η₁ η₂ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ η₁.1 η₂.1))
      map_smul' := fun c η ↦ congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ c η.1)) }
    (by cases k with
      | zero => intro z hz; rw [exactForms, Submodule.mem_bot] at hz; subst hz; simp
      | succ m =>
        intro z hz; rw [exactForms, Submodule.mem_map] at hz; rcases hz with ⟨α, _, hα⟩
        have hα' : GeometricBordism.extDeriv α = z.1 := congrArg Subtype.val hα
        rw [LinearMap.mem_ker]; change (Submodule.Quotient.mk _ : SmoothSingularCohomology d M (m + 1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨deRhamToSmoothCochain d M m α, Subtype.ext (by
          change realCoboundary _ m (deRhamToSmoothCochain d M m α) = deRhamToSmoothCochain d M (m + 1) z.1
          rw [← deRhamToSmoothCochain_extDeriv, hα'])⟩)

lemma smoothDeRhamInt_mk {k : ℕ} (η : DiffForm (𝓡 d) M k) (hη : GeometricBordism.extDeriv η = 0) :
    smoothDeRhamInt d M k (deRhamMk (𝓡 d) M η hη) =
      realCohomologyMk (smoothSSet d M : SSet.{0}) (deRhamToSmoothCochain d M k η)
        (by rw [← deRhamToSmoothCochain_extDeriv, hη, map_zero]) := rfl

/-- Naturality of `smoothDeRhamInt` under smooth maps. -/
theorem smoothDeRhamInt_natural {k : ℕ} (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f)
    (x : DeRhamCohomology (𝓡 d') N k) :
    smoothDeRhamInt d M k (deRhamPullback f hf x) =
      realCohomologyMap (smoothSSetMap f hf) k (smoothDeRhamInt d' N k x) :=
  Quotient.inductionOn' x fun η ↦ congrArg Submodule.Quotient.mk (Subtype.ext (deRhamToSmoothCochain_pullback f hf η.1))

/-- Natural restriction `H^k_{sing}(M; ℝ) →ₗ[ℝ] H^k_{sm}(M; ℝ)` from continuous to smooth simplices. -/
def realToSmoothSing (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    RealSingularCohomology M k →ₗ[ℝ] SmoothSingularCohomology d M k :=
  realCohomologyMap (smoothSSet d M).ι k

/-- Naturality of `realToSmoothSing` under smooth maps. -/
theorem realToSmoothSing_natural {k : ℕ} (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f)
    (x : RealSingularCohomology N k) :
    realToSmoothSing d M k (realSingularMap ⟨f, hf.continuous⟩ k x) =
      realCohomologyMap (smoothSSetMap f hf) k (realToSmoothSing d' N k x) := by
  change (realCohomologyMap (smoothSSet d M).ι k ∘ₗ realCohomologyMap (topSSetMap ⟨f, hf.continuous⟩) k) x =
    (realCohomologyMap (smoothSSetMap f hf) k ∘ₗ realCohomologyMap (smoothSSet d' N).ι k) x
  rw [← realCohomologyMap_comp, ← realCohomologyMap_comp]; rfl

end ComparisonMaps

/-! ### 2. Mayer–Vietoris Compatibility -/

section MVCompatibility

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

private def subcomplexEqHom {X : Type} [TopologicalSpace X] {S₁ S₂ : (topSSet X).Subcomplex} (h : S₁ = S₂) :
    (S₁ : SSet.{0}) ⟶ (S₂ : SSet.{0}) where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, h ▸ σ.2⟩
  naturality _ _ _ := rfl

private lemma openSubcomplex_top {X : Type} [TopologicalSpace X] (U : Opens X) :
    openSubcomplex (⊤ : (topSSet X).Subcomplex) U = ⊤ := by ext _ σ; simp [openSubcomplex]

private def topToSSetHom (X : Type) [TopologicalSpace X] :
    topSSet X ⟶ ((⊤ : (topSSet X).Subcomplex) : SSet.{0}) where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ, trivial⟩
  naturality _ _ _ := rfl

private lemma realCohomologyMap_comp_apply {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (k : ℕ)
    (x : RealCohomology S₃ k) :
    realCohomologyMap f k (realCohomologyMap g k x) = realCohomologyMap (f ≫ g) k x := by
  rw [← LinearMap.comp_apply, ← realCohomologyMap_comp]

/-- Linear equivalence `H^k_{sing}(X; ℝ) ≃ₗ[ℝ] H^k(⊤; ℝ)`. -/
def topInclEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    RealSingularCohomology X k ≃ₗ[ℝ] RealCohomology ((⊤ : (topSSet X).Subcomplex) : SSet.{0}) k :=
  LinearEquiv.ofLinearMap (realCohomologyMap (⊤ : (topSSet X).Subcomplex).ι k)
    (realCohomologyMap (topToSSetHom X) k)
    (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)
    (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)

/-- Linear equivalence `H^k(openSubcomplex (smoothSSet d M) U) ≃ₗ[ℝ] H^k_{sm}(U; ℝ)`. -/
def openSmoothEquiv (U : Opens M) (k : ℕ) :
    RealCohomology (openSubcomplex (smoothSSet d M) U : SSet.{0}) k ≃ₗ[ℝ] SmoothSingularCohomology d U k :=
  LinearEquiv.ofLinearMap (realCohomologyMap (subcomplexEqHom (openSubcomplex_smoothSSet U).symm) k)
    (realCohomologyMap (subcomplexEqHom (openSubcomplex_smoothSSet U)) k)
    (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)
    (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)

/-- Linear equivalence `H^k(openSubcomplex ⊤ U) ≃ₗ[ℝ] H^k_{sing}(U; ℝ)`. -/
def openTopEquiv {X : Type} [TopologicalSpace X] (U : Opens X) (k : ℕ) :
    RealCohomology (openSubcomplex (⊤ : (topSSet X).Subcomplex) U : SSet.{0}) k ≃ₗ[ℝ] RealSingularCohomology U k :=
  let e : RealCohomology (openSubcomplex (⊤ : (topSSet X).Subcomplex) U : SSet.{0}) k ≃ₗ[ℝ]
      RealCohomology ((⊤ : (topSSet U).Subcomplex) : SSet.{0}) k :=
    LinearEquiv.ofLinearMap (realCohomologyMap (subcomplexEqHom (openSubcomplex_top U).symm) k)
      (realCohomologyMap (subcomplexEqHom (openSubcomplex_top U)) k)
      (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)
      (by rw [← realCohomologyMap_comp]; exact realCohomologyMap_id _ k)
  e.trans (topInclEquiv U k).symm

private lemma topInclEquiv_apply {X : Type} [TopologicalSpace X] (k : ℕ) (x : RealSingularCohomology X k) :
    topInclEquiv X k x = realCohomologyMap (⊤ : (topSSet X).Subcomplex).ι k x := rfl

private lemma topInclEquiv_symm_apply {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : RealCohomology ((⊤ : (topSSet X).Subcomplex) : SSet.{0}) k) :
    (topInclEquiv X k).symm x = realCohomologyMap (topToSSetHom X) k x := rfl

private lemma openSmoothEquiv_apply (U : Opens M) (k : ℕ)
    (x : RealCohomology (openSubcomplex (smoothSSet d M) U : SSet.{0}) k) :
    openSmoothEquiv U k x = realCohomologyMap (subcomplexEqHom (openSubcomplex_smoothSSet U).symm) k x := rfl

private lemma openSmoothEquiv_symm_apply (U : Opens M) (k : ℕ) (x : SmoothSingularCohomology d U k) :
    (openSmoothEquiv U k).symm x = realCohomologyMap (subcomplexEqHom (openSubcomplex_smoothSSet U)) k x := rfl

private lemma openTopEquiv_apply {X : Type} [TopologicalSpace X] (U : Opens X) (k : ℕ)
    (x : RealCohomology (openSubcomplex (⊤ : (topSSet X).Subcomplex) U : SSet.{0}) k) :
    openTopEquiv U k x =
      realCohomologyMap (topToSSetHom U) k (realCohomologyMap (subcomplexEqHom (openSubcomplex_top U).symm) k x) := rfl

private lemma openTopEquiv_symm_apply {X : Type} [TopologicalSpace X] (U : Opens X) (k : ℕ)
    (x : RealSingularCohomology U k) :
    (openTopEquiv U k).symm x =
      realCohomologyMap (subcomplexEqHom (openSubcomplex_top U)) k (realCohomologyMap (⊤ : (topSSet U).Subcomplex).ι k x) := rfl

/-- Smooth singular Mayer–Vietoris restriction, difference, and connecting homomorphism. -/
def smoothMvRestr (P Q : Opens M) (k : ℕ) :
    SmoothSingularCohomology d M k →ₗ[ℝ] SmoothSingularCohomology d P k × SmoothSingularCohomology d Q k :=
  LinearMap.prod (realCohomologyMap (smoothSSetMap (Subtype.val : P → M) (contMDiff_opens_val P)) k)
    (realCohomologyMap (smoothSSetMap (Subtype.val : Q → M) (contMDiff_opens_val Q)) k)

def smoothMvDiff (P Q : Opens M) (k : ℕ) :
    SmoothSingularCohomology d P k × SmoothSingularCohomology d Q k →ₗ[ℝ] SmoothSingularCohomology d ↥(P ⊓ Q) k where
  toFun xy := realCohomologyMap (smoothSSetMap (opensInterLeft P Q) (contMDiff_opensInterLeft P Q)) k xy.1 -
    realCohomologyMap (smoothSSetMap (opensInterRight P Q) (contMDiff_opensInterRight P Q)) k xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

def smoothMvDelta {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    SmoothSingularCohomology d ↥(P ⊓ Q) k →ₗ[ℝ] SmoothSingularCohomology d M (k + 1) :=
  (realSubMvDelta (isAffClosed_smoothSSet d M) hPQ k).comp (openSmoothEquiv (P ⊓ Q) k).symm.toLinearMap

/-- Real singular Mayer–Vietoris restriction, difference, and connecting homomorphism. -/
def realMvRestr {X : Type} [TopologicalSpace X] (P Q : Opens X) (k : ℕ) :
    RealSingularCohomology X k →ₗ[ℝ] RealSingularCohomology P k × RealSingularCohomology Q k :=
  LinearMap.prod (realSingularMap ⟨Subtype.val, continuous_subtype_val⟩ k)
    (realSingularMap ⟨Subtype.val, continuous_subtype_val⟩ k)

def realMvDiff {X : Type} [TopologicalSpace X] (P Q : Opens X) (k : ℕ) :
    RealSingularCohomology P k × RealSingularCohomology Q k →ₗ[ℝ] RealSingularCohomology ↥(P ⊓ Q) k where
  toFun xy := realSingularMap ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ k xy.1 -
    realSingularMap ⟨fun x ↦ ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ k xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

def realMvDelta {X : Type} [TopologicalSpace X] {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    RealSingularCohomology ↥(P ⊓ Q) k →ₗ[ℝ] RealSingularCohomology X (k + 1) :=
  ((topInclEquiv X (k + 1)).symm.toLinearMap.comp
    (realSubMvDelta (isAffClosed_top X) hPQ k)).comp (openTopEquiv (P ⊓ Q) k).symm.toLinearMap

private lemma smoothMvRestr_eq (P Q : Opens M) (k : ℕ) :
    smoothMvRestr (d := d) P Q k =
      (LinearEquiv.prodCongr (openSmoothEquiv P k) (openSmoothEquiv Q k)).toLinearMap.comp
        (realSubMvRestr (smoothSSet d M) P Q k) := by
  apply LinearMap.ext; intro x; refine Prod.ext ?_ ?_
  · simp only [smoothMvRestr, realSubMvRestr, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, openSmoothEquiv_apply, realCohomologyMap_comp_apply]; rfl
  · simp only [smoothMvRestr, realSubMvRestr, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, openSmoothEquiv_apply, realCohomologyMap_comp_apply]; rfl

private lemma smoothMvDiff_eq (P Q : Opens M) (k : ℕ) :
    smoothMvDiff (d := d) P Q k =
      ((openSmoothEquiv (P ⊓ Q) k).toLinearMap.comp (realSubMvDiff (smoothSSet d M) P Q k)).comp
        (LinearEquiv.prodCongr (openSmoothEquiv P k) (openSmoothEquiv Q k)).symm.toLinearMap := by
  apply LinearMap.ext; rintro ⟨a, b⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]
  change realCohomologyMap _ k a - realCohomologyMap _ k b =
    openSmoothEquiv (P ⊓ Q) k (realCohomologyMap _ k ((openSmoothEquiv P k).symm a) -
      realCohomologyMap _ k ((openSmoothEquiv Q k).symm b))
  rw [map_sub]
  simp only [openSmoothEquiv_apply, openSmoothEquiv_symm_apply, realCohomologyMap_comp_apply]; rfl

private lemma realMvRestr_eq {X : Type} [TopologicalSpace X] (P Q : Opens X) (k : ℕ) :
    realMvRestr P Q k =
      ((LinearEquiv.prodCongr (openTopEquiv P k) (openTopEquiv Q k)).toLinearMap.comp
        (realSubMvRestr (⊤ : (topSSet X).Subcomplex) P Q k)).comp (topInclEquiv X k).toLinearMap := by
  apply LinearMap.ext; intro x; refine Prod.ext ?_ ?_
  · simp only [realMvRestr, realSubMvRestr, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, topInclEquiv_apply, openTopEquiv_apply,
      realCohomologyMap_comp_apply]; rfl
  · simp only [realMvRestr, realSubMvRestr, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, topInclEquiv_apply, openTopEquiv_apply,
      realCohomologyMap_comp_apply]; rfl

private lemma realMvDiff_eq {X : Type} [TopologicalSpace X] (P Q : Opens X) (k : ℕ) :
    realMvDiff P Q k =
      ((openTopEquiv (P ⊓ Q) k).toLinearMap.comp (realSubMvDiff (⊤ : (topSSet X).Subcomplex) P Q k)).comp
        (LinearEquiv.prodCongr (openTopEquiv P k) (openTopEquiv Q k)).symm.toLinearMap := by
  apply LinearMap.ext; rintro ⟨a, b⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]
  change realSingularMap _ k a - realSingularMap _ k b =
    openTopEquiv (P ⊓ Q) k (realCohomologyMap _ k ((openTopEquiv P k).symm a) -
      realCohomologyMap _ k ((openTopEquiv Q k).symm b))
  rw [map_sub]
  simp only [openTopEquiv_apply, openTopEquiv_symm_apply, realCohomologyMap_comp_apply]; rfl

/-- Exactness of the smooth singular Mayer–Vietoris sequence. -/
theorem smoothMvRestr_zero_inj {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) :
    Injective (smoothMvRestr (d := d) P Q 0) := by
  rw [smoothMvRestr_eq]; exact (LinearEquiv.prodCongr _ _).injective.comp (realSubMvRestr_zero_inj (isAffClosed_smoothSSet d M) hPQ)

theorem smoothMv_exact_at_prod {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (smoothMvDiff (d := d) P Q k) = LinearMap.range (smoothMvRestr (d := d) P Q k) := by
  rw [smoothMvDiff_eq, smoothMvRestr_eq, LinearMap.ker_comp, LinearMap.ker_comp,
    LinearEquiv.ker, Submodule.comap_bot, realSubMv_exact_at_prod (isAffClosed_smoothSSet d M) hPQ k]
  ext xy; simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (LinearEquiv.eq_symm_apply _).mp hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, (LinearEquiv.eq_symm_apply _).mpr hy⟩⟩

theorem smoothMv_exact_at_inter {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (smoothMvDelta (d := d) hPQ k) = LinearMap.range (smoothMvDiff (d := d) P Q k) := by
  rw [smoothMvDelta, smoothMvDiff_eq, LinearMap.ker_comp, realSubMv_exact_at_inter (isAffClosed_smoothSSet d M) hPQ k]
  ext z; simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨(LinearEquiv.prodCongr (openSmoothEquiv P k) (openSmoothEquiv Q k)) w, by simp [hw]⟩
  · rintro ⟨w, hw⟩; exact ⟨(LinearEquiv.prodCongr (openSmoothEquiv P k) (openSmoothEquiv Q k)).symm w, by
      apply (openSmoothEquiv (P ⊓ Q) k).injective; simpa using hw⟩

theorem smoothMv_exact_at_union {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) :
    LinearMap.ker (smoothMvRestr (d := d) P Q (k + 1)) = LinearMap.range (smoothMvDelta (d := d) hPQ k) := by
  rw [smoothMvRestr_eq, smoothMvDelta, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
    realSubMv_exact_at_union (isAffClosed_smoothSSet d M) hPQ k]
  ext x; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨openSmoothEquiv (P ⊓ Q) k w, by simpa using hw⟩, fun ⟨w, hw⟩ ↦ ⟨(openSmoothEquiv (P ⊓ Q) k).symm w, hw⟩⟩

/-- Exactness of the real singular Mayer–Vietoris sequence. -/
theorem realMvRestr_zero_inj {X : Type} [TopologicalSpace X] {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) :
    Injective (realMvRestr P Q 0) := by
  rw [realMvRestr_eq]
  exact ((LinearEquiv.prodCongr _ _).injective.comp (realSubMvRestr_zero_inj (isAffClosed_top X) hPQ)).comp (topInclEquiv X 0).injective

theorem realMv_exact_at_prod {X : Type} [TopologicalSpace X] {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realMvDiff P Q k) = LinearMap.range (realMvRestr P Q k) := by
  rw [realMvDiff_eq, realMvRestr_eq, LinearMap.ker_comp, LinearMap.ker_comp,
    LinearEquiv.ker, Submodule.comap_bot, realSubMv_exact_at_prod (isAffClosed_top X) hPQ k]
  ext xy; simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨(topInclEquiv X k).symm w, by simp [(LinearEquiv.eq_symm_apply _).mp hw]⟩
  · rintro ⟨w, hw⟩; exact ⟨topInclEquiv X k w, (LinearEquiv.eq_symm_apply _).mpr hw⟩

theorem realMv_exact_at_inter {X : Type} [TopologicalSpace X] {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realMvDelta hPQ k) = LinearMap.range (realMvDiff P Q k) := by
  rw [realMvDelta, realMvDiff_eq, LinearMap.ker_comp, LinearMap.ker_comp,
    LinearEquiv.ker, Submodule.comap_bot, realSubMv_exact_at_inter (isAffClosed_top X) hPQ k]
  ext z; simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨(LinearEquiv.prodCongr (openTopEquiv P k) (openTopEquiv Q k)) w, by simp [hw]⟩
  · rintro ⟨w, hw⟩; exact ⟨(LinearEquiv.prodCongr (openTopEquiv P k) (openTopEquiv Q k)).symm w, by
      apply (openTopEquiv (P ⊓ Q) k).injective; simpa using hw⟩

theorem realMv_exact_at_union {X : Type} [TopologicalSpace X] {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realMvRestr P Q (k + 1)) = LinearMap.range (realMvDelta hPQ k) := by
  rw [realMvRestr_eq, realMvDelta, LinearMap.ker_comp, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
    realSubMv_exact_at_union (isAffClosed_top X) hPQ k]
  ext x; simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨openTopEquiv (P ⊓ Q) k w, by simp [hw]⟩
  · rintro ⟨w, hw⟩; exact ⟨(openTopEquiv (P ⊓ Q) k).symm w, (LinearEquiv.symm_apply_eq _).mp hw⟩

/-- `smoothDeRhamInt` commutes with Mayer–Vietoris restriction, difference, and `δ_MV`. -/
theorem smoothDeRhamInt_mvRestr (P Q : Opens M) (k : ℕ) (x : DeRhamCohomology (𝓡 d) M k) :
    smoothMvRestr (d := d) P Q k (smoothDeRhamInt d M k x) =
      (smoothDeRhamInt d P k (deRhamMvRestr P Q k x).1, smoothDeRhamInt d Q k (deRhamMvRestr P Q k x).2) :=
  Prod.ext (smoothDeRhamInt_natural _ _ x).symm (smoothDeRhamInt_natural _ _ x).symm

theorem smoothDeRhamInt_mvDiff (P Q : Opens M) (k : ℕ) (xy : DeRhamCohomology (𝓡 d) P k × DeRhamCohomology (𝓡 d) Q k) :
    smoothMvDiff (d := d) P Q k (smoothDeRhamInt d P k xy.1, smoothDeRhamInt d Q k xy.2) =
      smoothDeRhamInt d ↥(P ⊓ Q) k (deRhamMvDiff P Q k xy) := by
  change realCohomologyMap _ k _ - realCohomologyMap _ k _ = smoothDeRhamInt d ↥(P ⊓ Q) k (_ - _)
  rw [map_sub, smoothDeRhamInt_natural, smoothDeRhamInt_natural]

theorem smoothDeRhamInt_mvDelta [T2Space M] [SigmaCompactSpace M] {P Q : Opens M}
    (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ) (z : DeRhamCohomology (𝓡 d) ↥(P ⊓ Q) k) :
    smoothMvDelta (d := d) hPQ k (smoothDeRhamInt d ↥(P ⊓ Q) k z) =
      smoothDeRhamInt d M (k + 1) (deRhamMvDelta hPQ k z) := by
  refine Quotient.inductionOn' z fun η ↦ ?_
  have hη : GeometricBordism.extDeriv η.1 = 0 := η.2
  obtain ⟨ρP, ρQ, hρP, hρQ, hsum⟩ := exists_two_smoothPOU (d := d) hPQ
  let α := extendFormToP ρQ hρQ η.1; let β := extendFormToQ ρP hρP η.1
  have hsplit : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) α -
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) β = η.1 :=
    extendFormToP_sub_extendFormToQ hρP hρQ hsum η.1
  have hda : pullbackForm (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) (GeometricBordism.extDeriv α) =
      pullbackForm (opensInterRight P Q) (contMDiff_opensInterRight P Q) (GeometricBordism.extDeriv β) := by
    rw [pullbackForm_extDeriv, pullbackForm_extDeriv, ← sub_eq_zero, ← extDeriv_sub, hsplit]; exact hη
  let γ := glueDiffForm hPQ (GeometricBordism.extDeriv α) (GeometricBordism.extDeriv β) hda
  have hγ : GeometricBordism.extDeriv γ = 0 := by
    rw [extDeriv_glueDiffForm]; exact glueDiffForm_eq_zero hPQ _ (extDeriv_extDeriv α) (extDeriv_extDeriv β)
  have hγP : pullbackForm (Subtype.val : P → M) (contMDiff_opens_val P) γ = GeometricBordism.extDeriv α :=
    pullbackForm_glueDiffForm_left hPQ _ _ hda
  have hγQ : pullbackForm (Subtype.val : Q → M) (contMDiff_opens_val Q) γ = GeometricBordism.extDeriv β :=
    pullbackForm_glueDiffForm_right hPQ _ _ hda
  have hdR := deRhamMvDelta_eq_of_split hPQ η.1 hη α β hsplit γ hγ hγP hγQ
  change smoothMvDelta (d := d) hPQ k (smoothDeRhamInt d ↥(P ⊓ Q) k (deRhamMk (𝓡 d) ↥(P ⊓ Q) η.1 hη)) =
    smoothDeRhamInt d M (k + 1) (deRhamMvDelta hPQ k (deRhamMk (𝓡 d) ↥(P ⊓ Q) η.1 hη))
  rw [hdR, smoothDeRhamInt_mk, smoothDeRhamInt_mk, smoothMvDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let φI := subcomplexEqHom (openSubcomplex_smoothSSet (d := d) (P ⊓ Q))
  let φP := subcomplexEqHom (openSubcomplex_smoothSSet (d := d) P)
  let φQ := subcomplexEqHom (openSubcomplex_smoothSSet (d := d) Q)
  refine realSubMvDelta_spec (isAffClosed_smoothSSet d M) hPQ
    (realCochainMap φI k (deRhamToSmoothCochain d ↥(P ⊓ Q) k η.1)) _
    (realCochainMap φP k (deRhamToSmoothCochain d P k α))
    (realCochainMap φQ k (deRhamToSmoothCochain d Q k β)) ?_
    (deRhamToSmoothCochain d M (k + 1) γ) _ ?_ ?_
  · have h0 : deRhamToSmoothCochain d ↥(P ⊓ Q) k η.1 =
        realCochainMap (smoothSSetMap (opensInterLeft P Q) (contMDiff_opensInterLeft P Q)) k (deRhamToSmoothCochain d P k α) -
        realCochainMap (smoothSSetMap (opensInterRight P Q) (contMDiff_opensInterRight P Q)) k (deRhamToSmoothCochain d Q k β) := by
      rw [← hsplit, map_sub, deRhamToSmoothCochain_pullback, deRhamToSmoothCochain_pullback]
    have hL : realCochainMap (openSubInterLeft (smoothSSet d M) P Q) k (realCochainMap φP k (deRhamToSmoothCochain d P k α)) =
        realCochainMap φI k (realCochainMap (smoothSSetMap (opensInterLeft P Q) (contMDiff_opensInterLeft P Q)) k (deRhamToSmoothCochain d P k α)) :=
      funext fun σ ↦ congrArg (deRhamToSmoothCochain d P k α) (Subtype.ext rfl)
    have hR : realCochainMap (openSubInterRight (smoothSSet d M) P Q) k (realCochainMap φQ k (deRhamToSmoothCochain d Q k β)) =
        realCochainMap φI k (realCochainMap (smoothSSetMap (opensInterRight P Q) (contMDiff_opensInterRight P Q)) k (deRhamToSmoothCochain d Q k β)) :=
      funext fun σ ↦ congrArg (deRhamToSmoothCochain d Q k β) (Subtype.ext rfl)
    rw [hL, hR, ← map_sub, ← h0]
  · rw [← realCochainMap_coboundary, ← deRhamToSmoothCochain_extDeriv, ← hγP, deRhamToSmoothCochain_pullback]; rfl
  · rw [← realCochainMap_coboundary, ← deRhamToSmoothCochain_extDeriv, ← hγQ, deRhamToSmoothCochain_pullback]; rfl

/-- `realToSmoothSing` commutes with Mayer–Vietoris restriction, difference, and `δ_MV`. -/
theorem realToSmoothSing_mvRestr (P Q : Opens M) (k : ℕ) (x : RealSingularCohomology M k) :
    smoothMvRestr (d := d) P Q k (realToSmoothSing d M k x) =
      (realToSmoothSing d P k (realMvRestr P Q k x).1, realToSmoothSing d Q k (realMvRestr P Q k x).2) :=
  Prod.ext (realToSmoothSing_natural (d := d) (d' := d) _ (contMDiff_opens_val P) x).symm
    (realToSmoothSing_natural (d := d) (d' := d) _ (contMDiff_opens_val Q) x).symm

theorem realToSmoothSing_mvDiff (P Q : Opens M) (k : ℕ) (xy : RealSingularCohomology P k × RealSingularCohomology Q k) :
    smoothMvDiff (d := d) P Q k (realToSmoothSing d P k xy.1, realToSmoothSing d Q k xy.2) =
      realToSmoothSing d ↥(P ⊓ Q) k (realMvDiff P Q k xy) := by
  have h1 := realToSmoothSing_natural (d := d) (d' := d) (opensInterLeft P Q) (contMDiff_opensInterLeft P Q) xy.1
  have h2 := realToSmoothSing_natural (d := d) (d' := d) (opensInterRight P Q) (contMDiff_opensInterRight P Q) xy.2
  change realCohomologyMap _ k _ - realCohomologyMap _ k _ = realToSmoothSing d ↥(P ⊓ Q) k (_ - _)
  rw [map_sub, ← h1, ← h2]; rfl

theorem realToSmoothSing_mvDelta {P Q : Opens M} (hPQ : (P : Set M) ∪ (Q : Set M) = Set.univ) (k : ℕ)
    (z : RealSingularCohomology ↥(P ⊓ Q) k) :
    smoothMvDelta (d := d) hPQ k (realToSmoothSing d ↥(P ⊓ Q) k z) =
      realToSmoothSing d M (k + 1) (realMvDelta hPQ k z) := by
  have hle : smoothSSet d M ≤ ⊤ := le_top
  have hnat := realSubMvDelta_incl (isAffClosed_smoothSSet d M) (isAffClosed_top M) hle hPQ k ((openTopEquiv (P ⊓ Q) k).symm z)
  have hLHS : realCohomologyMap (openSubIncl hle (P ⊓ Q)) k ((openTopEquiv (P ⊓ Q) k).symm z) =
      (openSmoothEquiv (P ⊓ Q) k).symm (realToSmoothSing d ↥(P ⊓ Q) k z) := by
    simp only [openTopEquiv_symm_apply, openSmoothEquiv_symm_apply, realToSmoothSing, realCohomologyMap_comp_apply]; rfl
  have hRHS : realCohomologyMap (Subfunctor.homOfLe hle) (k + 1) (realSubMvDelta (isAffClosed_top M) hPQ k ((openTopEquiv (P ⊓ Q) k).symm z)) =
      realToSmoothSing d M (k + 1) (realMvDelta hPQ k z) := by
    simp only [realMvDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, topInclEquiv_symm_apply,
      realToSmoothSing, realCohomologyMap_comp_apply]; rfl
  rw [← hRHS, hnat, hLHS]; rfl

end MVCompatibility

/-! ### 3. Convex Open Base Cases -/

section ConvexBaseCases

variable {N : ℕ}

private lemma isEmpty_subcomplex_of_isEmpty {X : Type} [TopologicalSpace X] (hX : IsEmpty X)
    (S : (topSSet X).Subcomplex) (k : ℕ) : IsEmpty ((S : SSet.{0}) _⦋k⦌) :=
  ⟨fun σ ↦ hX.false (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1) ⟨fun i ↦ if i = 0 then 1 else 0,
    fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩)⟩

/-- Base case: `smoothDeRhamInt` is bijective on every convex open subset `U ⊆ ℝ^N`. -/
theorem smoothDeRhamInt_convex_bijective (U : Opens (EuclideanSpace ℝ (Fin N)))
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (k : ℕ) :
    Bijective (smoothDeRhamInt N U k) := by
  by_cases hne : Nonempty U
  · obtain ⟨x₀⟩ := hne
    cases k with
    | zero =>
      let eL := deRhamCohomology_zero_starShaped U x₀.2 (isStarShapedFrom_of_convex hU x₀.2)
      let eR := realCohomology_zero_prism (hU := hU) x₀ (isPrismClosed_smoothSSet hU x₀)
      have hcomm : eR.toLinearMap.comp (smoothDeRhamInt N U 0) = eL.toLinearMap := by
        apply LinearMap.ext; intro x; refine Quotient.inductionOn' x fun η ↦ ?_
        let σ₀ : (smoothSSet N U : SSet.{0}) _⦋0⦌ := ⟨constSimp x₀ 0, (isPrismClosed_smoothSSet hU x₀).1 0⟩
        change integrateOverSimplex η.1 σ₀ = η.1 x₀ Fin.elim0
        rw [integrateOverSimplex_zero_deg]; rfl
      have hbij : Bijective (eR.toLinearMap.comp (smoothDeRhamInt N U 0)) := hcomm ▸ eL.bijective
      exact (Bijective.of_comp_iff' eR.bijective _).mp hbij
    | succ m =>
      have := deRhamCohomology_succ_convex_subsingleton U hU m
      have := realCohomology_succ_prism_subsingleton (hU := hU) x₀ (isPrismClosed_smoothSSet hU x₀) m
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hE : IsEmpty U := not_nonempty_iff.mp hne
    have := deRhamCohomology_empty_subsingleton U hE k
    have := realCohomology_empty_subsingleton (S := (smoothSSet N U : SSet.{0})) (isEmpty_subcomplex_of_isEmpty hE (smoothSSet N U) k)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Base case: `realToSmoothSing` is bijective on every convex open subset `U ⊆ ℝ^N`. -/
theorem realToSmoothSing_convex_bijective (U : Opens (EuclideanSpace ℝ (Fin N)))
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (k : ℕ) :
    Bijective (realToSmoothSing N U k) := by
  by_cases hne : Nonempty U
  · obtain ⟨x₀⟩ := hne
    cases k with
    | zero =>
      let eL := (topInclEquiv U 0).trans (realCohomology_zero_prism (hU := hU) x₀ (isPrismClosed_top hU x₀))
      let eR := realCohomology_zero_prism (hU := hU) x₀ (isPrismClosed_smoothSSet hU x₀)
      have hcomm : eR.toLinearMap.comp (realToSmoothSing N U 0) = eL.toLinearMap := by
        apply LinearMap.ext; intro x; refine Quotient.inductionOn' x fun _ ↦ rfl
      have hbij : Bijective (eR.toLinearMap.comp (realToSmoothSing N U 0)) := hcomm ▸ eL.bijective
      exact (Bijective.of_comp_iff' eR.bijective _).mp hbij
    | succ m =>
      have hT := realCohomology_succ_prism_subsingleton (hU := hU) x₀ (isPrismClosed_top hU x₀) m
      have : Subsingleton (RealSingularCohomology U (m + 1)) := (topInclEquiv U (m + 1)).injective.subsingleton
      have := realCohomology_succ_prism_subsingleton (hU := hU) x₀ (isPrismClosed_smoothSSet hU x₀) m
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hE : IsEmpty U := not_nonempty_iff.mp hne
    have hT := realCohomology_empty_subsingleton (S := ((⊤ : (topSSet U).Subcomplex) : SSet.{0}))
      (isEmpty_subcomplex_of_isEmpty hE (⊤ : (topSSet U).Subcomplex) k)
    have : Subsingleton (RealSingularCohomology U k) := (topInclEquiv U k).injective.subsingleton
    have := realCohomology_empty_subsingleton (S := (smoothSSet N U : SSet.{0})) (isEmpty_subcomplex_of_isEmpty hE (smoothSSet N U) k)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-vacuous sanity check: on `ℝ¹`, both `smoothDeRhamInt` and `realToSmoothSing` are bijective
in degree 0 and degree 1. -/
theorem smoothDeRham_r1_sanity :
    Bijective (smoothDeRhamInt 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 0) ∧
    Bijective (realToSmoothSing 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1) :=
  ⟨smoothDeRhamInt_convex_bijective ⊤ convex_univ 0, realToSmoothSing_convex_bijective ⊤ convex_univ 1⟩

end ConvexBaseCases

end SymmetryPhysics.Topology.GeometricBordism
