/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.EuclidSimplex
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.PoincareLemma
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.DeRhamMayerVietoris
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.RealMayerVietoris

/-!
# Smooth Singular Simplices, Simplex Integration, and Manifold Simplex Stokes

This file builds the smooth singular simplicial set `smoothSSet d M` on any smooth boundaryless
`d`-manifold `M`, defines integration of differential `k`-forms over smooth `k`-simplices, and
proves Stokes' theorem for smooth simplices:

1. **Smooth singular simplicial set:** `IsSmoothSimplex`, `smoothSSet`, `isAffClosed_smoothSSet`,
   `smoothSSetMap`, and `openSubcomplex_smoothSSet`.
2. **Simplex integration & Stokes:** `integrateOverSimplex`, extension independence
   `integrateOverSimplex_eq_of_ext`, linearity, degree-0 evaluation `integrateOverSimplex_zero_deg`,
   smooth pullback naturality `integrateOverSimplex_pullbackForm`, and `simplex_stokes`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Smooth Singular Simplicial Set -/

section SmoothSSet

variable {d d' : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N]

/-- A singular `k`-simplex `σ` in `M` is smooth if it extends to a `C^∞` map on an open
neighborhood of `euclidSimplex k ⊆ ℝ^k`. -/
def IsSmoothSimplex (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] {k : ℕ} (σ : (topSSet M) _⦋k⦌) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin k))) (g : EuclideanSpace ℝ (Fin k) → M),
    IsOpen U ∧ euclidSimplex k ⊆ U ∧ ContMDiffOn (𝓡 k) (𝓡 d) ∞ g U ∧
    ∀ x (hx : x ∈ euclidSimplex k), g x = ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ) (euclidToStdSimp k ⟨x, hx⟩)

/-- The subcomplex of smooth singular simplices in `topSSet M`. -/
def smoothSSet (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] : (topSSet M).Subcomplex where
  obj m := { σ | IsSmoothSimplex d σ }
  map {m n} f σ hσ := by
    rcases hσ with ⟨U, g, hU, hsub, hg, heq⟩
    refine ⟨mapEuclid f.unop.toOrderHom ⁻¹' U, g ∘ mapEuclid f.unop.toOrderHom,
      hU.preimage (contDiff_mapEuclid _).continuous, fun x hx ↦ hsub (mapEuclid_mem _ hx),
      hg.comp (contDiff_mapEuclid _).contMDiff.contMDiffOn (fun _ hx ↦ hx), fun x hx ↦ ?_⟩
    rw [Function.comp_apply, heq _ (mapEuclid_mem _ hx), euclidToStdSimp_mapEuclid]; rfl

lemma isAffClosed_smoothSSet (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] : IsAffClosed M (smoothSSet d M) := fun σ hσ v ↦ by
  rcases hσ with ⟨U, g, hU, hsub, hg, heq⟩
  refine ⟨affMapEuclid v ⁻¹' U, g ∘ affMapEuclid v,
    hU.preimage (contDiff_affMapEuclid v).continuous, fun x hx ↦ hsub (affMapEuclid_mem v hx),
    hg.comp (contDiff_affMapEuclid v).contMDiff.contMDiffOn (fun _ hx ↦ hx), fun x hx ↦ ?_⟩
  rw [Function.comp_apply, heq _ (affMapEuclid_mem v hx), euclidToStdSimp_affMapEuclid]; rfl

/-- Simplicial map `smoothSSet d M ⟶ smoothSSet d' N` induced by a smooth map `f : M → N`. -/
def smoothSSetMap (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f) :
    (smoothSSet d M : SSet.{0}) ⟶ (smoothSSet d' N : SSet.{0}) where
  app m := TypeCat.ofHom fun σ ↦ ⟨(topSSetMap ⟨f, hf.continuous⟩).app m σ.1, by
    rcases σ.2 with ⟨U, g, hU, hsub, hg, heq⟩
    exact ⟨U, f ∘ g, hU, hsub, hf.comp_contMDiffOn hg, fun x hx ↦ by rw [Function.comp_apply, heq x hx]; rfl⟩⟩
  naturality _ _ φ := by
    ext σ; exact Subtype.ext (congrFun (congrArg (fun ψ ↦ ψ.hom) ((topSSetMap ⟨f, hf.continuous⟩).naturality φ)) σ.1)

/-- Restricting `smoothSSet d M` to an open subset `W : Opens M` gives `smoothSSet d W`. -/
lemma openSubcomplex_smoothSSet (W : Opens M) : openSubcomplex (smoothSSet d M) W = smoothSSet d W := by
  ext m σ; constructor
  · rintro ⟨U, g, hU, hsub, hg, heq⟩
    have hU' : IsOpen (U ∩ g ⁻¹' (W : Set M)) := by
      have hc : ContinuousOn g U := hg.continuousOn
      rw [isOpen_iff_mem_nhds]; intro x ⟨hxU, hxW⟩
      have hnh := hc x hxU (W.isOpen.mem_nhds hxW)
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hxU)] at hnh
      exact Filter.inter_mem (hU.mem_nhds hxU) hnh
    have hsub' : euclidSimplex m.unop.len ⊆ U ∩ g ⁻¹' (W : Set M) := fun x hx ↦
      ⟨hsub hx, by rw [Set.mem_preimage, heq x hx]; exact (((TopCat.of W).toSSetObjEquiv m σ) (euclidToStdSimp _ ⟨x, hx⟩)).2⟩
    let v0 : StdSimp m.unop.len := ⟨fun i ↦ if i = 0 then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
    let g' : EuclideanSpace ℝ (Fin m.unop.len) → W := fun x ↦
      if h : g x ∈ W then ⟨g x, h⟩ else ((TopCat.of W).toSSetObjEquiv m σ) v0
    refine ⟨U ∩ g ⁻¹' (W : Set M), g', hU', hsub', fun x hx ↦ ?_, fun x hx ↦ Subtype.ext ?_⟩
    · rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
      refine ((hg x hx.1).mono Set.inter_subset_left).congr (fun y hy ↦ ?_) ?_
      · change (g' y).1 = g y; simp only [g', dif_pos (show g y ∈ W from hy.2)]
      · change (g' x).1 = g x; simp only [g', dif_pos (show g x ∈ W from hx.2)]
    · have hxW : g x ∈ W := (hsub' hx).2
      simp only [g', dif_pos hxW]; exact heq x hx
  · rintro ⟨U, g, hU, hsub, hg, heq⟩
    exact ⟨U, Subtype.val ∘ g, hU, hsub, contMDiff_subtype_val.comp_contMDiffOn hg,
      fun x hx ↦ by rw [Function.comp_apply, heq x hx]; rfl⟩

end SmoothSSet

/-! ### 2. Manifold Simplex Integration and Stokes' Theorem -/

section ManifoldSimplexStokes

variable {d d' : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N]

/-- Evaluate the pullback of `η` along a smooth map `g : ℝ^k → M` on the standard basis at `x`. -/
def simplexIntegrand {k : ℕ} (η : DiffForm (𝓡 d) M k) (g : EuclideanSpace ℝ (Fin k) → M)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  η (g x) (fun i : Fin k ↦ mfderiv (𝓡 k) (𝓡 d) g x (stdBasis k i))

private lemma simplexIntegrand_congr_open {k : ℕ} (η : DiffForm (𝓡 d) M k)
    {g₁ g₂ : EuclideanSpace ℝ (Fin k) → M} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ euclidSimplexOpen k) (heq : ∀ y ∈ euclidSimplex k, g₁ y = g₂ y) :
    simplexIntegrand η g₁ x = simplexIntegrand η g₂ x := by
  have hev : g₁ =ᶠ[𝓝 x] g₂ := Filter.eventually_of_mem ((isOpen_euclidSimplexOpen k).mem_nhds hx)
    fun y hy ↦ heq y (euclidSimplexOpen_subset k hy)
  have hgx : g₁ x = g₂ x := heq x (euclidSimplexOpen_subset k hx)
  have hmf : mfderiv (𝓡 k) (𝓡 d) g₁ x = mfderiv (𝓡 k) (𝓡 d) g₂ x := hev.mfderiv_eq
  unfold simplexIntegrand
  have h : ∀ (y₁ y₂ : M) (hy : y₁ = y₂) (L₁ : TangentSpace (𝓡 k) x →L[ℝ] TangentSpace (𝓡 d) y₁)
      (L₂ : TangentSpace (𝓡 k) x →L[ℝ] TangentSpace (𝓡 d) y₂),
      HEq L₁ L₂ → η y₁ (fun i ↦ L₁ (stdBasis k i)) = η y₂ (fun i ↦ L₂ (stdBasis k i)) := by
    rintro y _ rfl L₁ L₂ hL; cases eq_of_heq hL; rfl
  exact h _ _ hgx _ _ (by rw [hmf]; rfl)

/-- Integral of a smooth `k`-form `η` over a smooth `k`-simplex `σ` in `M`. -/
def integrateOverSimplex {k : ℕ} (η : DiffForm (𝓡 d) M k) (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) : ℝ :=
  ∫ x in euclidSimplex k, simplexIntegrand η (Classical.choose (Classical.choose_spec σ.2)) x

/-- `integrateOverSimplex` is independent of the chosen smooth extension `g` of `σ`. -/
theorem integrateOverSimplex_eq_of_ext {k : ℕ} (η : DiffForm (𝓡 d) M k)
    (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) {g : EuclideanSpace ℝ (Fin k) → M}
    (heq : ∀ x (hx : x ∈ euclidSimplex k), g x = ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.1) (euclidToStdSimp k ⟨x, hx⟩)) :
    integrateOverSimplex η σ = ∫ x in euclidSimplex k, simplexIntegrand η g x := by
  unfold integrateOverSimplex
  have hspec := Classical.choose_spec (Classical.choose_spec σ.2)
  rw [← setIntegral_congr_set (euclidSimplexOpen_ae_eq k), ← setIntegral_congr_set (euclidSimplexOpen_ae_eq k)]
  refine setIntegral_congr_fun (isOpen_euclidSimplexOpen k).measurableSet fun x hx ↦ ?_
  exact simplexIntegrand_congr_open η hx fun y hy ↦ (hspec.2.2.2 y hy).trans (heq y hy).symm

omit [IsManifold (𝓡 d) ∞ M] in
private lemma mfderiv_comp_opens_val {k : ℕ} {U : Opens (EuclideanSpace ℝ (Fin k))}
    {g : EuclideanSpace ℝ (Fin k) → M} (hg : ContMDiffOn (𝓡 k) (𝓡 d) ∞ g (U : Set _))
    (x : U) (v : EuclideanSpace ℝ (Fin k)) :
    mfderiv (𝓡 k) (𝓡 d) (fun z : U ↦ g z.1) x (modelToTangent (𝓡 k) x v) = mfderiv (𝓡 k) (𝓡 d) g x.1 v := by
  have hcomp := mfderiv_comp (I := 𝓡 k) (I' := 𝓡 k) (I'' := 𝓡 d) x
    (((hg x.1 x.2).contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 k) (n := ∞) (U := U) x).mdifferentiableAt (by simp))
  change (mfderiv (𝓡 k) (𝓡 d) (g ∘ Subtype.val) x) (modelToTangent (𝓡 k) x v) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_opens_val]; rfl

private lemma integrableOn_simplexIntegrand {k : ℕ} (η : DiffForm (𝓡 d) M k)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hsub : euclidSimplex k ⊆ U)
    {g : EuclideanSpace ℝ (Fin k) → M} (hg : ContMDiffOn (𝓡 k) (𝓡 d) ∞ g U) :
    IntegrableOn (simplexIntegrand η g) (euclidSimplex k) volume := by
  let Uop : Opens (EuclideanSpace ℝ (Fin k)) := ⟨U, hU⟩
  let gU : Uop → M := fun x ↦ g x.1
  have hgU : ContMDiff (𝓡 k) (𝓡 d) ∞ gU := fun x ↦
    ((hg x.1 x.2).contMDiffAt (hU.mem_nhds x.2)).comp x (contMDiff_subtype_val x)
  have hc : ContinuousOn (fun x ↦ openFormToEuclid Uop (pullbackForm gU hgU η) x (stdBasis k)) (Uop : Set _) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ (stdBasis k)).continuous.comp_continuousOn
      (contDiffOn_openFormToEuclid Uop (pullbackForm gU hgU η)).continuousOn
  refine ((hc.mono hsub).integrableOn_compact (isCompact_euclidSimplex k)).congr_fun (fun x hx ↦ ?_)
    (isClosed_euclidSimplex k).measurableSet
  have hxU : x ∈ Uop := hsub hx
  have hval := openFormToEuclid_apply (pullbackForm gU hgU η) ⟨x, hxU⟩ (stdBasis k)
  change openFormToEuclid Uop (pullbackForm gU hgU η) x (stdBasis k) = simplexIntegrand η g x
  rw [hval]; unfold pullbackForm simplexIntegrand; dsimp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; exact mfderiv_comp_opens_val hg ⟨x, hxU⟩ (stdBasis k i)

lemma integrateOverSimplex_zero {k : ℕ} (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) :
    integrateOverSimplex (0 : DiffForm (𝓡 d) M k) σ = 0 := by
  simp [integrateOverSimplex, simplexIntegrand]

lemma integrateOverSimplex_add {k : ℕ} (η₁ η₂ : DiffForm (𝓡 d) M k) (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) :
    integrateOverSimplex (η₁ + η₂) σ = integrateOverSimplex η₁ σ + integrateOverSimplex η₂ σ := by
  have hspec := Classical.choose_spec (Classical.choose_spec σ.2)
  exact integral_add (integrableOn_simplexIntegrand η₁ hspec.1 hspec.2.1 hspec.2.2.1)
    (integrableOn_simplexIntegrand η₂ hspec.1 hspec.2.1 hspec.2.2.1)

lemma integrateOverSimplex_smul {k : ℕ} (c : ℝ) (η : DiffForm (𝓡 d) M k) (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) :
    integrateOverSimplex (c • η) σ = c * integrateOverSimplex η σ := by
  unfold integrateOverSimplex simplexIntegrand; simp [integral_const_mul]

/-- Degree-0 simplex integration is pointwise evaluation at the unique vertex. -/
theorem integrateOverSimplex_zero_deg (η : DiffForm (𝓡 d) M 0) (σ : (smoothSSet d M : SSet.{0}) _⦋0⦌) :
    integrateOverSimplex η σ =
      η (((TopCat.of M).toSSetObjEquiv (op ⦋0⦌) σ.1) (euclidToStdSimp 0 ⟨0, by simp [euclidSimplex]⟩)) Fin.elim0 := by
  have hspec := Classical.choose_spec (Classical.choose_spec σ.2)
  unfold integrateOverSimplex
  have hconst : EqOn (simplexIntegrand η (Classical.choose (Classical.choose_spec σ.2)))
      (fun _ ↦ η (((TopCat.of M).toSSetObjEquiv (op ⦋0⦌) σ.1) (euclidToStdSimp 0 ⟨0, by simp [euclidSimplex]⟩)) Fin.elim0)
      (euclidSimplex 0) := fun x _ ↦ by
    have hx0 : x = 0 := Subsingleton.elim x 0; subst hx0
    unfold simplexIntegrand
    have hg0 := hspec.2.2.2 0 (by simp [euclidSimplex])
    have : (fun i : Fin 0 ↦ mfderiv (𝓡 0) (𝓡 d) (Classical.choose (Classical.choose_spec σ.2)) 0 (stdBasis 0 i)) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [this]; generalize h : Classical.choose (Classical.choose_spec σ.2) 0 = p at hg0; rw [hg0]
  rw [setIntegral_congr_fun (isClosed_euclidSimplex 0).measurableSet hconst, setIntegral_const]
  simp [Measure.real, volume_euclidSimplex_zero]

/-- Naturality of simplex integration under smooth pullbacks. -/
theorem integrateOverSimplex_pullbackForm {k : ℕ} (f : M → N) (hf : ContMDiff (𝓡 d) (𝓡 d') ∞ f)
    (η : DiffForm (𝓡 d') N k) (σ : (smoothSSet d M : SSet.{0}) _⦋k⦌) :
    integrateOverSimplex (pullbackForm f hf η) σ =
      integrateOverSimplex η ((smoothSSetMap f hf).app (op ⦋k⦌) σ) := by
  rcases σ.2 with ⟨U, g, hU, hsub, hg, heq⟩
  rw [integrateOverSimplex_eq_of_ext (pullbackForm f hf η) σ heq,
    integrateOverSimplex_eq_of_ext η ((smoothSSetMap f hf).app (op ⦋k⦌) σ)
      (g := f ∘ g) (fun x hx ↦ by rw [Function.comp_apply, heq x hx]; rfl)]
  refine setIntegral_congr_fun (isClosed_euclidSimplex k).measurableSet fun x hx ↦ ?_
  unfold simplexIntegrand pullbackForm; dsimp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  rw [mfderiv_comp x ((hf (g x)).mdifferentiableAt (by simp))
    (((hg x (hsub hx)).contMDiffAt (hU.mem_nhds (hsub hx))).mdifferentiableAt (by simp))]; rfl

/-- Manifold Simplex Stokes' Theorem: for any smooth `k`-form `η` on `M` and smooth `(k+1)`-simplex `σ`,
`∫_σ dη = ∑ i, (-1)^i ∫_{∂_i σ} η`. -/
theorem simplex_stokes {k : ℕ} (η : DiffForm (𝓡 d) M k) (σ : (smoothSSet d M : SSet.{0}) _⦋k + 1⦌) :
    integrateOverSimplex (GeometricBordism.extDeriv η) σ =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * integrateOverSimplex η ((smoothSSet d M : SSet.{0}).δ i σ) := by
  rcases σ.2 with ⟨U, g, hU, hsub, hg, heq⟩
  let Uop : Opens (EuclideanSpace ℝ (Fin (k + 1))) := ⟨U, hU⟩
  let gU : Uop → M := fun x ↦ g x.1
  have hgU : ContMDiff (𝓡 (k + 1)) (𝓡 d) ∞ gU := fun x ↦
    ((hg x.1 x.2).contMDiffAt (hU.mem_nhds x.2)).comp x (contMDiff_subtype_val x)
  let α : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ :=
    openFormToEuclid Uop (pullbackForm gU hgU η)
  have hα : ContDiffOn ℝ ∞ α U := contDiffOn_openFormToEuclid Uop (pullbackForm gU hgU η)
  have hLHS : integrateOverSimplex (GeometricBordism.extDeriv η) σ =
      ∫ x in euclidSimplex (k + 1), (euclidExtDeriv α Set.univ x) (stdBasis (k + 1)) := by
    rw [integrateOverSimplex_eq_of_ext _ σ heq]
    refine setIntegral_congr_fun (isClosed_euclidSimplex (k + 1)).measurableSet fun x hx ↦ ?_
    have hxU : x ∈ Uop := hsub hx
    rw [← openFormToEuclid_extDeriv Uop (pullbackForm gU hgU η) hxU,
      ← pullbackForm_extDeriv gU hgU η,
      openFormToEuclid_apply (pullbackForm gU hgU (GeometricBordism.extDeriv η)) ⟨x, hxU⟩ (stdBasis (k + 1))]
    unfold simplexIntegrand pullbackForm; dsimp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; exact (mfderiv_comp_opens_val hg ⟨x, hxU⟩ (stdBasis (k + 1) i)).symm
  rw [hLHS, euclidSimplex_stokes hU hsub α hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hface_ext : ∀ y (hy : y ∈ euclidSimplex k), (g ∘ faceMapEuclid i) y =
      ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) ((smoothSSet d M : SSet.{0}).δ i σ).1) (euclidToStdSimp k ⟨y, hy⟩) := fun y hy ↦ by
    change g (mapEuclid i.succAbove y) = _
    rw [heq _ (mapEuclid_mem _ hy), euclidToStdSimp_mapEuclid]; rfl
  rw [integrateOverSimplex_eq_of_ext η ((smoothSSet d M : SSet.{0}).δ i σ) hface_ext]
  refine setIntegral_congr_fun (isClosed_euclidSimplex k).measurableSet fun y hy ↦ ?_
  have hfyU : faceMapEuclid i y ∈ Uop := hsub (mapEuclid_mem _ hy)
  change openFormToEuclid Uop (pullbackForm gU hgU η) (faceMapEuclid i y) _ = simplexIntegrand η (g ∘ faceMapEuclid i) y
  rw [openFormToEuclid_apply (pullbackForm gU hgU η) ⟨faceMapEuclid i y, hfyU⟩]
  unfold simplexIntegrand pullbackForm; dsimp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext a
  have h1 := mfderiv_comp_opens_val hg ⟨faceMapEuclid i y, hfyU⟩ (fderiv ℝ (faceMapEuclid i) y (stdBasis k a))
  have h2 : mfderiv (𝓡 k) (𝓡 d) (g ∘ faceMapEuclid i) y =
      (mfderiv (𝓡 (k + 1)) (𝓡 d) g (faceMapEuclid i y)).comp (mfderiv (𝓡 k) (𝓡 (k + 1)) (faceMapEuclid i) y) :=
    mfderiv_comp (I := 𝓡 k) (I' := 𝓡 (k + 1)) (I'' := 𝓡 d) y
      (((hg _ hfyU).contMDiffAt (hU.mem_nhds hfyU)).mdifferentiableAt (by simp))
      (((contDiff_mapEuclid _).contMDiff y).mdifferentiableAt (by simp))
  change mfderiv (𝓡 (k + 1)) (𝓡 d) gU ⟨faceMapEuclid i y, hfyU⟩ _ = mfderiv (𝓡 k) (𝓡 d) (g ∘ faceMapEuclid i) y _
  rw [h1, h2]
  change mfderiv (𝓡 (k + 1)) (𝓡 d) g (faceMapEuclid i y) (fderiv ℝ (faceMapEuclid i) y (stdBasis k a)) =
    mfderiv (𝓡 (k + 1)) (𝓡 d) g (faceMapEuclid i y) (mfderiv (𝓡 k) (𝓡 (k + 1)) (faceMapEuclid i) y (stdBasis k a))
  rw [mfderiv_eq_fderiv]; rfl

/-- Non-vacuous sanity check: integrating `d(x_0)` over the identity 1-simplex `[0, 1]` in `ℝ¹`
yields `1`. -/
theorem simplex_stokes_sanity_r1 :
    let x0 : DiffForm (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 0 :=
      DiffForm.ofSmoothFun ⟨fun x ↦ x 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff⟩
    let σ : (smoothSSet 1 (EuclideanSpace ℝ (Fin 1)) : SSet.{0}) _⦋1⦌ :=
      ⟨((TopCat.of (EuclideanSpace ℝ (Fin 1))).toSSetObjEquiv (op ⦋1⦌)).symm
        ⟨fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t.1 1,
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ (continuous_apply 1).comp continuous_subtype_val)⟩,
        ⟨Set.univ, id, isOpen_univ, Set.subset_univ _, contMDiffOn_id, fun x hx ↦ by
          ext i; rw [Subsingleton.elim i 0]; rfl⟩⟩
    integrateOverSimplex (GeometricBordism.extDeriv x0) σ = 1 := by
  intro x0 σ
  rw [simplex_stokes, Fin.sum_univ_two, integrateOverSimplex_zero_deg, integrateOverSimplex_zero_deg]
  have hv : ∀ i : Fin 2, ((TopCat.of (EuclideanSpace ℝ (Fin 1))).toSSetObjEquiv (op ⦋0⦌)
      ((smoothSSet 1 (EuclideanSpace ℝ (Fin 1)) : SSet.{0}).δ i σ).1)
      (euclidToStdSimp 0 ⟨0, by simp [euclidSimplex]⟩) = faceMapEuclid i 0 := fun i ↦ by
    ext j; rw [Subsingleton.elim j 0]
    change (stdSimplex.map i.succAbove (euclidToStdSimp 0 ⟨0, by simp [euclidSimplex]⟩)).1 1 = (faceMapEuclid i 0).ofLp 0
    rw [← euclidToStdSimp_mapEuclid i.succAbove (by simp [euclidSimplex])]; rfl
  rw [hv 0, hv 1, faceMapEuclid_zero_apply, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, faceMapEuclid_succ_apply]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  change (1 - ∑ a : Fin 0, (0 : EuclideanSpace ℝ (Fin 0)) a) + (-1 : ℝ) ^ (0 + 1) * 0 = 1; norm_num

end ManifoldSimplexStokes

end SymmetryPhysics.Topology.GeometricBordism
