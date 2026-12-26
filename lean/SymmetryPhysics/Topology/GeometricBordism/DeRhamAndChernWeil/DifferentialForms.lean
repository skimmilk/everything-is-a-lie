/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.AlternatingWedge

/-!
# Smooth Differential Forms on Manifolds

This file defines smooth differential `k`-forms `DiffForm I M k` on a `C^∞` manifold `M` modelled
on `I : ModelWithCorners ℝ E H`, together with their exterior algebra structure and functorial
pullbacks:

- `formInChart`: coordinate representation of a pointwise alternating `k`-form on `TangentSpace I x`
  in any chart `e`, with transition law `formInChart_eq_of_chartChange`.
- `DiffForm I M k`: smooth sections whose coordinate representations are `C^∞` on every chart
  target (and hence on every chart in the maximal atlas, `smooth_in_maximalAtlas`).
- `AddCommGroup`, `Module ℝ`, smooth-function scalar multiplication `smulFun`, degree cast
  `castDegree`, and wedge product `wedge` satisfying bilinearity, associativity (`wedge_assoc`),
  and graded commutativity (`wedge_comm`).
- `pullbackForm`: functorial pullback along `C^∞` maps `f : M → N`, satisfying `pullbackForm_id`,
  `pullbackForm_comp`, linearity, and `pullbackForm_wedge`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Chart Representations and Smooth Differential Forms -/

section ManifoldForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M]

/-- Image of an open subset of a chart source under `e.extend I` is a neighborhood in `range I`. -/
lemma extend_image_mem_nhdsWithin {e : OpenPartialHomeomorph M H} {U : Set M}
    (hU : IsOpen U) (hUe : U ⊆ e.source) {x : M} (hx : x ∈ U) :
    (e.extend I) '' U ∈ 𝓝[Set.range I] (e.extend I x) := by
  have h1 : e '' U ∈ 𝓝 (e x) :=
    (e.isOpen_image_of_subset_source hU hUe).mem_nhds (mem_image_of_mem e hx)
  simpa [OpenPartialHomeomorph.extend_coe, image_image] using I.image_mem_nhdsWithin h1

variable [ChartedSpace H M]

/-- Canonical continuous linear equivalence identifying `E` with `TangentSpace I x`. -/
def modelToTangent (x : M) : E ≃L[ℝ] TangentSpace I x where
  toFun v := v; invFun v := v; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id
lemma modelToTangent_apply (x : M) (v : E) : (modelToTangent I x v : E) = v := rfl
lemma modelToTangent_symm_apply (x : M) (v : TangentSpace I x) : ((modelToTangent I x).symm v : E) = v := rfl

/-- Derivative at `y ∈ (e.extend I).target` of the transition from chart `e` to the preferred
chart at `x = (e.extend I).symm y`. -/
def chartTangentDeriv (e : OpenPartialHomeomorph M H) (y : E) :
    E →L[ℝ] TangentSpace I ((e.extend I).symm y) :=
  (modelToTangent I ((e.extend I).symm y)).toContinuousLinearMap.comp
    (fderivWithin ℝ (I.extendCoordChange e (chartAt H ((e.extend I).symm y))) (Set.range I) y)

/-- Coordinate representation of a pointwise alternating `k`-form in a chart `e`. -/
def formInChart {k : ℕ} (η : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (e : OpenPartialHomeomorph M H) (y : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (η ((e.extend I).symm y)).compContinuousLinearMap (chartTangentDeriv I e y)
omit [ChartedSpace H M] in
/-- Smoothness of `fderivWithin` of a smooth map on an open chart-image subset. -/
lemma contDiffOn_fderivWithin_range_of_open_image {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {e : OpenPartialHomeomorph M H} {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {φ : E → F'} (hφ : ContDiffOn ℝ ∞ φ ((e.extend I) '' U)) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ φ (Set.range I) z) ((e.extend I) '' U) := by
  have hs_sub : (e.extend I) '' U ⊆ Set.range I := by
    rintro _ ⟨w, hw, rfl⟩; exact e.extend_target_subset_range ((e.extend I).map_source (by rw [e.extend_source]; exact hUe hw))
  have hs_uniq : UniqueDiffOn ℝ ((e.extend I) '' U) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (I.uniqueDiffOn _ (hs_sub ⟨w, hw, rfl⟩)).mono_nhds (nhdsWithin_le_iff.mpr (extend_image_mem_nhdsWithin I hU hUe hw))
  refine (hφ.fderivWithin hs_uniq (by simp)).congr fun z ⟨w, hw, hzw⟩ ↦ ?_
  subst hzw
  have hz_nhds := extend_image_mem_nhdsWithin I hU hUe hw
  exact (fderivWithin_subset hs_sub ((I.uniqueDiffOn _ (hs_sub ⟨w, hw, rfl⟩)).mono_nhds (nhdsWithin_le_iff.mpr hz_nhds))
    (((hφ _ ⟨w, hw, rfl⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hz_nhds)).symm

/-- Smoothness of `fderivWithin (I.extendCoordChange e₁ e₂) (Set.range I)` on the transition source. -/
lemma contDiffOn_fderivWithin_extendCoordChange {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ maximalAtlas I ∞ M) (he₂ : e₂ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (I.extendCoordChange e₁ e₂) (Set.range I) z)
      (I.extendCoordChange e₁ e₂).source := by
  have hsrc : (I.extendCoordChange e₁ e₂).source = (e₁.extend I) '' (e₁.source ∩ e₂.source) :=
    (OpenPartialHomeomorph.extend_image_source_inter (I := I) e₁ e₂).symm
  rw [hsrc]; exact contDiffOn_fderivWithin_range_of_open_image I (e₁.open_source.inter e₂.open_source)
    inter_subset_left (hsrc ▸ I.contDiffOn_extendCoordChange he₁ he₂)

lemma chartTangentDeriv_chartAt_self (x : M) :
    chartTangentDeriv I (chartAt H x) (extChartAt I x x) = (modelToTangent I x).toContinuousLinearMap := by
  have hx : (extChartAt I x).symm (extChartAt I x x) = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hev : I.extendCoordChange (chartAt H x) (chartAt H x) =ᶠ[𝓝[Set.range I] (extChartAt I x x)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz; exact (extChartAt I x).right_inv hz
  have hfd : fderivWithin ℝ (I.extendCoordChange (chartAt H x) (chartAt H x)) (Set.range I) (extChartAt I x x) =
      ContinuousLinearMap.id ℝ E := by
    rw [hev.fderivWithin_eq (by change extChartAt I x ((extChartAt I x).symm (extChartAt I x x)) = extChartAt I x x; rw [hx]),
      fderivWithin_id (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))]
  ext v; simp only [chartTangentDeriv, ContinuousLinearMap.comp_apply]
  change (fderivWithin ℝ (I.extendCoordChange (chartAt H x) (chartAt H ((extChartAt I x).symm (extChartAt I x x))))
    (Set.range I) (extChartAt I x x) v : E) = v
  rw [hx, hfd]; rfl

lemma formInChart_chartAt_self {k : ℕ}
    (η : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)) (x : M) :
    formInChart I η (chartAt H x) (extChartAt I x x) =
      (η x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap := by
  have hx : ((chartAt H x).extend I).symm (extChartAt I x x) = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have h := chartTangentDeriv_chartAt_self I x
  ext v; simp only [formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  revert h; generalize hw : ((chartAt H x).extend I).symm (extChartAt I x x) = w at hx
  cases hx; intro h; rw [h]

variable [IsManifold I ∞ M]

/-- Chain-rule transformation of `chartTangentDeriv` between two charts in the maximal atlas. -/
lemma chartTangentDeriv_comp_coordChange {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ maximalAtlas I ∞ M) (he₂ : e₂ ∈ maximalAtlas I ∞ M)
    {y : E} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    let τ := I.extendCoordChange e₁ e₂
    let x := (e₁.extend I).symm y
    chartTangentDeriv I e₁ y =
      ((modelToTangent I x).toContinuousLinearMap.comp
        ((modelToTangent I ((e₂.extend I).symm (τ y))).symm.toContinuousLinearMap.comp
          (chartTangentDeriv I e₂ (τ y)))).comp (fderivWithin ℝ τ (Set.range I) y) := by
  intro τ x
  have hy₂ : x ∈ (e₂.extend I).source := hy.2
  have hx : (e₂.extend I).symm (τ y) = x := (e₂.extend I).left_inv hy₂
  have hx₁ : x ∈ e₁.source := by have := (e₁.extend I).map_target hy.1; rwa [e₁.extend_source] at this
  have hx₂ : x ∈ e₂.source := by rwa [e₂.extend_source] at hy₂
  have hxe₁ : e₁.extend I x = y := (e₁.extend I).right_inv hy.1
  have hsrc_nhds : τ.source ∈ 𝓝[Set.range I] y := hxe₁ ▸ I.extendCoordChange_source_mem_nhdsWithin' hx₁ hx₂
  have hτ_diff := (I.contDiffWithinAt_extendCoordChange he₁ he₂ hy).differentiableWithinAt (by simp)
  have h2_diff := (I.contDiffWithinAt_extendCoordChange' he₂ (subset_maximalAtlas (chart_mem_atlas H x))
    hx₂ (mem_chart_source H x)).differentiableWithinAt (by simp)
  have hcomp_at := (h2_diff.hasFDerivWithinAt.comp y
    (hτ_diff.hasFDerivWithinAt.mono fun z hz ↦ e₁.extend_target_subset_range hz.1)
    (fun z hz ↦ e₂.extend_target_subset_range ((e₂.extend I).map_source hz.2))).mono_of_mem_nhdsWithin hsrc_nhds
  have hcomp_eq : I.extendCoordChange e₁ (chartAt H x) =ᶠ[𝓝[Set.range I] y]
      (I.extendCoordChange e₂ (chartAt H x) ∘ τ) := by
    filter_upwards [hsrc_nhds] with z hz
    have hz₂ : (e₁.extend I).symm z ∈ (e₂.extend I).source := hz.2
    change extChartAt I x ((e₁.extend I).symm z) = extChartAt I x ((e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm z)))
    rw [(e₂.extend I).left_inv hz₂]
  have hfd_eq := (hcomp_at.congr_of_eventuallyEq hcomp_eq (by
    change extChartAt I x x = extChartAt I x ((e₂.extend I).symm (e₂.extend I x))
    rw [(e₂.extend I).left_inv hy₂])).fderivWithin (I.uniqueDiffOn y (e₁.extend_target_subset_range hy.1))
  ext v
  simp only [chartTangentDeriv, ContinuousLinearMap.comp_apply, hx,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun L : E →L[ℝ] E ↦ (modelToTangent I x) (L v)) hfd_eq

/-- Chart transition law for `formInChart`. -/
lemma formInChart_eq_of_chartChange {k : ℕ}
    (η : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ maximalAtlas I ∞ M) (he₂ : e₂ ∈ maximalAtlas I ∞ M)
    {y : E} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    formInChart I η e₁ y =
      (formInChart I η e₂ (I.extendCoordChange e₁ e₂ y)).compContinuousLinearMap
        (fderivWithin ℝ (I.extendCoordChange e₁ e₂) (Set.range I) y) := by
  let τ := I.extendCoordChange e₁ e₂
  have hx : (e₂.extend I).symm (τ y) = (e₁.extend I).symm y := (e₂.extend I).left_inv hy.2
  have hderiv := chartTangentDeriv_comp_coordChange I he₁ he₂ hy
  ext v
  simp only [formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  rw [hderiv]; simp only [ContinuousLinearMap.comp_apply]
  revert v; generalize hw : (e₂.extend I).symm (τ y) = w at hx ⊢
  cases hx; intro v; rfl

/-- A smooth differential `k`-form on a `C^∞` manifold `M` modelled on `I`. -/
structure DiffForm (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ) where
  toFun : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)
  smooth_in_chart : ∀ e ∈ atlas H M, ContDiffOn ℝ ∞ (formInChart I toFun e) (e.extend I).target

namespace DiffForm
variable {I}
instance {k : ℕ} : CoeFun (DiffForm I M k)
    (fun _ ↦ ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)) := ⟨DiffForm.toFun⟩
@[ext] lemma ext {k : ℕ} {α β : DiffForm I M k} (h : ∀ x, α x = β x) : α = β := by
  cases α; cases β; congr; funext x; exact h x

/-- If `formInChart` is `C^∞` on a covering family of maximal-atlas charts, then it is `C^∞` on
every chart of the maximal atlas. -/
lemma smooth_in_maximalAtlas_of_cover {k : ℕ}
    (η : ∀ x : M, ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (hcov : ∀ x : M, ∃ e ∈ maximalAtlas I ∞ M,
      x ∈ e.source ∧ ContDiffOn ℝ ∞ (formInChart I η e) (e.extend I).target)
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (formInChart I η e) (e.extend I).target := by
  intro y hy
  let x := (e.extend I).symm y
  have hx : x ∈ e.source := by have := (e.extend I).map_target hy; rwa [e.extend_source] at this
  have hxe : e.extend I x = y := (e.extend I).right_inv hy
  obtain ⟨e', he', hx', hη'⟩ := hcov x
  let τ := I.extendCoordChange e e'
  have hcongr : ContDiffOn ℝ ∞ (formInChart I η e) τ.source :=
    (contDiffOn_compContinuousLinearMap
      (hη'.comp (I.contDiffOn_extendCoordChange he he') fun z hz ↦ (e'.extend I).map_source hz.2)
      (contDiffOn_fderivWithin_extendCoordChange I he he')).congr fun z hz ↦
        formInChart_eq_of_chartChange I η he he' hz
  exact (hcongr y ⟨hy, by rwa [e'.extend_source]⟩).mono_of_mem_nhdsWithin
    (nhdsWithin_mono y (e.extend_target_subset_range (I := I))
      (hxe ▸ I.extendCoordChange_source_mem_nhdsWithin' hx hx'))

/-- Every smooth differential form is `C^∞` in every chart of the maximal atlas. -/
lemma smooth_in_maximalAtlas {k : ℕ} (η : DiffForm I M k)
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (formInChart I η e) (e.extend I).target :=
  smooth_in_maximalAtlas_of_cover η
    (fun x ↦ ⟨chartAt H x, subset_maximalAtlas (chart_mem_atlas H x),
      mem_chart_source H x, η.smooth_in_chart _ (chart_mem_atlas H x)⟩) he

/-! #### Vector Space Structure, Smooth Scalar Multiplication, and Wedge Product -/

instance {k : ℕ} : Zero (DiffForm I M k) :=
  ⟨⟨fun _ ↦ 0, fun e _ ↦ by
    rw [show formInChart I (fun _ : M ↦ (0 : ContinuousAlternatingMap ℝ (TangentSpace I _) ℝ (Fin k))) e =
      fun _ ↦ 0 by ext y v; rfl]; exact contDiffOn_const⟩⟩
instance {k : ℕ} : Add (DiffForm I M k) :=
  ⟨fun α β ↦ ⟨fun x ↦ α x + β x, fun e he ↦ by
    rw [show formInChart I (fun x ↦ α x + β x) e = fun y ↦ formInChart I α e y + formInChart I β e y by ext y v; rfl]
    exact (α.smooth_in_chart e he).add (β.smooth_in_chart e he)⟩⟩
instance {k : ℕ} : Neg (DiffForm I M k) :=
  ⟨fun α ↦ ⟨fun x ↦ -α x, fun e he ↦ by
    rw [show formInChart I (fun x ↦ -α x) e = fun y ↦ -formInChart I α e y by ext y v; rfl]
    exact (α.smooth_in_chart e he).neg⟩⟩
instance {k : ℕ} : Sub (DiffForm I M k) :=
  ⟨fun α β ↦ ⟨fun x ↦ α x - β x, fun e he ↦ by
    rw [show formInChart I (fun x ↦ α x - β x) e = fun y ↦ formInChart I α e y - formInChart I β e y by ext y v; rfl]
    exact (α.smooth_in_chart e he).sub (β.smooth_in_chart e he)⟩⟩
instance {k : ℕ} : SMul ℝ (DiffForm I M k) :=
  ⟨fun c α ↦ ⟨fun x ↦ c • α x, fun e he ↦ by
    rw [show formInChart I (fun x ↦ c • α x) e = fun y ↦ c • formInChart I α e y by ext y v; rfl]
    exact (contDiffOn_const (c := c)).smul (α.smooth_in_chart e he)⟩⟩

@[simp] lemma zero_apply {k : ℕ} (x : M) : (0 : DiffForm I M k) x = 0 := rfl
@[simp] lemma add_apply {k : ℕ} (α β : DiffForm I M k) (x : M) : (α + β) x = α x + β x := rfl
@[simp] lemma neg_apply {k : ℕ} (α : DiffForm I M k) (x : M) : (-α) x = -α x := rfl
@[simp] lemma sub_apply {k : ℕ} (α β : DiffForm I M k) (x : M) : (α - β) x = α x - β x := rfl
@[simp] lemma smul_apply {k : ℕ} (c : ℝ) (α : DiffForm I M k) (x : M) : (c • α) x = c • α x := rfl

instance {k : ℕ} : AddCommGroup (DiffForm I M k) where
  add_assoc _ _ _ := ext fun _ ↦ _root_.add_assoc _ _ _; zero_add _ := ext fun _ ↦ _root_.zero_add _
  add_zero _ := ext fun _ ↦ _root_.add_zero _; nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ _root_.neg_add_cancel _; add_comm _ _ := ext fun _ ↦ _root_.add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ _root_.sub_eq_add_neg _ _

instance {k : ℕ} : Module ℝ (DiffForm I M k) where
  one_smul _ := ext fun _ ↦ _root_.one_smul ℝ _; mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ _root_.smul_zero _; smul_add _ _ _ := ext fun _ ↦ _root_.smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ _root_.add_smul _ _ _; zero_smul _ := ext fun _ ↦ _root_.zero_smul ℝ _

omit [IsManifold I ∞ M] in
lemma contDiffOn_smoothFun_in_chart (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (f ∘ (e.extend I).symm) (e.extend I).target := by
  have h1 := (contMDiffOn_iff_of_mem_maximalAtlas' he
    (subset_maximalAtlas (chart_mem_atlas ℝ (0 : ℝ))) Subset.rfl (fun _ _ ↦ mem_univ _)).mp
    (f.contMDiff.contMDiffOn (s := e.source))
  rwa [show (e.extend I) '' e.source = (e.extend I).target by
    rw [← e.extend_source (I := I)]; exact (e.extend I).image_source_eq_target] at h1

/-- Pointwise multiplication of a differential form by a smooth scalar function. -/
def smulFun {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M k) : DiffForm I M k where
  toFun x := f x • η x
  smooth_in_chart e he := by
    have h : formInChart I (fun x ↦ f x • η x) e =
        fun y ↦ f ((e.extend I).symm y) • formInChart I η e y := by ext y v; rfl
    rw [h]; exact (contDiffOn_smoothFun_in_chart f (subset_maximalAtlas he)).smul (η.smooth_in_chart e he)

@[simp] lemma smulFun_apply {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M k) (x : M) :
    smulFun f η x = f x • η x := rfl

/-- Cast the degree of a differential form along an equality `k = l`. -/
def castDegree {k l : ℕ} (h : k = l) (η : DiffForm I M k) : DiffForm I M l where
  toFun x := (altDomCongr (finCongr h) ((η x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)).compContinuousLinearMap
    (modelToTangent I x).symm.toContinuousLinearMap
  smooth_in_chart e he := by
    rw [show formInChart I (fun x ↦ (altDomCongr (finCongr h) ((η x).compContinuousLinearMap
      (modelToTangent I x).toContinuousLinearMap)).compContinuousLinearMap (modelToTangent I x).symm.toContinuousLinearMap) e =
      fun y ↦ altDomCongrCLM E (finCongr h) (formInChart I η e y) by ext y v; rfl]
    exact (altDomCongrCLM E (finCongr h)).contDiff.comp_contDiffOn (η.smooth_in_chart e he)
@[simp] lemma castDegree_apply {k l : ℕ} (h : k = l) (η : DiffForm I M k) (x : M)
    (v : Fin l → TangentSpace I x) : castDegree h η x v = η x (v ∘ finCongr h) := rfl
/-- Wedge product `α ∧ β` of a `p`-form and a `q`-form on `M`. -/
def wedge {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) : DiffForm I M (p + q) where
  toFun x := (altWedge ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
    ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)).compContinuousLinearMap
      (modelToTangent I x).symm.toContinuousLinearMap
  smooth_in_chart e he := by
    rw [show formInChart I (fun x ↦ (altWedge ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)).compContinuousLinearMap
        (modelToTangent I x).symm.toContinuousLinearMap) e =
      fun y ↦ altWedge (formInChart I α e y) (formInChart I β e y) by
        ext y v
        let L : E →L[ℝ] E := (modelToTangent I ((e.extend I).symm y)).symm.toContinuousLinearMap.comp (chartTangentDeriv I e y)
        change (altWedge _ _).compContinuousLinearMap L v = altWedge (formInChart I α e y) (formInChart I β e y) v
        rw [altWedge_compContinuousLinearMap]; rfl]
    exact contDiffOn_altWedge (α.smooth_in_chart e he) (β.smooth_in_chart e he)

lemma formInChart_wedge {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q)
    (e : OpenPartialHomeomorph M H) (y : E) :
    formInChart I (wedge α β) e y = altWedge (formInChart I α e y) (formInChart I β e y) := by
  ext v
  let L : E →L[ℝ] E := (modelToTangent I ((e.extend I).symm y)).symm.toContinuousLinearMap.comp
    (chartTangentDeriv I e y)
  change (altWedge _ _).compContinuousLinearMap L v = altWedge (formInChart I α e y) (formInChart I β e y) v
  rw [altWedge_compContinuousLinearMap]; rfl

lemma wedge_add_left {p q : ℕ} (α₁ α₂ : DiffForm I M p) (β : DiffForm I M q) :
    wedge (α₁ + α₂) β = wedge α₁ β + wedge α₂ β := by ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_add_left _ _ _)
lemma wedge_add_right {p q : ℕ} (α : DiffForm I M p) (β₁ β₂ : DiffForm I M q) :
    wedge α (β₁ + β₂) = wedge α β₁ + wedge α β₂ := by ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_add_right _ _ _)
lemma wedge_smul_left {p q : ℕ} (c : ℝ) (α : DiffForm I M p) (β : DiffForm I M q) :
    wedge (c • α) β = c • wedge α β := by ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_smul_left c _ _)
lemma wedge_smul_right {p q : ℕ} (c : ℝ) (α : DiffForm I M p) (β : DiffForm I M q) :
    wedge α (c • β) = c • wedge α β := by ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_smul_right c _ _)
lemma wedge_zero_left {p q : ℕ} (β : DiffForm I M q) : wedge (0 : DiffForm I M p) β = 0 := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_zero_left _)
lemma wedge_zero_right {p q : ℕ} (α : DiffForm I M p) : wedge α (0 : DiffForm I M q) = 0 := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) (altWedge_zero_right _)

/-- Associativity of the wedge product on `DiffForm` (up to `Nat.add_assoc`). -/
theorem wedge_assoc {p q r : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) (γ : DiffForm I M r) :
    castDegree (Nat.add_assoc p q r) (wedge (wedge α β) γ) = wedge α (wedge β γ) := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i)))
    (altWedge_assoc ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((γ x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap))

/-- Graded commutativity of the wedge product on `DiffForm`. -/
theorem wedge_comm {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) :
    wedge α β = (-1 : ℝ) ^ (p * q) • castDegree (Nat.add_comm q p) (wedge β α) := by
  ext x v; exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i)))
    (altWedge_comm ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
      ((β x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap))

end DiffForm
end ManifoldForms

/-! ### 2. Functorial Pullback of Differential Forms -/

section Pullback

variable {E H E' H' E'' H'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

/-- Coordinate pullback formula: pulling back `η` via `mfderiv I J f` in coordinates equals
pulling back `formInChart J η e₂` along `F = e₂.extend J ∘ f ∘ (e₁.extend I).symm`. -/
lemma formInChart_pullback_eq {k : ℕ}
    (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k)
    {e₁ : OpenPartialHomeomorph M H} (he₁ : e₁ ∈ maximalAtlas I ∞ M)
    {e₂ : OpenPartialHomeomorph N H'} (he₂ : e₂ ∈ maximalAtlas J ∞ N)
    {y : E} (hy : y ∈ (e₁.extend I).target) (hfy : f ((e₁.extend I).symm y) ∈ e₂.source) :
    let F : E → E' := (e₂.extend J) ∘ f ∘ (e₁.extend I).symm
    formInChart I (fun x ↦ (η (f x)).compContinuousLinearMap (mfderiv I J f x)) e₁ y =
      (formInChart J η e₂ (F y)).compContinuousLinearMap (fderivWithin ℝ F (Set.range I) y) := by
  intro F
  let x := (e₁.extend I).symm y
  have hx₁ : x ∈ e₁.source := by have := (e₁.extend I).map_target hy; rwa [e₁.extend_source] at this
  have hxe₁ : e₁.extend I x = y := (e₁.extend I).right_inv hy
  have hFy_left : (e₂.extend J).symm (F y) = f x := (e₂.extend J).left_inv (by rwa [e₂.extend_source])
  have huniq : UniqueDiffWithinAt ℝ (Set.range I) y := I.uniqueDiffOn y (e₁.extend_target_subset_range hy)
  let g : E → E' := extChartAt J (f x) ∘ f ∘ (e₁.extend I).symm
  have hLHS : (modelToTangent J (f x)).symm.toContinuousLinearMap.comp
      ((mfderiv I J f x).comp (chartTangentDeriv I e₁ y)) = fderivWithin ℝ g (Set.range I) y := by
    have hmd : MDifferentiableAt I J f x := (hf x).mdifferentiableAt (by simp)
    have hmf_eq : (modelToTangent J (f x)).symm.toContinuousLinearMap.comp
        ((mfderiv I J f x).comp (modelToTangent I x).toContinuousLinearMap) =
        fderivWithin ℝ (writtenInExtChartAt I J x f) (Set.range I) (extChartAt I x x) := by
      ext v; change (if MDifferentiableAt I J f x then fderivWithin ℝ (writtenInExtChartAt I J x f) (Set.range I)
        (extChartAt I x x) else 0) v = _; rw [if_pos hmd]
    let τ₁ := I.extendCoordChange e₁ (chartAt H x)
    have hτ₁_nhds : τ₁.source ∈ 𝓝[Set.range I] y := hxe₁ ▸ I.extendCoordChange_source_mem_nhdsWithin' hx₁ (mem_chart_source H x)
    have hτ₁_diff := hxe₁ ▸ (I.contDiffWithinAt_extendCoordChange' he₁ (subset_maximalAtlas (chart_mem_atlas H x))
      hx₁ (mem_chart_source H x)).differentiableWithinAt (by simp)
    have hcomp_at := (hmd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt.comp y
      (hτ₁_diff.hasFDerivWithinAt.mono fun z hz ↦ e₁.extend_target_subset_range hz.1)
      (fun z hz ↦ extChartAt_target_subset_range x ((extChartAt I x).map_source hz.2))).mono_of_mem_nhdsWithin hτ₁_nhds
    have hev : g =ᶠ[𝓝[Set.range I] y] (writtenInExtChartAt I J x f ∘ τ₁) := by
      filter_upwards [hτ₁_nhds] with z hz
      have hz₂ : (e₁.extend I).symm z ∈ (extChartAt I x).source := hz.2
      change extChartAt J (f x) (f ((e₁.extend I).symm z)) =
        extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x ((e₁.extend I).symm z))))
      rw [(extChartAt I x).left_inv hz₂]
    have hfd := (hcomp_at.congr_of_eventuallyEq hev (by
      change extChartAt J (f x) (f x) = extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x)))
      rw [(extChartAt I x).left_inv (mem_extChartAt_source x)])).fderivWithin huniq
    rw [hfd]; ext v; exact congrArg (· (fderivWithin ℝ τ₁ (Set.range I) y v)) hmf_eq
  have hRHS : (fderivWithin ℝ (J.extendCoordChange e₂ (chartAt H' (f x))) (Set.range J) (F y)).comp
      (fderivWithin ℝ F (Set.range I) y) = fderivWithin ℝ g (Set.range I) y := by
    let τ₂ := J.extendCoordChange e₂ (chartAt H' (f x))
    let s : Set E := (e₁.extend I) '' (e₁.source ∩ f ⁻¹' e₂.source)
    have hs_nhds : s ∈ 𝓝[Set.range I] y :=
      hxe₁ ▸ extend_image_mem_nhdsWithin I (e₁.open_source.inter (e₂.open_source.preimage hf.continuous))
        inter_subset_left ⟨hx₁, hfy⟩
    have hF_diff : DifferentiableWithinAt ℝ F (Set.range I) y :=
      (((contMDiffOn_iff_of_mem_maximalAtlas' he₁ he₂ inter_subset_left (fun _ h ↦ h.2)).mp
        (hf.contMDiffOn (s := e₁.source ∩ f ⁻¹' e₂.source)) y ⟨x, ⟨hx₁, hfy⟩, hxe₁⟩).differentiableWithinAt
        (by simp)).mono_of_mem_nhdsWithin hs_nhds
    have hτ₂_diff := (J.contDiffWithinAt_extendCoordChange' he₂ (subset_maximalAtlas (chart_mem_atlas H' (f x)))
      hfy (mem_chart_source H' (f x))).differentiableWithinAt (by simp)
    have hs_sub : s ⊆ Set.range I := by
      rintro _ ⟨w, hw, rfl⟩; exact e₁.extend_target_subset_range ((e₁.extend I).map_source (by rw [e₁.extend_source]; exact hw.1))
    have hmaps : MapsTo F s (Set.range J) := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' := (e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hw.1)
      change e₂.extend J (f ((e₁.extend I).symm (e₁.extend I w))) ∈ Set.range J
      rw [hw']; exact e₂.extend_target_subset_range ((e₂.extend J).map_source (by rw [e₂.extend_source]; exact hw.2))
    have hcomp_at := (hτ₂_diff.hasFDerivWithinAt.comp y (hF_diff.hasFDerivWithinAt.mono hs_sub) hmaps).mono_of_mem_nhdsWithin hs_nhds
    have hev : g =ᶠ[𝓝[Set.range I] y] (τ₂ ∘ F) := by
      filter_upwards [hs_nhds] with z ⟨w, hw, hzw⟩
      have hzw' : (e₁.extend I).symm z = w := hzw ▸ (e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hw.1)
      change extChartAt J (f x) (f ((e₁.extend I).symm z)) =
        extChartAt J (f x) ((e₂.extend J).symm (e₂.extend J (f ((e₁.extend I).symm z))))
      rw [hzw', (e₂.extend J).left_inv (by rw [e₂.extend_source]; exact hw.2)]
    exact ((hcomp_at.congr_of_eventuallyEq hev (by
      change extChartAt J (f x) (f x) = extChartAt J (f x) ((e₂.extend J).symm (e₂.extend J (f x)))
      rw [(e₂.extend J).left_inv (by rw [e₂.extend_source]; exact hfy)])).fderivWithin huniq).symm
  ext v
  simp only [formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  have hvec : (fun i ↦ mfderiv I J f x (chartTangentDeriv I e₁ y (v i))) =
      (fun i ↦ (modelToTangent J (f x)) (fderivWithin ℝ (J.extendCoordChange e₂ (chartAt H' (f x)))
        (Set.range J) (F y) (fderivWithin ℝ F (Set.range I) y (v i)))) :=
    funext fun i ↦ congrArg (fun L : E →L[ℝ] E' ↦ L (v i)) (hLHS.trans hRHS.symm)
  rw [hvec]; simp only [chartTangentDeriv, ContinuousLinearMap.comp_apply]
  revert hFy_left; generalize hw : (e₂.extend J).symm (F y) = w; rintro rfl; rfl

/-- Pullback `f^* η` of a smooth differential `k`-form `η` along a `C^∞` map `f : M → N`. -/
def pullbackForm {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k) :
    DiffForm I M k where
  toFun x := (η (f x)).compContinuousLinearMap (mfderiv I J f x)
  smooth_in_chart e₁ he₁ y hy := by
    have he₁_max : e₁ ∈ maximalAtlas I ∞ M := subset_maximalAtlas he₁
    let x := (e₁.extend I).symm y
    have hx₁ : x ∈ e₁.source := by have := (e₁.extend I).map_target hy; rwa [e₁.extend_source] at this
    have hxe₁ : e₁.extend I x = y := (e₁.extend I).right_inv hy
    let e₂ := chartAt H' (f x)
    have he₂ : e₂ ∈ atlas H' N := chart_mem_atlas H' (f x)
    have he₂_max : e₂ ∈ maximalAtlas J ∞ N := subset_maximalAtlas he₂
    have hUopen : IsOpen (e₁.source ∩ f ⁻¹' e₂.source) := e₁.open_source.inter (e₂.open_source.preimage hf.continuous)
    let s : Set E := (e₁.extend I) '' (e₁.source ∩ f ⁻¹' e₂.source)
    have hs_sub : s ⊆ (e₁.extend I).target := by
      rintro _ ⟨w, hw, rfl⟩; exact (e₁.extend I).map_source (by rw [e₁.extend_source]; exact hw.1)
    let F : E → E' := (e₂.extend J) ∘ f ∘ (e₁.extend I).symm
    have hF_diff : ContDiffOn ℝ ∞ F s :=
      (contMDiffOn_iff_of_mem_maximalAtlas' he₁_max he₂_max inter_subset_left (fun _ h ↦ h.2)).mp
        (hf.contMDiffOn (s := e₁.source ∩ f ⁻¹' e₂.source))
    have hF_maps : MapsTo F s (e₂.extend J).target := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : (e₁.extend I).symm (e₁.extend I w) = w := (e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hw.1)
      change e₂.extend J (f ((e₁.extend I).symm (e₁.extend I w))) ∈ (e₂.extend J).target
      rw [hw']; exact (e₂.extend J).map_source (by rw [e₂.extend_source]; exact hw.2)
    have hcongr : ContDiffOn ℝ ∞
        (formInChart I (fun x ↦ (η (f x)).compContinuousLinearMap (mfderiv I J f x)) e₁) s :=
      (contDiffOn_compContinuousLinearMap ((η.smooth_in_chart e₂ he₂).comp hF_diff hF_maps)
        (contDiffOn_fderivWithin_range_of_open_image I hUopen inter_subset_left hF_diff)).congr
        fun z ⟨w, hw, hzw⟩ ↦ by
          subst hzw
          have hw' : (e₁.extend I).symm (e₁.extend I w) = w := (e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hw.1)
          exact formInChart_pullback_eq f hf η he₁_max he₂_max (hs_sub ⟨w, hw, rfl⟩) (hw'.symm ▸ hw.2)
    exact (hcongr y ⟨x, ⟨hx₁, mem_chart_source H' (f x)⟩, hxe₁⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_mono y (e₁.extend_target_subset_range (I := I))
        (hxe₁ ▸ extend_image_mem_nhdsWithin I hUopen inter_subset_left ⟨hx₁, mem_chart_source H' (f x)⟩))

@[simp] lemma pullbackForm_apply {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k)
    (x : M) : pullbackForm f hf η x = (η (f x)).compContinuousLinearMap (mfderiv I J f x) := rfl
theorem pullbackForm_id {k : ℕ} (η : DiffForm I M k) :
    pullbackForm (id : M → M) contMDiff_id η = η := by ext x v; simp [pullbackForm_apply, mfderiv_id]
theorem pullbackForm_comp {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → P) (hg : ContMDiff J K ∞ g) (η : DiffForm K P k) :
    pullbackForm (g ∘ f) (hg.comp hf) η = pullbackForm f hf (pullbackForm g hg η) := by
  ext x v; simp only [pullbackForm_apply, Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [mfderiv_comp x ((hg (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))]; rfl
lemma pullbackForm_add {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (α β : DiffForm J N k) :
    pullbackForm f hf (α + β) = pullbackForm f hf α + pullbackForm f hf β := by ext x v; rfl
lemma pullbackForm_smul {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (c : ℝ) (η : DiffForm J N k) :
    pullbackForm f hf (c • η) = c • pullbackForm f hf η := by ext x v; rfl
lemma pullbackForm_zero {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) :
    pullbackForm f hf (0 : DiffForm J N k) = 0 := by ext x v; rfl
lemma pullbackForm_smulFun {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯) (η : DiffForm J N k) :
    pullbackForm f hf (DiffForm.smulFun g η) =
      DiffForm.smulFun ⟨g ∘ f, g.contMDiff.comp hf⟩ (pullbackForm f hf η) := by ext x v; rfl
theorem pullbackForm_wedge {p q : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : DiffForm J N p) (β : DiffForm J N q) :
    pullbackForm f hf (DiffForm.wedge α β) = DiffForm.wedge (pullbackForm f hf α) (pullbackForm f hf β) := by
  ext x v
  let L : E →L[ℝ] E' := (modelToTangent J (f x)).symm.toContinuousLinearMap.comp
    ((mfderiv I J f x).comp (modelToTangent I x).toContinuousLinearMap)
  change (altWedge _ _).compContinuousLinearMap L (fun i ↦ (modelToTangent I x).symm (v i)) =
    altWedge _ _ (fun i ↦ (modelToTangent I x).symm (v i))
  rw [altWedge_compContinuousLinearMap]; rfl

end Pullback

/-! ### 3. Euclidean Forms and Concrete Non-Vacuous Sanity Checks -/

section SanityChecks

/-- A smooth `0`-form constructed from a `C^∞` real-valued function on `M`. -/
def DiffForm.ofSmoothFun {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : DiffForm I M 0 where
  toFun x := ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)
  smooth_in_chart e he := by
    let Φ := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
    rw [show formInChart I (fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) e =
      fun y ↦ Φ (f ((e.extend I).symm y)) by ext y v; rfl]
    exact Φ.contDiff.comp_contDiffOn (DiffForm.contDiffOn_smoothFun_in_chart f (subset_maximalAtlas he))

/-- Any `C^∞` map `E → E [⋀^Fin k]→L[ℝ] ℝ` defines a `DiffForm 𝓘(ℝ, E) E k`. -/
def DiffForm.ofEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (η : E → E [⋀^Fin k]→L[ℝ] ℝ) (hη : ContDiff ℝ ∞ η) : DiffForm 𝓘(ℝ, E) E k where
  toFun x := (η x).compContinuousLinearMap (modelToTangent 𝓘(ℝ, E) x).symm.toContinuousLinearMap
  smooth_in_chart e he := by
    have he_id : e = OpenPartialHomeomorph.refl E := by simpa [atlas] using he
    subst he_id
    rw [show formInChart 𝓘(ℝ, E) (fun x ↦ (η x).compContinuousLinearMap
        (modelToTangent 𝓘(ℝ, E) x).symm.toContinuousLinearMap) (OpenPartialHomeomorph.refl E) = η by
      ext y v
      have hfd : fderivWithin ℝ (𝓘(ℝ, E).extendCoordChange (OpenPartialHomeomorph.refl E)
          (OpenPartialHomeomorph.refl E)) (Set.range 𝓘(ℝ, E)) y = ContinuousLinearMap.id ℝ E := by
        rw [show ⇑(𝓘(ℝ, E).extendCoordChange (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E)) = id from
          funext fun _ ↦ rfl, ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id]
      change η y (fun i ↦ fderivWithin ℝ (𝓘(ℝ, E).extendCoordChange (OpenPartialHomeomorph.refl E)
        (OpenPartialHomeomorph.refl E)) (Set.range 𝓘(ℝ, E)) y (v i)) = η y v
      rw [hfd]; rfl]
    exact hη.contDiffOn

/-- Coordinate 1-form `dx_i` on `EuclideanSpace ℝ (Fin n)`. -/
def coordOneForm {n : ℕ} (i : Fin n) : DiffForm (𝓡 n) (EuclideanSpace ℝ (Fin n)) 1 :=
  DiffForm.ofEuclidean (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)) contDiff_const

/-- Non-vacuous sanity check: on `ℝ²`, `dx₀ ∧ dx₁ ≠ 0` and `dx₀ ∧ dx₁ = -(dx₁ ∧ dx₀)`. -/
example :
    DiffForm.wedge (coordOneForm (n := 2) 0) (coordOneForm (n := 2) 1) ≠ 0 ∧
    DiffForm.wedge (coordOneForm (n := 2) 0) (coordOneForm (n := 2) 1) =
      -(DiffForm.wedge (coordOneForm (n := 2) 1) (coordOneForm (n := 2) 0)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hval := congrArg (fun η : DiffForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 ↦
      η 0 (fun j ↦ (modelToTangent (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single j (1 : ℝ)))) h
    have hmul := factorial_mul_altWedge_apply
      (((coordOneForm (n := 2) 0) 0).compContinuousLinearMap (modelToTangent (𝓡 2) 0).toContinuousLinearMap)
      (((coordOneForm (n := 2) 1) 0).compContinuousLinearMap (modelToTangent (𝓡 2) 0).toContinuousLinearMap)
      (fun j ↦ EuclideanSpace.single j (1 : ℝ))
    have hsum : ∑ σ : Equiv.Perm (Fin 1 ⊕ Fin 1), (Equiv.Perm.sign σ : ℤ) •
        ((EuclideanSpace.single (finSumFinEquiv (σ (Sum.inl 0))) (1 : ℝ) 0) *
         (EuclideanSpace.single (finSumFinEquiv (σ (Sum.inr 0))) (1 : ℝ) 1)) = 1 := by
      rw [Fintype.sum_eq_add (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Equiv.swap (Sum.inl 0) (Sum.inr 0))]
      · simp [show finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (0 : Fin 2) from rfl,
          show finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (1 : Fin 2) from rfl]
      · intro hswap; have := Equiv.congr_fun hswap (Sum.inl (0 : Fin 1)); simp at this
      · intro σ ⟨h1, h2⟩; exfalso
        rcases hσ : σ (Sum.inl 0) with a | b
        · rw [Subsingleton.elim a 0] at hσ; apply h1; ext x; rcases x with i | j
          · rw [Subsingleton.elim i 0]; exact hσ
          · rw [Subsingleton.elim j 0]; rcases hσ' : σ (Sum.inr 0) with c | d
            · rw [Subsingleton.elim c 0] at hσ'; exact absurd (σ.injective (hσ.trans hσ'.symm)) (by simp)
            · simp [Subsingleton.elim d 0]
        · rw [Subsingleton.elim b 0] at hσ; apply h2; ext x; rcases x with i | j
          · rw [Subsingleton.elim i 0]; simp [hσ]
          · rw [Subsingleton.elim j 0]; rcases hσ' : σ (Sum.inr 0) with c | d
            · simp [Subsingleton.elim c 0]
            · rw [Subsingleton.elim d 0] at hσ'; exact absurd (σ.injective (hσ.trans hσ'.symm)) (by simp)
    simp only [Nat.factorial_one, mul_one, Nat.cast_one, one_mul] at hmul
    have h1 : DiffForm.wedge (coordOneForm (n := 2) 0) (coordOneForm (n := 2) 1) 0
        (fun j ↦ (modelToTangent (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single j (1 : ℝ))) = 1 :=
      hmul.trans hsum
    rw [h1] at hval; change (1 : ℝ) = 0 at hval; norm_num at hval
  · ext x v; simpa [DiffForm.castDegree_apply] using congrArg (fun η ↦ η x v)
      (DiffForm.wedge_comm (coordOneForm (n := 2) 0) (coordOneForm (n := 2) 1))

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism
