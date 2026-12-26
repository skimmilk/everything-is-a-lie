/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryCollar

/-!
# Boundary Submanifold Structure for Smooth Manifolds with Boundary

For any `C^∞` manifold with boundary `W` modelled on `(𝓡 d).prod (𝓡∂ 1)`, this file constructs
the canonical smooth `d`-manifold structure on `((𝓡 d).prod (𝓡∂ 1)).boundary W`:

- `instChartedSpaceBoundary`, `instIsManifoldBoundary`, `instCompactSpaceBoundary`: induced
  `ChartedSpace (EuclideanSpace ℝ (Fin d))`, `IsManifold (𝓡 d) ∞`, and `CompactSpace` instances
  on `∂W`.
- `contMDiff_boundary_val`, `contMDiff_mk_boundary`: smoothness of the inclusion `∂W ↪ W` and
  smoothness criterion for maps into `∂W`.
- `boundaryDiffeoOfCollar`: restricting a full-boundary `BoundaryCollar` to `t = 0` yields a
  `C^∞` diffeomorphism `M ≃ₘ^∞ ∂W`.
- `fderivWithin_coordChange_normal_pos`: at every boundary point, chart transition maps have
  strictly positive inward normal derivative.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Half-Space Model Coordinates -/

section HalfSpaceModel

/-- The standard unit inward vector `(1)` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitVec1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

@[simp] lemma unitVec1_apply (i : Fin 1) : unitVec1 i = 1 := rfl

lemma eq_smul_unitVec1 (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • unitVec1 := by
  ext i; rw [Subsingleton.elim i 0]; simp [unitVec1]

lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [unitVec1]

/-- Continuous linear projection `v ↦ v 0` on `EuclideanSpace ℝ (Fin 1)`. -/
def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma coordZeroCLM_apply (v : EuclideanSpace ℝ (Fin 1)) : coordZeroCLM v = v 0 := rfl

/-- The model half-space `range ((𝓡 d).prod (𝓡∂ 1))` inside `ℝ^d × ℝ^1`. -/
abbrev halfPosSet (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :=
  Set.range ((𝓡 d).prod (𝓡∂ 1))

lemma mem_halfPosSet_iff {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    p ∈ halfPosSet d ↔ 0 ≤ p.2 0 := by
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩; exact t.2
  · intro hp; exact ⟨(p.1, ⟨p.2, hp⟩), Prod.ext rfl rfl⟩

lemma mem_interior_halfPosSet_iff {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    p ∈ interior (halfPosSet d) ↔ 0 < p.2 0 := by
  change p ∈ interior (Set.range ((𝓡 d).prod (𝓡∂ 1))) ↔ 0 < p.2 0
  rw [ModelWithCorners.range_prod, interior_prod_eq,
    ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 d), interior_univ,
    interior_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

lemma halfModel_apply {d : ℕ}
    (p : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :
    ((𝓡 d).prod (𝓡∂ 1)) p = (p.1, p.2.1) := rfl

lemma halfModel_symm_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ((𝓡 d).prod (𝓡∂ 1)).symm (x, (0 : EuclideanSpace ℝ (Fin 1))) =
      ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) :=
  ((𝓡 d).prod (𝓡∂ 1)).left_inv (x, (0 : EuclideanHalfSpace 1))

lemma isBoundaryPoint_iff_chart_snd_eq_zero {d : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) {w : W} (hw : w ∈ e.source) :
    ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w ↔ (e w).2 = 0 := by
  have hk : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas hk he hw]
  have hmem : e w ∈ e.target := e.map_source hw
  have hint : e.extend ((𝓡 d).prod (𝓡∂ 1)) w ∈ interior (e.extend ((𝓡 d).prod (𝓡∂ 1))).target ↔
      e.extend ((𝓡 d).prod (𝓡∂ 1)) w ∈ interior (halfPosSet d) :=
    ⟨fun h ↦ OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
     fun h ↦ e.mem_interior_extend_target hmem h⟩
  rw [hint, mem_interior_halfPosSet_iff]
  change ¬ (0 < (e w).2.1 0) ↔ (e w).2 = 0
  rw [not_lt]
  exact ⟨fun h ↦ by ext i; rw [Subsingleton.elim i 0]; exact le_antisymm h (e w).2.2,
    fun h ↦ h ▸ le_rfl⟩

end HalfSpaceModel

/-! ### 2. Boundary Submanifold Structure on `((𝓡 d).prod (𝓡∂ 1)).boundary W` -/

section BoundarySubmanifold

variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

private lemma mem_boundary_of_chart_zero
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target) :
    e.symm (x, 0) ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary W := by
  change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint (e.symm (x, 0))
  rw [isBoundaryPoint_iff_chart_snd_eq_zero he (e.map_target hx), e.right_inv hx]

/-- Restrict a chart `e` of `W` to a boundary chart `∂W ⇀ ℝ^d` using a fallback boundary point `p₀`. -/
def boundaryChartOf (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)))
    (he : e ∈ atlas _ W) :
    OpenPartialHomeomorph (((𝓡 d).prod (𝓡∂ 1)).boundary W) (EuclideanSpace ℝ (Fin d)) where
  toFun q := (e q.1).1
  invFun x :=
    if hx : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
      ⟨e.symm (x, 0), mem_boundary_of_chart_zero he hx⟩
    else p₀
  source := Subtype.val ⁻¹' e.source
  target := {x : EuclideanSpace ℝ (Fin d) |
    ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target}
  map_source' q hq := by
    have h0 : (e q.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he hq).mp q.2
    have hpair : ((e q.1).1, (0 : EuclideanHalfSpace 1)) = e q.1 := Prod.ext rfl h0.symm
    change ((e q.1).1, (0 : EuclideanHalfSpace 1)) ∈ e.target
    rw [hpair]; exact e.map_source hq
  map_target' x hx := by
    have hx' : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := hx
    change (if h : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
      (⟨e.symm (x, 0), mem_boundary_of_chart_zero he h⟩ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
      else p₀).1 ∈ e.source
    rw [dif_pos hx']; exact e.map_target hx'
  left_inv' q hq := by
    have h0 : (e q.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he hq).mp q.2
    have hpair : ((e q.1).1, (0 : EuclideanHalfSpace 1)) = e q.1 := Prod.ext rfl h0.symm
    have hm : (((e q.1).1, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := by
      rw [hpair]; exact e.map_source hq
    ext1
    change (if h : (((e q.1).1, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
      (⟨e.symm ((e q.1).1, 0), mem_boundary_of_chart_zero he h⟩ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
      else p₀).1 = q.1
    rw [dif_pos hm]
    change e.symm ((e q.1).1, 0) = q.1
    rw [hpair, e.left_inv hq]
  right_inv' x hx := by
    have hx' : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := hx
    have h1 : (if h : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
        (⟨e.symm (x, 0), mem_boundary_of_chart_zero he h⟩ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
      else p₀).1 = e.symm (x, 0) := by rw [dif_pos hx']
    change (e _).1 = x
    rw [h1]
    exact congrArg Prod.fst (e.right_inv hx')
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    (continuous_fst.comp_continuousOn e.continuousOn).comp continuous_subtype_val.continuousOn
      (fun _ hq ↦ hq)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hbase : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ e.symm (x, (0 : EuclideanHalfSpace 1)))
        {x | ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target} :=
      e.continuousOn_invFun.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ hx)
    refine (continuousOn_iff_continuous_domRestrict.mp hbase).congr fun ⟨x, hx⟩ ↦ ?_
    have hx' : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := hx
    change e.symm (x, 0) =
      (if h : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
        (⟨e.symm (x, 0), mem_boundary_of_chart_zero he h⟩ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
      else p₀).1
    rw [dif_pos hx']

lemma boundaryChartOf_symm_val (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)))
    (he : e ∈ atlas _ W) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target) :
    ((boundaryChartOf p₀ e he).symm x).1 = e.symm (x, 0) := by
  change (if h : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target then
    (⟨e.symm (x, 0), mem_boundary_of_chart_zero he h⟩ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    else p₀).1 = e.symm (x, 0)
  rw [dif_pos hx]

/-- Canonical `ChartedSpace (EuclideanSpace ℝ (Fin d))` instance on the boundary `∂W`. -/
instance instChartedSpaceBoundary :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (((𝓡 d).prod (𝓡∂ 1)).boundary W) where
  atlas := {c | ∃ (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)))
    (he : e ∈ atlas _ W), c = boundaryChartOf p₀ e he}
  chartAt p := boundaryChartOf p (chartAt _ p.1) (chart_mem_atlas _ p.1)
  mem_chart_source p := mem_chart_source _ p.1
  chart_mem_atlas p := ⟨p, chartAt _ p.1, chart_mem_atlas _ p.1, rfl⟩

/-- Canonical `IsManifold (𝓡 d) ∞` instance on the boundary `∂W`. -/
instance instIsManifoldBoundary :
    IsManifold (𝓡 d) ∞ (((𝓡 d).prod (𝓡∂ 1)).boundary W) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  apply isManifold_of_contDiffOn
  rintro c₁ c₂ ⟨p₁, e₁, he₁, rfl⟩ ⟨p₂, e₂, he₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, comp_id, id_comp]
  have hcoord : ContDiffOn ℝ ∞ (J.extendCoordChange e₁ e₂) (J.extendCoordChange e₁ e₂).source :=
    J.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he₁)
      (IsManifold.subset_maximalAtlas he₂)
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (x, 0)
  have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hmaps : MapsTo ι ((boundaryChartOf p₁ e₁ he₁).symm.trans (boundaryChartOf p₂ e₂ he₂)).source
      (J.extendCoordChange e₁ e₂).source := by
    intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hx₁' : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e₁.target := hx₁
    have hmem₂ : e₁.symm (x, 0) ∈ e₂.source := by
      change ((boundaryChartOf p₁ e₁ he₁).symm x).1 ∈ e₂.source at hx₂
      rwa [boundaryChartOf_symm_val p₁ e₁ he₁ hx₁'] at hx₂
    have h1 : ι x ∈ (e₁.extend J).target :=
      ⟨J.target_eq.symm ▸ (mem_halfPosSet_iff (ι x)).mpr le_rfl, by
        change J.symm (x, 0) ∈ e₁.target; rw [halfModel_symm_zero]; exact hx₁'⟩
    refine ⟨h1, ?_⟩
    change (e₁.extend J).symm (ι x) ∈ (e₂.extend J).source
    rw [e₂.extend_source]
    change e₁.symm (J.symm (x, 0)) ∈ e₂.source
    rw [halfModel_symm_zero]; exact hmem₂
  refine (contDiff_fst.contDiffOn.comp (hcoord.comp hι.contDiffOn hmaps) (mapsTo_univ _ _)).congr ?_
  intro x hx
  have hx₁' : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e₁.target := hx.1
  change (e₂ ((boundaryChartOf p₁ e₁ he₁).symm x).1).1 = (J (e₂ (e₁.symm (J.symm (x, 0))))).1
  rw [boundaryChartOf_symm_val p₁ e₁ he₁ hx₁', halfModel_symm_zero]; rfl

/-- Compactness of `∂W` for a compact manifold with boundary `W`. -/
instance instCompactSpaceBoundary [CompactSpace W] :
    CompactSpace (((𝓡 d).prod (𝓡∂ 1)).boundary W) :=
  isCompact_iff_compactSpace.mp
    ((((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).isCompact)

/-- The canonical inclusion `∂W ↪ W` is `C^∞` smooth. -/
theorem contMDiff_boundary_val :
    ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (Subtype.val : ((𝓡 d).prod (𝓡∂ 1)).boundary W → W) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  have he : e ∈ atlas _ W := chart_mem_atlas _ p.1
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) |
      ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target} :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hp_mem : (e p.1).1 ∈ {x : EuclideanSpace ℝ (Fin d) |
      ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target} := by
    have h0 : (e p.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he (mem_chart_source _ p.1)).mp p.2
    have hpair : ((e p.1).1, (0 : EuclideanHalfSpace 1)) = e p.1 := Prod.ext rfl h0.symm
    change ((e p.1).1, (0 : EuclideanHalfSpace 1)) ∈ e.target
    rw [hpair]; exact e.map_source (mem_chart_source _ p.1)
  have hval_eq : ∀ x, ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target →
      (extChartAt J p.1 (Subtype.val ((extChartAt (𝓡 d) p).symm x))) =
        (x, (0 : EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    change J (e ((boundaryChartOf p e he).symm x).1) = (x, 0)
    rw [boundaryChartOf_symm_val p e he hx, e.right_inv hx]; rfl
  refine (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin d) ↦
    (0 : EuclideanSpace ℝ (Fin 1)))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hp_mem)] with x hx
    exact hval_eq x hx
  · exact hval_eq (e p.1).1 hp_mem

/-- A map `g : M → ∂W` is `C^∞` if and only if its composition `Subtype.val ∘ g : M → W` is `C^∞`. -/
theorem contMDiff_mk_boundary {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    {g : M → ((𝓡 d).prod (𝓡∂ 1)).boundary W} :
    ContMDiff I' (𝓡 d) ∞ g ↔ ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ (Subtype.val ∘ g) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  constructor
  · exact fun hg ↦ contMDiff_boundary_val.comp hg
  · intro hg x
    have hcont : ContinuousAt g x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hg x).continuousAt
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    have hgx := (contMDiffAt_iff.mp (hg x)).2
    have hfst : ContDiffWithinAt ℝ ∞
        ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) → _) ∘
          (extChartAt J (g x).1 ∘ (Subtype.val ∘ g) ∘ (extChartAt I' x).symm))
        (Set.range I') (extChartAt I' x x) :=
      contDiff_fst.contDiffAt.comp_contDiffWithinAt _ hgx
    exact hfst

/-- Restricting a full-boundary `BoundaryCollar` to `t = 0` yields a `C^∞` diffeomorphism
`M ≃ₘ^∞ ∂W`. -/
def boundaryDiffeoOfCollar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ M W)
    (hbdy : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary W) :
    Diffeomorph (𝓡 d) (𝓡 d) M (((𝓡 d).prod (𝓡∂ 1)).boundary W) ∞ :=
  let hk : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  let hmem : ∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, q.1 ∈ c.target := fun q ↦ by
    have hq : q.1 ∈ Set.range c.bdy := by rw [hbdy]; exact q.2
    rcases hq with ⟨x, hx⟩; exact hx ▸ c.bdy_mem_target x
  { toEquiv :=
      { toFun := fun x ↦ ⟨c.bdy x, c.bdy_mem_boundary hk x⟩
        invFun := fun q ↦ (c.symmVal ⟨q.1, hmem q⟩).1
        left_inv := fun x ↦ by simp [c.symmVal_bdy]
        right_inv := fun q ↦ by
          have hq : q.1 ∈ Set.range c.bdy := by rw [hbdy]; exact q.2
          rcases hq with ⟨x, hx⟩
          ext1
          change c.bdy (c.symmVal ⟨q.1, hmem q⟩).1 = q.1
          have hsub : (⟨q.1, hmem q⟩ : c.targetOpen) = ⟨c.bdy x, c.bdy_mem_target x⟩ :=
            Subtype.ext hx.symm
          rw [hsub, c.symmVal_bdy]; exact hx }
    contMDiff_toFun := by
      rw [contMDiff_mk_boundary]
      have h0 : ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞
          (fun y : M ↦ (⟨(y, (0 : EuclideanHalfSpace 1)), mem_collarDomain_zero y⟩ : collarOpen M)) := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        exact contMDiff_id.prodMk contMDiff_const
      exact contMDiff_subtype_val.comp (c.toDiffeomorph.contMDiff.comp h0)
    contMDiff_invFun := by
      intro q
      have h1 : ContMDiffAt (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞
          (fun r : ((𝓡 d).prod (𝓡∂ 1)).boundary W ↦ (⟨r.1, hmem r⟩ : c.targetOpen)) q := by
        rw [← ContMDiffAt.subtypeVal_comp_iff]
        exact contMDiff_boundary_val q
      have h2 : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) (𝓡 d) ∞
          (fun w : c.targetOpen ↦ (c.symmVal w).1) ⟨q.1, hmem q⟩ :=
        (contMDiff_fst.comp (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff)) ⟨q.1, hmem q⟩
      change ContMDiffAt (𝓡 d) (𝓡 d) ∞
        ((fun w : c.targetOpen ↦ (c.symmVal w).1) ∘
          (fun r : ((𝓡 d).prod (𝓡∂ 1)).boundary W ↦ (⟨r.1, hmem r⟩ : c.targetOpen))) q
      exact h2.comp q h1 }

/-- At any boundary point `w ∈ e₁.source ∩ e₂.source`, the inward normal derivative of the chart
transition map `e₂ ∘ e₁⁻¹` is strictly positive. -/
theorem fderivWithin_coordChange_normal_pos
    {e₁ e₂ : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ atlas _ W) (he₂ : e₂ ∈ atlas _ W)
    {w : W} (hw₁ : w ∈ e₁.source) (hw₂ : w ∈ e₂.source)
    (hwb : ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w) :
    let J := (𝓡 d).prod (𝓡∂ 1)
    0 < (fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet d) (e₁.extend J w) (0, unitVec1)).2 0 := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let τ := J.extendCoordChange e₁ e₂
  let p₀ := e₁.extend J w
  have hk : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hp₀_left : (e₁.extend J).symm p₀ = w :=
    (e₁.extend J).left_inv (e₁.extend_source (I := J) ▸ hw₁)
  have hp₀_src : p₀ ∈ τ.source := by
    refine ⟨(e₁.extend J).map_source (e₁.extend_source (I := J) ▸ hw₁), ?_⟩
    change (e₁.extend J).symm p₀ ∈ (e₂.extend J).source
    rw [e₂.extend_source, hp₀_left]; exact hw₂
  have hτ_diff : ContDiffOn ℝ ∞ τ τ.source :=
    J.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he₁)
      (IsManifold.subset_maximalAtlas he₂)
  have hsrc_nhds : τ.source ∈ 𝓝[halfPosSet d] p₀ := by
    have h1 : (e₁.extend J).target ∈ 𝓝[halfPosSet d] p₀ := e₁.extend_target_mem_nhdsWithin hw₁
    have h2 : (e₁.extend J).symm ⁻¹' e₂.source ∈ 𝓝[halfPosSet d] p₀ := by
      have hcont : ContinuousWithinAt (e₁.extend J).symm (halfPosSet d) p₀ :=
        ((e₁.continuousOn_extend_symm (I := J)).continuousWithinAt
          ((e₁.extend J).map_source (e₁.extend_source (I := J) ▸ hw₁))).mono_of_mem_nhdsWithin h1
      exact hcont.preimage_mem_nhdsWithin (e₂.open_source.mem_nhds (hp₀_left.symm ▸ hw₂))
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun z hz ↦ ⟨hz.1, ?_⟩
    change (e₁.extend J).symm z ∈ (e₂.extend J).source
    rw [e₂.extend_source]; exact hz.2
  have huniq : UniqueDiffWithinAt ℝ (halfPosSet d) p₀ := J.uniqueDiffOn p₀ (mem_range_self _)
  have hfd_eq : fderivWithin ℝ τ τ.source p₀ = fderivWithin ℝ τ (halfPosSet d) p₀ :=
    fderivWithin_subset (fun z hz ↦ (e₁.extend_target_subset_range (I := J)) hz.1)
      (UniqueDiffWithinAt.mono_nhds huniq (nhdsWithin_le_iff.mpr hsrc_nhds))
      ((hτ_diff.differentiableOn (by simp) p₀ hp₀_src).mono_of_mem_nhdsWithin hsrc_nhds)
  have hinv := J.isInvertible_fderivWithin_extendCoordChange hk (IsManifold.subset_maximalAtlas he₁)
    (IsManifold.subset_maximalAtlas he₂) hp₀_src
  rw [hfd_eq] at hinv
  have hfd_at : HasFDerivWithinAt τ (fderivWithin ℝ τ (halfPosSet d) p₀) (halfPosSet d) p₀ :=
    ((hτ_diff.differentiableOn (by simp) p₀ hp₀_src).mono_of_mem_nhdsWithin hsrc_nhds).hasFDerivWithinAt
  have hp₀_snd : p₀.2 = 0 := by
    have h0 := (isBoundaryPoint_iff_chart_snd_eq_zero he₁ hw₁).mp hwb
    change (e₁ w).2.1 = 0; rw [h0]; rfl
  have hτp₀_snd : (τ p₀).2 = 0 := by
    have h0 := (isBoundaryPoint_iff_chart_snd_eq_zero he₂ hw₂).mp hwb
    have heq : τ p₀ = e₂.extend J w := by
      change e₂.extend J ((e₁.extend J).symm p₀) = e₂.extend J w; rw [hp₀_left]
    rw [heq]; change (e₂ w).2.1 = 0; rw [h0]; rfl
  have hnonneg : 0 ≤ (fderivWithin ℝ τ (halfPosSet d) p₀ (0, unitVec1)).2 0 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ p₀ + s • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)
    have hγ0 : γ 0 = p₀ := by simp [γ]
    have hγ_maps : MapsTo γ (Ici 0) (halfPosSet d) := fun s (hs : 0 ≤ s) ↦ by
      rw [mem_halfPosSet_iff]; simp [γ, hp₀_snd, hs]
    have hγ_deriv : HasDerivAt γ ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1))
          ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) 0 := by
        have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
        have h' : HasDerivAt (fun s : ℝ ↦ s • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1))
            (((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)) 1) 0 := h
        simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h'
      exact hlin.const_add p₀
    have hcomp : HasDerivWithinAt (fun s ↦ (τ (γ s)).2 0)
        ((fderivWithin ℝ τ (halfPosSet d) p₀ (0, unitVec1)).2 0) (Ici 0) 0 := by
      let π : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
        coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)
      have h1 := (hγ0 ▸ hfd_at).comp_hasDerivWithinAt 0 hγ_deriv.hasDerivWithinAt hγ_maps
      have h2 := π.hasFDerivAt.comp_hasDerivWithinAt 0 h1
      simpa only [hγ0, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        coordZeroCLM_apply, π] using h2
    have hloc : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), 0 ≤ (τ (γ s)).2 0 := by
      have htd : Tendsto γ (𝓝[Ici 0] 0) (𝓝[halfPosSet d] p₀) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hγ0 ▸ hγ_deriv.continuousAt.continuousWithinAt.tendsto,
          Filter.eventually_of_mem self_mem_nhdsWithin hγ_maps⟩
      filter_upwards [htd hsrc_nhds] with s hs
      exact (mem_halfPosSet_iff _).mp ((e₂.extend_target_subset_range (I := J)) (τ.mapsTo hs).1)
    have hval0 : (τ (γ 0)).2 0 = 0 := by rw [hγ0, hτp₀_snd]; rfl
    by_contra hlt
    push Not at hlt
    set c : ℝ := (fderivWithin ℝ τ (halfPosSet d) p₀ (0, unitVec1)).2 0
    have h_o := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hcomp)
      (show 0 < (-c) / 2 by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h_o
    have hboth : ∀ᶠ s in 𝓝[Ioi 0] (0 : ℝ), s ∈ Ioo 0 δ ∧ 0 ≤ (τ (γ s)).2 0 :=
      Filter.Eventually.and (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ_pos))
        (nhdsWithin_mono _ Ioi_subset_Ici_self hloc)
    obtain ⟨s, ⟨hs0, hsδ⟩, hs_nonneg⟩ := hboth.exists
    have hbound : ‖(τ (γ s)).2 0 - (τ (γ 0)).2 0 - (s - 0) • c‖ ≤ (-c) / 2 * ‖s - 0‖ :=
      hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ, hs0.le⟩
    rw [sub_zero, hval0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs0] at hbound
    have hle := (abs_le.mp hbound).2
    nlinarith
  have hne : (fderivWithin ℝ τ (halfPosSet d) p₀ (0, unitVec1)).2 0 ≠ 0 := by
    intro hzero
    have htang : ∀ v : EuclideanSpace ℝ (Fin d),
        (fderivWithin ℝ τ (halfPosSet d) p₀ (v, 0)).2 0 = 0 := fun v ↦ by
      let γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
        fun s ↦ p₀ + s • (v, (0 : EuclideanSpace ℝ (Fin 1)))
      have hγ0 : γ 0 = p₀ := by simp [γ]
      have hγ_maps : MapsTo γ univ (halfPosSet d) := fun s _ ↦ by
        rw [mem_halfPosSet_iff]; simp [γ, hp₀_snd]
      have hγ_deriv : HasDerivAt γ (v, (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s • (v, (0 : EuclideanSpace ℝ (Fin 1))))
            (v, (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
          have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (v, (0 : EuclideanSpace ℝ (Fin 1)))).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
          have h' : HasDerivAt (fun s : ℝ ↦ s • (v, (0 : EuclideanSpace ℝ (Fin 1))))
              (((ContinuousLinearMap.id ℝ ℝ).smulRight (v, (0 : EuclideanSpace ℝ (Fin 1)))) 1) 0 := h
          simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h'
        exact hlin.const_add p₀
      have hcomp : HasDerivAt (fun s ↦ (τ (γ s)).2 0)
          ((fderivWithin ℝ τ (halfPosSet d) p₀ (v, 0)).2 0) 0 := by
        let π : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
          coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)
        have h1 := (hγ0 ▸ hfd_at).comp_hasDerivWithinAt 0 hγ_deriv.hasDerivWithinAt hγ_maps
        have h2 := (π.hasFDerivAt.comp_hasDerivWithinAt 0 h1).hasDerivAt univ_mem
        simpa only [hγ0, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          coordZeroCLM_apply, π] using h2
      have hev0 : (fun s ↦ (τ (γ s)).2 0) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have htd : Tendsto γ (𝓝 0) (𝓝[halfPosSet d] p₀) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hγ0 ▸ hγ_deriv.continuousAt.tendsto,
            Filter.Eventually.of_forall fun s ↦ hγ_maps (mem_univ s)⟩
        filter_upwards [htd hsrc_nhds] with s hs
        have hmem_src₁ : (e₁.extend J).symm (γ s) ∈ e₁.source := by
          rw [← e₁.extend_source (I := J)]; exact (e₁.extend J).map_target hs.1
        have hmem_src₂ : (e₁.extend J).symm (γ s) ∈ e₂.source := by
          have := hs.2; rwa [e₂.extend_source] at this
        have hbd : J.IsBoundaryPoint ((e₁.extend J).symm (γ s)) := by
          rw [isBoundaryPoint_iff_chart_snd_eq_zero he₁ hmem_src₁]
          have hrig := (e₁.extend J).right_inv hs.1
          ext i; rw [Subsingleton.elim i 0]
          have := congrArg (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) hrig
          change (e₁.extend J ((e₁.extend J).symm (γ s))).2 0 = 0
          simpa [γ, hp₀_snd] using this
        have h0 := (isBoundaryPoint_iff_chart_snd_eq_zero he₂ hmem_src₂).mp hbd
        change (e₂ ((e₁.extend J).symm (γ s))).2.1 0 = 0
        rw [h0]; rfl
      exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    obtain ⟨⟨v, t⟩, hvt⟩ := hinv.surjective ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)
    have hdecomp : (v, t) = (v, 0) + (t 0) • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) := by
      apply Prod.ext
      · simp
      · simp only [Prod.snd_add, zero_add]; exact eq_smul_unitVec1 t
    have hval := congrArg (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) hvt
    rw [hdecomp, map_add, map_smul] at hval
    simp only [Prod.snd_add, PiLp.add_apply, htang v, zero_add, unitVec1_apply] at hval
    have hzero' : ((t 0 • (fderivWithin ℝ τ (halfPosSet d) p₀) (0, unitVec1)).2 0) = 0 := by
      change (t 0) * ((fderivWithin ℝ τ (halfPosSet d) p₀ (0, unitVec1)).2 0) = 0
      rw [hzero, mul_zero]
    rw [hzero'] at hval
    norm_num at hval
  exact lt_of_le_of_ne hnonneg hne.symm

end BoundarySubmanifold

end SymmetryPhysics.Topology.GeometricBordism
