/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FormIntegration

/-!
# Stokes' Theorem on Compact Oriented Smooth Manifolds with Boundary

This file proves Stokes' theorem on compact oriented smooth manifolds with boundary and its
closed-manifold corollary for de Rham cohomology:

- `boundaryOrientedAtlasOf`, `boundaryOrientedAtlas`: equips `∂W` with the induced
  outward-normal-first orientation (`sign i = (-1)^(d+1) * O.sign i`), proved consistent via
  `det_blockUpper_halfSpace` and `fderivWithin_coordChange_normal_pos`.
- `OrientedCompactManifoldWithBoundary`, `OrientedClosedManifold`, `boundaryOf`: bundled oriented
  compact manifolds and the boundary construction.
- `manifold_stokes_theorem`, `manifold_stokes_bundled`: `∫_W dω = ∫_{∂W} i^* ω` for every
  smooth `d`-form `ω` on `W`.
- `integralForm_extDeriv_closed`: `∫_M dω = 0` on every compact oriented closed `(d + 1)`-manifold.
- `deRhamMk_ne_zero_of_integral_ne_zero`: a closed top-degree form with nonzero integral defines
  a nonzero class in `DeRhamCohomology (𝓡 (d + 1)) M (d + 1)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Locality, Linearity, and Product Haar Measure -/

section Helpers

/-- Product Lebesgue volume is an additive Haar measure. -/
instance instIsAddHaarMeasureVolumeProd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasureSpace E₂] [BorelSpace E₂] [(volume : Measure E₂).IsAddHaarMeasure] :
    (volume : Measure (E₁ × E₂)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exterior derivative is local: `formTsupport I (extDeriv η) ⊆ formTsupport I η`. -/
lemma formTsupport_extDeriv_subset {k : ℕ} (η : DiffForm I M k) :
    formTsupport I (extDeriv η) ⊆ formTsupport I η := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_formTsupport I η)
  by_contra hnot; apply hx
  let U : Set M := (formTsupport I η)ᶜ ∩ (chartAt H x).source
  have hU : IsOpen U := (isClosed_formTsupport I η).isOpen_compl.inter (chartAt H x).open_source
  have hxU : x ∈ U := ⟨hnot, mem_chart_source H x⟩
  have hnhds : (extChartAt I x) '' U ∈ 𝓝[Set.range I] (extChartAt I x x) :=
    extend_image_mem_nhdsWithin I hU inter_subset_right hxU
  have hev : formInChart I η (chartAt H x) =ᶠ[𝓝[Set.range I] (extChartAt I x x)] fun _ ↦ 0 := by
    filter_upwards [hnhds] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hw_inv : (extChartAt I x).symm (extChartAt I x w) = w :=
      (extChartAt I x).left_inv (by rw [extChartAt_source]; exact hw.2)
    change (η ((extChartAt I x).symm (extChartAt I x w))).compContinuousLinearMap _ = 0
    rw [hw_inv, eq_zero_of_notMem_formTsupport I hw.1]; ext v; rfl
  have hfd0 : fderivWithin ℝ (formInChart I η (chartAt H x)) (Set.range I) (extChartAt I x x) = 0 := by
    rw [hev.fderivWithin_eq (by
      change (η ((extChartAt I x).symm (extChartAt I x x))).compContinuousLinearMap _ = 0
      rw [(extChartAt I x).left_inv (mem_extChartAt_source x), eq_zero_of_notMem_formTsupport I hnot]
      ext v; rfl)]
    exact (hasFDerivWithinAt_const (0 : E [⋀^Fin k]→L[ℝ] ℝ) (extChartAt I x x) (Set.range I)).fderivWithin
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
  ext v
  change (ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin ℝ (formInChart I η (chartAt H x)) (Set.range I) (extChartAt I x x)))
    (fun i ↦ (modelToTangent I x).symm (v i)) = 0
  rw [hfd0]; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma extDeriv_finset_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → DiffForm I M k) :
    extDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, extDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extDeriv_add, ih]

lemma pullbackForm_finset_sum {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {k : ℕ} (g : M → N) (hg : ContMDiff I J ∞ g) {ι : Type*} (s : Finset ι)
    (f : ι → DiffForm J N k) :
    pullbackForm g hg (∑ i ∈ s, f i) = ∑ i ∈ s, pullbackForm g hg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pullbackForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pullbackForm_add, ih]

lemma isClosed_range_euclidean (d : ℕ) : IsClosed (Set.range (𝓡 d)) := by
  rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact isClosed_univ

end Helpers

/-! ### 2. Induced Outward-Normal Orientation on the Boundary -/

section BoundaryOrientation

variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

private lemma mem_boundaryCoordChange_source (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    {e₁ e₂ : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ atlas _ W) (he₂ : e₂ ∈ atlas _ W) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ ((𝓡 d).extendCoordChange (boundaryChartOf p₀ e₁ he₁) (boundaryChartOf p₀ e₂ he₂)).source) :
    ((z, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e₁.target ∧ e₁.symm (z, 0) ∈ e₂.source := by
  have hz1 : ((z, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e₁.target := hz.1.2
  have hz2 : ((boundaryChartOf p₀ e₁ he₁).symm z).1 ∈ e₂.source := by
    have h := hz.2; rwa [OpenPartialHomeomorph.extend_source] at h
  rw [boundaryChartOf_symm_val p₀ e₁ he₁ hz1] at hz2
  exact ⟨hz1, hz2⟩

private lemma fderivWithin_coordChange_tang
    (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    {e₁ e₂ : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ atlas _ W) (he₂ : e₂ ∈ atlas _ W)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ((𝓡 d).extendCoordChange (boundaryChartOf p₀ e₁ he₁) (boundaryChartOf p₀ e₂ he₂)).source) :
    let J := (𝓡 d).prod (𝓡∂ 1)
    let τ := J.extendCoordChange e₁ e₂
    let τ_bdy := (𝓡 d).extendCoordChange (boundaryChartOf p₀ e₁ he₁) (boundaryChartOf p₀ e₂ he₂)
    (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ τ.source ∧
    ∀ v : EuclideanSpace ℝ (Fin d),
      fderivWithin ℝ τ (halfPosSet d) (x, 0) (v, 0) =
        (fderivWithin ℝ τ_bdy (Set.range (𝓡 d)) x v, 0) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let c₁ := boundaryChartOf p₀ e₁ he₁; let c₂ := boundaryChartOf p₀ e₂ he₂
  let τ := J.extendCoordChange e₁ e₂; let τ_bdy := (𝓡 d).extendCoordChange c₁ c₂
  obtain ⟨hx1, hx2⟩ := mem_boundaryCoordChange_source p₀ he₁ he₂ hx
  have hx_τ : (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ τ.source := by
    refine ⟨⟨J.target_eq.symm ▸ (mem_halfPosSet_iff _).mpr le_rfl,
      by change J.symm (x, 0) ∈ e₁.target; rw [halfModel_symm_zero]; exact hx1⟩, ?_⟩
    change (e₁.extend J).symm (x, 0) ∈ (e₂.extend J).source
    rw [e₂.extend_source]; change e₁.symm (J.symm (x, 0)) ∈ e₂.source
    rw [halfModel_symm_zero]; exact hx2
  refine ⟨hx_τ, fun v ↦ ?_⟩
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) := fun z ↦ (z, 0)
  have hι_deriv : HasFDerivAt ι ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] _)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
  have hew : e₁.extend J (e₁.symm (x, 0)) = (x, 0) := by
    change J (e₁ (e₁.symm (x, 0))) = (x, 0); rw [e₁.right_inv hx1]; rfl
  have hτ_nhds : τ.source ∈ 𝓝[halfPosSet d] (x, 0) :=
    hew ▸ J.extendCoordChange_source_mem_nhdsWithin' (e₁.map_target hx1) hx2
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hτ_diff : HasFDerivWithinAt τ (fderivWithin ℝ τ (halfPosSet d) (x, 0)) (halfPosSet d) (x, 0) :=
    (((J.contDiffOn_extendCoordChange (subset_maximalAtlas he₁) (subset_maximalAtlas he₂)).differentiableOn
      hne0 (x, 0) hx_τ).mono_of_mem_nhdsWithin hτ_nhds).hasFDerivWithinAt
  have hcomp1 : HasFDerivAt (τ ∘ ι)
      ((fderivWithin ℝ τ (halfPosSet d) (x, 0)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
    (hτ_diff.comp x hι_deriv.hasFDerivWithinAt (fun z _ ↦ (mem_halfPosSet_iff _).mpr le_rfl)).hasFDerivAt univ_mem
  have hτb_open : IsOpen τ_bdy.source := by
    have h1 : c₁.target ∩ c₁.symm ⁻¹' c₂.source = τ_bdy.source := by
      ext z; simp [τ_bdy, ModelWithCorners.extendCoordChange]
    rw [← h1]
    exact c₁.continuousOn_symm.isOpen_inter_preimage c₁.open_target c₂.open_source
  have hτb_eq : τ ∘ ι =ᶠ[𝓝 x] fun z ↦ (τ_bdy z, (0 : EuclideanSpace ℝ (Fin 1))) := by
    filter_upwards [hτb_open.mem_nhds hx] with z hz
    obtain ⟨hz1, hz2⟩ := mem_boundaryCoordChange_source p₀ he₁ he₂ hz
    have hbd : J.IsBoundaryPoint (e₁.symm (z, 0)) := by
      rw [isBoundaryPoint_iff_chart_snd_eq_zero he₁ (e₁.map_target hz1), e₁.right_inv hz1]
    have h0 : (e₂ (e₁.symm (z, 0))).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he₂ hz2).mp hbd
    change J (e₂ (e₁.symm (J.symm (z, 0)))) = ((e₂ (c₁.symm z).1).1, 0)
    rw [halfModel_symm_zero, boundaryChartOf_symm_val p₀ e₁ he₁ hz1]
    exact Prod.ext rfl (by change (e₂ (e₁.symm (z, 0))).2.1 = 0; rw [h0]; rfl)
  have hτb_diff : HasFDerivAt τ_bdy (fderivWithin ℝ τ_bdy (Set.range (𝓡 d)) x) x := by
    have hc₁_atl : c₁ ∈ atlas (EuclideanSpace ℝ (Fin d)) (J.boundary W) := ⟨p₀, e₁, he₁, rfl⟩
    have hc₂_atl : c₂ ∈ atlas (EuclideanSpace ℝ (Fin d)) (J.boundary W) := ⟨p₀, e₂, he₂, rfl⟩
    have hcd := ((𝓡 d).contDiffOn_extendCoordChange (subset_maximalAtlas hc₁_atl)
      (subset_maximalAtlas hc₂_atl)).differentiableOn hne0 x hx
    have hfd := hcd.hasFDerivWithinAt.hasFDerivAt (hτb_open.mem_nhds hx)
    have hrg : Set.range (𝓡 d) = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
    rw [hrg, fderivWithin_univ, hfd.fderiv]; exact hfd
  have hcomp2 : HasFDerivAt (fun z ↦ (τ_bdy z, (0 : EuclideanSpace ℝ (Fin 1))))
      ((fderivWithin ℝ τ_bdy (Set.range (𝓡 d)) x).prod 0) x :=
    hτb_diff.prodMk (hasFDerivAt_const 0 x)
  have heq_fderiv := hcomp1.unique (hcomp2.congr_of_eventuallyEq hτb_eq)
  have h := congrArg (· v) heq_fderiv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] using h

/-- Induced outward-normal-first oriented atlas on `∂W` using a basepoint `p₀ ∈ ∂W`. -/
def boundaryOrientedAtlasOf (p₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (O : OrientedAtlas ((𝓡 d).prod (𝓡∂ 1)) W) :
    OrientedAtlas (𝓡 d) (((𝓡 d).prod (𝓡∂ 1)).boundary W) where
  ι := O.ι
  chart i := boundaryChartOf p₀ (O.chart i) (O.mem_atlas i)
  mem_atlas i := ⟨p₀, O.chart i, O.mem_atlas i, rfl⟩
  covers q := O.covers q.1
  sign i := (-1 : ℤˣ) ^ (d + 1) * O.sign i
  oriented i j x hx := by
    let J := (𝓡 d).prod (𝓡∂ 1)
    let e₁ := O.chart i; let e₂ := O.chart j
    have he₁ := O.mem_atlas i; have he₂ := O.mem_atlas j
    obtain ⟨hx_τ, htang⟩ := fderivWithin_coordChange_tang p₀ he₁ he₂ hx
    have hdet := det_blockUpper_halfSpace (fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet d) (x, 0))
      (fderivWithin ℝ ((𝓡 d).extendCoordChange (boundaryChartOf p₀ e₁ he₁) (boundaryChartOf p₀ e₂ he₂))
        (Set.range (𝓡 d)) x) htang
    obtain ⟨hx1, hw2⟩ := mem_boundaryCoordChange_source p₀ he₁ he₂ hx
    have hw1 : e₁.symm (x, 0) ∈ e₁.source := e₁.map_target hx1
    have hwb : J.IsBoundaryPoint (e₁.symm (x, 0)) := by
      rw [isBoundaryPoint_iff_chart_snd_eq_zero he₁ hw1, e₁.right_inv hx1]
    have hew : e₁.extend J (e₁.symm (x, 0)) = (x, 0) := by
      change J (e₁ (e₁.symm (x, 0))) = (x, 0); rw [e₁.right_inv hx1]; rfl
    have hnorm_pos : 0 < (fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet d) (x, 0) (0, unitVec1)).2 0 :=
      hew ▸ fderivWithin_coordChange_normal_pos he₁ he₂ hw1 hw2 hwb
    have horient := O.oriented i j (x, 0) hx_τ
    rw [hdet] at horient
    have hsign_eq : ((((-1 : ℤˣ) ^ (d + 1) * O.sign i : ℤˣ) : ℤ) : ℝ) *
        ((((-1 : ℤˣ) ^ (d + 1) * O.sign j : ℤˣ) : ℤ) : ℝ) = ((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hsq : ((-1 : ℝ) ^ (d + 1)) * ((-1 : ℝ) ^ (d + 1)) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (d + 1) * (O.sign i : ℤ) * ((-1 : ℝ) ^ (d + 1) * (O.sign j : ℤ))
          = ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1)) * ((O.sign i : ℤ) * (O.sign j : ℤ)) := by ring
        _ = (O.sign i : ℤ) * (O.sign j : ℤ) := by rw [hsq, one_mul]
    rw [hsign_eq]
    have hmul : 0 < (fderivWithin ℝ (J.extendCoordChange e₁ e₂) (halfPosSet d) (x, 0) (0, unitVec1)).2 0 *
        (((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ) *
          (fderivWithin ℝ ((𝓡 d).extendCoordChange (boundaryChartOf p₀ e₁ he₁)
            (boundaryChartOf p₀ e₂ he₂)) (Set.range (𝓡 d)) x).det) := by linarith [horient]
    exact pos_of_mul_pos_right hmul hnorm_pos.le

/-- Canonical induced outward-normal-first oriented atlas on `∂W` (handles empty boundary as well). -/
def boundaryOrientedAtlas (O : OrientedAtlas ((𝓡 d).prod (𝓡∂ 1)) W) :
    OrientedAtlas (𝓡 d) (((𝓡 d).prod (𝓡∂ 1)).boundary W) :=
  if h : Nonempty (((𝓡 d).prod (𝓡∂ 1)).boundary W) then
    boundaryOrientedAtlasOf (Classical.choice h) O
  else
    { ι := PEmpty, chart := PEmpty.elim, mem_atlas := fun i ↦ PEmpty.elim i,
      covers := fun q ↦ False.elim (h ⟨q⟩), sign := PEmpty.elim, oriented := fun i ↦ PEmpty.elim i }

end BoundaryOrientation

/-! ### 3. Stokes' Theorem on Compact Oriented Manifolds with Boundary -/

section ManifoldStokes

/-- Stokes' theorem on a compact Hausdorff oriented smooth `(d + 1)`-manifold with boundary `W`:
`∫_W dη = ∫_{∂W} i^* η`. -/
theorem manifold_stokes_theorem {d : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [CompactSpace W] [T2Space W]
    (O : OrientedAtlas ((𝓡 d).prod (𝓡∂ 1)) W)
    (η : DiffForm ((𝓡 d).prod (𝓡∂ 1)) W d) :
    integralForm ((𝓡 d).prod (𝓡∂ 1)) (halfSpaceBasis d) O (extDeriv η) =
      integralForm (𝓡 d) (stdBasis d) (boundaryOrientedAtlas O)
        (pullbackForm (Subtype.val : ((𝓡 d).prod (𝓡∂ 1)).boundary W → W)
          contMDiff_boundary_val η) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let ρ := Classical.choose (exists_pou_subordinate J O)
  have hρ := Classical.choose_spec (exists_pou_subordinate J O)
  let S := (finite_nonempty_support_pou J O ρ).toFinset
  have hdecomp : η = ∑ i ∈ S, DiffForm.smulFun (ρ i) η := smulFun_pou_sum J O ρ η
  conv_lhs => rw [hdecomp, extDeriv_finset_sum, integralForm_finset_sum J (halfSpaceBasis d) (isClosed_halfPosSet d)]
  conv_rhs => rw [hdecomp, pullbackForm_finset_sum, integralForm_finset_sum (𝓡 d) (stdBasis d) (isClosed_range_euclidean d)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let α : DiffForm J W d := DiffForm.smulFun (ρ i) η
  let e := O.chart i; have he : e ∈ atlas _ W := O.mem_atlas i
  have hsupp_α : formTsupport J α ⊆ e.source := (formTsupport_smulFun_subset_tsupport J (ρ i) η).trans (hρ i)
  rw [integralForm_of_tsupport_subset_chart J (halfSpaceBasis d) (isClosed_halfPosSet d) O i (extDeriv α)
    ((formTsupport_extDeriv_subset α).trans hsupp_α)]
  let ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) [⋀^Fin d]→L[ℝ] ℝ :=
    fun p ↦ if p ∈ (e.extend J).target then formInChart J α e p else 0
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) := (e.extend J) '' formTsupport J α
  have hK_comp : IsCompact K :=
    (isClosed_formTsupport J α).isCompact.image_of_continuousOn ((e.continuousOn_extend (I := J)).mono (by rwa [e.extend_source]))
  have hK_sub : K ⊆ (e.extend J).target := by
    rintro _ ⟨w, hw, rfl⟩; exact (e.extend J).map_source (by rw [e.extend_source]; exact hsupp_α hw)
  have hψ_supp : ∀ p ∈ halfPosSet d, p ∉ K → ψ p = 0 := fun p _ hpK ↦ by
    dsimp only [ψ]; split_ifs with ht
    · have hnot : (e.extend J).symm p ∉ formTsupport J α := fun hmem ↦
        hpK ⟨(e.extend J).symm p, hmem, (e.extend J).right_inv ht⟩
      change (α ((e.extend J).symm p)).compContinuousLinearMap _ = 0
      rw [eq_zero_of_notMem_formTsupport J hnot]; ext v; rfl
    · rfl
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (halfPosSet d) := fun p hp ↦ by
    by_cases ht : p ∈ (e.extend J).target
    · have hnhds : (e.extend J).target ∈ 𝓝[halfPosSet d] p := by
        have hw : (e.extend J).symm p ∈ e.source := by have := (e.extend J).map_target ht; rwa [e.extend_source] at this
        exact (e.extend J).right_inv ht ▸ e.extend_target_mem_nhdsWithin hw
      have hev : ψ =ᶠ[𝓝[halfPosSet d] p] formInChart J α e := by
        filter_upwards [hnhds] with q hq; dsimp only [ψ]; rw [if_pos hq]
      exact ((α.smooth_in_chart e he p ht).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev
        (by dsimp only [ψ]; rw [if_pos ht])
    · have hpK : p ∉ K := fun h ↦ ht (hK_sub h)
      have hev : ψ =ᶠ[𝓝[halfPosSet d] p] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hpK), self_mem_nhdsWithin] with q hq1 hq2
        exact hψ_supp q hq2 hq1
      exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hψ_supp p hp hpK)
  have hdψ_on : ∀ p ∈ (e.extend J).target, euclidExtDeriv ψ (halfPosSet d) p = formInChart J (extDeriv α) e p := fun p ht ↦ by
    have hw : (e.extend J).symm p ∈ e.source := by have := (e.extend J).map_target ht; rwa [e.extend_source] at this
    have hnhds : (e.extend J).target ∈ 𝓝[halfPosSet d] p := (e.extend J).right_inv ht ▸ e.extend_target_mem_nhdsWithin hw
    have hev : ψ =ᶠ[𝓝[halfPosSet d] p] formInChart J α e := by
      filter_upwards [hnhds] with q hq; dsimp only [ψ]; rw [if_pos hq]
    rw [formInChart_extDeriv α (subset_maximalAtlas he) ht]; unfold euclidExtDeriv
    exact hev.extDerivWithin_eq_of_mem (e.extend_target_subset_range ht)
  have hdψ_off : ∀ p ∈ halfPosSet d, p ∉ (e.extend J).target → euclidExtDeriv ψ (halfPosSet d) p = 0 := fun p hp ht ↦ by
    have hpK : p ∉ K := fun h ↦ ht (hK_sub h)
    have hev : ψ =ᶠ[𝓝[halfPosSet d] p] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hpK), self_mem_nhdsWithin] with q hq1 hq2
      exact hψ_supp q hq2 hq1
    have hfd0 : fderivWithin ℝ ψ (halfPosSet d) p = 0 := by
      rw [hev.fderivWithin_eq (hψ_supp p hp hpK)]
      exact (hasFDerivWithinAt_const _ p (halfPosSet d)).fderivWithin (J.uniqueDiffOn p hp)
    ext w; simp [euclidExtDeriv, extDerivWithin, hfd0, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hLHS_hs : chartIntegral J (halfSpaceBasis d) e (O.sign i) (extDeriv α) =
      ((O.sign i : ℤ) : ℝ) * ∫ p in halfPosSet d, (euclidExtDeriv ψ (halfPosSet d) p) (halfSpaceBasis d) := by
    simp only [chartIntegral]; congr 1
    rw [setIntegral_congr_fun (measurableSet_extend_target J (isClosed_halfPosSet d) e)
      (fun p hp ↦ (congrArg (· (halfSpaceBasis d)) (hdψ_on p hp)).symm)]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (isClosed_halfPosSet d).measurableSet.nullMeasurableSet
      (fun _ hp ↦ e.extend_target_subset_range hp)
      (Filter.Eventually.of_forall fun p hp ↦ by rw [hdψ_off p hp.1 hp.2]; rfl)).symm
  rw [hLHS_hs, halfSpace_stokes ψ hψ_smooth ⟨K, hK_comp, hψ_supp⟩]
  by_cases hne : Nonempty (J.boundary W)
  · have hne' : Nonempty (((𝓡 d).prod (𝓡∂ 1)).boundary W) := hne
    dsimp only [boundaryOrientedAtlas]; rw [dif_pos hne']
    let p₀ := Classical.choice hne; let c := boundaryChartOf p₀ e he
    let β := pullbackForm (Subtype.val : J.boundary W → W) contMDiff_boundary_val α
    have hsupp_β : formTsupport (𝓡 d) β ⊆ c.source := by
      have hsub : formSupport (𝓡 d) β ⊆ Subtype.val ⁻¹' formTsupport J α := fun q hq ↦ by
        by_contra hnot; apply hq; change (α q.1).compContinuousLinearMap _ = 0
        rw [eq_zero_of_notMem_formTsupport J hnot]; ext v; rfl
      exact (closure_minimal hsub ((isClosed_formTsupport J α).preimage continuous_subtype_val)).trans (preimage_mono hsupp_α)
    rw [integralForm_of_tsupport_subset_chart (𝓡 d) (stdBasis d) (isClosed_range_euclidean d)
      (boundaryOrientedAtlasOf p₀ O) i β hsupp_β]
    have hc_tgt : (c.extend (𝓡 d)).target = c.target := by ext x; simp
    have hc_mem : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ c.target ↔ (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ (e.extend J).target := fun x ↦ by
      simp only [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage]
      constructor
      · intro hx; exact ⟨by rw [halfModel_symm_zero]; exact hx, (mem_halfPosSet_iff _).mpr le_rfl⟩
      · rintro ⟨hx, _⟩; change J.symm (x, 0) ∈ e.target at hx; rwa [halfModel_symm_zero] at hx
    have hpb_on : ∀ x ∈ c.target, (formInChart (𝓡 d) β c x) (stdBasis d) =
        ψ (x, 0) (fun j : Fin d ↦ (stdBasis d j, 0)) := fun x hx ↦ by
      have hx_e : (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ (e.extend J).target := (hc_mem x).mp hx
      have hx_c : x ∈ (c.extend (𝓡 d)).target := hc_tgt ▸ hx
      have hval_src : ((c.extend (𝓡 d)).symm x).1 ∈ e.source := by
        have hx1 : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := hx
        change (c.symm x).1 ∈ e.source; rw [boundaryChartOf_symm_val p₀ e he hx1]; exact e.map_target hx1
      have hpb := formInChart_pullback_eq (Subtype.val : J.boundary W → W) contMDiff_boundary_val α
        (subset_maximalAtlas ⟨p₀, e, he, rfl⟩) (subset_maximalAtlas he) hx_c hval_src
      let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
        (e.extend J) ∘ Subtype.val ∘ (c.extend (𝓡 d)).symm
      have hF_ev : F =ᶠ[𝓝 x] fun z ↦ (z, (0 : EuclideanSpace ℝ (Fin 1))) := by
        filter_upwards [c.open_target.mem_nhds hx] with z hz
        have hz1 : ((z, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := hz
        change J (e (c.symm z).1) = (z, 0); rw [boundaryChartOf_symm_val p₀ e he hz1, e.right_inv hz1]; rfl
      have hFx : F x = (x, 0) := hF_ev.eq_of_nhds
      have hF_fd : fderivWithin ℝ F (Set.range (𝓡 d)) x =
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] _) := by
        rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
        exact (((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)).congr_of_eventuallyEq hF_ev).fderiv
      have hpb' : formInChart (𝓡 d) β c x =
          (formInChart J α e (F x)).compContinuousLinearMap (fderivWithin ℝ F (Set.range (𝓡 d)) x) := hpb
      rw [hpb', hFx, hF_fd]
      dsimp only [ψ]; rw [if_pos hx_e]; rfl
    have hψ_off : ∀ x : EuclideanSpace ℝ (Fin d), x ∉ c.target → ψ (x, 0) (fun j : Fin d ↦ (stdBasis d j, 0)) = 0 := fun x hx ↦ by
      have hnt : (x, (0 : EuclideanSpace ℝ (Fin 1))) ∉ (e.extend J).target := fun h ↦ hx ((hc_mem x).mpr h)
      dsimp only [ψ]; rw [if_neg hnt]; rfl
    have hint_eq : ∫ x in (c.extend (𝓡 d)).target, (formInChart (𝓡 d) β c x) (stdBasis d) =
        ∫ x : EuclideanSpace ℝ (Fin d), ψ (x, 0) (fun j : Fin d ↦ (stdBasis d j, 0)) := by
      rw [hc_tgt, setIntegral_congr_fun c.open_target.measurableSet hpb_on]
      conv_rhs => rw [← setIntegral_univ]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Filter.Eventually.of_forall fun x hx ↦ hψ_off x hx.2)).symm
    change ((O.sign i : ℤ) : ℝ) * ((-1 : ℝ) ^ (d + 1) * _) =
      ((((-1 : ℤˣ) ^ (d + 1) * O.sign i : ℤˣ) : ℤ) : ℝ) *
        ∫ x in (c.extend (𝓡 d)).target, (formInChart (𝓡 d) β c x) (stdBasis d)
    rw [hint_eq]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  · have hψ0 : ∀ x : EuclideanSpace ℝ (Fin d), ψ (x, 0) = 0 := fun x ↦ by
      dsimp only [ψ]; split_ifs with ht
      · exfalso; apply hne
        have hx1 : ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target := by
          have := ht.2; change J.symm (x, 0) ∈ e.target at this; rwa [halfModel_symm_zero] at this
        exact ⟨⟨e.symm (x, 0), by
          change J.IsBoundaryPoint (e.symm (x, 0))
          rw [isBoundaryPoint_iff_chart_snd_eq_zero he (e.map_target hx1), e.right_inv hx1]⟩⟩
      · rfl
    have hL0 : ((O.sign i : ℤ) : ℝ) * ((-1 : ℝ) ^ (d + 1) * ∫ x : EuclideanSpace ℝ (Fin d),
        ψ (x, 0) (fun j : Fin d ↦ (stdBasis d j, 0))) = 0 := by simp [hψ0]
    have hR0 : integralForm (𝓡 d) (stdBasis d) (boundaryOrientedAtlas O)
        (pullbackForm (Subtype.val : J.boundary W → W) contMDiff_boundary_val α) = 0 := by
      have hα0 : pullbackForm (Subtype.val : J.boundary W → W) contMDiff_boundary_val α = 0 := by
        ext q; exact False.elim (hne ⟨q⟩)
      rw [hα0, integralForm_zero]
    rw [hL0, hR0]

end ManifoldStokes

/-! ### 4. Bundled Oriented Manifolds and Closed-Manifold Corollary -/

section BundledAndClosed

/-- A compact Hausdorff oriented smooth `(d + 1)`-manifold with boundary. -/
structure OrientedCompactManifoldWithBoundary (d : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [charted : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) carrier]
  [smooth : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]
  orientedAtlas : OrientedAtlas ((𝓡 d).prod (𝓡∂ 1)) carrier

attribute [instance] OrientedCompactManifoldWithBoundary.top
  OrientedCompactManifoldWithBoundary.charted OrientedCompactManifoldWithBoundary.smooth
  OrientedCompactManifoldWithBoundary.compact OrientedCompactManifoldWithBoundary.t2

/-- A compact Hausdorff oriented smooth closed `d`-manifold without boundary. -/
structure OrientedClosedManifold (d : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  [smooth : IsManifold (𝓡 d) ∞ carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]
  orientedAtlas : OrientedAtlas (𝓡 d) carrier

attribute [instance] OrientedClosedManifold.top
  OrientedClosedManifold.charted OrientedClosedManifold.smooth
  OrientedClosedManifold.compact OrientedClosedManifold.t2

def boundaryOf {d : ℕ} (W : OrientedCompactManifoldWithBoundary d) : OrientedClosedManifold d where
  carrier := ((𝓡 d).prod (𝓡∂ 1)).boundary W.carrier
  orientedAtlas := boundaryOrientedAtlas W.orientedAtlas

def boundaryIncl {d : ℕ} (W : OrientedCompactManifoldWithBoundary d) : (boundaryOf W).carrier → W.carrier := Subtype.val

def integralFormW {d : ℕ} (W : OrientedCompactManifoldWithBoundary d)
    (η : DiffForm ((𝓡 d).prod (𝓡∂ 1)) W.carrier (d + 1)) : ℝ :=
  integralForm ((𝓡 d).prod (𝓡∂ 1)) (halfSpaceBasis d) W.orientedAtlas η

def integralFormClosed {d : ℕ} (M : OrientedClosedManifold d) (η : DiffForm (𝓡 d) M.carrier d) : ℝ :=
  integralForm (𝓡 d) (stdBasis d) M.orientedAtlas η

/-- Bundled Stokes' theorem: `∫_W dω = ∫_{∂W} i^* ω`. -/
theorem manifold_stokes_bundled {d : ℕ} (W : OrientedCompactManifoldWithBoundary d)
    (η : DiffForm ((𝓡 d).prod (𝓡∂ 1)) W.carrier d) :
    integralFormW W (extDeriv η) =
      integralFormClosed (boundaryOf W) (pullbackForm (boundaryIncl W) contMDiff_boundary_val η) :=
  manifold_stokes_theorem W.orientedAtlas η

/-- Euclidean Stokes' theorem without boundary: `∫ dη = 0` for compactly supported smooth `η`. -/
theorem euclidSpace_stokes_zero {d : ℕ}
    (η : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η)
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact K ∧ ∀ x ∉ K, η x = 0) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (euclidExtDeriv η Set.univ x) (stdBasis (d + 1)) = 0 := by
  obtain ⟨K, hK_comp, hK_supp⟩ := hsupp
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hbox : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), R - 1 < ‖x‖ → η x = 0 := fun x hgt ↦
    hK_supp x fun hmem ↦ by
      have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
      have : R₀ ≤ R - 1 := by simp only [R]; linarith [le_max_left R₀ 1]
      linarith
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  let g : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun i x ↦
    (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun q ↦ η q (i.removeNth (stdBasis (d + 1)))) x (stdBasis (d + 1) i)
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦
    continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (stdBasis (d + 1) i)).continuous.comp
      (((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth (stdBasis (d + 1)))).contDiff.comp hη).continuous_fderiv hne0))
  have hg_supp : ∀ i x, R < ‖x‖ → g i x = 0 := fun i x hgt ↦ by
    have hev : (fun q ↦ η q (i.removeNth (stdBasis (d + 1)))) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : R - 1 < ‖x‖)] with q hq
      simp [hbox q hq]
    have hfd0 : fderiv ℝ (fun q ↦ η q (i.removeNth (stdBasis (d + 1)))) x = 0 :=
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
    simp [g, hfd0]
  have hg_int : ∀ i, Integrable (g i) volume := fun i ↦ by
    have hint' : Integrable (indicator (Metric.closedBall 0 R) (g i)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        ((hg_cont i).continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
    refine hint'.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact (hg_supp i x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).symm
  have hpt : (fun x ↦ (euclidExtDeriv η Set.univ x) (stdBasis (d + 1))) = fun x ↦ ∑ i, g i x := funext fun x ↦ by
    unfold euclidExtDeriv
    rw [extDerivWithin_apply (hη.differentiable hne0 x).differentiableWithinAt uniqueDiffWithinAt_univ]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [fderivWithin_univ, zsmul_eq_mul]; push_cast; rfl
  rw [hpt, integral_finsetSum _ (fun i _ ↦ hg_int i)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let e := (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j).comp
      (PiLp.volume_preserving_ofLp (Fin (d + 1)))
  have he_lin : ∀ (u : Fin d → ℝ) (r : ℝ), e.symm (r, u) = e.symm (0, u) + r • stdBasis (d + 1) j := fun u r ↦ by
    ext k; simp only [stdBasis_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    change (j.insertNth (α := fun _ ↦ ℝ) r u) k = (j.insertNth (α := fun _ ↦ ℝ) 0 u) k + r * if k = j then 1 else 0
    by_cases hkj : k = j
    · subst hkj; simp
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj; simp [Fin.succAbove_ne]
  have hinner : ∀ u : Fin d → ℝ, ∫ s : ℝ, g j (e.symm (s, u)) = 0 := fun u ↦ by
    have hγ_eq : (fun r ↦ e.symm (r, u)) = fun r ↦ e.symm (0, u) + r • stdBasis (d + 1) j := funext (he_lin u)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ e.symm (r, u)) (stdBasis (d + 1) j) s := fun s ↦ by
      rw [hγ_eq]; simpa using ((hasDerivAt_id s).smul_const (stdBasis (d + 1) j)).const_add (e.symm (0, u))
    have hf_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (-1 : ℝ) ^ (j : ℕ) * η (e.symm (r, u)) (j.removeNth (stdBasis (d + 1))))
        (g j (e.symm (s, u))) s := fun s ↦ by
      have h1 : HasFDerivAt (fun q ↦ η q (j.removeNth (stdBasis (d + 1))))
          (fderiv ℝ (fun q ↦ η q (j.removeNth (stdBasis (d + 1)))) (e.symm (s, u))) (e.symm (s, u)) :=
        ((ContinuousAlternatingMap.apply ℝ _ ℝ (j.removeNth (stdBasis (d + 1)))).differentiableAt.comp
          (e.symm (s, u)) (hη.differentiable hne0 (e.symm (s, u)))).hasFDerivAt
      exact (h1.comp_hasDerivAt s (hγ_deriv s)).const_mul ((-1 : ℝ) ^ (j : ℕ))
    have hcont_γ : Continuous (fun r : ℝ ↦ e.symm (r, u)) := by
      rw [hγ_eq]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hf_supp : ∀ s : ℝ, R ≤ |s| → (-1 : ℝ) ^ (j : ℕ) * η (e.symm (s, u)) (j.removeNth (stdBasis (d + 1))) = 0 := fun s hs ↦ by
      have hj_eq : (e.symm (s, u)).ofLp j = s := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j s u
      have h1 : |s| ≤ ‖e.symm (s, u)‖ := by have hle := PiLp.norm_apply_le (e.symm (s, u)) j; rwa [hj_eq, Real.norm_eq_abs] at hle
      simp [hbox (e.symm (s, u)) (by linarith)]
    exact integral_deriv_eq_zero_of_support hR_pos hf_deriv ((hg_cont j).comp hcont_γ) hf_supp
  have hcomp := hmp.integral_comp' (fun z : ℝ × (Fin d → ℝ) ↦ g j (e.symm z))
  simp only [MeasurableEquiv.symm_apply_apply] at hcomp
  have hint_slice : Integrable (fun z : ℝ × (Fin d → ℝ) ↦ g j (e.symm z)) volume :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hg_int j)
  rw [hcomp, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]; simp [hinner]

/-- Closed-manifold Stokes' theorem: every exact top-degree form integrates to `0` on a compact
oriented closed manifold. -/
theorem integralForm_extDeriv_closed {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]
    [CompactSpace M] [T2Space M]
    (O : OrientedAtlas (𝓡 (d + 1)) M) (η : DiffForm (𝓡 (d + 1)) M d) :
    integralForm (𝓡 (d + 1)) (stdBasis (d + 1)) O (extDeriv η) = 0 := by
  let I := 𝓡 (d + 1)
  let ρ := Classical.choose (exists_pou_subordinate I O)
  have hρ := Classical.choose_spec (exists_pou_subordinate I O)
  rw [smulFun_pou_sum I O ρ η, extDeriv_finset_sum, integralForm_finset_sum I (stdBasis (d + 1)) (isClosed_range_euclidean (d + 1))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let α := DiffForm.smulFun (ρ i) η
  let e := O.chart i; have he := O.mem_atlas i
  have hsupp_α : formTsupport I α ⊆ e.source := (formTsupport_smulFun_subset_tsupport I (ρ i) η).trans (hρ i)
  rw [integralForm_of_tsupport_subset_chart I (stdBasis (d + 1)) (isClosed_range_euclidean (d + 1)) O i (extDeriv α)
    ((formTsupport_extDeriv_subset α).trans hsupp_α)]
  let ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ :=
    fun y ↦ if y ∈ e.target then formInChart I α e y else 0
  let K : Set (EuclideanSpace ℝ (Fin (d + 1))) := e '' formTsupport I α
  have hK_comp : IsCompact K := (isClosed_formTsupport I α).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp_α)
  have hK_sub : K ⊆ e.target := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hsupp_α hx)
  have hψ_supp : ∀ y ∉ K, ψ y = 0 := fun y hyK ↦ by
    dsimp only [ψ]; split_ifs with ht
    · have hnot : e.symm y ∉ formTsupport I α := fun hmem ↦ hyK ⟨e.symm y, hmem, e.right_inv ht⟩
      change (α (e.symm y)).compContinuousLinearMap _ = 0; rw [eq_zero_of_notMem_formTsupport I hnot]; ext v; rfl
    · rfl
  have he_tgt : (e.extend I).target = e.target := by ext y; simp [I]
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases ht : y ∈ e.target
    · have hev : ψ =ᶠ[𝓝 y] formInChart I α e := by filter_upwards [e.open_target.mem_nhds ht] with z hz; simp [ψ, hz]
      exact ((α.smooth_in_chart e he y (he_tgt ▸ ht)).contDiffAt (he_tgt ▸ e.open_target.mem_nhds ht)).congr_of_eventuallyEq hev
    · have hyK : y ∉ K := fun h ↦ ht (hK_sub h)
      have hev : ψ =ᶠ[𝓝 y] fun _ ↦ 0 := by filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz; exact hψ_supp z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hrg : Set.range I = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
  have hd_on : ∀ y ∈ e.target, euclidExtDeriv ψ Set.univ y = formInChart I (extDeriv α) e y := fun y ht ↦ by
    have hev : ψ =ᶠ[𝓝 y] formInChart I α e := by filter_upwards [e.open_target.mem_nhds ht] with z hz; simp [ψ, hz]
    rw [formInChart_extDeriv α (subset_maximalAtlas he) (he_tgt ▸ ht), hrg]
    unfold euclidExtDeriv; exact (hev.filter_mono nhdsWithin_le_nhds).extDerivWithin_eq_of_mem trivial
  have hd_off : ∀ y ∉ e.target, euclidExtDeriv ψ Set.univ y = 0 := fun y ht ↦ by
    have hyK : y ∉ K := fun h ↦ ht (hK_sub h)
    have hev : ψ =ᶠ[𝓝 y] fun _ ↦ 0 := by filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz; exact hψ_supp z hz
    have hfd0 : fderivWithin ℝ ψ Set.univ y = 0 := by
      rw [fderivWithin_univ]; exact ((hasFDerivAt_const _ y).congr_of_eventuallyEq hev).fderiv
    ext w; simp [euclidExtDeriv, extDerivWithin, hfd0, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change ((O.sign i : ℤ) : ℝ) * ∫ y in (e.extend I).target, (formInChart I (extDeriv α) e y) (stdBasis (d + 1)) = 0
  rw [he_tgt, setIntegral_congr_fun e.open_target.measurableSet (fun y hy ↦ (congrArg (· (stdBasis (d + 1))) (hd_on y hy)).symm),
    ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet (subset_univ _)
      (Filter.Eventually.of_forall fun y hy ↦ by rw [hd_off y hy.2]; rfl),
    setIntegral_univ, euclidSpace_stokes_zero ψ hψ_smooth ⟨K, hK_comp, hψ_supp⟩, mul_zero]

/-- Any closed top-degree form on a compact oriented closed manifold with nonzero integral defines
a nonzero class in top de Rham cohomology. -/
theorem deRhamMk_ne_zero_of_integral_ne_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]
    [CompactSpace M] [T2Space M]
    (O : OrientedAtlas (𝓡 (d + 1)) M) (η : DiffForm (𝓡 (d + 1)) M (d + 1))
    (hη : extDeriv η = 0) (hint : integralForm (𝓡 (d + 1)) (stdBasis (d + 1)) O η ≠ 0) :
    deRhamMk (𝓡 (d + 1)) M η hη ≠ 0 := by
  intro h0
  rw [deRhamMk, Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map] at h0
  rcases h0 with ⟨γ, _, hγ⟩
  have hγ' : extDeriv γ = η := congrArg Subtype.val hγ
  apply hint; rw [← hγ']; exact integralForm_extDeriv_closed O γ

end BundledAndClosed

end SymmetryPhysics.Topology.GeometricBordism
