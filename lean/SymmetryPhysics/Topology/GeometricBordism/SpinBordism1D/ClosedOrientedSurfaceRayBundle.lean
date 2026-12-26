/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryManifold
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.OrientedBundleSWVanishing
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.WuTheoremTangentBundle
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralGLSign
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameBundle
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedSurfaceGlue
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedSurfaceOps
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedClosedDiskTwo

/-!
# Closed Oriented Surfaces: Tangent Orientation, `w_2 = 0`, and Ray-Bundle Injectivity

For any closed oriented smooth 2-manifold `S : OrientedSmoothManifold2.{0}` with empty boundary
`hbdy : J2.boundary S.W = ∅`, this module:

1. Equips the type synonym `ClosedSurface2 S hbdy` with a smooth boundaryless `ChartedSpace ℝ²`
   and `IsManifold (𝓡 2) ∞` structure whose atlas consists of the oriented charts of `S` composed
   with `h2OpenToR2`.
2. Constructs the induced integral orientation `closedSurface2_orientation` on
   `TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)` using `linearEquiv_action_intStdThomClass`.
3. Deduces `bundleSWClass_two_tangent_eq_zero_of_closed_oriented_surface`: `w_2(TS) = 0`
   unconditionally from `bundleSWClass_one_eq_zero_of_oriented` (`w_1 = 0`) and Wu's theorem
   (`WuTheorem.wu_theorem_tangentBundle`).
4. Constructs the canonical continuous metric-free ray projection
   `tangentToRayBundle : (TS \ 0) → UnitTangentBundle2 S.W` over `id_S` and deduces
   `unitTangentBundle2_baseProj_injective`: the pullback
   `baseProj^* : H^2(S; 𝔽₂) → H^2(UnitTangentBundle2 S; 𝔽₂)` is injective.
5. Supplies a concrete non-vacuous sanity check on the glued 2-sphere `D² ∪_{S¹} D²`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.GeometricBordism.WuTheorem
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Open Half-Space to `ℝ²` Equivalence and Boundaryless Charts -/

/-- Open partial homeomorphism `{p : H2 | 0 < p.2.1 0} ⇀ {v : ℝ² | 0 < v 1}` via `e2ToR2 ∘ J2`. -/
def h2OpenToR2 : OpenPartialHomeomorph H2 (EuclideanSpace ℝ (Fin 2)) where
  toFun p := e2ToR2 (J2 p)
  invFun v := J2.symm (e2ToR2.symm v)
  source := Set.ofPred fun p : H2 => 0 < p.2.1 0
  target := Set.ofPred fun v : EuclideanSpace ℝ (Fin 2) => 0 < v 1
  map_source' p hp := by
    change 0 < (e2ToR2 (J2 p)) 1; exact hp
  map_target' v hv := by
    have hmem : e2ToR2.symm v ∈ Set.range J2 := by
      rw [show Set.range J2 = halfPosSet 1 from rfl, mem_halfPosSet_iff]
      exact le_of_lt hv
    have hinv : J2 (J2.symm (e2ToR2.symm v)) = e2ToR2.symm v := J2.right_inv hmem
    change 0 < (J2 (J2.symm (e2ToR2.symm v))).2 0; rw [hinv]; exact hv
  left_inv' p _ := by rw [e2ToR2.symm_apply_apply]; exact J2.left_inv p
  right_inv' v hv := by
    have hmem : e2ToR2.symm v ∈ Set.range J2 := by
      rw [show Set.range J2 = halfPosSet 1 from rfl, mem_halfPosSet_iff]
      exact le_of_lt hv
    change e2ToR2 (J2 (J2.symm (e2ToR2.symm v))) = v
    rw [J2.right_inv hmem, e2ToR2.apply_symm_apply]
  open_source := isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp continuous_snd))
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  continuousOn_toFun := (e2ToR2.continuous.comp J2.continuous).continuousOn
  continuousOn_invFun := (J2.continuous_symm.comp e2ToR2.symm.continuous).continuousOn

lemma range_J2_mem_nhds_of_pos {x : E2} (hx : 0 < x.2 0) : Set.range J2 ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds]
  exact (mem_interior_halfPosSet_iff x).mpr hx

lemma chart_snd_pos_of_boundary_empty {W : Type*} [TopologicalSpace W] [ChartedSpace H2 W]
    [IsManifold J2 ∞ W] (hbdy : J2.boundary W = ∅)
    {e : OpenPartialHomeomorph W H2} (he : e ∈ IsManifold.maximalAtlas J2 ∞ W)
    {w : W} (hw : w ∈ e.source) : 0 < (e w).2.1 0 := by
  have hintW : J2.IsInteriorPoint w := by
    rw [J2.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h; exact Set.eq_empty_iff_forall_notMem.mp hbdy w h
  have he_md : MDifferentiableAt J2 J2 e w :=
    (contMDiffOn_of_mem_maximalAtlas he |>.contMDiffAt (e.open_source.mem_nhds hw)).mdifferentiableAt (by simp)
  have hes_md : MDifferentiableAt J2 J2 e.symm (e w) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he |>.contMDiffAt
      (e.open_target.mem_nhds (e.map_source hw))).mdifferentiableAt (by simp)
  have hcomp : e ∘ e.symm =ᶠ[𝓝 (e w)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hw)] with y hy
    exact e.right_inv hy
  have hmf : (mfderiv J2 J2 e w).comp (mfderiv J2 J2 e.symm (e w)) = ContinuousLinearMap.id ℝ E2 := by
    have h1 := mfderiv_comp (e w) (by rwa [e.left_inv hw]) hes_md
    rw [e.left_inv hw] at h1
    rw [← h1, hcomp.mfderiv_eq, mfderiv_id]; rfl
  have hsurj : Function.Surjective (mfderiv J2 J2 e w) := fun v =>
    ⟨mfderiv J2 J2 e.symm (e w) v, DFunLike.congr_fun hmf v⟩
  have hintH : J2.IsInteriorPoint (e w) := he_md.isInteriorPoint_of_surjective_mfderiv hsurj hintW
  exact (mem_interior_halfPosSet_iff (J2 (e w))).mp hintH

/-- Type synonym carrying the boundaryless `ℝ²`-charted smooth manifold structure of a closed
oriented smooth 2-manifold `S`. -/
def ClosedSurface2 (S : OrientedSmoothManifold2.{0}) (_ : J2.boundary S.W = ∅) : Type := S.W

namespace ClosedSurface2

variable (S : OrientedSmoothManifold2.{0}) (hbdy : J2.boundary S.W = ∅)

instance instTopologicalSpace : TopologicalSpace (ClosedSurface2 S hbdy) := S.topSpace
instance instT2Space : T2Space (ClosedSurface2 S hbdy) := S.t2Space
instance instCompactSpace : CompactSpace (ClosedSurface2 S hbdy) := S.compactSpace

/-- Oriented `H2`-chart chosen at `w : S.W`. -/
def orientChartAt (w : S.W) : OpenPartialHomeomorph S.W H2 :=
  Classical.choose (S.orientAtlas_cover w)

lemma orientChartAt_mem (w : S.W) : orientChartAt S w ∈ S.orientAtlas :=
  (Classical.choose_spec (S.orientAtlas_cover w)).1

lemma mem_orientChartAt_source (w : S.W) : w ∈ (orientChartAt S w).source :=
  (Classical.choose_spec (S.orientAtlas_cover w)).2

/-- Promote any chart `e : OpenPartialHomeomorph S.W H2` to a boundaryless `ℝ²`-chart. -/
def closedChart (e : OpenPartialHomeomorph S.W H2) :
    OpenPartialHomeomorph (ClosedSurface2 S hbdy) (EuclideanSpace ℝ (Fin 2)) :=
  e.trans h2OpenToR2

lemma closedChart_source {e : OpenPartialHomeomorph S.W H2}
    (he : e ∈ IsManifold.maximalAtlas J2 ∞ S.W) :
    (closedChart S hbdy e).source = e.source := by
  ext w; simp only [closedChart, OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => h.1, fun hw => ⟨hw, chart_snd_pos_of_boundary_empty hbdy he hw⟩⟩

/-- Boundaryless `ChartedSpace (EuclideanSpace ℝ (Fin 2))` built from `S.orientAtlas`. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ClosedSurface2 S hbdy) where
  atlas := closedChart S hbdy '' S.orientAtlas
  chartAt w := closedChart S hbdy (orientChartAt S w)
  mem_chart_source w := by
    rw [closedChart_source S hbdy (S.orientAtlas_subset (orientChartAt_mem S w))]
    exact mem_orientChartAt_source S w
  chart_mem_atlas w := ⟨orientChartAt S w, orientChartAt_mem S w, rfl⟩

lemma chartChange_contDiffOn {e₁ e₂ : OpenPartialHomeomorph S.W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ S.W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ S.W) :
    ContDiffOn ℝ ∞ ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂))
      ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂)).source := by
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ J2 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂
  have hcd : ContDiffOn ℝ ∞ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm)
      (J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ Set.range J2) := hmem.1
  have heq : Set.EqOn ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂))
      (fun v => e2ToR2 ((J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (e2ToR2.symm v)))
      ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂)).source := by
    intro v hv; rfl
  refine (e2ToR2.contDiff.comp_contDiffOn (hcd.comp e2ToR2.symm.contDiff.contDiffOn fun v hv => ?_)).congr heq
  have hv1 : v ∈ (closedChart S hbdy e₁).target := hv.1
  have hvpos : 0 < v 1 := hv1.1
  have hmemJ : e2ToR2.symm v ∈ Set.range J2 := by
    rw [show Set.range J2 = halfPosSet 1 from rfl, mem_halfPosSet_iff]; exact le_of_lt hvpos
  have hsrc : J2.symm (e2ToR2.symm v) ∈ (e₁.symm.trans e₂).source :=
    ⟨hv1.2, by
      have hv2 : (closedChart S hbdy e₁).symm v ∈ (closedChart S hbdy e₂).source := hv.2
      rw [closedChart_source S hbdy he₂] at hv2; exact hv2⟩
  exact ⟨hsrc, hmemJ⟩

instance instIsManifold : IsManifold (𝓡 2) ∞ (ClosedSurface2 S hbdy) := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ (ClosedSurface2 S hbdy) ?_
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have h := chartChange_contDiffOn S hbdy (S.orientAtlas_subset he₁) (S.orientAtlas_subset he₂)
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def] using h

lemma fderiv_closedChart_trans {e₁ e₂ : OpenPartialHomeomorph S.W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ S.W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ S.W)
    {w : S.W} (hw₁ : w ∈ e₁.source) (hw₂ : w ∈ e₂.source) :
    fderiv ℝ ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂)) (closedChart S hbdy e₁ w) =
      e2ToR2.toContinuousLinearMap.comp
        ((fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (Set.range J2) (J2 (e₁ w))).comp
          e2ToR2.symm.toContinuousLinearMap) := by
  have hpos : 0 < (J2 (e₁ w)).2 0 := chart_snd_pos_of_boundary_empty hbdy he₁ hw₁
  have hnhdsJ : Set.range J2 ∈ 𝓝 (J2 (e₁ w)) := range_J2_mem_nhds_of_pos hpos
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ J2 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂
  have hsrc_open : IsOpen (J2.symm ⁻¹' (e₁.symm.trans e₂).source) :=
    (e₁.symm.trans e₂).open_source.preimage J2.continuous_symm
  have hsrc_mem : J2 (e₁ w) ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source := by
    change J2.symm (J2 (e₁ w)) ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source
    rw [J2.left_inv]; exact ⟨e₁.map_source hw₁, by simpa [e₁.left_inv hw₁] using hw₂⟩
  have hdiffJ : DifferentiableAt ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (J2 (e₁ w)) :=
    (hmem.1 (J2 (e₁ w)) ⟨hsrc_mem, ⟨e₁ w, rfl⟩⟩).differentiableWithinAt (by simp) |>.differentiableAt
      (Filter.inter_mem (hsrc_open.mem_nhds hsrc_mem) hnhdsJ)
  have hf_eq : ((closedChart S hbdy e₁).symm.trans (closedChart S hbdy e₂)) =
      fun v => e2ToR2 ((J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (e2ToR2.symm v)) := funext fun _ => rfl
  rw [hf_eq, fderivWithin_of_mem_nhds hnhdsJ]
  have h1 : HasFDerivAt (fun v => e2ToR2 ((J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (e2ToR2.symm v)))
      (e2ToR2.toContinuousLinearMap.comp
        ((fderiv ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (J2 (e₁ w))).comp e2ToR2.symm.toContinuousLinearMap))
      (closedChart S hbdy e₁ w) := by
    have hbase : e2ToR2.symm (closedChart S hbdy e₁ w) = J2 (e₁ w) := e2ToR2.symm_apply_apply _
    exact (e2ToR2.hasFDerivAt.comp _ (by rw [hbase]; exact hdiffJ.hasFDerivAt)).comp _ e2ToR2.symm.hasFDerivAt
  exact h1.fderiv

/-! ### 2. Integral Orientation on `T(ClosedSurface2 S hbdy)` and `w_2 = 0` -/

private lemma det_eucEquivFin_conj_e2ToR2 (L : E2 →L[ℝ] E2) :
    let eR2 : (Fin 2 → ℝ) ≃ₗ[ℝ] E2 :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).trans e2ToR2.symm.toLinearEquiv
    (LinearMap.toMatrix' ((eR2.symm.toLinearMap.comp L.toLinearMap).comp eR2.toLinearMap)).det = det2 L := by
  intro eR2
  rw [Matrix.det_fin_two]
  have he0 : eR2 (Pi.single 0 1) = (EuclideanSpace.single 0 1, 0) :=
    Prod.ext (by ext i; fin_cases i; simp [eR2, e2ToR2, EuclideanSpace.single])
      (by ext i; fin_cases i; simp [eR2, e2ToR2])
  have he1 : eR2 (Pi.single 1 1) = (0, EuclideanSpace.single 0 1) :=
    Prod.ext (by ext i; fin_cases i; simp [eR2, e2ToR2])
      (by ext i; fin_cases i; simp [eR2, e2ToR2, EuclideanSpace.single])
  have hcol : ∀ (i j : Fin 2),
      LinearMap.toMatrix' ((eR2.symm.toLinearMap.comp L.toLinearMap).comp eR2.toLinearMap) i j =
        (eR2.symm (L (eR2 (Pi.single j 1)))) i := fun i j => by
    simp [LinearMap.toMatrix'_apply]
  rw [hcol 0 0, hcol 1 1, hcol 0 1, hcol 1 0, he0, he1]; rfl

/-- Integral orientation on the tangent bundle `TangentSpace (𝓡 2)` of a closed oriented surface. -/
def tangentOrientation :
    OrientedVectorBundle 2 (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)) where
  ori w := intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 2)
    ⟨eucEquivFin 2, (eucEquivFin 2).continuous⟩ (fun v hv => (eucEquivFin_nonzero 2 v).mp hv) 2 (intStdThomClass 2)
  local_compat w₀ := by
    let F := EuclideanSpace ℝ (Fin 2)
    let M := ClosedSurface2 S hbdy
    let t := trivializationAt F (TangentSpace (𝓡 2) (M := M)) w₀
    refine ⟨t, inferInstance, 1, mem_baseSet_trivializationAt F (TangentSpace (𝓡 2)) w₀, Or.inl rfl, fun w hw => ?_⟩
    rw [one_zsmul]
    let w' : S.W := w
    let e_w := orientChartAt S w'
    let e_0 := orientChartAt S w₀
    have hw_e0 : w' ∈ e_0.source := by
      have hsrc : w ∈ (closedChart S hbdy e_0).source := hw
      rwa [closedChart_source S hbdy (S.orientAtlas_subset (orientChartAt_mem S w₀))] at hsrc
    let L : E2 →L[ℝ] E2 :=
      fderivWithin ℝ (J2 ∘ (e_w.symm.trans e_0) ∘ J2.symm) (Set.range J2) (J2 (e_w w'))
    have hLpos : 0 < det2 L := by
      refine S.orientAtlas_pos e_w (orientChartAt_mem S w') e_0 (orientChartAt_mem S w₀) (J2 (e_w w')) ⟨?_, ⟨e_w w', rfl⟩⟩
      change J2.symm (J2 (e_w w')) ∈ e_w.target ∩ e_w.symm ⁻¹' e_0.source
      rw [J2.left_inv]
      exact ⟨e_w.map_source (mem_orientChartAt_source S w'), by simpa [e_w.left_inv (mem_orientChartAt_source S w')] using hw_e0⟩
    have htriv_eq : ∀ v : TangentSpace (𝓡 2) (M := M) w,
        (t (Bundle.TotalSpace.mk' F w v)).2 = e2ToR2 (L (e2ToR2.symm v)) := fun v => by
      have hcoord : (t (Bundle.TotalSpace.mk' F w v)).2 =
          fderiv ℝ ((closedChart S hbdy e_w).symm.trans (closedChart S hbdy e_0)) (closedChart S hbdy e_w w') v := by
        change (tangentBundleCore (𝓡 2) M).coordChange (achart F w) (achart F w₀) w v = _
        simp only [tangentBundleCore, Function.comp_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]; rfl
      rw [hcoord, fderiv_closedChart_trans S hbdy (S.orientAtlas_subset (orientChartAt_mem S w'))
        (S.orientAtlas_subset (orientChartAt_mem S w₀)) (mem_orientChartAt_source S w') hw_e0]
      rfl
    let φL : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).trans <|
        ((t.linearEquivAt ℝ w hw).trans (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv)
    have hφL_eq : ∀ v : Fin 2 → ℝ,
        φL v = ((EuclideanSpace.equiv (Fin 2) ℝ) (e2ToR2 (L (e2ToR2.symm ((EuclideanSpace.equiv (Fin 2) ℝ).symm v))))) := fun v => by
      let v' : TangentSpace (𝓡 2) (M := M) w := (EuclideanSpace.equiv (Fin 2) ℝ).symm v
      have h1 : (t.linearEquivAt ℝ w hw) v' = (t (Bundle.TotalSpace.mk' F w v')).2 :=
        t.linearEquivAt_apply (R := ℝ) w hw v'
      exact congrArg (EuclideanSpace.equiv (Fin 2) ℝ) (h1.trans (htriv_eq v'))
    have hdet_pos : 0 < (LinearMap.toMatrix' (φL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det := by
      have hmat : (φL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
          ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).trans e2ToR2.symm.toLinearEquiv).symm.toLinearMap.comp
            L.toLinearMap).comp
            (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).trans e2ToR2.symm.toLinearEquiv).toLinearMap :=
        LinearMap.ext hφL_eq
      rw [hmat, det_eucEquivFin_conj_e2ToR2 L]; exact hLpos
    have hact := linearEquiv_action_intStdThomClass φL
    simp only [intMatSign, if_pos hdet_pos, one_zsmul] at hact
    let Mφ := LinearMap.toMatrix' (φL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    let fφ : C(Fin 2 → ℝ, Fin 2 → ℝ) :=
      ⟨φL, (matMulVecCont Mφ).continuous.congr fun v =>
        congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' (φL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) v⟩
    have hfφ_nz : Set.MapsTo fφ (finNonzero 2) (finNonzero 2) := fun v hv h0 =>
      hv (φL.injective (h0.trans (map_zero φL).symm))
    have hcomp_eq : intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 2)
        ⟨fun v => eucEquivFin 2 (t (Bundle.TotalSpace.mk' F w v)).2,
          (eucEquivFin 2).continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
            (FiberBundle.continuous_totalSpaceMk F (TangentSpace (𝓡 2) (M := M)) w)
            (fun _ => by rw [t.mem_source]; exact hw))⟩
        (fun v hv => by
          change eucEquivFin 2 (t (Bundle.TotalSpace.mk' F w v)).2 ≠ 0
          rw [← eucEquivFin_nonzero 2, ← t.linearEquivAt_apply (R := ℝ) w hw v]
          exact (t.linearEquivAt ℝ w hw).map_ne_zero_iff.mpr hv) 2 (intStdThomClass 2) =
        intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero 2)
          ⟨eucEquivFin 2, (eucEquivFin 2).continuous⟩ (fun v hv => (eucEquivFin_nonzero 2 v).mp hv) 2
          (intTopRelCohomologyMap fφ hfφ_nz 2 (intStdThomClass 2)) :=
      Quotient.inductionOn' (intStdThomClass 2) fun α =>
        congrArg (intRelCohomologyMk _ _ 2) (Subtype.ext (funext fun σ =>
          congrArg α.1 (((TopCat.of (Fin 2 → ℝ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun s => by
            change eucEquivFin 2 (t (Bundle.TotalSpace.mk' F w _)).2 = φL (eucEquivFin 2 _)
            rw [htriv_eq, hφL_eq]; rfl))))
    exact (hcomp_eq.trans (congrArg _ hact)).symm

/-- Every closed oriented smooth 2-manifold has vanishing second tangent Stiefel–Whitney class
`w_2(TS) = 0`. -/
theorem bundleSWClass_two_tangent_eq_zero :
    bundleSWClass 2 (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)) 2 = 0 := by
  let M := ClosedSurface2 S hbdy
  have hw1 : bundleSWClass 2 (TangentSpace (𝓡 2) (M := M)) 1 = 0 :=
    bundleSWClass_one_eq_zero_of_oriented (by omega) (tangentOrientation S hbdy)
  have hsw1 : swClass 2 M 1 = 0 := by
    rw [← wu_theorem_tangentBundle 2 M 1, hw1, map_zero]
  have hv1 : wuClass 2 M 1 = 0 := by
    rw [swClass, swClassOfDuality, Fin.sum_univ_two] at hsw1
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, topSq_zero,
      topSq_of_gt (TopCat.of M) (by decide : 0 < 1), map_zero, add_zero] at hsw1
    exact hsw1
  have hv2 : wuClass 2 M 2 = 0 := wuClassOfDuality_of_two_mul_gt _ _ _ _ _ (by omega : 2 < 2 * 2)
  have hsw2 : swClass 2 M 2 = 0 := by
    unfold wuClass at hv1 hv2
    rw [swClass, swClassOfDuality, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, hv2, hv1,
      topSq_of_gt (TopCat.of M) (by decide : 0 < 2), map_zero, add_zero]
  apply (topCohomologyEquivSingular M 2).injective
  rw [wu_theorem_tangentBundle 2 M 2, hsw2, map_zero]

/-! ### 3. Metric-Free Ray Projection `TS \ 0 → UnitTangentBundle2 S` and `baseProj^*` Injectivity -/

include hbdy in
private lemma fderiv_chart_comp_eq {e₁ e₂ e₃ : OpenPartialHomeomorph S.W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ S.W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ S.W)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas J2 ∞ S.W) {w : S.W}
    (hw₁ : w ∈ e₁.source) (hw₂ : w ∈ e₂.source) (hw₃ : w ∈ e₃.source) :
    (fderivWithin ℝ (J2 ∘ (e₂.symm.trans e₃) ∘ J2.symm) (Set.range J2) (J2 (e₂ w))).comp
      (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (Set.range J2) (J2 (e₁ w))) =
    fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₃) ∘ J2.symm) (Set.range J2) (J2 (e₁ w)) := by
  have h12 : DifferentiableAt ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (J2 (e₁ w)) := by
    have hmem := StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂
    have hsrc_mem : J2 (e₁ w) ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source := by
      change J2.symm (J2 (e₁ w)) ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source
      rw [J2.left_inv]; exact ⟨e₁.map_source hw₁, by simpa [e₁.left_inv hw₁] using hw₂⟩
    exact (hmem.1 (J2 (e₁ w)) ⟨hsrc_mem, ⟨e₁ w, rfl⟩⟩).differentiableWithinAt (by simp) |>.differentiableAt
      (Filter.inter_mem (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hsrc_mem)
        (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₁ hw₁)))
  have h23 : DifferentiableAt ℝ (J2 ∘ (e₂.symm.trans e₃) ∘ J2.symm) (J2 (e₂ w)) := by
    have hmem := StructureGroupoid.compatible_of_mem_maximalAtlas he₂ he₃
    have hsrc_mem : J2 (e₂ w) ∈ J2.symm ⁻¹' (e₂.symm.trans e₃).source := by
      change J2.symm (J2 (e₂ w)) ∈ e₂.target ∩ e₂.symm ⁻¹' e₃.source
      rw [J2.left_inv]; exact ⟨e₂.map_source hw₂, by simpa [e₂.left_inv hw₂] using hw₃⟩
    exact (hmem.1 (J2 (e₂ w)) ⟨hsrc_mem, ⟨e₂ w, rfl⟩⟩).differentiableWithinAt (by simp) |>.differentiableAt
      (Filter.inter_mem (((e₂.symm.trans e₃).open_source.preimage J2.continuous_symm).mem_nhds hsrc_mem)
        (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₂ hw₂)))
  have hval : (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (J2 (e₁ w)) = J2 (e₂ w) := by
    change J2 (e₂ (e₁.symm (J2.symm (J2 (e₁ w))))) = J2 (e₂ w)
    rw [J2.left_inv, e₁.left_inv hw₁]
  have hgerm : ((J2 ∘ (e₂.symm.trans e₃) ∘ J2.symm) ∘ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm)) =ᶠ[𝓝 (J2 (e₁ w))]
      (J2 ∘ (e₁.symm.trans e₃) ∘ J2.symm) := by
    have hopen : IsOpen (J2.symm ⁻¹' (e₁.symm.trans e₂).source) :=
      (e₁.symm.trans e₂).open_source.preimage J2.continuous_symm
    have hmem12 : J2 (e₁ w) ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source := by
      change J2.symm (J2 (e₁ w)) ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source
      rw [J2.left_inv]; exact ⟨e₁.map_source hw₁, by simpa [e₁.left_inv hw₁] using hw₂⟩
    filter_upwards [hopen.mem_nhds hmem12] with x hx
    have hx2 : e₁.symm (J2.symm x) ∈ e₂.source := hx.2
    change J2 (e₃ (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm x))))))) = J2 (e₃ (e₁.symm (J2.symm x)))
    rw [J2.left_inv, e₂.left_inv hx2]
  rw [fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₂ hw₂)),
    fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₁ hw₁)),
    fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₁ hw₁))]
  rw [← hgerm.fderiv_eq, fderiv_comp (J2 (e₁ w)) (by rwa [hval]) h12, hval]

include hbdy in
private lemma fderiv_chart_ne_zero {e₁ e₂ : OpenPartialHomeomorph S.W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ S.W) (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ S.W)
    {w : S.W} (hw₁ : w ∈ e₁.source) (hw₂ : w ∈ e₂.source) {v : E2} (hv : v ≠ 0) :
    fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (Set.range J2) (J2 (e₁ w)) v ≠ 0 := by
  intro h0
  have hcomp := fderiv_chart_comp_eq S hbdy he₁ he₂ he₁ hw₁ hw₂ hw₁
  have hid : fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₁) ∘ J2.symm) (Set.range J2) (J2 (e₁ w)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₁ hw₁))]
    have hgerm : (J2 ∘ (e₁.symm.trans e₁) ∘ J2.symm) =ᶠ[𝓝 (J2 (e₁ w))] id := by
      have hopen : IsOpen (J2.symm ⁻¹' e₁.target) := e₁.open_target.preimage J2.continuous_symm
      have hmem : J2 (e₁ w) ∈ J2.symm ⁻¹' e₁.target := by
        change J2.symm (J2 (e₁ w)) ∈ e₁.target; rw [J2.left_inv]; exact e₁.map_source hw₁
      filter_upwards [Filter.inter_mem (hopen.mem_nhds hmem)
        (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₁ hw₁))] with x hx
      change J2 (e₁ (e₁.symm (J2.symm x))) = x
      rw [e₁.right_inv hx.1, J2.right_inv hx.2]
    rw [hgerm.fderiv_eq, fderiv_id]
  have h1 := DFunLike.congr_fun (hcomp.trans hid) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [h0, map_zero] at h1
  exact hv h1.symm

/-- Canonical continuous ray projection `(TS \ 0) → UnitTangentBundle2 S.W` commuting with
base projection. -/
def tangentToRayBundle :
    C(↥(nonzeroSet (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy))),
      UnitTangentBundle2 S.W) where
  toFun p :=
    let w : S.W := p.1.1
    let v : EuclideanSpace ℝ (Fin 2) := p.1.2
    let e_w := orientChartAt S w
    ⟨w, normalizeR2 (e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
      (Set.range J2) (J2 (e_w w)) (e2ToR2.symm v)))⟩
  continuous_toFun := by
    let F := EuclideanSpace ℝ (Fin 2)
    let M := ClosedSurface2 S hbdy
    rw [continuous_iff_continuousAt]; intro p₀
    let w₀ : S.W := p₀.1.1
    let k := achart H2 w₀
    let e₀ := orientChartAt S w₀
    let tT := trivializationAt F (TangentSpace (𝓡 2) (M := M)) w₀
    let tU := (unitTangentCore S.W).localTriv k
    have hbase : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) => p.1.1) p₀ :=
      ((FiberBundle.continuous_proj F (TangentSpace (𝓡 2) (M := M))).comp continuous_subtype_val).continuousAt
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨hbase, ?_⟩
    have hUopen : IsOpen (e₀.source ∩ k.1.source) := e₀.open_source.inter k.1.open_source
    have hw₀U : w₀ ∈ e₀.source ∩ k.1.source := ⟨mem_orientChartAt_source S w₀, mem_chart_source H2 w₀⟩
    have hmem : ∀ᶠ p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) in 𝓝 p₀, p.1.1 ∈ e₀.source ∩ k.1.source :=
      (hUopen.preimage ((FiberBundle.continuous_proj F (TangentSpace (𝓡 2) (M := M))).comp continuous_subtype_val)).mem_nhds hw₀U
    have he₀_max : e₀ ∈ IsManifold.maximalAtlas J2 ∞ S.W := S.orientAtlas_subset (orientChartAt_mem S w₀)
    have hk_max : k.1 ∈ IsManifold.maximalAtlas J2 ∞ S.W := IsManifold.subset_maximalAtlas k.2
    have hcd : ContDiffOn ℝ ∞ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm)
        (J2.symm ⁻¹' (e₀.symm.trans k.1).source ∩ Set.range J2) :=
      (StructureGroupoid.compatible_of_mem_maximalAtlas he₀_max hk_max).1
    have hD_cont : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) =>
        fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ p.1.1))) p₀ := by
      have hsrc_open : IsOpen (J2.symm ⁻¹' (e₀.symm.trans k.1).source) :=
        (e₀.symm.trans k.1).open_source.preimage J2.continuous_symm
      have hsrc_mem : J2 (e₀ w₀) ∈ J2.symm ⁻¹' (e₀.symm.trans k.1).source := by
        change J2.symm (J2 (e₀ w₀)) ∈ e₀.target ∩ e₀.symm ⁻¹' k.1.source
        rw [J2.left_inv]; exact ⟨e₀.map_source hw₀U.1, by simpa [e₀.left_inv hw₀U.1] using hw₀U.2⟩
      have hca : ContDiffAt ℝ ∞ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ w₀)) :=
        (hcd (J2 (e₀ w₀)) ⟨hsrc_mem, ⟨e₀ w₀, rfl⟩⟩).contDiffAt
          (Filter.inter_mem (hsrc_open.mem_nhds hsrc_mem)
            (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₀_max hw₀U.1)))
      have hfd_cont : ContinuousAt (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm)) (J2 (e₀ w₀)) :=
        hca.continuousAt_fderiv (by simp)
      have he₀_cont : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) => J2 (e₀ p.1.1)) p₀ :=
        J2.continuous.continuousAt.comp ((e₀.continuousOn_toFun.continuousAt (e₀.open_source.mem_nhds hw₀U.1)).comp hbase)
      exact hfd_cont.comp (f := fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) => J2 (e₀ p.1.1)) he₀_cont
    have htT_cont : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) => (tT p.1).2) p₀ :=
      (((FiberBundle.continuousAt_totalSpace (F := F) (E := TangentSpace (𝓡 2) (M := M)) id).mp
        continuousAt_id).2).comp continuous_subtype_val.continuousAt
    have hvec_cont : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) =>
        e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ p.1.1)) (e2ToR2.symm (tT p.1).2))) p₀ :=
      e2ToR2.continuous.continuousAt.comp (hD_cont.clm_apply (e2ToR2.symm.continuous.continuousAt.comp htT_cont))
    have hvec_nz : e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ w₀)) (e2ToR2.symm (tT p₀.1).2)) ≠ 0 := by
      have htT_nz : (tT p₀.1).2 ≠ 0 := by
        have hmem0 : p₀.1.1 ∈ tT.baseSet := mem_baseSet_trivializationAt F (TangentSpace (𝓡 2) (M := M)) p₀.1.1
        rw [← tT.linearEquivAt_apply (R := ℝ) p₀.1.1 hmem0 p₀.1.2]
        exact (tT.linearEquivAt ℝ p₀.1.1 hmem0).map_ne_zero_iff.mpr p₀.2
      rw [← fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₀_max hw₀U.1))]
      intro h0
      exact fderiv_chart_ne_zero S hbdy he₀_max hk_max hw₀U.1 hw₀U.2
        (fun h => htT_nz (e2ToR2.symm.injective (h.trans (map_zero e2ToR2.symm).symm)))
        (e2ToR2.injective (h0.trans (map_zero e2ToR2).symm))
    have hnorm_cont : ContinuousAt (fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) =>
        normalizeR2 (e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ p.1.1)) (e2ToR2.symm (tT p.1).2)))) p₀ :=
      (contMDiffOn_normalizeR2.continuousOn.continuousAt (isOpen_ne.mem_nhds hvec_nz)).comp
        (f := fun p : ↥(nonzeroSet F (TangentSpace (𝓡 2) (M := M))) =>
          e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ p.1.1)) (e2ToR2.symm (tT p.1).2))) hvec_cont
    refine hnorm_cont.congr ?_
    filter_upwards [hmem] with p ⟨hpe₀, hpk⟩
    let w : S.W := p.1.1
    let e_w := orientChartAt S w
    have hew_max : e_w ∈ IsManifold.maximalAtlas J2 ∞ S.W := S.orientAtlas_subset (orientChartAt_mem S w)
    have hcw_max : chartAt H2 w ∈ IsManifold.maximalAtlas J2 ∞ S.W := IsManifold.subset_maximalAtlas (chart_mem_atlas H2 w)
    have htT_val : (tT p.1).2 = e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans e₀) ∘ J2.symm)
        (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2)) := by
      have hcoord : (tT p.1).2 =
          fderiv ℝ ((closedChart S hbdy e_w).symm.trans (closedChart S hbdy e₀)) (closedChart S hbdy e_w w) p.1.2 := by
        change (tangentBundleCore (𝓡 2) M).coordChange (achart F p.1.1) (achart F w₀) p.1.1 p.1.2 = _
        simp only [tangentBundleCore, Function.comp_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]; rfl
      rw [hcoord, fderiv_closedChart_trans S hbdy hew_max he₀_max (mem_orientChartAt_source S w) hpe₀]; rfl
    have hD1_nz : fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
        (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2) ≠ 0 :=
      fderiv_chart_ne_zero S hbdy hew_max hcw_max (mem_orientChartAt_source S w) (mem_chart_source H2 w)
        (fun h => p.2 (e2ToR2.symm.injective (h.trans (map_zero e2ToR2.symm).symm)))
    have hnorm_eq : (e2ToR2.symm (normalizeR2 (e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
        (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2)))).1) =
        ‖e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
          (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2))‖⁻¹ •
          fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
            (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2) := by
      have hne : e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
          (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2)) ≠ 0 := fun h => hD1_nz (e2ToR2.injective (by simpa using h))
      rw [normalizeR2_of_ne_zero hne, map_smul, e2ToR2.symm_apply_apply]
    have hcompL := DFunLike.congr_fun
      (fderiv_chart_comp_eq S hbdy hew_max hcw_max hk_max (mem_orientChartAt_source S w) (mem_chart_source H2 w) hpk)
      (e2ToR2.symm p.1.2)
    have hcompR := DFunLike.congr_fun
      (fderiv_chart_comp_eq S hbdy hew_max he₀_max hk_max (mem_orientChartAt_source S w) hpe₀ hpk)
      (e2ToR2.symm p.1.2)
    change normalizeR2 (e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ w)) (e2ToR2.symm (tT p.1).2))) =
      actUnit ((tangentBundleCore J2 S.W).coordChange (achart H2 w) k w)
        (normalizeR2 (e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
          (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2))))
    unfold actUnit
    rw [hnorm_eq, map_smul, map_smul]
    have hcoord_eq : (tangentBundleCore J2 S.W).coordChange (achart H2 w) k w =
        fderivWithin ℝ (J2 ∘ ((chartAt H2 w).symm.trans k.1) ∘ J2.symm) (Set.range J2) (J2 (chartAt H2 w w)) := rfl
    rw [hcoord_eq]
    change normalizeR2 (e2ToR2 (fderiv ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (J2 (e₀ w)) (e2ToR2.symm (tT p.1).2))) =
      normalizeR2 (_ • e2ToR2 (((fderivWithin ℝ (J2 ∘ ((chartAt H2 w).symm.trans k.1) ∘ J2.symm) (Set.range J2) (J2 (chartAt H2 w w))).comp
        (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm) (Set.range J2) (J2 (e_w w)))) (e2ToR2.symm p.1.2)))
    rw [hcompL, ← hcompR, htT_val, e2ToR2.symm_apply_apply,
      ← fderivWithin_of_mem_nhds (range_J2_mem_nhds_of_pos (chart_snd_pos_of_boundary_empty hbdy he₀_max hpe₀))]
    have hpos_inv : 0 < ‖e2ToR2 (fderivWithin ℝ (J2 ∘ (e_w.symm.trans (chartAt H2 w)) ∘ J2.symm)
        (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2))‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr fun h => hD1_nz (e2ToR2.injective (by simpa using h)))
    have hnz_final : e2ToR2 (fderivWithin ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (Set.range J2) (J2 (e₀ w))
        (fderivWithin ℝ (J2 ∘ (e_w.symm.trans e₀) ∘ J2.symm) (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2))) ≠ 0 := by
      rw [show fderivWithin ℝ (J2 ∘ (e₀.symm.trans k.1) ∘ J2.symm) (Set.range J2) (J2 (e₀ w))
          (fderivWithin ℝ (J2 ∘ (e_w.symm.trans e₀) ∘ J2.symm) (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2)) =
          fderivWithin ℝ (J2 ∘ (e_w.symm.trans k.1) ∘ J2.symm) (Set.range J2) (J2 (e_w w)) (e2ToR2.symm p.1.2) from hcompR]
      intro h0
      exact fderiv_chart_ne_zero S hbdy hew_max hk_max (mem_orientChartAt_source S w) hpk
        (fun h => p.2 (e2ToR2.symm.injective (h.trans (map_zero e2ToR2.symm).symm)))
        (e2ToR2.injective (h0.trans (map_zero e2ToR2).symm))
    exact (normalizeR2_smul_pos hpos_inv hnz_final).symm

include hbdy in
/-- **Ray-bundle pullback injectivity for every closed oriented smooth 2-manifold:**
`baseProj^* : H^2(S; 𝔽₂) → H^2(UnitTangentBundle2 S; 𝔽₂)` is injective. -/
theorem unitTangentBundle2_baseProj_injective :
    Function.Injective (Mod2CapProduct.cohomologyMap
      (topSSetMap (⟨UnitTangentBundle2.baseProj, UnitTangentBundle2.continuous_baseProj⟩ :
        C(UnitTangentBundle2 S.W, S.W))) 2) := by
  have hinj := gysin_proj_injective_of_topSW_eq_zero 2
    (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)) (bundleSWClass_two_tangent_eq_zero S hbdy)
  intro x₁ x₂ h
  apply hinj
  have hcomp : ∀ x : topCohomology S.W 2,
      Mod2CapProduct.cohomologyMap (topSSetMap (nonzeroProj 2 (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)))) 2 x =
        Mod2CapProduct.cohomologyMap (topSSetMap (tangentToRayBundle S hbdy)) 2
          (Mod2CapProduct.cohomologyMap (topSSetMap
            (⟨UnitTangentBundle2.baseProj, UnitTangentBundle2.continuous_baseProj⟩ :
              C(UnitTangentBundle2 S.W, S.W))) 2 x) := fun x =>
    Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ 2) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of S.W).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  rw [hcomp x₁, hcomp x₂, h]

end ClosedSurface2

/-! ### 4. Non-Vacuous Sanity Check on the Glued 2-Sphere `D² ∪_{S¹} D²` -/

/-- Non-vacuous witness: gluing `orientedClosedDiskTwo.reverse` and `orientedClosedDiskTwo` along
`S¹` yields a closed oriented smooth 2-manifold with `w_2(TS) = 0` and injective `baseProj^*`. -/
theorem closedOrientedSurface_doubleDisk_sanity :
    ∃ (S : OrientedSmoothManifold2.{0}) (hbdy : J2.boundary S.W = ∅),
      Nonempty S.W ∧
      bundleSWClass 2 (TangentSpace (𝓡 2) (M := ClosedSurface2 S hbdy)) 2 = 0 ∧
      Function.Injective (Mod2CapProduct.cohomologyMap
        (topSSetMap (⟨UnitTangentBundle2.baseProj, UnitTangentBundle2.continuous_baseProj⟩ :
          C(UnitTangentBundle2 S.W, S.W))) 2) := by
  have hcl : IsClosed (Set.range diskTwoBoundaryCollar.bdy) :=
    (isCompact_range diskTwoBoundaryCollar.continuous_bdy).isClosed
  let D : GluingData (𝓡 1) ∞ (SmoothSphere 1) ClosedDiskTwo ClosedDiskTwo :=
    ⟨diskTwoBoundaryCollar, diskTwoBoundaryCollar, hcl, hcl⟩
  let S : OrientedSmoothManifold2.{0} :=
    OrientedSmoothManifold2.glue orientedSmoothSphere1 orientedClosedDiskTwo.reverse orientedClosedDiskTwo D
      (OrientedSmoothManifold2.isOrientCollarSign_reverseW isOrientPreservingCollar_diskTwoBoundaryCollar)
      isOrientPreservingCollar_diskTwoBoundaryCollar
  have hbdy : J2.boundary S.W = ∅ := by
    change J2.boundary D.GluedManifold = ∅
    rw [D.boundary_gluedManifold (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)]
    have hdisk : J2.boundary ClosedDiskTwo = Set.range diskTwoBoundaryCollar.bdy := by
      ext p; rw [boundary_closedDiskTwo]; constructor
      · intro h1; refine ⟨⟨p.1, by simpa [Metric.mem_sphere] using h1⟩, Subtype.ext ?_⟩
        rw [diskTwoBoundaryCollar_bdy]
      · rintro ⟨z, rfl⟩; rw [diskTwoBoundaryCollar_bdy]; exact norm_eq_of_mem_sphere z
    simp [D, hdisk]
  exact ⟨S, hbdy, ⟨D.ι₂ ⟨0, by simp⟩⟩,
    ClosedSurface2.bundleSWClass_two_tangent_eq_zero S hbdy,
    ClosedSurface2.unitTangentBundle2_baseProj_injective S hbdy⟩

end SymmetryPhysics.Topology.GeometricBordism
