/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCover
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinStructureOne

/-!
# Oriented 2-Manifolds, Tangent Ray Bundle `UnitTangentBundle2`, and `SpinStructure2`

Defines `OrientedSmoothManifold2`, oriented boundary collars (`IsOrientPreservingCollar`,
`IsOrientReversingCollar`), the metric-free oriented tangent ray bundle `UnitTangentBundle2 W`
modelled on `I_UT = ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)`, smooth normal sections along collars,
`SpinStructure2 W`, and boundary restrictions `restrictLeft` / `restrictRight`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Oriented 2-Manifolds with Boundary -/

/-- Tangent model space `ℝ¹ × ℝ¹` for a 2-manifold with boundary. -/
abbrev E2 := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
/-- Model space `ℝ¹ × [0, ∞)` for a 2-manifold with boundary. -/
abbrev H2 := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
/-- Model with corners `(𝓡 1).prod (𝓡∂ 1)` for a 2-manifold with boundary. -/
abbrev J2 : ModelWithCorners ℝ E2 H2 := (𝓡 1).prod (𝓡∂ 1)
/-- Model space `(ℝ¹ × ℝ¹) × [0, ∞)` for `UnitTangentBundle2 W`. -/
abbrev H_UT := ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (EuclideanHalfSpace 1)
/-- Model with corners `((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)` for `UnitTangentBundle2 W`. -/
abbrev I_UT : ModelWithCorners ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) H_UT :=
  ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)

/-- Canonical continuous linear equivalence `ℝ¹ × ℝ¹ ≃L[ℝ] ℝ²`. -/
def e2ToR2 : E2 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v.1 0, v.2 0]
  invFun v := (WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0), WithLp.toLp 2 (fun _ : Fin 1 ↦ v 1))
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) (by ext i; rw [Subsingleton.elim i 0]; simp)
  right_inv _ := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst;
      exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd])
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ (EuclideanSpace.proj (0 : Fin 2)).continuous)).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ (EuclideanSpace.proj (1 : Fin 2)).continuous))
/-- 2×2 determinant of a continuous linear map `L : E2 →L[ℝ] E2`. -/
def det2 (L : E2 →L[ℝ] E2) : ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  (L (e0, 0)).1 0 * (L (0, e0)).2 0 - (L (0, e0)).1 0 * (L (e0, 0)).2 0
lemma det2_id : det2 (ContinuousLinearMap.id ℝ E2) = 1 := by simp [det2]

lemma det2_comp (L₁ L₂ : E2 →L[ℝ] E2) : det2 (L₁.comp L₂) = det2 L₁ * det2 L₂ := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hL1 : ∀ v : E2, L₁ v = (v.1 0) • L₁ (e0, 0) + (v.2 0) • L₁ (0, e0) := fun v ↦ by
    have hdec : v = (v.1 0) • (e0, 0) + (v.2 0) • (0, e0) :=
      Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [e0]) (by ext i; rw [Subsingleton.elim i 0]; simp [e0])
    conv_lhs => rw [hdec]; rw [map_add, map_smul, map_smul]
  simp only [det2, ContinuousLinearMap.comp_apply]; rw [hL1 (L₂ (e0, 0)), hL1 (L₂ (0, e0))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Oriented compact Hausdorff smooth 2-manifold with boundary modelled on `J2 = (𝓡 1).prod (𝓡∂ 1)`. -/
structure OrientedSmoothManifold2.{u} where
  W : Type u
  [topSpace : TopologicalSpace W]
  [t2Space : T2Space W]
  [chartedSpace : ChartedSpace H2 W]
  [isManifold : IsManifold J2 ∞ W]
  [compactSpace : CompactSpace W]
  orientAtlas : Set (OpenPartialHomeomorph W H2)
  orientAtlas_subset : orientAtlas ⊆ IsManifold.maximalAtlas J2 ∞ W
  orientAtlas_cover : ∀ w : W, ∃ e ∈ orientAtlas, w ∈ e.source
  orientAtlas_pos : ∀ e₁ ∈ orientAtlas, ∀ e₂ ∈ orientAtlas,
    ∀ x ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2,
      0 < det2 (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x)

namespace OrientedSmoothManifold2

instance (Y : OrientedSmoothManifold2) : TopologicalSpace Y.W := Y.topSpace
instance (Y : OrientedSmoothManifold2) : T2Space Y.W := Y.t2Space
instance (Y : OrientedSmoothManifold2) : ChartedSpace H2 Y.W := Y.chartedSpace
instance (Y : OrientedSmoothManifold2) : IsManifold J2 ∞ Y.W := Y.isManifold
instance (Y : OrientedSmoothManifold2) : CompactSpace Y.W := Y.compactSpace

/-- Local chart expression of a boundary collar `c` in oriented charts `eM` and `eW`. -/
def collarChartMap {M W : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) (eM : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1)))
    (eW : OpenPartialHomeomorph W H2) (w₀ : W) : E2 → E2 :=
  J2 ∘ eW ∘ c.extendVal w₀ ∘ (eM.prod (OpenPartialHomeomorph.refl _)).symm ∘ J2.symm

/-- Oriented boundary collar predicate with sign `s` (`0 < s * det2`). -/
def IsOrientCollarSign (s : ℝ) (X : OrientedSmoothManifold1) (Y : OrientedSmoothManifold2)
    (c : BoundaryCollar (𝓡 1) ∞ X.M Y.W) : Prop :=
  ∀ eM ∈ X.orientAtlas, ∀ eW ∈ Y.orientAtlas,
    ∀ x ∈ J2.symm ⁻¹' ((eM.prod (OpenPartialHomeomorph.refl _)).target ∩
      (eM.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X.M) ∩ range J2,
      ∀ (hmem : (eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X.M),
      c.val ⟨_, hmem⟩ ∈ eW.source →
      0 < s * det2 (fderivWithin ℝ (collarChartMap c eM eW (c.val ⟨_, hmem⟩)) (range J2) x)

/-- Orientation-preserving boundary collar `X.M × [0, 1) → Y.W` (`det2 > 0`). -/
abbrev IsOrientPreservingCollar := IsOrientCollarSign 1

/-- Orientation-reversing boundary collar `X.M × [0, 1) → Y.W` (`det2 < 0`). -/
abbrev IsOrientReversingCollar := IsOrientCollarSign (-1)

end OrientedSmoothManifold2

/-! ### 2. Metric-Free Oriented Tangent Ray Bundle `UnitTangentBundle2` -/

/-- Normalize a nonzero vector in `ℝ²` to `SmoothSphere 1` (with fallback `e_0` at `0`). -/
def normalizeR2 (v : EuclideanSpace ℝ (Fin 2)) : SmoothSphere 1 :=
  open Classical in
  if hv : v ≠ 0 then
    ⟨‖v‖⁻¹ • v, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  else smoothSphereBasepoint 1

lemma normalizeR2_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (normalizeR2 v : EuclideanSpace ℝ (Fin 2)) = ‖v‖⁻¹ • v := by simp [normalizeR2, hv]
lemma normalizeR2_smul_pos {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    normalizeR2 (c • v) = normalizeR2 v :=
  Subtype.ext <| by
    rw [normalizeR2_of_ne_zero (smul_ne_zero hc.ne' hv), normalizeR2_of_ne_zero hv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul, show c⁻¹ * ‖v‖⁻¹ * c = ‖v‖⁻¹ by field_simp [hc.ne']]
lemma normalizeR2_unit (u : SmoothSphere 1) : normalizeR2 u.1 = u :=
  Subtype.ext <| by rw [normalizeR2_of_ne_zero (ne_zero_of_mem_unit_sphere u), norm_eq_of_mem_sphere u, inv_one, one_smul]

/-- Normalization `v ↦ v / ‖v‖` is `C^∞` on `ℝ² \ {0}` into `SmoothSphere 1`. -/
lemma contMDiffOn_normalizeR2 :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ normalizeR2 {v | v ≠ 0} := by
  have hval_cd : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (normalizeR2 v : EuclideanSpace ℝ (Fin 2)))
      {v | v ≠ 0} :=
    (((contDiffOn_id.norm ℝ fun _ hv ↦ hv).inv fun _ (hv : _ ≠ 0) ↦ norm_ne_zero_iff.mpr hv).smul
      contDiffOn_id).congr fun _ hv ↦ normalizeR2_of_ne_zero hv
  have hval_cont : ContinuousOn normalizeR2 {v | v ≠ 0} := continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hval_cd.continuousOn) _)
  have hproj0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)
  have hproj1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)
  have hchart : ∀ (ch : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
      ch ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (SmoothSphere 1) →
      ∀ v₀ ∈ ({v | v ≠ 0} ∩ normalizeR2 ⁻¹' ch.source),
      ContDiffOn ℝ ∞ (fun v ↦ (ch (normalizeR2 v)) 0) ({v | v ≠ 0} ∩ normalizeR2 ⁻¹' ch.source) →
      ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ normalizeR2 {v | v ≠ 0} v₀ := by
    intro ch hch v₀ hv₀ hcd
    have hcomp : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ (ch ∘ normalizeR2)
        ({v | v ≠ 0} ∩ normalizeR2 ⁻¹' ch.source) :=
      contMDiffOn_iff_contDiffOn.mpr ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact hcd))
    exact (((contMDiffOn_symm_of_mem_maximalAtlas hch).comp hcomp (fun _ hv ↦ ch.map_source hv.2)).congr
      (fun _ hv ↦ (ch.left_inv hv.2).symm) v₀ hv₀).contMDiffAt
      ((hval_cont.isOpen_inter_preimage isOpen_ne ch.open_source).mem_nhds hv₀) |>.contMDiffWithinAt
  intro v₀ hv₀
  by_cases h0 : (normalizeR2 v₀).1 0 ≠ -1
  · exact hchart s1StereoChart0 s1StereoChart0_mem_maximalAtlas v₀ ⟨hv₀, h0⟩
      ((hproj1.comp_contDiffOn (hval_cd.mono inter_subset_left)).div
        (contDiffOn_const.add (hproj0.comp_contDiffOn (hval_cd.mono inter_subset_left))) fun _ hv h ↦ hv.2 (by linarith))
  · exact hchart s1StereoChart1 s1StereoChart1_mem_maximalAtlas v₀ ⟨hv₀, fun h ↦ h0 (by linarith)⟩
      (((hproj1.comp_contDiffOn (hval_cd.mono inter_subset_left)).neg).div
        (contDiffOn_const.add (hproj0.comp_contDiffOn (hval_cd.mono inter_subset_left)).neg)
        fun v hv h ↦ hv.2 (by have hn : ((-normalizeR2 v : SmoothSphere 1) : EuclideanSpace ℝ (Fin 2)) 0 = -(normalizeR2 v).1 0 := rfl; rw [hn] at h; linarith))

/-- Normalize the pushforward of a unit vector `u ∈ S¹` under a linear map `L : E2 →L[ℝ] E2`. -/
def actUnit (L : E2 →L[ℝ] E2) (u : SmoothSphere 1) : SmoothSphere 1 := normalizeR2 (e2ToR2 (L (e2ToR2.symm u.1)))

lemma actUnit_id (u : SmoothSphere 1) : actUnit (ContinuousLinearMap.id ℝ E2) u = u := by simp [actUnit, normalizeR2_unit]

lemma actUnit_comp {L₁ L₂ : E2 →L[ℝ] E2} {u : SmoothSphere 1} (h₂ : L₂ (e2ToR2.symm u.1) ≠ 0) :
    actUnit L₁ (actUnit L₂ u) = actUnit (L₁.comp L₂) u := by
  have hv : e2ToR2 (L₂ (e2ToR2.symm u.1)) ≠ 0 := fun h ↦ h₂ (e2ToR2.injective (by simpa using h))
  unfold actUnit; rw [normalizeR2_of_ne_zero hv, map_smul, e2ToR2.symm_apply_apply, map_smul, map_smul]
  by_cases h12 : e2ToR2 (L₁ (L₂ (e2ToR2.symm u.1))) = 0
  · simp [h12]
  · exact normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) h12

private lemma tangentCoordChange_ne_zero {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (i j : atlas H2 W) {w : W} (hwi : w ∈ i.1.source) (hwj : w ∈ j.1.source) (u : SmoothSphere 1) :
    (tangentBundleCore J2 W).coordChange i j w (e2ToR2.symm u.1) ≠ 0 := fun h0 ↦ by
  have hback := (tangentBundleCore J2 W).coordChange_comp i j i w ⟨⟨hwi, hwj⟩, hwi⟩ (e2ToR2.symm u.1)
  rw [h0, map_zero, (tangentBundleCore J2 W).coordChange_self i w hwi] at hback
  exact ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (by simpa using hback.symm))

/-- `FiberBundleCore` of the metric-free oriented tangent ray bundle `UnitTangentBundle2 W`. -/
def unitTangentCore (W : Type u) [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W] :
    FiberBundleCore (atlas H2 W) W (SmoothSphere 1) where
  baseSet i := i.1.source; isOpen_baseSet i := i.1.open_source
  indexAt w := achart H2 w; mem_baseSet_at w := mem_chart_source H2 w
  coordChange i j w u := actUnit ((tangentBundleCore J2 W).coordChange i j w) u
  coordChange_self i w hw u := by
    unfold actUnit; rw [(tangentBundleCore J2 W).coordChange_self i w hw, e2ToR2.apply_symm_apply, normalizeR2_unit]
  continuousOn_coordChange i j := contMDiffOn_normalizeR2.continuousOn.comp
    (e2ToR2.continuous.comp_continuousOn ((((tangentBundleCore J2 W).continuousOn_coordChange i j).comp
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)).clm_apply
      (e2ToR2.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn))
    fun ⟨w, u⟩ ⟨⟨hwi, hwj⟩, _⟩ h0 ↦ tangentCoordChange_ne_zero i j hwi hwj u (e2ToR2.injective (by simpa using h0))
  coordChange_comp i j k w hw u := by
    rw [actUnit_comp (tangentCoordChange_ne_zero i j hw.1.1 hw.1.2 u)]
    unfold actUnit; congr 2; exact (tangentBundleCore J2 W).coordChange_comp i j k w hw (e2ToR2.symm u.1)

/-- The oriented unit tangent bundle (metric-free tangent ray bundle `(TW \ 0) / ℝ_{>0}`) of a
smooth 2-manifold with boundary `W`. -/
abbrev UnitTangentBundle2 (W : Type u) [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W] :
    Type u := (unitTangentCore W).TotalSpace

namespace UnitTangentBundle2

variable {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]

instance instTopologicalSpace : TopologicalSpace (UnitTangentBundle2 W) := (unitTangentCore W).toTopologicalSpace
instance instFiberBundle : FiberBundle (SmoothSphere 1) (unitTangentCore W).Fiber := (unitTangentCore W).fiberBundle

/-- Projection `UnitTangentBundle2 W → W`. -/
def baseProj (z : UnitTangentBundle2 W) : W := Bundle.TotalSpace.proj z
lemma continuous_baseProj : Continuous (baseProj (W := W)) := (unitTangentCore W).continuous_proj

instance [T2Space W] : T2Space (UnitTangentBundle2 W) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  by_cases hbase : z₁.proj = z₂.proj
  · let i := (unitTangentCore W).indexAt z₁.proj; let triv := (unitTangentCore W).localTriv i
    have hz₁ : z₁ ∈ triv.source := (unitTangentCore W).mem_baseSet_at z₁.proj
    have hz₂ : z₂ ∈ triv.source := by change z₂.proj ∈ i.1.source; rw [← hbase]; exact hz₁
    obtain ⟨U₁, U₂, hU₁o, hU₂o, h1, h2, hdisj⟩ := t2_separation (fun h ↦ hne (triv.injOn hz₁ hz₂ h))
    exact ⟨triv.source ∩ triv ⁻¹' U₁, triv.source ∩ triv ⁻¹' U₂,
      triv.continuousOn_toFun.isOpen_inter_preimage triv.open_source hU₁o,
      triv.continuousOn_toFun.isOpen_inter_preimage triv.open_source hU₂o, ⟨hz₁, h1⟩, ⟨hz₂, h2⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ Set.disjoint_left.mp hdisj hz1 hz2⟩
  · obtain ⟨U₁, U₂, hU₁o, hU₂o, h1, h2, hdisj⟩ := t2_separation hbase
    exact ⟨baseProj ⁻¹' U₁, baseProj ⁻¹' U₂, hU₁o.preimage continuous_baseProj,
      hU₂o.preimage continuous_baseProj, h1, h2, hdisj.preimage baseProj⟩

instance [CompactSpace W] : CompactSpace (UnitTangentBundle2 W) := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]; intro f _
  obtain ⟨w, _, hw⟩ := isCompact_univ.ultrafilter_le_nhds (f.map baseProj) (by simp)
  let triv := (unitTangentCore W).localTriv ((unitTangentCore W).indexAt w)
  have hmem : triv.source ∈ (f : Filter _) :=
    hw (((unitTangentCore W).indexAt w).1.open_source.mem_nhds ((unitTangentCore W).mem_baseSet_at w))
  obtain ⟨u, _, hu⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (fun z ↦ (triv z).2)) (by simp)
  let z₀ := triv.toOpenPartialHomeomorph.symm (w, u); refine ⟨z₀, mem_univ _, ?_⟩
  have hprod : Filter.map triv (f : Filter _) ≤ 𝓝 (w, u) := by
    rw [nhds_prod_eq, Filter.le_prod]; refine ⟨?_, by rw [Filter.Tendsto, Filter.map_map]; exact hu⟩
    rw [Filter.Tendsto, Filter.map_map]
    have hfst : Filter.map (Prod.fst ∘ triv) (f : Filter _) = Filter.map baseProj (f : Filter _) :=
      Filter.map_congr (Filter.mem_of_superset hmem fun z hz ↦ triv.proj_toFun z hz)
    rw [hfst]; exact hw
  have hcont : ContinuousAt triv.toOpenPartialHomeomorph.symm (w, u) :=
    triv.continuousOn_invFun.continuousAt (triv.open_target.mem_nhds ⟨(unitTangentCore W).mem_baseSet_at w, mem_univ _⟩)
  have hsymm : Filter.map (triv.toOpenPartialHomeomorph.symm ∘ triv) (f : Filter _) ≤ 𝓝 z₀ := by
    rw [← Filter.map_map]; exact (Filter.map_mono hprod).trans hcont.tendsto
  have hself : Filter.map (triv.toOpenPartialHomeomorph.symm ∘ triv) (f : Filter _) = (f : Filter _) :=
    (Filter.map_congr (Filter.mem_of_superset hmem fun z hz ↦ triv.left_inv hz)).trans Filter.map_id
  rwa [hself] at hsymm

/-- Coordinate swap `((x, t), θ) ≃ₜ ((x, θ), t)` moving the half-space coordinate to the right. -/
def swapUTHomeo : ModelProd H2 (EuclideanSpace ℝ (Fin 1)) ≃ₜ H_UT where
  toFun p := ((p.1.1, p.2), p.1.2); invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)

/-- Chart of `UnitTangentBundle2 W` over `i ∈ atlas H2 W` and `f ∈ atlas ℝ¹ S¹`. -/
def utChart (i : atlas H2 W) (f : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (UnitTangentBundle2 W) H_UT :=
  (((unitTangentCore W).localTriv i).toOpenPartialHomeomorph.trans (i.1.prod f)).trans swapUTHomeo.toOpenPartialHomeomorph

instance instChartedSpaceUnitTangentBundle2 : ChartedSpace H_UT (UnitTangentBundle2 W) where
  atlas := {φ | ∃ i : atlas H2 W, ∃ f ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1), φ = utChart i f}
  chartAt z := utChart (achart H2 z.proj) (chartAt (EuclideanSpace ℝ (Fin 1)) (z.2 : SmoothSphere 1))
  mem_chart_source z := by
    let u : SmoothSphere 1 := z.2
    refine ⟨⟨mem_chart_source H2 z.proj, ⟨mem_chart_source H2 z.proj, ?_⟩⟩, mem_univ _⟩
    have hself : ((unitTangentCore W).localTriv (achart H2 z.proj) z).2 = u := by
      simp only [FiberBundleCore.localTriv_apply]
      exact (unitTangentCore W).coordChange_self (achart H2 z.proj) z.proj (mem_chart_source H2 z.proj) u
    change ((unitTangentCore W).localTriv (achart H2 z.proj) z).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) u).source
    rw [hself]; exact mem_chart_source (EuclideanSpace ℝ (Fin 1)) u
  chart_mem_atlas z :=
    let u : SmoothSphere 1 := z.2; ⟨achart H2 z.proj, chartAt _ u, chart_mem_atlas _ u, rfl⟩

private lemma localTriv_comp_symm_snd (i₁ i₂ : atlas H2 W) {w : W}
    (hw1 : w ∈ i₁.1.source) (hw2 : w ∈ i₂.1.source) (u : SmoothSphere 1) :
    ((unitTangentCore W).localTriv i₂ (((unitTangentCore W).localTriv i₁).toOpenPartialHomeomorph.symm (w, u))).2 =
      (unitTangentCore W).coordChange i₁ i₂ w u := by
  simp only [FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_symm_apply]
  exact (unitTangentCore W).coordChange_comp i₁ (achart H2 w) i₂ w ⟨⟨hw1, mem_chart_source H2 w⟩, hw2⟩ u

instance instIsManifoldUnitTangentBundle2 : IsManifold I_UT ∞ (UnitTangentBundle2 W) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  apply isManifold_of_contDiffOn; rintro _ _ ⟨i₁, f₁, hf₁, rfl⟩ ⟨i₂, f₂, hf₂, rfl⟩
  let s := I_UT.symm ⁻¹' ((utChart i₁ f₁).symm.trans (utChart i₂ f₂)).source ∩ range I_UT
  have htr := (StructureGroupoid.compatible (contDiffGroupoid ∞ J2) i₁.2 i₂.2).1
  have hswap_cd : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1) ↦ (p.1.1, p.2)) := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hmaps_base : MapsTo (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1) ↦ (p.1.1, p.2)) s (J2.symm ⁻¹' (i₁.1.symm.trans i₂.1).source ∩ range J2) := by
    rintro ⟨⟨x, θ⟩, t⟩ ⟨⟨h1, h2⟩, ⟨⟨⟨_, _⟩, t'⟩, ht'⟩⟩
    have hteq : t = t'.1 := by simpa [I_UT] using (congrArg Prod.snd ht').symm
    exact ⟨⟨h1.2.1.1, h2.1.1⟩, ⟨(x, mkHalf (t 0) (hteq ▸ t'.2)), Prod.ext rfl (by ext k; rw [Subsingleton.elim k 0]; rfl)⟩⟩
  have hbase_cd := htr.comp hswap_cd.contDiffOn hmaps_base
  have hopen_src := (i₁.1.symm.trans i₂.1).open_source.preimage J2.continuous_symm
  have hfderiv_cd : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ (i₂.1.extend J2 ∘ (i₁.1.extend J2).symm) (range J2) q)
      (J2.symm ⁻¹' (i₁.1.symm.trans i₂.1).source ∩ range J2) :=
    (htr.fderivWithin (inter_comm _ _ ▸ J2.uniqueDiffOn.inter hopen_src) (by simp)).congr fun q hq ↦ by
      rw [inter_comm]; exact (fderivWithin_inter (hopen_src.mem_nhds hq.1)).symm
  have hvec_cd : ContDiffOn ℝ ∞
      (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
        e2ToR2 (fderivWithin ℝ (i₂.1.extend J2 ∘ (i₁.1.extend J2).symm) (range J2) (p.1.1, p.2)
          (e2ToR2.symm (f₁.symm p.1.2).1))) s := by
    have h2 : ContDiffOn ℝ ∞ (fun θ ↦ (f₁.symm θ : EuclideanSpace ℝ (Fin 2))) f₁.target :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf₁)))
    exact e2ToR2.contDiff.comp_contDiffOn ((hfderiv_cd.comp hswap_cd.contDiffOn hmaps_base).clm_apply
      (e2ToR2.symm.contDiff.comp_contDiffOn (h2.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun p hp ↦ hp.1.1.2.1.2)))
  have hL_eq : ∀ p ∈ s, fderivWithin ℝ (i₂.1.extend J2 ∘ (i₁.1.extend J2).symm) (range J2) (p.1.1, p.2) =
      (tangentBundleCore J2 W).coordChange i₁ i₂ (i₁.1.symm (J2.symm (p.1.1, p.2))) := fun p hp ↦ by
    have hmaps := hmaps_base hp; rw [tangentBundleCore_coordChange]; congr 1
    simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, i₁.1.right_inv hmaps.1.1]
    exact (J2.right_inv (J2.range_eq_target ▸ hmaps.2)).symm
  have hact_md : ContMDiffOn 𝓘(ℝ, _) (𝓡 1) ∞
      (fun p ↦ actUnit (fderivWithin ℝ (i₂.1.extend J2 ∘ (i₁.1.extend J2).symm) (range J2) (p.1.1, p.2)) (f₁.symm p.1.2)) s :=
    contMDiffOn_normalizeR2.comp (contMDiffOn_iff_contDiffOn.mpr hvec_cd) fun p hp h0 ↦ by
      have hmaps := hmaps_base hp; rw [hL_eq p hp] at h0
      exact tangentCoordChange_ne_zero i₁ i₂ (i₁.1.map_target hmaps.1.1) hmaps.1.2 (f₁.symm p.1.2)
        (e2ToR2.injective (by simpa using h0))
  have hfiber_cd : ContDiffOn ℝ ∞
      (fun p ↦ f₂ (actUnit (fderivWithin ℝ (i₂.1.extend J2 ∘ (i₁.1.extend J2).symm) (range J2) (p.1.1, p.2)) (f₁.symm p.1.2))) s := by
    refine contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf₂)).comp hact_md fun p hp ↦ ?_)
    have hmaps := hmaps_base hp; change actUnit (fderivWithin ℝ _ (range J2) (p.1.1, p.2)) (f₁.symm p.1.2) ∈ f₂.source
    rw [hL_eq p hp]
    have hmem2 : ((unitTangentCore W).localTriv i₂ (((unitTangentCore W).localTriv i₁).toOpenPartialHomeomorph.symm
        (i₁.1.symm (J2.symm (p.1.1, p.2)), f₁.symm p.1.2))).2 ∈ f₂.source := hp.1.2.1.2.2
    rwa [localTriv_comp_symm_snd i₁ i₂ (i₁.1.map_target hmaps.1.1) hmaps.1.2] at hmem2
  refine (((contDiff_fst.comp_contDiffOn hbase_cd).prodMk hfiber_cd).prodMk (contDiff_snd.comp_contDiffOn hbase_cd)).congr fun p hp ↦ ?_
  have hmaps := hmaps_base hp; refine Prod.ext (Prod.ext rfl ?_) rfl
  change f₂ (((unitTangentCore W).localTriv i₂ (((unitTangentCore W).localTriv i₁).toOpenPartialHomeomorph.symm
      (i₁.1.symm (J2.symm (p.1.1, p.2)), f₁.symm p.1.2))).2) =
    f₂ (actUnit (fderivWithin ℝ _ (range J2) (p.1.1, p.2)) (f₁.symm p.1.2))
  rw [localTriv_comp_symm_snd i₁ i₂ (i₁.1.map_target hmaps.1.1) hmaps.1.2, hL_eq p hp]; rfl

end UnitTangentBundle2

/-! ### 3. Boundary Normal Sections and `SpinStructure2` -/

private lemma extend_image_inter_J2 {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X H2) (A : Set X) :
    e.extend J2 '' (e.source ∩ A) = range J2 ∩ J2.symm ⁻¹' (e.target ∩ e.symm ⁻¹' A) := by
  ext q; constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨mem_range_self _, by show J2.symm (J2 (e p)) ∈ _; rw [J2.left_inv]; exact e.map_source hp1,
      by show e.symm (J2.symm (J2 (e p))) ∈ A; rw [J2.left_inv, e.left_inv hp1]; exact hp2⟩
  · rintro ⟨hqr, hq1, hq2⟩
    refine ⟨e.symm (J2.symm q), ⟨e.map_target hq1, hq2⟩, ?_⟩
    change J2 (e (e.symm (J2.symm q))) = q; rw [e.right_inv hq1, J2.right_inv (J2.range_eq_target ▸ hqr)]

/-- Normal ray section `M → UnitTangentBundle2 W` along a boundary collar `c` with normal sign `s`. -/
def collarNormalSection {M W : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) (s : ℝ) (x : M) : UnitTangentBundle2 W :=
  let v : E2 := (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  ⟨c.bdy x, actUnit (mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0)) (normalizeR2 (e2ToR2 v))⟩

/-- Outward normal ray section `M → UnitTangentBundle2 W` along a boundary collar `c`. -/
abbrev collarOutwardSection {M W : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) : M → UnitTangentBundle2 W := collarNormalSection c (-1)

/-- Inward normal ray section `M → UnitTangentBundle2 W` along a boundary collar `c`. -/
abbrev collarInwardSection {M W : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) : M → UnitTangentBundle2 W := collarNormalSection c 1

lemma contMDiff_collarNormalSection {M W : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) {s : ℝ} (hs : s ≠ 0) :
    ContMDiff (𝓡 1) I_UT ∞ (collarNormalSection c s) := by
  let v : E2 := (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv : v ≠ 0 := fun h ↦ hs (by have := congrArg (fun p : E2 ↦ p.2 0) h; simpa [v] using this)
  have he2v : e2ToR2 v ≠ 0 := fun h ↦ hv (e2ToR2.injective (by simpa using h))
  intro x₀
  let w₀ := c.bdy x₀; let eM := chartAt (EuclideanSpace ℝ (Fin 1)) x₀
  let eW := chartAt H2 w₀; let iW : atlas H2 W := achart H2 w₀; let F := c.extendVal w₀
  have hF_md : ContMDiffOn J2 J2 ∞ F (collarDomain M) := c.contMDiffOn_extendVal w₀
  have hF0 : ∀ x : M, F (x, 0) = c.bdy x := fun x ↦ c.extendVal_of_lt w₀ (mem_collarDomain_zero x)
  let eProd : OpenPartialHomeomorph (M × EuclideanHalfSpace 1) H2 :=
    eM.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  have heProd_mem : eProd ∈ IsManifold.maximalAtlas J2 ∞ (M × EuclideanHalfSpace 1) :=
    IsManifold.subset_maximalAtlas (mem_image2_of_mem (chart_mem_atlas _ x₀)
      (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
  have h0e : ∀ {x : M}, x ∈ eM.source →
      (eProd.extend J2).symm (eM x, (0 : EuclideanSpace ℝ (Fin 1))) = (x, (0 : EuclideanHalfSpace 1)) :=
    fun hx ↦ Prod.ext (eM.left_inv hx) (by
      change (𝓡∂ 1).symm ((𝓡∂ 1) (0 : EuclideanHalfSpace 1)) = 0; rw [(𝓡∂ 1).left_inv])
  let A2 : Set (M × EuclideanHalfSpace 1) := collarDomain M ∩ F ⁻¹' eW.source
  let O : Set M := eM.source ∩ c.bdy ⁻¹' eW.source
  have hOo : IsOpen O := eM.open_source.inter (eW.open_source.preimage c.continuous_bdy)
  have hF_cd : ContDiffOn ℝ ∞ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (eProd.extend J2 '' (eProd.source ∩ A2)) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := F) (e := eProd) (e' := eW) heProd_mem
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w₀)) inter_subset_left (fun _ h ↦ h.2.2)).mp
      (hF_md.mono (fun _ h ↦ h.2.1))
  have hA2_open := (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target
    (hF_md.continuousOn.isOpen_inter_preimage (isOpen_collarDomain M) eW.open_source)).preimage J2.continuous_symm
  have hS2_eq := extend_image_inter_J2 eProd A2
  have hfd_cd : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (range J2) q)
      (eProd.extend J2 '' (eProd.source ∩ A2)) :=
    (hF_cd.fderivWithin (hS2_eq ▸ J2.uniqueDiffOn.inter hA2_open) (by simp)).congr fun q hq ↦ by
      rw [hS2_eq] at hq ⊢; exact (fderivWithin_inter (hA2_open.mem_nhds hq.2)).symm
  have hmaps_O : MapsTo (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y, (0 : EuclideanSpace ℝ (Fin 1))))
      (eM '' O) (eProd.extend J2 '' (eProd.source ∩ A2)) := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨(x, 0), ⟨⟨hx1, mem_univ _⟩, mem_collarDomain_zero x, by show F (x, 0) ∈ eW.source; rw [hF0]; exact hx2⟩, rfl⟩
  let vecMap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    e2ToR2 (fderivWithin ℝ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (range J2) (y, 0) v)
  have hvec_cd : ContDiffOn ℝ ∞ vecMap (eM '' O) :=
    e2ToR2.contDiff.comp_contDiffOn
      ((hfd_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmaps_O).clm_apply contDiffOn_const)
  have hL_rel : ∀ x ∈ O,
      (tangentBundleCore J2 W).coordChange (achart H2 (c.bdy x)) iW (c.bdy x)
        (mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0) v) =
      fderivWithin ℝ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (range J2) (eM x, 0) v := by
    intro x ⟨hx1, hx2⟩
    let p₀ : M × EuclideanHalfSpace 1 := (x, 0); let q₀ : E2 := (eM x, 0)
    have heqF : c.extendVal (c.bdy x) =ᶠ[𝓝 p₀] F := by
      filter_upwards [(isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x)] with p hp
      show c.extendVal (c.bdy x) p = c.extendVal w₀ p; rw [c.extendVal_of_lt _ hp, c.extendVal_of_lt _ hp]
    rw [heqF.mfderiv_eq]
    have hdiffF : MDifferentiableAt J2 J2 F p₀ :=
      (hF_md.contMDiffAt ((isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
    rw [tangentBundleCore_coordChange]; simp only [mfderiv, hdiffF, ↓reduceIte]
    have hch1 : DifferentiableWithinAt ℝ (eW.extend J2 ∘ (extChartAt J2 (c.bdy x)).symm) (range J2)
        (extChartAt J2 (c.bdy x) (c.bdy x)) := by
      have hm : extChartAt J2 (c.bdy x) (c.bdy x) ∈
          J2.symm ⁻¹' ((chartAt H2 (c.bdy x)).symm.trans eW).source ∩ range J2 :=
        ⟨⟨by simp only [extChartAt, OpenPartialHomeomorph.extend_coe, comp_apply, J2.left_inv]
             exact (chartAt H2 (c.bdy x)).map_source (mem_chart_source _ _),
          by simp only [extChartAt, OpenPartialHomeomorph.extend_coe, comp_apply, J2.left_inv]
             simpa [(chartAt H2 (c.bdy x)).left_inv (mem_chart_source _ _)] using hx2⟩, mem_range_self _⟩
      exact ((StructureGroupoid.compatible (contDiffGroupoid ∞ J2)
        (chart_mem_atlas H2 (c.bdy x)) (chart_mem_atlas H2 w₀)).1.differentiableOn (by simp) _ hm).mono_of_mem_nhdsWithin
        (inter_comm _ _ ▸ inter_mem_nhdsWithin _
          ((((chartAt H2 (c.bdy x)).symm.trans eW).open_source.preimage J2.continuous_symm).mem_nhds hm.1))
    have hdiffM : DifferentiableAt ℝ ((chartAt (EuclideanSpace ℝ (Fin 1)) x) ∘ eM.symm) (eM x) :=
      ((StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 1)) (chart_mem_atlas _ x₀)
        (chart_mem_atlas _ x)).1.contDiffAt (by
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
            (eM.symm.trans (chartAt _ x)).open_source.mem_nhds
              ⟨eM.map_source hx1, by simp [eM.left_inv hx1, mem_chart_source _ x]⟩)).differentiableAt (by simp)
    have h3 : HasFDerivWithinAt (extChartAt J2 p₀ ∘ (eProd.extend J2).symm)
        (((fderiv ℝ ((chartAt (EuclideanSpace ℝ (Fin 1)) x) ∘ eM.symm) (eM x)).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) (range J2) q₀ := by
      refine ((hdiffM.hasFDerivAt.comp q₀ (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).hasFDerivWithinAt.congr ?_ ?_
      · rintro ⟨y, t⟩ ⟨⟨_, t'⟩, hqt⟩
        have ht : t = (𝓡∂ 1) t' := by simpa [J2] using (congrArg Prod.snd hqt).symm
        exact Prod.ext rfl (by change (𝓡∂ 1) ((𝓡∂ 1).symm t) = t; rw [ht, (𝓡∂ 1).left_inv])
      · exact Prod.ext rfl (by change (𝓡∂ 1) ((𝓡∂ 1).symm ((𝓡∂ 1) (0 : EuclideanHalfSpace 1))) = 0; rw [(𝓡∂ 1).left_inv]; rfl)
    have h2 : HasFDerivWithinAt (writtenInExtChartAt J2 J2 p₀ F)
        (fderivWithin ℝ (writtenInExtChartAt J2 J2 p₀ F) (range J2) (extChartAt J2 p₀ p₀))
        (range J2) ((extChartAt J2 p₀ ∘ (eProd.extend J2).symm) q₀) := by
      rw [comp_apply, h0e hx1]; have h2' := hdiffF.2.hasFDerivWithinAt
      rw [preimage_univ, preimage_univ, univ_inter] at h2'; exact h2'
    have h23 := h2.comp q₀ h3 (fun _ _ ↦ mem_range_self _)
    have hval : (writtenInExtChartAt J2 J2 p₀ F ∘ (extChartAt J2 p₀ ∘ (eProd.extend J2).symm)) q₀ =
        extChartAt J2 (c.bdy x) (c.bdy x) := by
      simp only [comp_apply, writtenInExtChartAt, q₀, p₀, h0e hx1, (extChartAt J2 (x, (0 : EuclideanHalfSpace 1))).left_inv (mem_extChartAt_source _), hF0]
    have h123 := (hval ▸ hch1.hasFDerivWithinAt).comp q₀ h23 (fun _ _ ↦ mem_range_self _)
    have hcongr : (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) =ᶠ[𝓝[range J2] q₀]
        (eW.extend J2 ∘ (extChartAt J2 (c.bdy x)).symm) ∘
        (writtenInExtChartAt J2 J2 p₀ F ∘ (extChartAt J2 p₀ ∘ (eProd.extend J2).symm)) := by
      have h2o := eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target
        ((chartAt H2 p₀).open_source.inter
          (hF_md.continuousOn.isOpen_inter_preimage (isOpen_collarDomain M) (chartAt H2 (c.bdy x)).open_source))
      have hmem0 : q₀ ∈ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' ((chartAt H2 p₀).source ∩
          (collarDomain M ∩ F ⁻¹' (chartAt H2 (c.bdy x)).source))) :=
        ⟨⟨eM.map_source hx1, mem_univ _⟩, by
          rw [mem_preimage]; have h0e' : eProd.symm (J2.symm q₀) = p₀ := h0e hx1
          rw [h0e']; exact ⟨mem_chart_source _ _, mem_collarDomain_zero x, hF0 x ▸ mem_chart_source _ _⟩⟩
      filter_upwards [inter_mem_nhdsWithin _ ((h2o.preimage J2.continuous_symm).mem_nhds hmem0)] with q ⟨_, hq1⟩
      simp only [comp_apply, writtenInExtChartAt]
      rw [(extChartAt J2 p₀).left_inv (by simpa [extChartAt] using (show (eProd.extend J2).symm q ∈ (chartAt H2 p₀).source from hq1.2.1)),
        hF0, (extChartAt J2 (c.bdy x)).left_inv (by simpa [extChartAt] using (show F ((eProd.extend J2).symm q) ∈ (chartAt H2 (c.bdy x)).source from hq1.2.2.2))]
    have hfd_eq := (h123.congr_of_eventuallyEq hcongr (by
      simp only [comp_apply, writtenInExtChartAt, q₀, p₀, h0e hx1,
        (extChartAt J2 (x, (0 : EuclideanHalfSpace 1))).left_inv (mem_extChartAt_source _),
        hF0, (extChartAt J2 (c.bdy x)).left_inv (mem_extChartAt_source _)])).fderivWithin (J2.uniqueDiffOn _ ⟨(eM x, 0), rfl⟩)
    rw [hfd_eq]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, hval, v]; rfl
  have hvec_ne : ∀ y ∈ eM '' O, vecMap y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    let q₀ : E2 := (eM x, 0)
    have hL0 : fderivWithin ℝ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (range J2) q₀ v = 0 :=
      e2ToR2.injective (by simpa [vecMap] using h0)
    have hmF := hmaps_O ⟨x, hx, rfl⟩
    have hnbF : eProd.extend J2 '' (eProd.source ∩ A2) ∈ 𝓝[range J2] q₀ :=
      hS2_eq.symm ▸ inter_mem_nhdsWithin _ (hA2_open.mem_nhds (hS2_eq ▸ hmF).2)
    have hF_at := (hF_cd.differentiableOn (by simp) _ hmF).mono_of_mem_nhdsWithin hnbF
    have hG_md := c.contMDiffOn_extendSymmVal (x₀, 0); let AG : Set W := c.target ∩ c.extendSymmVal (x₀, 0) ⁻¹' eProd.source
    have hcdG : ContDiffOn ℝ ∞ (eProd.extend J2 ∘ c.extendSymmVal (x₀, 0) ∘ (eW.extend J2).symm) (eW.extend J2 '' (eW.source ∩ AG)) :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (e := eW) (e' := eProd) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w₀))
        heProd_mem inter_subset_left (fun _ h ↦ h.2.2)).mp (hG_md.mono (fun _ h ↦ h.2.1))
    have hG_open := (eW.continuousOn_invFun.isOpen_inter_preimage eW.open_target
      (hG_md.continuousOn.isOpen_inter_preimage c.isOpen_target eProd.open_source)).preimage J2.continuous_symm
    have hmG : eW.extend J2 (F (x, 0)) ∈ eW.extend J2 '' (eW.source ∩ AG) := ⟨F (x, 0), ⟨hF0 x ▸ hx.2, hF0 x ▸ c.bdy_mem_target x, by
      change c.extendSymmVal (x₀, 0) (F (x, 0)) ∈ eProd.source
      rw [hF0, c.extendSymmVal_of_mem _ (c.bdy_mem_target x), c.symmVal_bdy]; exact ⟨hx.1, mem_univ _⟩⟩, rfl⟩
    have hG_at := (hcdG.differentiableOn (by simp) _ hmG).mono_of_mem_nhdsWithin
      ((extend_image_inter_J2 eW AG).symm ▸ inter_mem_nhdsWithin _ (hG_open.mem_nhds ((extend_image_inter_J2 eW AG) ▸ hmG).2))
    have hcomp_id : (eProd.extend J2 ∘ c.extendSymmVal (x₀, 0) ∘ (eW.extend J2).symm) ∘
        (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) =ᶠ[𝓝[range J2] q₀] id := by
      filter_upwards [hnbF] with q hq; rcases hq with ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
      have hFp : F p = c.val ⟨p, hp2⟩ := c.extendVal_of_lt w₀ hp2
      simp only [comp_apply, id_eq, OpenPartialHomeomorph.extend_left_inv eProd hp1, hFp,
        OpenPartialHomeomorph.extend_left_inv eW (show c.val ⟨p, hp2⟩ ∈ eW.source from hFp ▸ hp3),
        c.extendSymmVal_of_mem _ (c.val_mem_target _), c.symmVal_val]
    have hG_at' : HasFDerivWithinAt (eProd.extend J2 ∘ c.extendSymmVal (x₀, 0) ∘ (eW.extend J2).symm)
        (fderivWithin ℝ (eProd.extend J2 ∘ c.extendSymmVal (x₀, 0) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 (F (x, 0))))
        (range J2) ((eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) q₀) := by
      simp only [comp_apply, q₀, h0e hx.1]; exact hG_at.hasFDerivWithinAt
    have hcomp2 := (hasFDerivWithinAt_id (𝕜 := ℝ) q₀ (range J2)).congr_of_eventuallyEq hcomp_id (by
      simp only [comp_apply, id_eq, q₀, h0e hx.1, hF0, OpenPartialHomeomorph.extend_left_inv eW hx.2,
        c.extendSymmVal_of_mem _ (c.bdy_mem_target x), c.symmVal_bdy]; rfl)
    have hv0 := congrArg (fun L : E2 →L[ℝ] E2 ↦ L v) ((J2.uniqueDiffOn _ ⟨(eM x, 0), rfl⟩).eq
      (hG_at'.comp q₀ hF_at.hasFDerivWithinAt (fun _ _ ↦ mem_range_self _)) hcomp2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, q₀, hL0, map_zero] at hv0; exact hv hv0.symm
  have hunit_md : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (fun y ↦ normalizeR2 (vecMap y)) (eM '' O) :=
    contMDiffOn_normalizeR2.comp (contMDiffOn_iff_contDiffOn.mpr hvec_cd) hvec_ne
  let u₀ : SmoothSphere 1 := normalizeR2 (vecMap (eM x₀))
  let fS := chartAt (EuclideanSpace ℝ (Fin 1)) u₀
  let O' : Set M := O ∩ (fun x ↦ normalizeR2 (vecMap (eM x))) ⁻¹' fS.source
  have hO'o : IsOpen O' := (hunit_md.continuousOn.comp (eM.continuousOn_toFun.mono inter_subset_left)
    (fun x hx ↦ ⟨x, hx, rfl⟩)).isOpen_inter_preimage hOo fS.open_source
  have hx₀O' : x₀ ∈ O' := ⟨⟨mem_chart_source _ x₀, mem_chart_source _ w₀⟩, mem_chart_source (EuclideanSpace ℝ (Fin 1)) u₀⟩
  have hact_eq : ∀ x ∈ O',
      ((unitTangentCore W).localTriv iW (collarNormalSection c s x)).2 = normalizeR2 (vecMap (eM x)) := fun x hx ↦ by
    let L₁ : E2 →L[ℝ] E2 := mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0)
    let L₂ : E2 →L[ℝ] E2 := (tangentBundleCore J2 W).coordChange (achart H2 (c.bdy x)) iW (c.bdy x)
    have hrel : L₂ (L₁ v) = fderivWithin ℝ (eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) (range J2) (eM x, 0) v := hL_rel x hx.1
    have hne1 : L₁ (e2ToR2.symm (normalizeR2 (e2ToR2 v)).1) ≠ 0 := fun h0 ↦ by
      have h1 : L₂ (L₁ (e2ToR2.symm (normalizeR2 (e2ToR2 v)).1)) = 0 := by rw [h0, map_zero]
      rw [normalizeR2_of_ne_zero he2v, map_smul, e2ToR2.symm_apply_apply, map_smul, map_smul] at h1
      have h1' : ‖e2ToR2 v‖⁻¹ • e2ToR2 (L₂ (L₁ v)) = 0 := by rw [← map_smul, ← map_zero e2ToR2]; exact congrArg e2ToR2 h1
      rw [hrel] at h1'; exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr he2v)) (hvec_ne _ ⟨x, hx.1, rfl⟩) h1'
    change actUnit L₂ (actUnit L₁ (normalizeR2 (e2ToR2 v))) = normalizeR2 (vecMap (eM x))
    rw [actUnit_comp hne1]; unfold actUnit
    rw [normalizeR2_of_ne_zero he2v, map_smul, e2ToR2.symm_apply_apply, map_smul, map_smul, ContinuousLinearMap.comp_apply, hrel]
    exact normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr he2v)) (hvec_ne _ ⟨x, hx.1, rfl⟩)
  have hmd_on : ContMDiffOn (𝓡 1) I_UT ∞ (collarNormalSection c s) O' := by
    have hut_mem : UnitTangentBundle2.utChart iW fS ∈ atlas H_UT (UnitTangentBundle2 W) := ⟨iW, fS, chart_mem_atlas _ u₀, rfl⟩
    refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := collarNormalSection c s) (e := eM)
      (e' := UnitTangentBundle2.utChart iW fS) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀))
      (IsManifold.subset_maximalAtlas hut_mem) (inter_subset_left.trans inter_subset_left) fun x hx ↦
        ⟨⟨hx.1.2, ⟨hx.1.2, by change ((unitTangentCore W).localTriv iW _).2 ∈ _; rw [hact_eq x hx]; exact hx.2⟩⟩, mem_univ _⟩).mpr ?_
    have hbase_cd : ContDiffOn ℝ ∞ ((eW.extend J2 ∘ F ∘ (eProd.extend J2).symm) ∘ fun y ↦ (y, 0)) (eM '' O') :=
      hF_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (hmaps_O.mono_left (image_mono (show O' ⊆ O from inter_subset_left)))
    have hfS_cd : ContDiffOn ℝ ∞ (fun y ↦ fS (normalizeR2 (vecMap y))) (eM '' O') :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ u₀))).comp
        (hunit_md.mono (image_mono inter_subset_left)) (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
    refine (((contDiff_fst.comp_contDiffOn hbase_cd).prodMk hfS_cd).prodMk
      (contDiff_snd.comp_contDiffOn hbase_cd)).congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe]
    have h1 : (eM.extend (𝓡 1)).symm (eM x) = x := eM.left_inv hx.1.1
    have hsec : UnitTangentBundle2.utChart iW fS (collarNormalSection c s x) =
        (((eW (c.bdy x)).1, fS (normalizeR2 (vecMap (eM x)))), (eW (c.bdy x)).2) := by
      change (((eW (c.bdy x)).1, fS ((unitTangentCore W).localTriv iW _).2), (eW (c.bdy x)).2) = _; rw [hact_eq x hx]
    rw [h1, hsec, h0e hx.1.1, hF0]; rfl
  exact (hmd_on x₀ hx₀O').contMDiffAt (hO'o.mem_nhds hx₀O')

/-- A spin structure on a smooth 2-manifold with boundary `W` is a smooth 2-sheeted covering space
`Q → UnitTangentBundle2 W` whose restriction to every `S¹`-fiber is connected. -/
structure SpinStructure2.{u} (W : Type u) [TopologicalSpace W] [ChartedSpace H2 W]
    [IsManifold J2 ∞ W] where
  toCover : SmoothDoubleCover.{u} I_UT (UnitTangentBundle2 W)
  fiber_connected : ∀ w : W,
    IsConnected (toCover.proj ⁻¹' {z : UnitTangentBundle2 W | z.proj = w})

namespace SpinStructure2

variable {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]

/-- Restrict a 2-dimensional spin structure on `W` to a left boundary component via `collarOutwardSection`. -/
def restrictLeft {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [CompactSpace M] [T2Space W] (Q : SpinStructure2.{u} W) (c : BoundaryCollar (𝓡 1) ∞ M W) :
    SpinStructure1.{u} M := Q.toCover.pullback (contMDiff_collarNormalSection c (by norm_num : (-1 : ℝ) ≠ 0))

/-- Restrict a 2-dimensional spin structure on `W` to a right boundary component via `collarInwardSection`. -/
def restrictRight {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [CompactSpace M] [T2Space W] (Q : SpinStructure2.{u} W) (c : BoundaryCollar (𝓡 1) ∞ M W) :
    SpinStructure1.{u} M := Q.toCover.pullback (contMDiff_collarNormalSection c one_ne_zero)

end SpinStructure2

end SymmetryPhysics.Topology.GeometricBordism
