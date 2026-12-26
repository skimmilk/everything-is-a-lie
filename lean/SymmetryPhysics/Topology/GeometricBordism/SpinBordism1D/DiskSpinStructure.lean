/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedClosedDiskTwo

/-!
# Spin Structure on the Closed 2-Disk `D²`

Constructs the unique spin structure `diskSpinStructure : SpinStructure2 ClosedDiskTwo` by pulling
back the nontrivial double cover `sqS1 : S¹ → S¹` along the canonical Euclidean framing map
`diskRayProj : UnitTangentBundle2 ClosedDiskTwo → SmoothSphere 1`, and proves that its restriction
along `diskTwoBoundaryCollar` is isomorphic to `boundingSpinCircle`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

private local instance : TopologicalSpace (UnitTangentBundle2 ClosedDiskTwo) := UnitTangentBundle2.instTopologicalSpace

/-! ### 1. Euclidean Embedding Derivative and Canonical Framing `diskRayProj` -/

private lemma contMDiff_diskVal :
    ContMDiff J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) := by
  intro w; obtain ⟨c, hc, hwc⟩ := orientedClosedDiskTwo.orientAtlas_cover w
  have hc_max : (c : OpenPartialHomeomorph ClosedDiskTwo H2) ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo :=
    orientedClosedDiskTwo.orientAtlas_subset hc
  have h1 : ContMDiffOn J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) c.source := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := c) (e' := OpenPartialHomeomorph.refl _)
      hc_max (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin 2))))
      subset_rfl (fun _ _ ↦ mem_univ _)).mpr ?_
    rcases hc with rfl | rfl | rfl
    · refine (e2ToR2.toContinuousLinearMap.contDiff.sub (contDiff_const (c := WithLp.toLp 2 ![(0 : ℝ), 2]))).contDiffOn.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hli := OpenPartialHomeomorph.extend_left_inv diskIntChart (I := J2) hx
      change ((diskIntChart.extend J2).symm (diskIntChart.extend J2 x)).1 =
        e2ToR2 (diskIntChart.extend J2 x) - WithLp.toLp 2 ![(0 : ℝ), 2]
      rw [hli]
      have hpos : 0 ≤ x.1 1 + 2 := by
        have h1 : |x.1 1| ≤ ‖x.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 1
        linarith [(abs_lt.mp (h1.trans_lt hx)).1]
      ext i; fin_cases i
      · change x.1 0 = x.1 0 - 0; ring
      · change x.1 1 = max (x.1 1 + 2) 0 - 2; rw [max_eq_left hpos]; ring
    · refine (contDiff_stereoRadialVec 1).contDiffOn.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact diskCollarChart_stereo_val_eq (Or.inl ⟨rfl, rfl⟩) (mem_range_self _) ((diskCollarChart s1StereoChart0).map_source hx).2
    · refine (contDiff_stereoRadialVec (-1)).contDiffOn.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact diskCollarChart_stereo_val_eq (Or.inr ⟨rfl, rfl⟩) (mem_range_self _) ((diskCollarChart s1StereoChart1).map_source hx).2
  exact ((h1 w hwc).contMDiffAt (c.open_source.mem_nhds hwc)).contMDiffWithinAt

private lemma mfderiv_diskVal_in_chart {c : OpenPartialHomeomorph ClosedDiskTwo H2}
    (hc : c ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo) {w : ClosedDiskTwo} (hw : w ∈ c.source)
    {L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : HasFDerivWithinAt (Subtype.val ∘ (c.extend J2).symm) L (range J2) (c.extend J2 w)) :
    (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) w :
      E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      L.comp (fderivWithin ℝ (J2 ∘ ((chartAt H2 w).symm.trans c) ∘ J2.symm) (range J2) (extChartAt J2 w w)) := by
  have hwO : extChartAt J2 w w ∈ J2.symm ⁻¹' ((chartAt H2 w).symm.trans c).source := by
    change J2.symm (J2 (chartAt H2 w w)) ∈ ((chartAt H2 w).symm.trans c).source; rw [J2.left_inv]
    exact ⟨(chartAt H2 w).map_source (mem_chart_source _ _), by
      change (chartAt H2 w).symm (chartAt H2 w w) ∈ c.source; rw [(chartAt H2 w).left_inv (mem_chart_source _ _)]; exact hw⟩
  have htr := hasFDerivWithinAt_chartTrans (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w)) hc ⟨hwO, mem_range_self _⟩
  have hcomp_eq : (Subtype.val ∘ (extChartAt J2 w).symm) =ᶠ[𝓝[range J2] extChartAt J2 w w]
      (Subtype.val ∘ (c.extend J2).symm) ∘ (J2 ∘ ((chartAt H2 w).symm.trans c) ∘ J2.symm) := by
    filter_upwards [inter_mem_nhdsWithin _
      ((((chartAt H2 w).symm.trans c).open_source.preimage J2.continuous_symm).mem_nhds hwO)] with q ⟨_, _, hq2⟩
    have hq2' : (chartAt H2 w).symm (J2.symm q) ∈ c.source := hq2
    change ((chartAt H2 w).symm (J2.symm q)).1 = (c.symm (J2.symm (J2 (c ((chartAt H2 w).symm (J2.symm q)))))).1
    rw [J2.left_inv, c.left_inv hq2']
  have hval0 : (J2 ∘ ((chartAt H2 w).symm.trans c) ∘ J2.symm) (extChartAt J2 w w) = c.extend J2 w := by
    change J2 (c ((chartAt H2 w).symm (J2.symm (J2 (chartAt H2 w w))))) = J2 (c w)
    rw [J2.left_inv, (chartAt H2 w).left_inv (mem_chart_source _ w)]
  have hfd := ((hval0 ▸ hL).comp (extChartAt J2 w w) htr (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq
    hcomp_eq (hcomp_eq.self_of_nhdsWithin (mem_range_self _)) |>.fderivWithin (J2.uniqueDiffOn _ (mem_range_self _))
  have hmd : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) w :=
    (contMDiff_diskVal w).mdifferentiableAt (by simp)
  ext v
  simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_comp]
  exact congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M v) hfd

private lemma mfderiv_diskVal_injective (w : ClosedDiskTwo) :
    Injective (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) w) := by
  obtain ⟨c, hc, hwc⟩ := orientedClosedDiskTwo.orientAtlas_cover w
  have hc_max := orientedClosedDiskTwo.orientAtlas_subset hc
  have htr_inj : Injective (fderivWithin ℝ (J2 ∘ ((chartAt H2 w).symm.trans c) ∘ J2.symm) (range J2) (extChartAt J2 w w)) :=
    fderivWithin_chartTrans_injective (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w)) hc_max
      ⟨by change J2.symm (J2 (chartAt H2 w w)) ∈ ((chartAt H2 w).symm.trans c).source; rw [J2.left_inv]
          exact ⟨(chartAt H2 w).map_source (mem_chart_source _ _), by
            change (chartAt H2 w).symm (chartAt H2 w w) ∈ c.source; rw [(chartAt H2 w).left_inv (mem_chart_source _ _)]; exact hwc⟩,
       mem_range_self _⟩
  have hstereo : ∀ (sgn : ℝ) (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
      ((sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1)) → w ∈ (diskCollarChart e).source →
      ∃ L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2), Injective L ∧
        HasFDerivWithinAt (Subtype.val ∘ ((diskCollarChart e).extend J2).symm) L (range J2) ((diskCollarChart e).extend J2 w) := by
    intro sgn e he hw
    have hsgn : sgn ^ 2 = 1 := by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    refine ⟨fderiv ℝ (stereoRadialVec sgn) ((diskCollarChart e).extend J2 w),
      fun u v h ↦ det2_ne_zero_injective (det2_stereoRadialVec hsgn (show ((diskCollarChart e).extend J2 w).2 0 < 1 from
        ((diskCollarChart e).map_source hw).2)).ne' (by simpa using congrArg e2ToR2.symm h), ?_⟩
    have hEq : (Subtype.val ∘ ((diskCollarChart e).extend J2).symm) =ᶠ[𝓝[range J2] (diskCollarChart e).extend J2 w]
        stereoRadialVec sgn := by
      have hw' : (diskCollarChart e).extend J2 w ∈ J2.symm ⁻¹' (diskCollarChart e).target := by
        show J2.symm (J2 ((diskCollarChart e) w)) ∈ (diskCollarChart e).target
        rw [J2.left_inv]; exact (diskCollarChart e).map_source hw
      filter_upwards [inter_mem_nhdsWithin _ (((diskCollarChart e).open_target.preimage J2.continuous_symm).mem_nhds hw')] with q ⟨hq_rg, hqt⟩
      exact diskCollarChart_stereo_val_eq he hq_rg ((J2_symm_eq_of_mem_range hq_rg).2.1 ▸ hqt.2)
    exact ((contDiff_stereoRadialVec sgn).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      hEq (hEq.self_of_nhdsWithin (mem_range_self _))
  obtain ⟨L, hLinj, hLfd⟩ : ∃ L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2), Injective L ∧
      HasFDerivWithinAt (Subtype.val ∘ (c.extend J2).symm) L (range J2) (c.extend J2 w) := by
    rcases hc with rfl | rfl | rfl
    · refine ⟨e2ToR2.toContinuousLinearMap, e2ToR2.injective, ?_⟩
      have hEq : (Subtype.val ∘ (diskIntChart.extend J2).symm) =ᶠ[𝓝[range J2] diskIntChart.extend J2 w]
          fun q : E2 ↦ e2ToR2 q - WithLp.toLp 2 ![(0 : ℝ), 2] := by
        have hw' : diskIntChart.extend J2 w ∈ J2.symm ⁻¹' diskIntChart.target := by
          show J2.symm (J2 (diskIntChart w)) ∈ diskIntChart.target
          rw [J2.left_inv]; exact diskIntChart.map_source hwc
        filter_upwards [inter_mem_nhdsWithin _ ((diskIntChart.open_target.preimage J2.continuous_symm).mem_nhds hw')] with q ⟨hq_rg, hqt⟩
        obtain ⟨h1, h2, _⟩ := J2_symm_eq_of_mem_range hq_rg
        have hqt' : ((J2.symm q).1 0) ^ 2 + ((J2.symm q).2.1 0 - 2) ^ 2 < 1 := hqt
        have hlt : ‖WithLp.toLp 2 ![(J2.symm q).1 0, (J2.symm q).2.1 0 - 2]‖ ^ 2 < 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hqt'
        have hle : ‖WithLp.toLp 2 ![(J2.symm q).1 0, (J2.symm q).2.1 0 - 2]‖ ≤ 1 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(J2.symm q).1 0, (J2.symm q).2.1 0 - 2])]
        change (if h : ‖WithLp.toLp 2 ![(J2.symm q).1 0, (J2.symm q).2.1 0 - 2]‖ ≤ 1 then
          (⟨WithLp.toLp 2 ![(J2.symm q).1 0, (J2.symm q).2.1 0 - 2], _⟩ : ClosedDiskTwo) else ⟨0, _⟩).1 = _
        rw [dif_pos hle]; ext i; fin_cases i
        · change (J2.symm q).1 0 = q.1 0 - 0; rw [h1]; ring
        · change (J2.symm q).2.1 0 - 2 = q.2 0 - 2; rw [h2]
      have hfd : HasFDerivAt (fun q : E2 ↦ e2ToR2 q - WithLp.toLp 2 ![(0 : ℝ), 2]) e2ToR2.toContinuousLinearMap
          (diskIntChart.extend J2 w) := by
        simpa using e2ToR2.toContinuousLinearMap.hasFDerivAt.fun_sub (hasFDerivAt_const (WithLp.toLp 2 ![(0 : ℝ), 2]) _)
      exact hfd.hasFDerivWithinAt.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin (mem_range_self _))
    · exact hstereo 1 s1StereoChart0 (Or.inl ⟨rfl, rfl⟩) hwc
    · exact hstereo (-1) s1StereoChart1 (Or.inr ⟨rfl, rfl⟩) hwc
  rw [mfderiv_diskVal_in_chart hc_max hwc hLfd]; exact hLinj.comp htr_inj

/-- Canonical Euclidean framing map `UnitTangentBundle2 ClosedDiskTwo → SmoothSphere 1`. -/
def diskRayProj (z : UnitTangentBundle2 ClosedDiskTwo) : SmoothSphere 1 :=
  normalizeR2 (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2))
    z.proj (e2ToR2.symm z.2.1))

private lemma continuous_diskRayProj : Continuous diskRayProj := by
  rw [continuous_iff_continuousAt]; intro z₀
  let eW := chartAt H2 z₀.proj; let iW := achart H2 z₀.proj
  have heW_max : eW ∈ IsManifold.maximalAtlas J2 ∞ ClosedDiskTwo := IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  let F : E2 → EuclideanSpace ℝ (Fin 2) := Subtype.val ∘ (eW.extend J2).symm
  have hF_cd : ContDiffOn ℝ ∞ F (eW.extend J2 '' eW.source) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (e := eW) (e' := OpenPartialHomeomorph.refl _)
      heW_max (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin 2))))
      subset_rfl (fun _ _ ↦ mem_univ _)).mp contMDiff_diskVal.contMDiffOn
  have hF_ext : eW.extend J2 '' eW.source = range J2 ∩ J2.symm ⁻¹' eW.target := by
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨mem_range_self _, by show J2.symm (J2 (eW w)) ∈ eW.target; rw [J2.left_inv]; exact eW.map_source hw⟩
    · rintro ⟨hq, hqt⟩; refine ⟨eW.symm (J2.symm q), eW.map_target hqt, ?_⟩
      change J2 (eW (eW.symm (J2.symm q))) = q; rw [eW.right_inv hqt, J2.right_inv hq]
  have hF_at : ∀ w ∈ eW.source, HasFDerivWithinAt F (fderivWithin ℝ F (range J2) (eW.extend J2 w)) (range J2) (eW.extend J2 w) := fun w hw ↦ by
    have hnb : eW.extend J2 '' eW.source ∈ 𝓝[range J2] eW.extend J2 w := by
      rw [hF_ext]; exact inter_mem_nhdsWithin _ ((eW.open_target.preimage J2.continuous_symm).mem_nhds
        (by show J2.symm (J2 (eW w)) ∈ eW.target; rw [J2.left_inv]; exact eW.map_source hw))
    exact ((hF_cd.differentiableOn (by simp) _ ⟨w, hw, rfl⟩).mono_of_mem_nhdsWithin hnb).hasFDerivWithinAt
  have hF_df : ContinuousOn (fun q ↦ fderivWithin ℝ F (range J2) q) (eW.extend J2 '' eW.source) :=
    (hF_cd.continuousOn_fderivWithin (by rw [hF_ext]; exact J2.uniqueDiffOn.inter (eW.open_target.preimage J2.continuous_symm)) (by simp)).congr
      fun q hq ↦ by rw [hF_ext, fderivWithin_inter ((eW.open_target.preimage J2.continuous_symm).mem_nhds (hF_ext ▸ hq).2)]
  let U : Set (UnitTangentBundle2 ClosedDiskTwo) := UnitTangentBundle2.baseProj ⁻¹' eW.source
  have hL_eq : ∀ z ∈ U, ∀ v : E2,
      mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) z.proj v =
      fderivWithin ℝ F (range J2) (eW.extend J2 z.proj)
        ((tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj v) := fun z hz v ↦ by
    have h1 := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M v) (mfderiv_diskVal_in_chart heW_max hz (hF_at z.proj hz))
    exact h1
  have hcc_inv : ∀ z ∈ U, ∀ v : E2, (tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj
      ((tangentBundleCore J2 ClosedDiskTwo).coordChange iW (achart H2 z.proj) z.proj v) = v := fun z hz v ↦ by
    rw [(tangentBundleCore J2 ClosedDiskTwo).coordChange_comp iW (achart H2 z.proj) iW z.proj ⟨⟨hz, mem_chart_source _ _⟩, hz⟩]
    exact (tangentBundleCore J2 ClosedDiskTwo).coordChange_self iW z.proj hz v
  have hrel : ∀ z ∈ U, diskRayProj z = normalizeR2 (fderivWithin ℝ F (range J2) (eW.extend J2 z.proj)
      (e2ToR2.symm (((unitTangentCore ClosedDiskTwo).localTriv iW z).2).1)) := fun z hz ↦ by
    let u : SmoothSphere 1 := z.2
    have hcc_ne : e2ToR2 ((tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj (e2ToR2.symm u.1)) ≠ 0 :=
      fun h0 ↦ ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (by
        have h1 := (tangentBundleCore J2 ClosedDiskTwo).coordChange_comp (achart H2 z.proj) iW (achart H2 z.proj) z.proj
          ⟨⟨mem_chart_source _ _, hz⟩, mem_chart_source _ _⟩ (e2ToR2.symm u.1)
        rw [(tangentBundleCore J2 ClosedDiskTwo).coordChange_self _ _ (mem_chart_source _ _)] at h1
        have hcc0 : (tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj (e2ToR2.symm u.1) = 0 :=
          e2ToR2.injective (h0.trans (map_zero _).symm)
        rw [← h1, hcc0, map_zero]; exact (map_zero e2ToR2.symm).symm))
    have hvec_ne : fderivWithin ℝ F (range J2) (eW.extend J2 z.proj)
        ((tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj (e2ToR2.symm u.1)) ≠ 0 := by
      rw [← hL_eq z hz (e2ToR2.symm u.1)]
      intro h0; exact ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (mfderiv_diskVal_injective z.proj (h0.trans (map_zero _).symm)))
    change normalizeR2 (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Subtype.val z.proj (e2ToR2.symm u.1)) =
      normalizeR2 (fderivWithin ℝ F (range J2) (eW.extend J2 z.proj)
        (e2ToR2.symm (actUnit ((tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj) u).1))
    rw [hL_eq z hz (e2ToR2.symm u.1)]
    unfold actUnit; rw [normalizeR2_of_ne_zero hcc_ne, map_smul, e2ToR2.symm_apply_apply, map_smul]
    exact (normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hcc_ne)) hvec_ne).symm
  let vec : UnitTangentBundle2 ClosedDiskTwo → EuclideanSpace ℝ (Fin 2) := fun z ↦
    fderivWithin ℝ F (range J2) (eW.extend J2 z.proj) (e2ToR2.symm (((unitTangentCore ClosedDiskTwo).localTriv iW z).2).1)
  have hvec_cont : ContinuousOn vec U :=
    (hF_df.comp ((J2.continuous.comp_continuousOn eW.continuousOn_toFun).comp
      UnitTangentBundle2.continuous_baseProj.continuousOn (fun _ hz ↦ hz)) (fun z hz ↦ ⟨z.proj, hz, rfl⟩)).clm_apply
    (e2ToR2.symm.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (continuous_snd.comp_continuousOn ((unitTangentCore ClosedDiskTwo).localTriv iW).continuousOn_toFun)))
  have hvec_ne : ∀ z ∈ U, vec z ≠ 0 := fun z hz h0 ↦ by
    have hL_inj : Injective (fderivWithin ℝ F (range J2) (eW.extend J2 z.proj)) := fun u v huv ↦ by
      have h1 : (tangentBundleCore J2 ClosedDiskTwo).coordChange iW (achart H2 z.proj) z.proj u =
          (tangentBundleCore J2 ClosedDiskTwo).coordChange iW (achart H2 z.proj) z.proj v :=
        mfderiv_diskVal_injective z.proj (by
          rw [hL_eq z hz _, hL_eq z hz _, hcc_inv z hz u, hcc_inv z hz v]; exact huv)
      have h2 := congrArg ((tangentBundleCore J2 ClosedDiskTwo).coordChange (achart H2 z.proj) iW z.proj) h1
      rwa [hcc_inv z hz u, hcc_inv z hz v] at h2
    exact ne_zero_of_mem_unit_sphere ((unitTangentCore ClosedDiskTwo).localTriv iW z).2
      (e2ToR2.symm.injective (hL_inj (h0.trans (map_zero _).symm)))
  exact (((contMDiffOn_normalizeR2.continuousOn).comp hvec_cont hvec_ne).congr hrel z₀ (mem_chart_source _ _)).continuousAt
    ((eW.open_source.preimage UnitTangentBundle2.continuous_baseProj).mem_nhds (mem_chart_source _ _))

private lemma diskRayProj_collarOutward (z : SmoothSphere 1) :
    diskRayProj (collarOutwardSection diskTwoBoundaryCollar z) = z := by
  let L₁ : E2 →L[ℝ] E2 := mfderiv J2 J2 (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) (z, 0)
  let L₂ : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) (diskTwoBoundaryCollar.bdy z)
  let v0 : E2 := (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv0_norm : e2ToR2.symm (normalizeR2 (e2ToR2 v0)).1 = v0 := by
    have hv : e2ToR2 v0 = WithLp.toLp 2 ![(0 : ℝ), -1] := by
      ext i; fin_cases i
      · change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp
      · change ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1; simp
    have hnorm : ‖e2ToR2 v0‖ = 1 := by rw [hv, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [normalizeR2_of_ne_zero (by rw [← norm_ne_zero_iff, hnorm]; exact one_ne_zero), hnorm, inv_one, one_smul, e2ToR2.symm_apply_apply]
  have hL1_at : MDifferentiableAt J2 J2 (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) (z, 0) :=
    ((diskTwoBoundaryCollar.contMDiffOn_extendVal _).contMDiffAt
      ((isOpen_collarDomain (SmoothSphere 1)).mem_nhds (mem_collarDomain_zero z))).mdifferentiableAt (by simp)
  have h0val : diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) (z, 0) = diskTwoBoundaryCollar.bdy z :=
    diskTwoBoundaryCollar.extendVal_of_lt _ (mem_collarDomain_zero z)
  have hL2_at : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2))
      (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) (z, 0)) := (contMDiff_diskVal _).mdifferentiableAt (by simp)
  have hL1_ne : e2ToR2 (L₁ v0) ≠ 0 := by
    have hg_at : MDifferentiableAt J2 J2 (diskTwoBoundaryCollar.extendSymmVal (z, 0))
        (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) (z, 0)) :=
      h0val.symm ▸ ((diskTwoBoundaryCollar.contMDiffOn_extendSymmVal (z, 0)).contMDiffAt
        (diskTwoBoundaryCollar.isOpen_target.mem_nhds (diskTwoBoundaryCollar.bdy_mem_target z))).mdifferentiableAt (by simp)
    have hcomp_id : diskTwoBoundaryCollar.extendSymmVal (z, 0) ∘
        diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) =ᶠ[𝓝 (z, 0)] id := by
      filter_upwards [(isOpen_collarDomain (SmoothSphere 1)).mem_nhds (mem_collarDomain_zero z)] with p hp
      simp [diskTwoBoundaryCollar.extendVal_of_lt _ hp,
        diskTwoBoundaryCollar.extendSymmVal_of_mem _ (diskTwoBoundaryCollar.val_mem_target _), diskTwoBoundaryCollar.symmVal_val]
    have hlinv := (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (z, (0 : EuclideanHalfSpace 1)) hg_at hL1_at).symm.trans
      (hcomp_id.mfderiv_eq.trans mfderiv_id)
    intro h0
    have hv0 : v0 = 0 := by
      have h1 := congrArg (fun M : E2 →L[ℝ] E2 ↦ M v0) hlinv
      have hL10 : L₁ v0 = 0 := e2ToR2.injective (h0.trans (map_zero _).symm)
      change (mfderiv J2 J2 (diskTwoBoundaryCollar.extendSymmVal (z, 0)) _) (L₁ v0) = v0 at h1
      rw [hL10] at h1
      have hmz : (mfderiv J2 J2 (diskTwoBoundaryCollar.extendSymmVal (z, 0))
          (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) (z, 0)) : E2 →L[ℝ] E2) 0 = 0 := map_zero _
      exact (hmz.symm.trans h1).symm
    have : (-1 : ℝ) = 0 := by simpa [v0] using congrArg (fun w : E2 ↦ w.2 0) hv0
    norm_num at this
  have hcomp_val : L₂ (L₁ v0) = (2⁻¹ : ℝ) • z.1 := by
    have hcmp := mfderiv_comp (I := J2) (I' := J2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (z, (0 : EuclideanHalfSpace 1)) hL2_at hL1_at
    have h2 : L₂ (L₁ v0) = mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val ∘ diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) (z, 0) v0 := by
      have h1 := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M v0) hcmp
      change mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val ∘ _) (z, 0) v0 =
        (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Subtype.val (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) (z, 0))) (L₁ v0) at h1
      rw [h0val] at h1; exact h1.symm
    rw [h2]; let eS := chartAt (EuclideanSpace ℝ (Fin 1)) z
    let q₀ : E2 := (eS z, 0)
    have hq₀_rg : q₀ ∈ range J2 := ⟨(eS z, 0), rfl⟩
    have hmd_comp : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val ∘ diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) (z, 0) := hL2_at.comp (z, 0) hL1_at
    let g : E2 → EuclideanSpace ℝ (Fin 2) := fun q ↦ (1 - q.2 0 / 2) • (eS.symm q.1).1
    have hcongr : writtenInExtChartAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (z, (0 : EuclideanHalfSpace 1))
        (Subtype.val ∘ diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) =ᶠ[𝓝[range J2] q₀] g := by
      have hO : IsOpen (J2.symm ⁻¹' ((eS.prod (OpenPartialHomeomorph.refl _)).target ∩
          (eS.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain (SmoothSphere 1))) :=
        ((eS.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
          (eS.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain _)).preimage J2.continuous_symm
      have h0mem : q₀ ∈ J2.symm ⁻¹' ((eS.prod (OpenPartialHomeomorph.refl _)).target ∩
          (eS.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain (SmoothSphere 1)) :=
        ⟨⟨eS.map_source (mem_chart_source _ _), mem_univ _⟩, by
          change ((J2.symm q₀).2).1 0 < 1; rw [(J2_symm_eq_of_mem_range hq₀_rg).2.1]; norm_num [q₀]⟩
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds h0mem)] with q ⟨hq_rg, _, hq2⟩
      obtain ⟨hq1', hq2', hq0'⟩ := J2_symm_eq_of_mem_range hq_rg
      have hqlt : q.2 0 < 1 := hq2' ▸ hq2
      change (diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z) ((eS.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm q))).1 = g q
      rw [diskTwoBoundaryCollar.extendVal_of_lt _ hq2]
      change (max (min (1 - (J2.symm q).2.1 0 / 2) 1) 0) • (eS.symm (J2.symm q).1).1 = (1 - q.2 0 / 2) • (eS.symm q.1).1
      rw [hq1', hq2', min_eq_left (by linarith), max_eq_left (by linarith)]
    have heS_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) (eS z) := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
      exact ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z))))).contDiffAt
        (eS.open_target.mem_nhds (eS.map_source (mem_chart_source _ _)))).differentiableAt (by simp)
    let p2 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have h1r : HasFDerivAt (fun q : E2 ↦ 1 - q.2 0 / 2) (-(2⁻¹ : ℝ) • p2) q₀ := by
      have h := (hasFDerivAt_const (1 : ℝ) q₀).fun_sub (p2.hasFDerivAt.const_mul (2⁻¹ : ℝ))
      have heq : (fun q : E2 ↦ 1 - q.2 0 / 2) = fun q : E2 ↦ 1 - 2⁻¹ * p2 q := funext fun q ↦ by simp [p2, div_eq_inv_mul]
      rw [heq]; refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hsc : HasFDerivAt (fun q : E2 ↦ (eS.symm q.1).1)
        ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) (eS z)).comp (ContinuousLinearMap.fst ℝ _ _)) q₀ := by
      change HasFDerivAt ((fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) ∘ Prod.fst) _ q₀
      exact heS_diff.hasFDerivAt.comp q₀ (hasFDerivAt_fst (𝕜 := ℝ))
    have hfd := ((h1r.smul hsc).hasFDerivWithinAt.congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hq₀_rg)).fderivWithin (J2.uniqueDiffOn _ hq₀_rg)
    have hq0 : extChartAt J2 (z, (0 : EuclideanHalfSpace 1)) (z, 0) = q₀ := rfl
    have heval := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M v0) hfd
    have hmf : mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val ∘ diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z)) (z, 0) v0 =
        fderivWithin ℝ (writtenInExtChartAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (z, (0 : EuclideanHalfSpace 1))
          (Subtype.val ∘ diskTwoBoundaryCollar.extendVal (diskTwoBoundaryCollar.bdy z))) (range J2) q₀ v0 := by
      simp only [mfderiv, hmd_comp, ↓reduceIte, hq0]; rfl
    rw [hmf, heval]
    have hfst0 : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) v0 = 0 := rfl
    have hp2v0 : p2 v0 = -1 := by simp [p2, v0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      hfst0, map_zero, smul_zero, zero_add, hp2v0, q₀, eS.left_inv (mem_chart_source _ _)]
    norm_num
  unfold diskRayProj collarOutwardSection collarNormalSection
  change normalizeR2 (L₂ (e2ToR2.symm (actUnit L₁ (normalizeR2 (e2ToR2 v0))).1)) = z
  unfold actUnit; rw [hv0_norm, normalizeR2_of_ne_zero hL1_ne, map_smul, e2ToR2.symm_apply_apply, map_smul, hcomp_val, smul_smul]
  rw [normalizeR2_smul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hL1_ne)) (by norm_num)) (ne_zero_of_mem_unit_sphere z)]
  exact normalizeR2_unit z

/-! ### 2. Spin Structure on `ClosedDiskTwo` and Boundary Restriction -/

private abbrev DiskSpinTotal : Type :=
  {p : UnitTangentBundle2 ClosedDiskTwo × SmoothSphere 1 // diskRayProj p.1 = sqS1 p.2}

private def diskSpinProj (p : DiskSpinTotal) : UnitTangentBundle2 ClosedDiskTwo := p.1.1

private def diskSpinDeck (p : DiskSpinTotal) : DiskSpinTotal :=
  ⟨(p.1.1, boundingSpinCircle.deck p.1.2), p.2.trans (boundingSpinCircle.proj_deck p.1.2).symm⟩

private lemma diskSpinProj_local_homeo (p₀ : DiskSpinTotal) :
    ∃ ψ : OpenPartialHomeomorph DiskSpinTotal (UnitTangentBundle2 ClosedDiskTwo),
      p₀ ∈ ψ.source ∧ EqOn diskSpinProj ψ ψ.source := by
  obtain ⟨V, U, s, hVo, hpV, hUo, hpU, _, _, hU, hV, hs⟩ := boundingSpinCircle.evenlyCoveredAt p₀.1.2
  let O : Set (UnitTangentBundle2 ClosedDiskTwo) := diskRayProj ⁻¹' U
  let V' : Set DiskSpinTotal := {p : DiskSpinTotal | p.1.1 ∈ O ∧ p.1.2 ∈ V}
  let sec : UnitTangentBundle2 ClosedDiskTwo → DiskSpinTotal := fun z ↦
    open Classical in if hz : z ∈ O then ⟨(z, s (diskRayProj z)), (hU (diskRayProj z) hz).2.symm⟩ else p₀
  have hsec_cont : ContinuousOn sec O := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Continuous.subtype_mk (continuous_subtype_val.prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hs.continuousOn).comp
        (Continuous.subtype_mk (continuous_diskRayProj.comp continuous_subtype_val) fun z ↦ z.2))) _).congr
      fun z ↦ by dsimp only [sec, Set.domRestrict_apply]; rw [dif_pos z.2]; exact Subtype.ext (Prod.ext rfl rfl)
  have hval_cont : Continuous (fun p : DiskSpinTotal ↦ p.1) := continuous_subtype_val
  refine ⟨{
    toFun := diskSpinProj, invFun := sec, source := V', target := O
    map_source' := fun _ hp ↦ hp.1
    map_target' := fun z hz ↦ by dsimp only [sec]; rw [dif_pos hz]; exact ⟨hz, (hU (diskRayProj z) hz).1⟩
    left_inv' := fun p hp ↦ by
      apply Subtype.ext; dsimp only [sec, diskSpinProj]; rw [dif_pos hp.1]
      exact Prod.ext rfl (by change s (diskRayProj p.1.1) = p.1.2; rw [p.2]; exact hV p.1.2 hp.2)
    right_inv' := fun z hz ↦ by dsimp only [sec]; rw [dif_pos hz]; rfl
    open_source := ((hUo.preimage continuous_diskRayProj).preimage (continuous_fst.comp hval_cont)).inter
      (hVo.preimage (continuous_snd.comp hval_cont))
    open_target := hUo.preimage continuous_diskRayProj
    continuousOn_toFun := (continuous_fst.comp hval_cont).continuousOn
    continuousOn_invFun := hsec_cont }, ⟨by change diskRayProj p₀.1.1 ∈ U; rw [p₀.2]; exact hpU, hpV⟩, fun _ _ ↦ rfl⟩

private def diskSpinCover : SmoothDoubleCover.{0} I_UT (UnitTangentBundle2 ClosedDiskTwo) :=
  let hval : Continuous (fun p : DiskSpinTotal ↦ p.1) := continuous_subtype_val
  SmoothDoubleCover.ofTopDoubleCover I_UT DiskSpinTotal diskSpinProj diskSpinDeck
    (continuous_fst.comp hval)
    (Continuous.subtype_mk ((continuous_fst.comp hval).prodMk
      (boundingSpinCircle.continuous_deck.comp (continuous_snd.comp hval))) _)
    (fun p ↦ Subtype.ext (Prod.ext rfl (boundingSpinCircle.deck_deck p.1.2)))
    (fun p h ↦ boundingSpinCircle.deck_ne p.1.2 (congrArg (Prod.snd ∘ Subtype.val) h))
    (fun _ ↦ rfl)
    (fun z ↦ let ⟨u, hu⟩ := boundingSpinCircle.proj_surjective (diskRayProj z); ⟨⟨(z, u), hu.symm⟩, rfl⟩)
    (fun p q h ↦ by
      rcases boundingSpinCircle.fiber_two p.1.2 q.1.2 (p.2.symm.trans ((congrArg diskRayProj h).trans q.2)) with h2 | h2
      · exact Or.inl (Subtype.ext (Prod.ext h.symm h2))
      · exact Or.inr (Subtype.ext (Prod.ext h.symm h2)))
    diskSpinProj_local_homeo

/-- The unique spin structure on the closed 2-disk `ClosedDiskTwo`. -/
def diskSpinStructure : SpinStructure2.{0} ClosedDiskTwo where
  toCover := diskSpinCover
  fiber_connected w := by
    let L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : ClosedDiskTwo → EuclideanSpace ℝ (Fin 2)) w
    let eL' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveEndo (L.toLinearMap.comp e2ToR2.symm.toLinearMap)
        ((mfderiv_diskVal_injective w).comp e2ToR2.symm.injective)).toContinuousLinearEquiv
    let invRay : SmoothSphere 1 → SmoothSphere 1 := fun v ↦ normalizeR2 (eL'.symm v.1)
    have hinvRay_cont : Continuous invRay :=
      (contMDiffOn_normalizeR2.continuousOn).comp_continuous (eL'.symm.continuous.comp continuous_subtype_val)
        (fun v h0 ↦ ne_zero_of_mem_unit_sphere v (eL'.symm.injective (h0.trans (map_zero _).symm)))
    have hinvRay_right : ∀ v : SmoothSphere 1, diskRayProj ⟨w, invRay v⟩ = v := fun v ↦ by
      have hne : eL'.symm v.1 ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere v (eL'.symm.injective (h0.trans (map_zero _).symm))
      change normalizeR2 (L (e2ToR2.symm (normalizeR2 (eL'.symm v.1)).1)) = v
      rw [normalizeR2_of_ne_zero hne, map_smul, map_smul]
      change normalizeR2 (‖eL'.symm v.1‖⁻¹ • eL' (eL'.symm v.1)) = v
      rw [eL'.apply_symm_apply, normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (ne_zero_of_mem_unit_sphere v)]
      exact normalizeR2_unit v
    have hinvRay_left : ∀ u : SmoothSphere 1, invRay (diskRayProj ⟨w, u⟩) = u := fun u ↦ by
      have hne : eL' u.1 ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere u (eL'.injective (h0.trans (map_zero _).symm))
      change normalizeR2 (eL'.symm (normalizeR2 (eL' u.1)).1) = u
      rw [normalizeR2_of_ne_zero hne, map_smul, eL'.symm_apply_apply,
        normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (ne_zero_of_mem_unit_sphere u)]
      exact normalizeR2_unit u
    let triv := (unitTangentCore ClosedDiskTwo).localTriv (achart H2 w)
    have hmk_eq : ∀ u : SmoothSphere 1, triv.toOpenPartialHomeomorph.symm (w, u) = (⟨w, u⟩ : UnitTangentBundle2 ClosedDiskTwo) := fun u ↦ by
      refine Bundle.TotalSpace.ext (triv.proj_symm_apply' (mem_chart_source _ w)) (heq_of_eq ?_)
      change (unitTangentCore ClosedDiskTwo).coordChange (achart H2 w) (achart H2 w) w u = u
      exact (unitTangentCore ClosedDiskTwo).coordChange_self (achart H2 w) w (mem_chart_source _ w) u
    let γ : SmoothSphere 1 → DiskSpinTotal := fun u ↦ ⟨(⟨w, invRay (sqS1 u)⟩, u), hinvRay_right (sqS1 u)⟩
    have hγ_cont : Continuous γ := by
      have h1 : Continuous (fun u : SmoothSphere 1 ↦ (⟨w, invRay (sqS1 u)⟩ : UnitTangentBundle2 ClosedDiskTwo)) :=
        (triv.continuousOn_invFun.comp_continuous
          (continuous_const.prodMk (hinvRay_cont.comp boundingSpinCircle.continuous_proj))
          (fun _ ↦ ⟨mem_chart_source _ w, mem_univ _⟩)).congr fun u ↦ hmk_eq (invRay (sqS1 u))
      exact Continuous.subtype_mk (h1.prodMk continuous_id) _
    have himg : diskSpinCover.proj ⁻¹' {z : UnitTangentBundle2 ClosedDiskTwo | z.proj = w} = Set.range γ := by
      ext ⟨⟨⟨w', u⟩, s⟩, h⟩; constructor
      · intro hw'
        have hw_eq : w' = w := hw'
        subst hw_eq
        let u' : SmoothSphere 1 := u
        have hu_eq : invRay (sqS1 s) = u' := by
          have h' : diskRayProj ⟨w', u'⟩ = sqS1 s := h
          rw [← h']; exact hinvRay_left u'
        exact ⟨s, Subtype.ext (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq hu_eq)) rfl)⟩
      · rintro ⟨s', hs'⟩; exact congrArg (fun p : DiskSpinTotal ↦ p.1.1.proj) hs'.symm
    rw [himg]; exact isConnected_range hγ_cont

/-- Restricting `diskSpinStructure` to `∂D² = S¹` along `diskTwoBoundaryCollar` yields the
nontrivial (connected) bounding spin structure `boundingSpinCircle`. -/
def diskSpinStructure_restrictLeft_iso :
    SpinStructure1Iso (diskSpinStructure.restrictLeft diskTwoBoundaryCollar) boundingSpinCircle :=
  let f : boundingSpinCircle.Total → (diskSpinStructure.restrictLeft diskTwoBoundaryCollar).Total :=
    fun u ↦ ⟨(sqS1 u, ⟨(collarOutwardSection diskTwoBoundaryCollar (sqS1 u), u),
      diskRayProj_collarOutward (sqS1 u)⟩), rfl⟩
  SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := boundingSpinCircle) (P₂ := diskSpinStructure.restrictLeft diskTwoBoundaryCollar) f
    (Continuous.subtype_mk
      (boundingSpinCircle.continuous_proj.prodMk
        (Continuous.subtype_mk
          (((contMDiff_collarNormalSection diskTwoBoundaryCollar (by norm_num : (-1 : ℝ) ≠ 0)).continuous.comp
            boundingSpinCircle.continuous_proj).prodMk continuous_id) _)) _)
    (fun _ ↦ rfl)
    (fun u ↦ Subtype.ext (Prod.ext (boundingSpinCircle.proj_deck u)
      (Subtype.ext (Prod.ext (congrArg (collarOutwardSection diskTwoBoundaryCollar) (boundingSpinCircle.proj_deck u)) rfl)))))

end SymmetryPhysics.Topology.GeometricBordism
