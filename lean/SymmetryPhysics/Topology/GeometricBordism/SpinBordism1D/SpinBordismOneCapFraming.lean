/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordismOneCap
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TopCoverAndPushUT

/-!
# Disk-Collar Cap Immersion Framing, Overlap Trivialization, and Outward Normal Homotopy

Builds on `SpinBordismOneCap` to establish the tangent-ray bundle properties needed for the
Mayer–Vietoris comparison on `W ∪_{S¹} D²`:

1. **Smooth immersion (`mfderiv_capMap_injective`):** `capMap c` has injective manifold derivative
   throughout `capOpen c`.
2. **Canonical Euclidean framing and trivializations (`capRayProj`, `capRayTriv`,
   `capOverlapTriv`):** `mfderiv (capMap c)` induces a continuous framing
   `capRayProj c : baseProj ⁻¹' capOpen c → SmoothSphere 1` that trivializes `UnitTangentBundle2`
   over `capOpen c` and over the overlap `U₁ ∩ capOpen c`.
3. **Outward normal section at collar depth `1/2` (`collarOutwardHalf`,
   `collarOutwardHalf_homotopic`, `capRayProj_pushUT_collarOutwardHalf`):** the outward normal
   section at collar depth `1/2` is homotopic to `collarOutwardSection c` and maps under
   `capRayProj c ∘ pushUT ι₁` to the antipodal map `negSphere1`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

local instance : ChartedSpace H2 ClosedDiskTwo := instChartedSpaceClosedDiskTwo
local instance : IsManifold J2 ∞ ClosedDiskTwo := instIsManifoldClosedDiskTwo

/-! ### 1. Elementary 2×2 Matrix Inverse for Continuous Fiber Trivialization -/

section Inv2x2

private def eR2₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private def eR2₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private def detR2 (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M eR2₀ 0 * M eR2₁ 1 - M eR2₁ 0 * M eR2₀ 1

private def invR2 (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(M eR2₁ 1 * v 0 - M eR2₁ 0 * v 1) / detR2 M,
                  (-M eR2₀ 1 * v 0 + M eR2₀ 0 * v 1) / detR2 M]

private lemma apply_eq_basis (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : M v = v 0 • M eR2₀ + v 1 • M eR2₁ := by
  have hv : v = v 0 • eR2₀ + v 1 • eR2₁ := by ext i; fin_cases i <;> simp [eR2₀, eR2₁]
  conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]

private lemma detR2_ne_zero_of_injective {M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hM : Injective M) : detR2 M ≠ 0 := by
  intro h0
  have hv₁ : M (WithLp.toLp 2 ![M eR2₁ 1, -M eR2₀ 1]) = 0 := by
    rw [apply_eq_basis]; ext i; fin_cases i <;> [ (change M eR2₁ 1 * M eR2₀ 0 + -M eR2₀ 1 * M eR2₁ 0 = 0; unfold detR2 at h0; linarith); (change M eR2₁ 1 * M eR2₀ 1 + -M eR2₀ 1 * M eR2₁ 1 = 0; ring) ]
  have hv₂ : M (WithLp.toLp 2 ![-M eR2₁ 0, M eR2₀ 0]) = 0 := by
    rw [apply_eq_basis]; ext i; fin_cases i <;> [ (change -M eR2₁ 0 * M eR2₀ 0 + M eR2₀ 0 * M eR2₁ 0 = 0; ring); (change -M eR2₁ 0 * M eR2₀ 1 + M eR2₀ 0 * M eR2₁ 1 = 0; unfold detR2 at h0; linarith) ]
  have h1 := hM (hv₁.trans (map_zero M).symm); have h2 := hM (hv₂.trans (map_zero M).symm)
  have he0 : M eR2₀ = 0 := by ext i; fin_cases i <;> [ exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h2; exact neg_eq_zero.mp (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h1) ]
  exact one_ne_zero (by simpa [eR2₀] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (hM (he0.trans (map_zero M).symm)) : (1 : ℝ) = 0)

private lemma apply_invR2 {M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hM : Injective M) (v : EuclideanSpace ℝ (Fin 2)) : M (invR2 M v) = v := by
  have hd : detR2 M ≠ 0 := detR2_ne_zero_of_injective hM
  rw [apply_eq_basis]; ext i; fin_cases i
  · change (M eR2₁ 1 * v 0 - M eR2₁ 0 * v 1) / detR2 M * M eR2₀ 0 + (-M eR2₀ 1 * v 0 + M eR2₀ 0 * v 1) / detR2 M * M eR2₁ 0 = v 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; unfold detR2; ring
  · change (M eR2₁ 1 * v 0 - M eR2₁ 0 * v 1) / detR2 M * M eR2₀ 1 + (-M eR2₀ 1 * v 0 + M eR2₀ 0 * v 1) / detR2 M * M eR2₁ 1 = v 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; unfold detR2; ring

end Inv2x2

section CapFraming

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace H2 W] [IsManifold J2 ∞ W]
  (c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W)

/-! ### 2. Smooth Immersion `capMap` and Continuously Varying Chart Derivatives -/

lemma mfderiv_capMap_in_chart {ch : OpenPartialHomeomorph (capGluingData c).GluedManifold H2}
    (hch : ch ∈ IsManifold.maximalAtlas J2 ∞ (capGluingData c).GluedManifold)
    {z : (capGluingData c).GluedManifold} (hz : z ∈ capOpen c) (hzm : z ∈ ch.source)
    {L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : HasFDerivWithinAt (capMap c ∘ (ch.extend J2).symm) L (range J2) (ch.extend J2 z)) :
    (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      L.comp (fderivWithin ℝ (J2 ∘ ((chartAt H2 z).symm.trans ch) ∘ J2.symm) (range J2) (extChartAt J2 z z)) := by
  have hwO : extChartAt J2 z z ∈ J2.symm ⁻¹' ((chartAt H2 z).symm.trans ch).source := by
    show J2.symm (J2 (chartAt H2 z z)) ∈ ((chartAt H2 z).symm.trans ch).source; rw [J2.left_inv]
    exact ⟨(chartAt H2 z).map_source (mem_chart_source _ _), by
      show (chartAt H2 z).symm (chartAt H2 z z) ∈ ch.source
      rw [(chartAt H2 z).left_inv (mem_chart_source _ _)]; exact hzm⟩
  have htr := hasFDerivWithinAt_chartTrans (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z)) hch
    ⟨hwO, mem_range_self _⟩
  have hcomp_eq : (capMap c ∘ (extChartAt J2 z).symm) =ᶠ[𝓝[range J2] extChartAt J2 z z]
      (capMap c ∘ (ch.extend J2).symm) ∘ (J2 ∘ ((chartAt H2 z).symm.trans ch) ∘ J2.symm) := by
    filter_upwards [inter_mem_nhdsWithin _
      ((((chartAt H2 z).symm.trans ch).open_source.preimage J2.continuous_symm).mem_nhds hwO)] with q ⟨_, _, hq2⟩
    have hq2' : (chartAt H2 z).symm (J2.symm q) ∈ ch.source := hq2
    change capMap c ((chartAt H2 z).symm (J2.symm q)) =
      capMap c (ch.symm (J2.symm (J2 (ch ((chartAt H2 z).symm (J2.symm q))))))
    rw [J2.left_inv, ch.left_inv hq2']
  have hval0 : (J2 ∘ ((chartAt H2 z).symm.trans ch) ∘ J2.symm) (extChartAt J2 z z) = ch.extend J2 z := by
    change J2 (ch ((chartAt H2 z).symm (J2.symm (J2 (chartAt H2 z z))))) = J2 (ch z)
    rw [J2.left_inv, (chartAt H2 z).left_inv (mem_chart_source _ z)]
  have hfd := ((hval0 ▸ hL).comp (extChartAt J2 z z) htr (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq
    hcomp_eq (hcomp_eq.self_of_nhdsWithin (mem_range_self _)) |>.fderivWithin (J2.uniqueDiffOn _ (mem_range_self _))
  have hmd : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z :=
    (((contMDiffOn_capMap_capOpen c) z hz).contMDiffAt ((isOpen_capOpen c).mem_nhds hz)).mdifferentiableAt (by simp)
  ext v; simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_comp]
  exact congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M v) hfd

lemma mfderiv_capMap_injective {z : (capGluingData c).GluedManifold} (hz : z ∈ capOpen c) :
    Injective (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z) := by
  let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
  have hnb_of : ∀ (ch : OpenPartialHomeomorph D.GluedManifold H2) {q}, q ∈ ch.source →
      ch.extend J2 '' ch.source ∈ 𝓝[range J2] ch.extend J2 q := fun ch {q} hq ↦ by
    have h := extend_image_J2_cap ch univ; simp only [inter_univ, preimage_univ] at h; rw [h]
    exact inter_mem_nhdsWithin _ ((ch.open_target.preimage J2.continuous_symm).mem_nhds
      (by show J2.symm (J2 (ch q)) ∈ ch.target; rw [J2.left_inv]; exact ch.map_source hq))
  have hvia : ∀ (ch : OpenPartialHomeomorph D.GluedManifold H2)
      (hch : ch ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold) (hzm : z ∈ ch.source)
      (L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)), Injective L →
      HasFDerivWithinAt (capMap c ∘ (ch.extend J2).symm) L (range J2) (ch.extend J2 z) →
      Injective (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z) := fun ch hch hzm L hLinj hL ↦ by
    rw [mfderiv_capMap_in_chart c hch hz hzm hL]
    refine hLinj.comp (fderivWithin_chartTrans_injective (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z)) hch ?_)
    exact ⟨by show J2.symm (J2 (chartAt H2 z z)) ∈ ((chartAt H2 z).symm.trans ch).source; rw [J2.left_inv]
              exact ⟨(chartAt H2 z).map_source (mem_chart_source _ _), by
                show (chartAt H2 z).symm (chartAt H2 z z) ∈ ch.source
                rw [(chartAt H2 z).left_inv (mem_chart_source _ _)]; exact hzm⟩, mem_range_self _⟩
  rcases hz with ⟨w₂, hw₂, rfl⟩ | hs
  · let ch := D.rightChart ⟨0, by simp⟩ diskIntChart
    have hch_max : ch ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inl (Or.inr ⟨⟨0, by simp⟩, diskIntChart, Or.inl rfl, rfl⟩))
    have hmem : D.ι₂ w₂ ∈ ch.source := D.mem_rightChart_source hw₂
      (lt_of_le_of_ne (mem_closedBall_zero_iff.mp w₂.2) fun h1 ↦
        hw₂ ⟨⟨w₂.1, by simpa [Metric.mem_sphere] using h1⟩, Subtype.ext (congrArg Subtype.val (diskTwoBoundaryCollar_bdy _))⟩)
    refine hvia ch hch_max hmem e2ToR2.toContinuousLinearMap e2ToR2.injective ?_
    have hfd : HasFDerivWithinAt (fun q : E2 ↦ e2ToR2 q - WithLp.toLp 2 ![(0 : ℝ), 2]) e2ToR2.toContinuousLinearMap (range J2) (ch.extend J2 (D.ι₂ w₂)) := by
      have h1 := e2ToR2.toContinuousLinearMap.hasFDerivAt.fun_sub (hasFDerivAt_const (WithLp.toLp 2 ![(0 : ℝ), 2]) (ch.extend J2 (D.ι₂ w₂)))
      rw [sub_zero] at h1; exact h1.hasFDerivWithinAt
    exact hfd.congr_of_eventuallyEq (Filter.mem_of_superset (hnb_of ch hmem) (capMap_comp_rightChart c)) (capMap_comp_rightChart c _ ⟨_, hmem, rfl⟩)
  · have hstereo : ∀ (sgn : ℝ) (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
        ((sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1)) → (D.seamToFun x₀ z).1 ∈ e.source →
        Injective (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z) := fun sgn e he hze ↦ by
      have hsgn : sgn ^ 2 = 1 := by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      let ch := D.seamChart x₀ e
      have hch_max : ch ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
        seamChart_mem_maximalAtlas c x₀ (by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact s1StereoChart0_mem_maximalAtlas; exact s1StereoChart1_mem_maximalAtlas)
      have hmem : z ∈ ch.source := ⟨hs, hze, mem_univ _⟩
      have hq2lt : (seamAff (ch.extend J2 z)).2 0 < 1 := by
        have ht2 : (D.seamToFun x₀ z).2.1 0 < 2 := ((D.seamHomeo x₀).map_source hs).2
        change (1 / 2 : ℝ) * (D.seamToFun x₀ z).2.1 0 - 1 / 2 < 1; linarith
      have hL_inj : Injective ((fderiv ℝ (stereoRadialVec sgn) (seamAff (ch.extend J2 z))).comp seamAffL) := by
        have hdet2 : det2 ((e2ToR2.symm.toContinuousLinearMap.comp (fderiv ℝ (stereoRadialVec sgn) (seamAff (ch.extend J2 z)))).comp seamAffL) ≠ 0 := by
          rw [det2_comp, show det2 seamAffL = 1 / 2 by unfold det2; simp [seamAffL]]; linarith [det2_stereoRadialVec hsgn hq2lt]
        intro u v huv; exact det2_ne_zero_injective hdet2 (by simpa [ContinuousLinearMap.comp_apply] using congrArg e2ToR2.symm huv)
      refine hvia ch hch_max hmem ((fderiv ℝ (stereoRadialVec sgn) (seamAff (ch.extend J2 z))).comp seamAffL) hL_inj ?_
      have haff_fd : HasFDerivAt seamAff seamAffL (ch.extend J2 z) := by
        have h1 := seamAffL.hasFDerivAt.fun_sub (hasFDerivAt_const ((0, WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) : E2) (ch.extend J2 z))
        rw [sub_zero] at h1; exact h1
      have hfd : HasFDerivWithinAt (stereoRadialVec sgn ∘ seamAff) ((fderiv ℝ (stereoRadialVec sgn) (seamAff (ch.extend J2 z))).comp seamAffL) (range J2) (ch.extend J2 z) :=
        (((contDiff_stereoRadialVec sgn).differentiable (by simp) _).hasFDerivAt.comp (ch.extend J2 z) haff_fd).hasFDerivWithinAt
      exact hfd.congr_of_eventuallyEq (Filter.mem_of_superset (hnb_of ch hmem) (capMap_comp_seamChart c x₀ sgn e he)) (capMap_comp_seamChart c x₀ sgn e he _ ⟨_, hmem, rfl⟩)
    by_cases h0 : (D.seamToFun x₀ z).1.1 0 ≠ -1
    · exact hstereo 1 s1StereoChart0 (Or.inl ⟨rfl, rfl⟩) h0
    · exact hstereo (-1) s1StereoChart1 (Or.inr ⟨rfl, rfl⟩) (fun h ↦ h0 (by linarith))

private lemma capMap_chart_fderiv_continuousOn (w₀ : (capGluingData c).GluedManifold) :
    let eW := chartAt H2 w₀
    ContinuousOn (fun w ↦ fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w))
      (eW.source ∩ capOpen c) ∧
    ∀ w ∈ eW.source ∩ capOpen c,
      (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) w : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w)).comp
          ((tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange (achart H2 w) (achart H2 w₀) w) := by
  let eW := chartAt H2 w₀; let F := capMap c ∘ (eW.extend J2).symm
  have heW_max : eW ∈ IsManifold.maximalAtlas J2 ∞ (capGluingData c).GluedManifold :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  have hF_cd : ContDiffOn ℝ ∞ F (eW.extend J2 '' (eW.source ∩ capOpen c)) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (e := eW) (e' := OpenPartialHomeomorph.refl _)
      heW_max (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin 2))))
      inter_subset_left (fun _ _ ↦ mem_univ _)).mp ((contMDiffOn_capMap_capOpen c).mono inter_subset_right)
  have hOp : IsOpen (J2.symm ⁻¹' (eW.target ∩ eW.symm ⁻¹' capOpen c)) :=
    (eW.continuousOn_invFun.isOpen_inter_preimage eW.open_target (isOpen_capOpen c)).preimage J2.continuous_symm
  have hF_ext := extend_image_J2_cap eW (capOpen c)
  have hF_df : ContinuousOn (fun q ↦ fderivWithin ℝ F (range J2) q) (eW.extend J2 '' (eW.source ∩ capOpen c)) :=
    (hF_cd.continuousOn_fderivWithin (by rw [hF_ext]; exact J2.uniqueDiffOn.inter hOp) (by simp)).congr
      fun q hq ↦ by rw [hF_ext, fderivWithin_inter (hOp.mem_nhds (hF_ext ▸ hq).2)]
  refine ⟨hF_df.comp (J2.continuous.comp_continuousOn (eW.continuousOn_toFun.mono inter_subset_left))
    (fun w hw ↦ ⟨w, hw, rfl⟩), fun w hw ↦ ?_⟩
  have hnb : eW.extend J2 '' (eW.source ∩ capOpen c) ∈ 𝓝[range J2] eW.extend J2 w := by
    rw [hF_ext]; exact inter_mem_nhdsWithin _ (hOp.mem_nhds
      ⟨by show J2.symm (J2 (eW w)) ∈ eW.target; rw [J2.left_inv]; exact eW.map_source hw.1,
       by show eW.symm (J2.symm (J2 (eW w))) ∈ capOpen c; rw [J2.left_inv, eW.left_inv hw.1]; exact hw.2⟩)
  exact mfderiv_capMap_in_chart c heW_max hw.2 hw.1
    (((hF_cd.differentiableOn (by simp) _ ⟨w, hw, rfl⟩).mono_of_mem_nhdsWithin hnb).hasFDerivWithinAt)

private lemma fderivWithin_capMap_injective {w₀ w : (capGluingData c).GluedManifold}
    (hw : w ∈ (chartAt H2 w₀).source ∩ capOpen c) :
    Injective (fderivWithin ℝ (capMap c ∘ ((chartAt H2 w₀).extend J2).symm) (range J2) ((chartAt H2 w₀).extend J2 w)) := by
  let iW : atlas H2 (capGluingData c).GluedManifold := achart H2 w₀
  have hL := (capMap_chart_fderiv_continuousOn c w₀).2 w hw
  have hcc : ∀ v : E2, (tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange (achart H2 w) iW w
      ((tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange iW (achart H2 w) w v) = v := fun v ↦ by
    rw [(tangentBundleCore J2 _).coordChange_comp iW (achart H2 w) iW w ⟨⟨hw.1, mem_chart_source _ _⟩, hw.1⟩]
    exact (tangentBundleCore J2 _).coordChange_self iW w hw.1 v
  intro u v huv
  have h1 : (tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange iW (achart H2 w) w u =
      (tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange iW (achart H2 w) w v := by
    apply mfderiv_capMap_injective c hw.2
    have hu := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M ((tangentBundleCore J2 _).coordChange iW (achart H2 w) w u)) hL
    have hv := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M ((tangentBundleCore J2 _).coordChange iW (achart H2 w) w v)) hL
    have hmid : (fderivWithin ℝ (capMap c ∘ ((chartAt H2 w₀).extend J2).symm) (range J2) ((chartAt H2 w₀).extend J2 w) ∘L (tangentBundleCore J2 _).coordChange (achart H2 w) iW w)
        ((tangentBundleCore J2 _).coordChange iW (achart H2 w) w u) =
      (fderivWithin ℝ (capMap c ∘ ((chartAt H2 w₀).extend J2).symm) (range J2) ((chartAt H2 w₀).extend J2 w) ∘L (tangentBundleCore J2 _).coordChange (achart H2 w) iW w)
        ((tangentBundleCore J2 _).coordChange iW (achart H2 w) w v) := by simp only [ContinuousLinearMap.comp_apply, hcc]; exact huv
    exact hu.trans (hmid.trans hv.symm)
  exact (hcc u).symm.trans ((congrArg ((tangentBundleCore J2 _).coordChange (achart H2 w) iW w) h1).trans (hcc v))

/-! ### 3. Canonical Euclidean Framing `capRayProj` and Bundle Trivializations -/

/-- Continuous Euclidean framing `baseProj ⁻¹' capOpen c → SmoothSphere 1` induced by `capMap c`. -/
def capRayProj :
    C(↥(UnitTangentBundle2.baseProj ⁻¹' capOpen c :
        Set (UnitTangentBundle2 (capGluingData c).GluedManifold)), SmoothSphere 1) where
  toFun z := normalizeR2 (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z.1.proj (e2ToR2.symm z.1.2.1))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro z₀
    let w₀ := z₀.1.proj; let eW := chartAt H2 w₀
    let iW : atlas H2 (capGluingData c).GluedManifold := achart H2 w₀
    obtain ⟨hF_cont, hL_eq⟩ := capMap_chart_fderiv_continuousOn c w₀
    let U : Set ↥(UnitTangentBundle2.baseProj ⁻¹' capOpen c : Set (UnitTangentBundle2 (capGluingData c).GluedManifold)) :=
      {z | z.1.proj ∈ eW.source}
    have hUo : IsOpen U := (eW.open_source.preimage UnitTangentBundle2.continuous_baseProj).preimage continuous_subtype_val
    let vec : ↥(UnitTangentBundle2.baseProj ⁻¹' capOpen c : Set (UnitTangentBundle2 (capGluingData c).GluedManifold)) →
        EuclideanSpace ℝ (Fin 2) := fun z ↦
      fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z.1.proj)
        (e2ToR2.symm (((unitTangentCore (capGluingData c).GluedManifold).localTriv iW z.1).2).1)
    have hrel : ∀ z ∈ U, normalizeR2 (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) z.1.proj (e2ToR2.symm z.1.2.1)) =
        normalizeR2 (vec z) := fun z hz ↦ by
      let u : SmoothSphere 1 := z.1.2
      have hcc_ne : e2ToR2 ((tangentBundleCore J2 (capGluingData c).GluedManifold).coordChange (achart H2 z.1.proj) iW z.1.proj
          (e2ToR2.symm u.1)) ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (by
        have h1 := (tangentBundleCore J2 _).coordChange_comp (achart H2 z.1.proj) iW (achart H2 z.1.proj)
          z.1.proj ⟨⟨mem_chart_source _ _, hz⟩, mem_chart_source _ _⟩ (e2ToR2.symm u.1)
        rw [(tangentBundleCore J2 _).coordChange_self _ _ (mem_chart_source _ _)] at h1
        rw [← h1, e2ToR2.injective (h0.trans (map_zero _).symm), map_zero]; exact (map_zero e2ToR2.symm).symm))
      have hL := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M (e2ToR2.symm u.1)) (hL_eq z.1.proj ⟨hz, z.2⟩)
      have hvec_ne : fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z.1.proj)
          ((tangentBundleCore J2 _).coordChange (achart H2 z.1.proj) iW z.1.proj (e2ToR2.symm u.1)) ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective
          (mfderiv_capMap_injective c z.2 ((hL.trans h0).trans (map_zero _).symm)))
      refine (congrArg normalizeR2 hL).trans ?_
      change normalizeR2 (fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z.1.proj)
          ((tangentBundleCore J2 _).coordChange (achart H2 z.1.proj) iW z.1.proj (e2ToR2.symm u.1))) =
        normalizeR2 (fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 z.1.proj)
          (e2ToR2.symm (actUnit ((tangentBundleCore J2 _).coordChange (achart H2 z.1.proj) iW z.1.proj) u).1))
      unfold actUnit; rw [normalizeR2_of_ne_zero hcc_ne, map_smul, e2ToR2.symm_apply_apply, map_smul]
      exact (normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hcc_ne)) hvec_ne).symm
    have hvec_cont : ContinuousOn vec U :=
      (hF_cont.comp (UnitTangentBundle2.continuous_baseProj.comp continuous_subtype_val).continuousOn
        (fun z hz ↦ ⟨hz, z.2⟩)).clm_apply
      (e2ToR2.symm.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
        (continuous_snd.comp_continuousOn (((unitTangentCore _).localTriv iW).continuousOn_toFun.comp
          continuous_subtype_val.continuousOn (fun _ hz ↦ hz)))))
    have hvec_ne : ∀ z ∈ U, vec z ≠ 0 := fun z hz h0 ↦
      ne_zero_of_mem_unit_sphere ((unitTangentCore _).localTriv iW z.1).2
        (e2ToR2.symm.injective (fderivWithin_capMap_injective c ⟨hz, z.2⟩ (h0.trans (map_zero _).symm)))
    exact (((contMDiffOn_normalizeR2.continuousOn).comp hvec_cont hvec_ne).congr hrel z₀
      (mem_chart_source _ _)).continuousAt (hUo.mem_nhds (mem_chart_source _ _))

private def capMapLin (w : ↥(capOpen c)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) w.1 : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp e2ToR2.symm.toContinuousLinearMap

private lemma capMapLin_inj (w : ↥(capOpen c)) : Injective (capMapLin c w) :=
  (mfderiv_capMap_injective c w.2).comp e2ToR2.symm.injective

private def capRayTrivInv (p : ↥(capOpen c) × SmoothSphere 1) :
    ↥(UnitTangentBundle2.baseProj ⁻¹' capOpen c : Set (UnitTangentBundle2 (capGluingData c).GluedManifold)) :=
  ⟨⟨p.1.1, normalizeR2 (invR2 (capMapLin c p.1) p.2.1)⟩, p.1.2⟩

/-- Global trivialization of `UnitTangentBundle2` over `capOpen c` via `capRayProj c`. -/
def capRayTriv :
    ↥(UnitTangentBundle2.baseProj ⁻¹' capOpen c : Set (UnitTangentBundle2 (capGluingData c).GluedManifold)) ≃ₜ
      ↥(capOpen c) × SmoothSphere 1 where
  toFun z := (⟨z.1.proj, z.2⟩, capRayProj c z)
  invFun := capRayTrivInv c
  left_inv := fun ⟨⟨w, u⟩, hw⟩ ↦ Subtype.ext <| Bundle.TotalSpace.ext rfl <| heq_of_eq <| by
    let u' : SmoothSphere 1 := u; let M := capMapLin c ⟨w, hw⟩; have hM := capMapLin_inj c ⟨w, hw⟩
    have hne : M u'.1 ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere u' (hM (h0.trans (map_zero _).symm))
    change normalizeR2 (invR2 M (normalizeR2 (M u'.1)).1) = u'; rw [normalizeR2_of_ne_zero hne]
    have hsmul : invR2 M (‖M u'.1‖⁻¹ • M u'.1) = ‖M u'.1‖⁻¹ • u'.1 := by apply hM; rw [apply_invR2 hM, map_smul]
    rw [hsmul, normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (ne_zero_of_mem_unit_sphere u')]
    exact normalizeR2_unit u'
  right_inv := fun ⟨w, v⟩ ↦ Prod.ext rfl <| by
    let M := capMapLin c w; have hM := capMapLin_inj c w
    have hne : invR2 M v.1 ≠ 0 := fun h0 ↦
      ne_zero_of_mem_unit_sphere v ((apply_invR2 hM v.1).symm.trans ((congrArg M h0).trans (map_zero _)))
    change normalizeR2 (M (normalizeR2 (invR2 M v.1)).1) = v
    rw [normalizeR2_of_ne_zero hne, map_smul, apply_invR2 hM,
      normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (ne_zero_of_mem_unit_sphere v)]
    exact normalizeR2_unit v
  continuous_toFun := (Continuous.subtype_mk (UnitTangentBundle2.continuous_baseProj.comp
    continuous_subtype_val) (fun z ↦ z.2)).prodMk (capRayProj c).continuous
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun ⟨w₀, v₀⟩ ↦ ?_)
    let eW := chartAt H2 w₀.1; let iW : atlas H2 (capGluingData c).GluedManifold := achart H2 w₀.1
    let triv := (unitTangentCore (capGluingData c).GluedManifold).localTriv iW
    obtain ⟨hF_cont, hL_eq⟩ := capMap_chart_fderiv_continuousOn c w₀.1
    let Mloc : ↥(capOpen c) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun w ↦
      (fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w.1)).comp e2ToR2.symm.toContinuousLinearMap
    let O : Set (↥(capOpen c) × SmoothSphere 1) := {p | p.1.1 ∈ eW.source}
    have hOo : IsOpen O := (eW.open_source.preimage continuous_subtype_val).preimage continuous_fst
    have hMloc_inj : ∀ w : ↥(capOpen c), w.1 ∈ eW.source → Injective (Mloc w) := fun w hw ↦
      (fderivWithin_capMap_injective c ⟨hw, w.2⟩).comp e2ToR2.symm.injective
    have hloc_eq : ∀ p ∈ O, (capRayTrivInv c p).1 = triv.toOpenPartialHomeomorph.symm
        (p.1.1, normalizeR2 (invR2 (Mloc p.1) p.2.1)) := fun p hp ↦ by
      let M := capMapLin c p.1; have hM := capMapLin_inj c p.1
      have hne_loc : invR2 (Mloc p.1) p.2.1 ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unit_sphere p.2 ((apply_invR2 (hMloc_inj p.1 hp) p.2.1).symm.trans ((congrArg (Mloc p.1) h0).trans (map_zero _)))
      have hne_M : invR2 M p.2.1 ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unit_sphere p.2 ((apply_invR2 hM p.2.1).symm.trans ((congrArg M h0).trans (map_zero _)))
      have htr : triv (capRayTrivInv c p).1 = (p.1.1, normalizeR2 (invR2 (Mloc p.1) p.2.1)) := by
        refine Prod.ext rfl ?_
        have hcc_eq : e2ToR2 ((tangentBundleCore J2 _).coordChange (achart H2 p.1.1) iW p.1.1
            (e2ToR2.symm (invR2 M p.2.1))) = invR2 (Mloc p.1) p.2.1 := by
          apply hMloc_inj p.1 hp; rw [apply_invR2 (hMloc_inj p.1 hp)]
          have hL := congrArg (fun L : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L (e2ToR2.symm (invR2 M p.2.1))) (hL_eq p.1.1 ⟨hp, p.1.2⟩)
          change fderivWithin ℝ (capMap c ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 p.1.1)
            (e2ToR2.symm (e2ToR2 ((tangentBundleCore J2 _).coordChange (achart H2 p.1.1) iW p.1.1
              (e2ToR2.symm (invR2 M p.2.1))))) = p.2.1
          rw [e2ToR2.symm_apply_apply]; exact hL.symm.trans (apply_invR2 hM p.2.1)
        change actUnit ((tangentBundleCore J2 _).coordChange (achart H2 p.1.1) iW p.1.1)
          (normalizeR2 (invR2 M p.2.1)) = normalizeR2 (invR2 (Mloc p.1) p.2.1)
        unfold actUnit; rw [normalizeR2_of_ne_zero hne_M, map_smul, map_smul, map_smul, hcc_eq]
        exact normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hne_M)) hne_loc
      rw [← htr]; exact (triv.left_inv hp).symm
    have heval : ∀ (e : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        ContinuousOn (fun p : ↥(capOpen c) × SmoothSphere 1 ↦ (Mloc p.1 e) i) O := fun e i ↦
      (EuclideanSpace.proj i).continuous.comp_continuousOn
        ((hF_cont.comp (continuous_subtype_val.comp continuous_fst).continuousOn (fun p hp ↦ ⟨hp, p.1.2⟩)).clm_apply
          (continuousOn_const (c := e2ToR2.symm e)))
    have hdet_cont : ContinuousOn (fun p : ↥(capOpen c) × SmoothSphere 1 ↦ detR2 (Mloc p.1)) O :=
      ((heval eR2₀ 0).mul (heval eR2₁ 1)).sub ((heval eR2₁ 0).mul (heval eR2₀ 1))
    have hinvR2_cont : ContinuousOn (fun p : ↥(capOpen c) × SmoothSphere 1 ↦ invR2 (Mloc p.1) p.2.1) O := by
      have hv : ∀ i : Fin 2, ContinuousOn (fun p : ↥(capOpen c) × SmoothSphere 1 ↦ p.2.1 i) O := fun i ↦
        ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (((heval eR2₁ 1).mul (hv 0)).sub ((heval eR2₁ 0).mul (hv 1))).div hdet_cont
          (fun p hp ↦ detR2_ne_zero_of_injective (hMloc_inj p.1 hp))
      · exact ((((heval eR2₀ 1).neg).mul (hv 0)).add ((heval eR2₀ 0).mul (hv 1))).div hdet_cont
          (fun p hp ↦ detR2_ne_zero_of_injective (hMloc_inj p.1 hp))
    have hrhs_cont : ContinuousAt (fun p : ↥(capOpen c) × SmoothSphere 1 ↦
        triv.toOpenPartialHomeomorph.symm (p.1.1, normalizeR2 (invR2 (Mloc p.1) p.2.1))) (w₀, v₀) :=
      (triv.continuousOn_invFun.continuousAt (triv.open_target.mem_nhds ⟨mem_chart_source _ _, mem_univ _⟩)).comp
        ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (((contMDiffOn_normalizeR2.continuousOn).comp hinvR2_cont fun p hp h0 ↦
            ne_zero_of_mem_unit_sphere p.2 ((apply_invR2 (hMloc_inj p.1 hp) p.2.1).symm.trans
              ((congrArg (Mloc p.1) h0).trans (map_zero _)))).continuousAt (hOo.mem_nhds (mem_chart_source _ _))))
    refine hrhs_cont.congr ?_
    filter_upwards [hOo.mem_nhds (mem_chart_source _ _)] with p hp; exact (hloc_eq p hp).symm

/-- Trivialization of `UnitTangentBundle2` over the overlap `U₁ ∩ capOpen c`. -/
def capOverlapTriv :
    ↥(UnitTangentBundle2.baseProj ⁻¹' ((capGluingData c).U₁ ∩ capOpen c) : Set (UnitTangentBundle2 (capGluingData c).GluedManifold)) ≃ₜ
      ↥((capGluingData c).U₁ ∩ capOpen c) × SmoothSphere 1 where
  toFun z := (⟨z.1.proj, z.2⟩, capRayProj c ⟨z.1, z.2.2⟩)
  invFun p := ⟨((capRayTriv c).symm (⟨p.1.1, p.1.2.2⟩, p.2)).1, p.1.2.1, p.1.2.2⟩
  left_inv z := Subtype.ext <| by change ((capRayTriv c).symm ((capRayTriv c) ⟨z.1, z.2.2⟩)).1 = z.1; exact congrArg Subtype.val ((capRayTriv c).symm_apply_apply ⟨z.1, z.2.2⟩)
  right_inv p := Prod.ext (Subtype.ext <| by change (((capRayTriv c) ((capRayTriv c).symm (⟨p.1.1, p.1.2.2⟩, p.2))).1).1 = p.1.1; exact congrArg (fun q : ↥(capOpen c) × SmoothSphere 1 ↦ q.1.1) ((capRayTriv c).apply_symm_apply (⟨p.1.1, p.1.2.2⟩, p.2)))
    (by change ((capRayTriv c) ((capRayTriv c).symm (⟨p.1.1, p.1.2.2⟩, p.2))).2 = p.2; exact congrArg Prod.snd ((capRayTriv c).apply_symm_apply (⟨p.1.1, p.1.2.2⟩, p.2)))
  continuous_toFun := (Continuous.subtype_mk (UnitTangentBundle2.continuous_baseProj.comp continuous_subtype_val) (fun z ↦ z.2)).prodMk ((capRayProj c).continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun z ↦ z.2.2)))
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp ((capRayTriv c).symm.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) (fun p ↦ p.1.2.2)).prodMk continuous_snd))) (fun p ↦ ⟨p.1.2.1, p.1.2.2⟩)

/-! ### 4. Outward Normal Section at Collar Depth `1/2`, Homotopy, and Antipodal Image -/

private def outwardVecE2 : E2 := (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
private def outwardUnit : SmoothSphere 1 := normalizeR2 (e2ToR2 outwardVecE2)

private lemma e2ToR2_symm_outwardUnit : e2ToR2.symm outwardUnit.1 = outwardVecE2 := by
  have hv : e2ToR2 outwardVecE2 = WithLp.toLp 2 ![(0 : ℝ), -1] := by ext i; fin_cases i <;> [ (change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp); (change ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1; simp) ]
  have hn : ‖e2ToR2 outwardVecE2‖ = 1 := by rw [hv, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  unfold outwardUnit; rw [normalizeR2_of_ne_zero (by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero), hn, inv_one, one_smul, e2ToR2.symm_apply_apply]

private lemma continuous_collarSection_outward :
    Continuous (fun p : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ (⟨p, outwardUnit⟩ : UnitTangentBundle2 (SmoothSphere 1 × EuclideanHalfSpace 1))) := by
  rw [continuous_iff_continuousAt]; intro p₀
  let i₀ : atlas H2 (SmoothSphere 1 × EuclideanHalfSpace 1) := achart H2 p₀
  let triv := (unitTangentCore (SmoothSphere 1 × EuclideanHalfSpace 1)).localTriv i₀
  have htr_eq : ∀ p ∈ i₀.1.source, (⟨p, outwardUnit⟩ : UnitTangentBundle2 (SmoothSphere 1 × EuclideanHalfSpace 1)) = triv.toOpenPartialHomeomorph.symm (p, outwardUnit) := fun p hp ↦ by
    have hcc : (tangentBundleCore J2 (SmoothSphere 1 × EuclideanHalfSpace 1)).coordChange (achart H2 p) i₀ p outwardVecE2 = outwardVecE2 := by
      have hmd := (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 1)) (chart_mem_atlas _ p.1) (chart_mem_atlas _ p₀.1)).1
      have hdiff : DifferentiableAt ℝ ((chartAt (EuclideanSpace ℝ (Fin 1)) p₀.1) ∘ (chartAt (EuclideanSpace ℝ (Fin 1)) p.1).symm) (chartAt _ p.1 p.1) :=
        (hmd.contDiffAt (by simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
          ((chartAt _ p.1).symm.trans (chartAt _ p₀.1)).open_source.mem_nhds ⟨(chartAt _ p.1).map_source (mem_chart_source _ _), by simp [(chartAt _ p.1).left_inv (mem_chart_source _ _), hp.1]⟩)).differentiableAt (by simp)
      have hfd : HasFDerivWithinAt (i₀.1.extend J2 ∘ (extChartAt J2 p).symm)
          (((fderiv ℝ ((chartAt _ p₀.1) ∘ (chartAt _ p.1).symm) (chartAt _ p.1 p.1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))
          (range J2) (extChartAt J2 p p) := by
        refine ((hdiff.hasFDerivAt.comp (extChartAt J2 p p) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).prodMk (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).hasFDerivWithinAt.congr ?_ ?_
        · rintro ⟨x, t⟩ ⟨⟨_, t'⟩, hqt⟩; have ht : t = (𝓡∂ 1) t' := by simpa [J2] using (congrArg Prod.snd hqt).symm
          exact Prod.ext rfl (by change (𝓡∂ 1) ((𝓡∂ 1).symm t) = t; rw [ht, (𝓡∂ 1).left_inv])
        · exact Prod.ext rfl (by change (𝓡∂ 1) ((𝓡∂ 1).symm ((𝓡∂ 1) p.2)) = (𝓡∂ 1) p.2; rw [(𝓡∂ 1).left_inv])
      rw [tangentBundleCore_coordChange]
      exact (congrArg (fun L : E2 →L[ℝ] E2 ↦ L outwardVecE2) (hfd.fderivWithin (J2.uniqueDiffOn _ (mem_range_self _)))).trans (by simp [outwardVecE2])
    have htr : triv ⟨p, outwardUnit⟩ = (p, outwardUnit) := Prod.ext rfl (by change actUnit ((tangentBundleCore J2 _).coordChange (achart H2 p) i₀ p) outwardUnit = outwardUnit; unfold actUnit; rw [e2ToR2_symm_outwardUnit, hcc]; rfl)
    rw [← htr]; exact (triv.left_inv hp).symm
  have h1 : ContinuousAt (fun q : (SmoothSphere 1 × EuclideanHalfSpace 1) × SmoothSphere 1 ↦ triv.toOpenPartialHomeomorph.symm q) (p₀, outwardUnit) :=
    triv.continuousOn_invFun.continuousAt (triv.open_target.mem_nhds ⟨mem_chart_source _ _, mem_univ _⟩)
  have h2 : ContinuousAt (fun p : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ (p, outwardUnit)) p₀ := continuousAt_id.prodMk continuousAt_const
  refine (ContinuousAt.comp (g := fun q ↦ triv.toOpenPartialHomeomorph.symm q) (f := fun p ↦ (p, outwardUnit)) h1 h2).congr ?_
  filter_upwards [i₀.1.open_source.mem_nhds (mem_chart_source _ _)] with p hp; exact (htr_eq p hp).symm

omit [T2Space W] [IsManifold J2 ∞ W] in
private lemma mfderiv_extendVal_injective (p : SmoothSphere 1 × EuclideanHalfSpace 1)
    (hp : p ∈ collarDomain (SmoothSphere 1)) :
    Injective (mfderiv J2 J2 (c.extendVal (c.bdy (smoothSphereBasepoint 1))) p) := by
  let w₀ := c.bdy (smoothSphereBasepoint 1)
  have hf := ((c.contMDiffOn_extendVal w₀ p hp).contMDiffAt ((isOpen_collarDomain _).mem_nhds hp)).mdifferentiableAt (by simp)
  have hfp : c.extendVal w₀ p = c.val ⟨p, hp⟩ := c.extendVal_of_lt w₀ hp
  have hg := (hfp.symm ▸ (c.contMDiffOn_extendSymmVal (smoothSphereBasepoint 1, 0) _ (c.val_mem_target _)).contMDiffAt
    (c.isOpen_target.mem_nhds (c.val_mem_target _))).mdifferentiableAt (by simp)
  have hid : c.extendSymmVal (smoothSphereBasepoint 1, 0) ∘ c.extendVal w₀ =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_collarDomain _).mem_nhds hp] with q hq
    simp [c.extendVal_of_lt w₀ hq, c.extendSymmVal_of_mem _ (c.val_mem_target _), c.symmVal_val]
  have hcmp := (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) p hg hf).symm.trans (hid.mfderiv_eq.trans mfderiv_id)
  intro u v huv
  have hu := congrArg (fun L : E2 →L[ℝ] E2 ↦ L u) hcmp; have hv := congrArg (fun L : E2 →L[ℝ] E2 ↦ L v) hcmp
  change (mfderiv J2 J2 _ _) (mfderiv J2 J2 _ p u) = u at hu
  change (mfderiv J2 J2 _ _) (mfderiv J2 J2 _ p v) = v at hv
  rw [← hu, ← hv, huv]

/-- Outward normal section of `UnitTangentBundle2 W` along the collar circle at depth `1/2`. -/
def collarOutwardHalf : C(SmoothSphere 1, UnitTangentBundle2 W) where
  toFun z := pushUT (c.extendVal (c.bdy (smoothSphereBasepoint 1)))
    ⟨(z, mkHalf (1 / 2) (by norm_num)), outwardUnit⟩
  continuous_toFun :=
    (continuousOn_pushUT (isOpen_collarDomain _) (c.contMDiffOn_extendVal _) (mfderiv_extendVal_injective c)).comp_continuous
      (continuous_collarSection_outward.comp (continuous_id.prodMk continuous_const))
      fun z ↦ by change (mkHalf (1 / 2) (by norm_num)).1 0 < 1; norm_num [mkHalf]

omit [T2Space W] in
lemma collarOutwardHalf_homotopic :
    ContinuousMap.Homotopic (⟨collarOutwardSection c, (contMDiff_collarNormalSection c (by norm_num : (-1 : ℝ) ≠ 0)).continuous⟩ : C(SmoothSphere 1, UnitTangentBundle2 W)) (collarOutwardHalf c) := by
  let w₀ := c.bdy (smoothSphereBasepoint 1)
  refine ⟨{
    toFun := fun p ↦ pushUT (c.extendVal w₀) ⟨(p.2, mkHalfClamped (p.1.1 / 2)), outwardUnit⟩
    continuous_toFun :=
      (continuousOn_pushUT (isOpen_collarDomain _) (c.contMDiffOn_extendVal w₀) (mfderiv_extendVal_injective c)).comp_continuous
        (continuous_collarSection_outward.comp (continuous_snd.prodMk (continuous_mkHalfClamped.comp ((continuous_subtype_val.comp continuous_fst).div_const 2))))
        fun p ↦ by change (mkHalfClamped (p.1.1 / 2)).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [p.1.2.1])]; linarith [p.1.2.2]
    map_zero_left := fun z ↦ by
      rw [show mkHalfClamped ((0 : unitInterval).1 / 2) = (0 : EuclideanHalfSpace 1) by ext i; fin_cases i; simp [mkHalfClamped_val_zero]]
      have hcg : c.extendVal w₀ =ᶠ[𝓝 (z, (0 : EuclideanHalfSpace 1))] c.extendVal (c.bdy z) := by
        filter_upwards [(isOpen_collarDomain _).mem_nhds (mem_collarDomain_zero z)] with q hq; rw [c.extendVal_of_lt w₀ hq, c.extendVal_of_lt _ hq]
      rw [pushUT_congr hcg]; exact Bundle.TotalSpace.ext (c.extendVal_of_lt (c.bdy z) (mem_collarDomain_zero z)) (heq_of_eq rfl)
    map_one_left := fun z ↦ by
      rw [show mkHalfClamped ((1 : unitInterval).1 / 2) = mkHalf (1 / 2) (by norm_num) by ext i; fin_cases i; simp [mkHalfClamped_val_zero, mkHalf]]; rfl }⟩

/-- Antipodal map `z ↦ -z` on `SmoothSphere 1`. -/
def negSphere1 : C(SmoothSphere 1, SmoothSphere 1) where
  toFun z := ⟨-z.1, by simp [norm_eq_of_mem_sphere]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.neg)
    (fun z ↦ by simp [norm_eq_of_mem_sphere])

omit [T2Space W] [IsManifold J2 ∞ W] in
private lemma collarHalf_not_bdy (z : SmoothSphere 1) :
    c.val ⟨(z, mkHalf (1 / 2) (by norm_num)), by change (1 / 2 : ℝ) < 1; norm_num⟩ ∉ Set.range c.bdy := by
  rintro ⟨y, hy⟩
  have h0 := congrArg (fun p : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ p.2.1 0)
    ((c.symmVal_bdy y).symm.trans ((congrArg (fun w : c.targetOpen ↦ c.symmVal w) (Subtype.ext hy)).trans (c.symmVal_val _)))
  change (0 : ℝ) = 1 / 2 at h0; norm_num at h0

lemma collarOutwardHalf_proj_mem_overlap (z : SmoothSphere 1) :
    (capGluingData c).ι₁ (collarOutwardHalf c z).proj ∈ (capGluingData c).U₁ ∩ capOpen c := by
  let D := capGluingData c; have hlt : (mkHalf (1 / 2) (by norm_num)).1 0 < 1 := by norm_num [mkHalf]
  rw [show (collarOutwardHalf c z).proj = c.val ⟨(z, mkHalf (1 / 2) (by norm_num)), hlt⟩ from c.extendVal_of_lt _ hlt]
  refine ⟨⟨_, collarHalf_not_bdy c z, rfl⟩, Or.inr ?_⟩
  change c.val ⟨(z, mkHalf (1 / 2) (by norm_num)), hlt⟩ ∈ D.ι₁ ⁻¹' D.U_seam
  rw [D.preimage_ι₁_U_seam]; exact c.val_mem_target _

lemma capRayProj_pushUT_collarOutwardHalf (z : SmoothSphere 1) :
    capRayProj c ⟨pushUT (capGluingData c).ι₁ (collarOutwardHalf c z),
      (collarOutwardHalf_proj_mem_overlap c z).2⟩ = negSphere1 z := by
  let D := capGluingData c; let w₀ := c.bdy (smoothSphereBasepoint 1)
  let p₀ : SmoothSphere 1 × EuclideanHalfSpace 1 := (z, mkHalf (1 / 2) (by norm_num))
  have hp₀ : p₀ ∈ collarDomain (SmoothSphere 1) := by change (1 / 2 : ℝ) < 1; norm_num
  have hnotbdy : c.extendVal w₀ p₀ ∉ Set.range c.bdy := by rw [c.extendVal_of_lt w₀ hp₀]; exact collarHalf_not_bdy c z
  have hmd1 : MDifferentiableAt J2 J2 (c.extendVal w₀) p₀ :=
    ((c.contMDiffOn_extendVal w₀ p₀ hp₀).contMDiffAt ((isOpen_collarDomain _).mem_nhds hp₀)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt J2 J2 D.ι₁ (c.extendVal w₀ p₀) :=
    ((contMDiffAt_subtype_iff (U := D.complBdy₁Open) (f := D.ι₁) (x := ⟨c.extendVal w₀ p₀, hnotbdy⟩)).mp
      ((contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.contMDiff).contMDiffAt)).mdifferentiableAt (by simp)
  have hmd3 : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) (D.ι₁ (c.extendVal w₀ p₀)) :=
    (((contMDiffOn_capMap_capOpen c) _ (collarOutwardHalf_proj_mem_overlap c z).2).contMDiffAt
      ((isOpen_capOpen c).mem_nhds (collarOutwardHalf_proj_mem_overlap c z).2)).mdifferentiableAt (by simp)
  have hpush : pushUT D.ι₁ (collarOutwardHalf c z) = pushUT (D.ι₁ ∘ c.extendVal w₀) ⟨p₀, outwardUnit⟩ :=
    (pushUT_comp hmd1 hmd2 (mfderiv_extendVal_injective c p₀ hp₀)).symm
  let L₁ : E2 →L[ℝ] E2 := mfderiv J2 J2 (D.ι₁ ∘ c.extendVal w₀) p₀
  let L₂ : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c) (D.ι₁ (c.extendVal w₀ p₀))
  have hcomp_val : L₂ (L₁ outwardVecE2) = -(2⁻¹ : ℝ) • z.1 := by
    have hcmp := congrArg (fun M : E2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ M outwardVecE2)
      (mfderiv_comp (I := J2) (I' := J2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀ hmd3 (hmd2.comp p₀ hmd1))
    change mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c ∘ (D.ι₁ ∘ c.extendVal w₀)) p₀ outwardVecE2 =
      L₂ (L₁ outwardVecE2) at hcmp
    rw [← hcmp]; let eS := chartAt (EuclideanSpace ℝ (Fin 1)) z
    let q₀ : E2 := (eS z, (mkHalf (1 / 2) (by norm_num)).1)
    have hq₀_rg : q₀ ∈ range J2 := ⟨(eS z, mkHalf (1 / 2) (by norm_num)), rfl⟩
    let g : E2 → EuclideanSpace ℝ (Fin 2) := fun q ↦ (1 + q.2 0 / 2) • (eS.symm q.1).1
    have hcongr : writtenInExtChartAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p₀ (capMap c ∘ (D.ι₁ ∘ c.extendVal w₀))
        =ᶠ[𝓝[range J2] q₀] g := by
      have hO : IsOpen (J2.symm ⁻¹' ((eS.prod (OpenPartialHomeomorph.refl _)).target ∩
          (eS.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain (SmoothSphere 1))) :=
        ((eS.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
          (eS.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain _)).preimage J2.continuous_symm
      have h0m : q₀ ∈ J2.symm ⁻¹' ((eS.prod (OpenPartialHomeomorph.refl _)).target ∩
          (eS.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain (SmoothSphere 1)) :=
        ⟨⟨eS.map_source (mem_chart_source _ _), mem_univ _⟩, by
          change (J2.symm q₀).2.1 0 < 1; rw [(J2_symm_eq_of_mem_range hq₀_rg).2.1]; norm_num [q₀, mkHalf]⟩
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds h0m)] with q ⟨hq_rg, _, hq2⟩
      obtain ⟨hq1', hq2', _⟩ := J2_symm_eq_of_mem_range hq_rg
      change capMap c (D.ι₁ (c.extendVal w₀ ((eS.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm q)))) = g q
      rw [c.extendVal_of_lt w₀ hq2, capMap_ι₁_collar c (c.val_mem_target _), c.symmVal_val]
      change (1 + (J2.symm q).2.1 0 / 2) • (eS.symm (J2.symm q).1).1 = (1 + q.2 0 / 2) • (eS.symm q.1).1
      rw [hq1', hq2']
    have heS_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) (eS z) := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
      exact ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z))))).contDiffAt
        (eS.open_target.mem_nhds (eS.map_source (mem_chart_source _ _)))).differentiableAt (by simp)
    let p2 : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have h1r : HasFDerivAt (fun q : E2 ↦ 1 + q.2 0 / 2) ((2⁻¹ : ℝ) • p2) q₀ := by
      have h := (hasFDerivAt_const (1 : ℝ) q₀).fun_add (p2.hasFDerivAt.const_mul (2⁻¹ : ℝ))
      rw [show (fun q : E2 ↦ 1 + q.2 0 / 2) = fun q : E2 ↦ 1 + 2⁻¹ * p2 q from funext fun q ↦ by simp [p2, div_eq_inv_mul]]
      exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hsc : HasFDerivAt (fun q : E2 ↦ (eS.symm q.1).1)
        ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) (eS z)).comp (ContinuousLinearMap.fst ℝ _ _)) q₀ := by
      change HasFDerivAt ((fun y : EuclideanSpace ℝ (Fin 1) ↦ (eS.symm y).1) ∘ Prod.fst) _ q₀
      exact heS_diff.hasFDerivAt.comp q₀ (hasFDerivAt_fst (𝕜 := ℝ))
    have hfd := ((h1r.smul hsc).hasFDerivWithinAt.congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hq₀_rg)).fderivWithin (J2.uniqueDiffOn _ hq₀_rg)
    have hmd_all : MDifferentiableAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c ∘ (D.ι₁ ∘ c.extendVal w₀)) p₀ :=
      hmd3.comp p₀ (hmd2.comp p₀ hmd1)
    rw [show mfderiv J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (capMap c ∘ (D.ι₁ ∘ c.extendVal w₀)) p₀ outwardVecE2 =
        fderivWithin ℝ (writtenInExtChartAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p₀ (capMap c ∘ (D.ι₁ ∘ c.extendVal w₀)))
          (range J2) q₀ outwardVecE2 by simp only [mfderiv, hmd_all, ↓reduceIte]; rfl, hfd]
    have hfst0 : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) outwardVecE2 = 0 := rfl
    have hp2v0 : p2 outwardVecE2 = -1 := by simp [p2, outwardVecE2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hfst0, map_zero, smul_zero, zero_add, hp2v0, q₀,
      eS.left_inv (mem_chart_source _ _)]; norm_num
  have hL1_ne : e2ToR2 (L₁ outwardVecE2) ≠ 0 := fun h0 ↦ by
    have h2 : -(2⁻¹ : ℝ) • z.1 = 0 := hcomp_val.symm.trans ((congrArg L₂ (e2ToR2.injective (h0.trans (map_zero _).symm))).trans (map_zero _))
    exact ne_zero_of_mem_unit_sphere z (by simpa using smul_eq_zero.mp h2 |>.resolve_left (by norm_num))
  have h1 : capRayProj c ⟨pushUT D.ι₁ (collarOutwardHalf c z), (collarOutwardHalf_proj_mem_overlap c z).2⟩ =
      capRayProj c ⟨pushUT (D.ι₁ ∘ c.extendVal w₀) ⟨p₀, outwardUnit⟩,
        hpush ▸ (collarOutwardHalf_proj_mem_overlap c z).2⟩ := by congr 1; exact Subtype.ext hpush
  rw [h1]; change normalizeR2 (L₂ (e2ToR2.symm (actUnit L₁ outwardUnit).1)) = negSphere1 z
  unfold actUnit
  rw [e2ToR2_symm_outwardUnit, normalizeR2_of_ne_zero hL1_ne, map_smul, e2ToR2.symm_apply_apply, map_smul,
    hcomp_val, smul_smul,
    show ‖e2ToR2 (L₁ outwardVecE2)‖⁻¹ * -(2⁻¹ : ℝ) = (‖e2ToR2 (L₁ outwardVecE2)‖⁻¹ * 2⁻¹) * (-1) by ring,
    ← smul_smul, neg_one_smul,
    normalizeR2_smul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hL1_ne)) (by norm_num))
      (neg_ne_zero.mpr (ne_zero_of_mem_unit_sphere z))]
  change normalizeR2 (negSphere1 z).1 = negSphere1 z; exact normalizeR2_unit (negSphere1 z)

end CapFraming

/-! ### Non-Vacuous Sanity Check on `ClosedDiskTwo` -/

lemma capFraming_diskTwo_sanity (z : SmoothSphere 1) :
    capRayProj diskTwoBoundaryCollar
      ⟨pushUT (capGluingData diskTwoBoundaryCollar).ι₁ (collarOutwardHalf diskTwoBoundaryCollar z),
        (collarOutwardHalf_proj_mem_overlap diskTwoBoundaryCollar z).2⟩ = negSphere1 z :=
  capRayProj_pushUT_collarOutwardHalf diskTwoBoundaryCollar z

end SymmetryPhysics.Topology.GeometricBordism
