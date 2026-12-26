/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarGluing
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TopCoverAndPushUT
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedCylinder

/-!
# Smoothness and Tangent-Ray Pushforwards of Collar-Gluing Inclusions

For collar-gluing data `D : GluingData (𝓡 1) ∞ N W₁ W₂`, establishes:
- Global smoothness (`contMDiff_ι₁`, `contMDiff_ι₂`) and injectivity of differentials
  (`mfderiv_ι₁_injective`, `mfderiv_ι₂_injective`) for both gluing inclusions `D.ι₁` and `D.ι₂`.
- Continuity, injectivity, and image characterization of `pushUT D.ι₁` and `pushUT D.ι₂`.
- Seam normal matching: `pushUT D.ι₁ (collarInwardSection D.c₁ x) = pushUT D.ι₂ (collarOutwardSection D.c₂ x)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-- The point `1` in `EuclideanHalfSpace 1`. -/
def halfOne : EuclideanHalfSpace 1 := mkHalf 1 zero_le_one

lemma mem_seamDomain_halfOne {N : Type u} (x : N) : (x, halfOne) ∈ seamDomain N := by
  change 0 < (1 : ℝ) ∧ (1 : ℝ) < 2; norm_num

private lemma prodMapDiag_injective {c₁ c₂ : ℝ} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    Injective (prodMapDiag c₁ c₂) := fun v₁ v₂ h ↦ by
  refine Prod.ext (smul_right_injective _ h₁ ?_) (smul_right_injective _ h₂ ?_)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma actUnit_injective {L : E2 →L[ℝ] E2} (hL : Injective L) : Injective (actUnit L) := by
  intro u₁ u₂ h
  have hne1 : L (e2ToR2.symm u₁.1) ≠ 0 := fun h0 ↦
    ne_zero_of_mem_unit_sphere u₁ (e2ToR2.symm.injective ((hL (h0.trans (map_zero L).symm)).trans (map_zero _).symm))
  have hne2 : L (e2ToR2.symm u₂.1) ≠ 0 := fun h0 ↦
    ne_zero_of_mem_unit_sphere u₂ (e2ToR2.symm.injective ((hL (h0.trans (map_zero L).symm)).trans (map_zero _).symm))
  have hne1' : e2ToR2 (L (e2ToR2.symm u₁.1)) ≠ 0 := fun h0 ↦ hne1 (e2ToR2.injective (h0.trans (map_zero _).symm))
  have hne2' : e2ToR2 (L (e2ToR2.symm u₂.1)) ≠ 0 := fun h0 ↦ hne2 (e2ToR2.injective (h0.trans (map_zero _).symm))
  have h1 : (‖e2ToR2 (L (e2ToR2.symm u₁.1))‖⁻¹ : ℝ) • e2ToR2 (L (e2ToR2.symm u₁.1)) =
      (‖e2ToR2 (L (e2ToR2.symm u₂.1))‖⁻¹ : ℝ) • e2ToR2 (L (e2ToR2.symm u₂.1)) := by
    have := congrArg Subtype.val h
    simp only [actUnit, normalizeR2, dif_pos hne1', dif_pos hne2'] at this
    exact this
  let c : ℝ := ‖e2ToR2 (L (e2ToR2.symm u₂.1))‖ / ‖e2ToR2 (L (e2ToR2.symm u₁.1))‖
  have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hne2') (norm_pos_iff.mpr hne1')
  have hsmul : c • (e2ToR2.symm u₁.1) = e2ToR2.symm u₂.1 := by
    apply hL; rw [map_smul]; apply e2ToR2.injective; rw [map_smul]
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖e2ToR2 (L (e2ToR2.symm u₂.1))‖ • v) h1
    simp only [smul_smul] at h2
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne2'), one_smul] at h2
    exact (by simpa [c, div_eq_mul_inv] using h2)
  have hu : c • u₁.1 = u₂.1 := by simpa using congrArg e2ToR2 hsmul
  have hc1 : c = 1 := by
    have hn := congrArg norm hu
    have hu1 : ‖u₁.1‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp u₁.2]
    have hu2 : ‖u₂.1‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp u₂.2]
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hu1, hu2, mul_one] at hn; exact hn
  exact Subtype.ext (by rwa [hc1, one_smul] at hu)

private lemma mfderiv_injective_of_leftInv {W A : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    [TopologicalSpace A] [ChartedSpace H2 A] [IsManifold J2 ∞ A]
    {f : W → A} {g : A → W} {w : W} (hf : MDifferentiableAt J2 J2 f w) (hg : MDifferentiableAt J2 J2 g (f w))
    (hinv : g ∘ f =ᶠ[𝓝 w] id) : Injective (mfderiv J2 J2 f w) := by
  have hc : (mfderiv J2 J2 g (f w)).comp (mfderiv J2 J2 f w) = ContinuousLinearMap.id ℝ (TangentSpace J2 w) := by
    rw [← mfderiv_comp w hg hf, hinv.mfderiv_eq, mfderiv_id]
  intro v₁ v₂ h
  have hv := fun v : TangentSpace J2 w ↦ congrArg (fun L : TangentSpace J2 w →L[ℝ] TangentSpace J2 w ↦ L v) hc
  exact (hv v₁).symm.trans ((congrArg (mfderiv J2 J2 g (f w)) h).trans (hv v₂))

private lemma pushUT_injective_of_mfderiv {W A : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    [TopologicalSpace A] [ChartedSpace H2 A] [IsManifold J2 ∞ A] {f : W → A}
    (hf : Injective f) (hfd : ∀ w, Injective (mfderiv J2 J2 f w)) : Injective (pushUT f) := by
  intro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h
  have hw : w₁ = w₂ := hf (congrArg Bundle.TotalSpace.proj h)
  subst hw
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (actUnit_injective (hfd w₁)
    (eq_of_heq (Bundle.TotalSpace.ext_iff.mp h).2)))

private lemma normalizeR2_pos_smul {c : ℝ} (hc : 0 < c) (u : SmoothSphere 1) :
    normalizeR2 (c • u.1) = u := by
  have hu : ‖u.1‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp u.2]
  have hne : c • u.1 ≠ 0 := smul_ne_zero hc.ne' (ne_zero_of_mem_unit_sphere u)
  apply Subtype.ext
  change (if hv : c • u.1 ≠ 0 then (⟨‖c • u.1‖⁻¹ • (c • u.1), _⟩ : SmoothSphere 1) else _).1 = u.1
  rw [dif_pos hne]
  change ‖c • u.1‖⁻¹ • (c • u.1) = u.1
  rw [norm_smul, Real.norm_of_nonneg hc.le, hu, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private lemma range_pushUT_of_mfderiv {W A : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    [TopologicalSpace A] [ChartedSpace H2 A] [IsManifold J2 ∞ A] {f : W → A}
    (hfd : ∀ w, Injective (mfderiv J2 J2 f w)) :
    Set.range (pushUT f) = UnitTangentBundle2.baseProj ⁻¹' Set.range f := by
  ext ⟨z, u⟩; constructor
  · rintro ⟨⟨w, v⟩, h⟩; exact ⟨w, congrArg Bundle.TotalSpace.proj h⟩
  · rintro ⟨w, rfl⟩
    let L : E2 →L[ℝ] E2 := mfderiv J2 J2 f w
    have hbij : Bijective L := ⟨hfd w, LinearMap.injective_iff_surjective.mp (hfd w)⟩
    let v : E2 := (Equiv.ofBijective L hbij).symm (e2ToR2.symm u.1)
    have hv : L v = e2ToR2.symm u.1 := (Equiv.ofBijective L hbij).apply_symm_apply _
    have hv_ne : e2ToR2 v ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere u <| by
      have hv0 : v = 0 := e2ToR2.injective (h0.trans (map_zero _).symm)
      rw [hv0, map_zero] at hv; exact e2ToR2.symm.injective (hv.symm.trans (map_zero _).symm)
    refine ⟨⟨w, normalizeR2 (e2ToR2 v)⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    change normalizeR2 (e2ToR2 (L (e2ToR2.symm (normalizeR2 (e2ToR2 v)).1))) = u
    have hnorm : e2ToR2.symm (normalizeR2 (e2ToR2 v)).1 = (‖e2ToR2 v‖⁻¹ : ℝ) • v := by
      have h1 : (normalizeR2 (e2ToR2 v)).1 = (‖e2ToR2 v‖⁻¹ : ℝ) • e2ToR2 v := by
        unfold normalizeR2; rw [dif_pos hv_ne]
      rw [h1, map_smul, e2ToR2.symm_apply_apply]
    rw [hnorm, map_smul, hv, map_smul, e2ToR2.apply_symm_apply]
    exact normalizeR2_pos_smul (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) u

/-- Seam normal unit vector `u₀ = (0, -1)` in `S¹`. -/
def seamUnitNeg : SmoothSphere 1 :=
  normalizeR2 (e2ToR2 (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

lemma seamUnitNeg_val : seamUnitNeg.1 = !₂[(0 : ℝ), -1] := by
  have hvec : e2ToR2 (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = !₂[(0 : ℝ), -1] := by
    ext i; fin_cases i
    · change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp
    · change ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1; simp
  have hnorm : ‖!₂[(0 : ℝ), -1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hne : !₂[(0 : ℝ), -1] ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  unfold seamUnitNeg normalizeR2; rw [hvec, dif_pos hne]
  change ‖!₂[(0 : ℝ), -1]‖⁻¹ • !₂[(0 : ℝ), -1] = !₂[(0 : ℝ), -1]; rw [hnorm, inv_one, one_smul]

private lemma seamUnitPos_val :
    (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1 = !₂[(0 : ℝ), 1] := by
  have hvec : e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i
    · change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp
    · change ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp
  have hnorm : ‖!₂[(0 : ℝ), 1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hne : !₂[(0 : ℝ), 1] ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  unfold normalizeR2; rw [hvec, dif_pos hne]
  change ‖!₂[(0 : ℝ), 1]‖⁻¹ • !₂[(0 : ℝ), 1] = !₂[(0 : ℝ), 1]; rw [hnorm, inv_one, one_smul]

section SeamPushUT

variable {N W₁ W₂ : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
  [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
  (D : GluingData (𝓡 1) ∞ N W₁ W₂)

lemma contMDiffOn_seamToFun (x₀ : N) : ContMDiffOn J2 J2 ∞ (D.seamToFun x₀) D.U_seam := by
  intro z hz
  let eN := chartAt (EuclideanSpace ℝ (Fin 1)) (D.seamToFun x₀ z).1
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H2 := eN.prod (OpenPartialHomeomorph.refl _)
  have hmem1 : D.seamChart x₀ eN ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
    IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, eN, chart_mem_atlas _ _, rfl⟩)
  have hmem2 : eProd ∈ IsManifold.maximalAtlas J2 ∞ (N × EuclideanHalfSpace 1) :=
    IsManifold.mem_maximalAtlas_prod (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
  have hcmd : ContMDiffOn J2 J2 ∞ (D.seamToFun x₀) (D.seamChart x₀ eN).source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := D.seamToFun x₀) (e := D.seamChart x₀ eN) (e' := eProd)
      hmem1 hmem2 subset_rfl (fun _ hw ↦ hw.2)]
    refine contDiffOn_id.congr ?_
    rintro _ ⟨w, hw, rfl⟩
    change J2 (eProd (D.seamToFun x₀ ((D.seamChart x₀ eN).extend J2 |>.symm ((D.seamChart x₀ eN).extend J2 w)))) = _
    rw [OpenPartialHomeomorph.extend_left_inv _ hw]; rfl
  exact (hcmd.contMDiffAt ((D.seamChart x₀ eN).open_source.mem_nhds ⟨hz, mem_chart_source _ _, mem_univ _⟩)).contMDiffWithinAt

lemma contMDiffOn_seamInvFun (x₀ : N) : ContMDiffOn J2 J2 ∞ (D.seamInvFun x₀) (seamDomain N) := by
  intro p hp
  let eN := chartAt (EuclideanSpace ℝ (Fin 1)) p.1
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H2 := eN.prod (OpenPartialHomeomorph.refl _)
  have hmem1 : eProd ∈ IsManifold.maximalAtlas J2 ∞ (N × EuclideanHalfSpace 1) :=
    IsManifold.mem_maximalAtlas_prod (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
  have hmem2 : D.seamChart x₀ eN ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
    IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, eN, chart_mem_atlas _ _, rfl⟩)
  let S : Set (N × EuclideanHalfSpace 1) := eProd.source ∩ seamDomain N
  have hcmd : ContMDiffOn J2 J2 ∞ (D.seamInvFun x₀) S := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := D.seamInvFun x₀) (e := eProd) (e' := D.seamChart x₀ eN) (s := S)
      hmem1 hmem2 inter_subset_left (fun q hq ↦ ⟨(D.seamHomeo x₀).map_target hq.2, by
        change (D.seamHomeo x₀) ((D.seamHomeo x₀).symm q) ∈ eProd.source
        rw [(D.seamHomeo x₀).right_inv hq.2]; exact hq.1⟩)]
    refine contDiffOn_id.congr ?_
    rintro _ ⟨q, hq, rfl⟩
    change J2 (eProd ((D.seamHomeo x₀) ((D.seamHomeo x₀).symm ((eProd.extend J2).symm (eProd.extend J2 q))))) = _
    rw [OpenPartialHomeomorph.extend_left_inv _ hq.1, (D.seamHomeo x₀).right_inv hq.2]; rfl
  exact (hcmd.contMDiffAt ((eProd.open_source.inter (isOpen_seamDomain N)).mem_nhds
    ⟨⟨mem_chart_source _ _, mem_univ _⟩, hp⟩)).contMDiffWithinAt

lemma mfderiv_seamInvFun_injective (x₀ : N) {p : N × EuclideanHalfSpace 1} (hp : p ∈ seamDomain N) :
    Injective (mfderiv J2 J2 (D.seamInvFun x₀) p) :=
  mfderiv_injective_of_leftInv
    (((contMDiffOn_seamInvFun D x₀ p hp).contMDiffAt ((isOpen_seamDomain N).mem_nhds hp)).mdifferentiableAt (by simp))
    (((contMDiffOn_seamToFun D x₀ (D.seamInvFun x₀ p) ((D.seamHomeo x₀).map_target hp)).contMDiffAt
      (D.isOpen_U_seam.mem_nhds ((D.seamHomeo x₀).map_target hp))).mdifferentiableAt (by simp))
    (by filter_upwards [(isOpen_seamDomain N).mem_nhds hp] with q hq; exact (D.seamHomeo x₀).right_inv hq)

private def collarFlip (N : Type u) : N × EuclideanHalfSpace 1 → N × EuclideanHalfSpace 1 :=
  fun p ↦ (p.1, mkHalfClamped (1 - p.2.1 0))

private def collarShift (N : Type u) : N × EuclideanHalfSpace 1 → N × EuclideanHalfSpace 1 :=
  fun p ↦ (p.1, mkHalfClamped (1 + p.2.1 0))

omit [IsManifold (𝓡 1) ∞ N] in
private lemma contMDiffAt_collarFlip {p : N × EuclideanHalfSpace 1} (hp : p ∈ collarDomain N) :
    ContMDiffAt J2 J2 ∞ (collarFlip N) p := by
  have hp1 : p.2.1 0 < 1 := hp
  have h1 : ContMDiffAt J2 (𝓡 1) ∞ (fun q : N × EuclideanHalfSpace 1 ↦ q.1) p := contMDiff_fst.contMDiffAt
  have h2 : ContMDiffAt J2 (𝓡∂ 1) ∞ (fun q : N × EuclideanHalfSpace 1 ↦ mkHalfClamped (1 - q.2.1 0)) p := by
    have hcont : ContinuousAt (fun q : N × EuclideanHalfSpace 1 ↦ mkHalfClamped (1 - q.2.1 0)) p :=
      (continuous_mkHalfClamped.comp (continuous_const.sub
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd)))).continuousAt
    rw [contMDiffAt_iff]; refine ⟨hcont, ?_⟩
    have hcd : ContDiffAt ℝ ∞ (fun v : E2 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - v.2) (extChartAt J2 p p) :=
      contDiffAt_const.sub contDiffAt_snd
    refine hcd.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · let U : Set E2 := J2.symm ⁻¹' ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target ∩
          {v : E2 | v.2 0 < 1}
      have hUo : IsOpen U :=
        (((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).open_target.preimage
          J2.continuous_symm).inter (isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd) continuous_const)
      have hxU : extChartAt J2 p p ∈ U := ⟨by
        change J2.symm (J2 (chartAt _ p.1 p.1, p.2)) ∈
          ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target
        rw [J2.left_inv]; exact ⟨mem_chart_target _ _, mem_univ _⟩, hp1⟩
      filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds hxU)] with v ⟨hv_rg, _, hv1⟩
      obtain ⟨_, hv2, _⟩ := J2_symm_eq_of_mem_range (by simpa [OpenPartialHomeomorph.extend_target] using hv_rg)
      have hv2_0 : (J2.symm v).2.1 0 = v.2 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv2
      have hv1' : v.2 0 < 1 := hv1
      ext i; rw [Subsingleton.elim i 0]
      change max (1 - (J2.symm v).2.1 0) 0 = 1 - v.2 0; rw [hv2_0, max_eq_left (by linarith)]
    · ext i; rw [Subsingleton.elim i 0]
      change max (1 - (J2.symm (J2 (chartAt _ p.1 p.1, p.2))).2.1 0) 0 = 1 - p.2.1 0
      rw [J2.left_inv, max_eq_left (sub_nonneg.mpr hp1.le)]
  exact h1.prodMk h2

omit [IsManifold (𝓡 1) ∞ N] in
private lemma hasMFDerivAt_collarFlip {p : N × EuclideanHalfSpace 1} (hp : p ∈ collarDomain N) :
    HasMFDerivAt J2 J2 (collarFlip N) p (prodMapDiag 1 (-1)) := by
  have hp1 : p.2.1 0 < 1 := hp
  refine ⟨(contMDiffAt_collarFlip hp).continuousAt, ?_⟩
  let U : Set E2 := J2.symm ⁻¹' ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target ∩
      {v : E2 | v.2 0 < 1}
  have hUo : IsOpen U :=
    (((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).open_target.preimage
      J2.continuous_symm).inter (isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd) continuous_const)
  have hxU : extChartAt J2 p p ∈ U := ⟨by
    change J2.symm (J2 (chartAt _ p.1 p.1, p.2)) ∈
      ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target
    rw [J2.left_inv]; exact ⟨mem_chart_target _ _, mem_univ _⟩, hp1⟩
  have hcongr : writtenInExtChartAt J2 J2 p (collarFlip N) =ᶠ[𝓝[range J2] extChartAt J2 p p]
      fun v : E2 ↦ (v.1, EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (1 : ℝ) • v.2) := by
    filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds hxU)] with v ⟨hv_rg, hv_tgt, hv1⟩
    obtain ⟨hv1', hv2', _⟩ := J2_symm_eq_of_mem_range hv_rg
    have hv2_0 : (J2.symm v).2.1 0 = v.2 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv2'
    have hv1'' : v.2 0 < 1 := hv1
    refine Prod.ext (by change chartAt _ p.1 ((chartAt _ p.1).symm (J2.symm v).1) = v.1
                        rw [(chartAt _ p.1).right_inv hv_tgt.1, hv1'])
      (by ext i; rw [Subsingleton.elim i 0]; change max (1 - (J2.symm v).2.1 0) 0 = 1 - 1 * v.2 0
          rw [hv2_0, one_mul, max_eq_left (by linarith)])
  have h1' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v) ((1 : ℝ) • ContinuousLinearMap.id ℝ _) (extChartAt J2 p p).1 := by
    rw [one_smul]; exact hasFDerivAt_id _
  exact (hasFDerivAt_prod_diag h1' (hasFDerivAt_one_sub_fin1 1 _)).hasFDerivWithinAt.congr_of_eventuallyEq
    hcongr (hcongr.self_of_nhdsWithin (mem_range_self _))

omit [IsManifold (𝓡 1) ∞ N] in
private lemma contMDiffAt_collarShift (p : N × EuclideanHalfSpace 1) :
    ContMDiffAt J2 J2 ∞ (collarShift N) p := by
  have h1 : ContMDiffAt J2 (𝓡 1) ∞ (fun q : N × EuclideanHalfSpace 1 ↦ q.1) p := contMDiff_fst.contMDiffAt
  have h2 : ContMDiffAt J2 (𝓡∂ 1) ∞ (fun q : N × EuclideanHalfSpace 1 ↦ mkHalfClamped (1 + q.2.1 0)) p := by
    have hcont : ContinuousAt (fun q : N × EuclideanHalfSpace 1 ↦ mkHalfClamped (1 + q.2.1 0)) p :=
      (continuous_mkHalfClamped.comp (continuous_const.add
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd)))).continuousAt
    rw [contMDiffAt_iff]; refine ⟨hcont, ?_⟩
    have hcd : ContDiffAt ℝ ∞ (fun v : E2 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + v.2) (extChartAt J2 p p) :=
      contDiffAt_const.add contDiffAt_snd
    refine hcd.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv_rg
      obtain ⟨_, hv2, hv0⟩ := J2_symm_eq_of_mem_range (by simpa [OpenPartialHomeomorph.extend_target] using hv_rg)
      have hv2_0 : (J2.symm v).2.1 0 = v.2 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv2
      ext i; rw [Subsingleton.elim i 0]; change max (1 + (J2.symm v).2.1 0) 0 = 1 + v.2 0
      rw [hv2_0, max_eq_left (by linarith)]
    · ext i; rw [Subsingleton.elim i 0]
      change max (1 + (J2.symm (J2 (chartAt _ p.1 p.1, p.2))).2.1 0) 0 = 1 + p.2.1 0
      rw [J2.left_inv, max_eq_left (add_nonneg zero_le_one p.2.2)]
  exact h1.prodMk h2

omit [IsManifold (𝓡 1) ∞ N] in
private lemma hasMFDerivAt_collarShift (p : N × EuclideanHalfSpace 1) :
    HasMFDerivAt J2 J2 (collarShift N) p (prodMapDiag 1 1) := by
  refine ⟨(contMDiffAt_collarShift p).continuousAt, ?_⟩
  let U : Set E2 := J2.symm ⁻¹' ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target
  have hUo : IsOpen U :=
    ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).open_target.preimage J2.continuous_symm
  have hxU : extChartAt J2 p p ∈ U := by
    change J2.symm (J2 (chartAt _ p.1 p.1, p.2)) ∈
      ((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl _)).target
    rw [J2.left_inv]; exact ⟨mem_chart_target _ _, mem_univ _⟩
  have hcongr : writtenInExtChartAt J2 J2 p (collarShift N) =ᶠ[𝓝[range J2] extChartAt J2 p p]
      fun v : E2 ↦ (v.1, EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + v.2) := by
    filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds hxU)] with v ⟨hv_rg, hv_tgt⟩
    obtain ⟨hv1', hv2', hv0⟩ := J2_symm_eq_of_mem_range hv_rg
    have hv2_0 : (J2.symm v).2.1 0 = v.2 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv2'
    refine Prod.ext (by change chartAt _ p.1 ((chartAt _ p.1).symm (J2.symm v).1) = v.1
                        rw [(chartAt _ p.1).right_inv hv_tgt.1, hv1'])
      (by ext i; rw [Subsingleton.elim i 0]; change max (1 + (J2.symm v).2.1 0) 0 = 1 + v.2 0
          rw [hv2_0, max_eq_left (by linarith)])
  have h1' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v) ((1 : ℝ) • ContinuousLinearMap.id ℝ _) (extChartAt J2 p p).1 := by
    rw [one_smul]; exact hasFDerivAt_id _
  have h2' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + v)
      ((1 : ℝ) • ContinuousLinearMap.id ℝ _) (extChartAt J2 p p).2 := by
    have ha := (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (extChartAt J2 p p).2).add
      (hasFDerivAt_id (𝕜 := ℝ) (extChartAt J2 p p).2)
    rw [zero_add, ← one_smul ℝ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))] at ha; exact ha
  exact (hasFDerivAt_prod_diag h1' h2').hasFDerivWithinAt.congr_of_eventuallyEq
    hcongr (hcongr.self_of_nhdsWithin (mem_range_self _))

private lemma ι₁_eq_seamInv_collarFlip (x₀ : N) {p : N × EuclideanHalfSpace 1} (hp : p ∈ collarDomain N) :
    D.ι₁ (D.c₁.val ⟨p, hp⟩) = D.seamInvFun x₀ (collarFlip N p) := by
  have hp1 : p.2.1 0 < 1 := hp
  have h1' : (0 : ℝ) < (collarFlip N p).2.1 0 := by
    change 0 < max (1 - p.2.1 0) 0; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith
  have hle : (collarFlip N p).2.1 0 ≤ 1 := by
    change max (1 - p.2.1 0) 0 ≤ 1; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith [p.2.2]
  rcases D.seamInvFun_of_le x₀ (p := collarFlip N p) h1' hle with ⟨hlt', hEq⟩
  rw [hEq]; congr 1; apply congrArg D.c₁.val; apply Subtype.ext; refine Prod.ext rfl ?_
  ext i; rw [Subsingleton.elim i 0]
  change p.2.1 0 = max (1 - max (1 - p.2.1 0) 0) 0
  rw [max_eq_left (sub_nonneg.mpr hp1.le), sub_sub_cancel, max_eq_left p.2.2]

private lemma ι₂_eq_seamInv_collarShift (x₀ : N) {p : N × EuclideanHalfSpace 1} (hp : p ∈ collarDomain N) :
    D.ι₂ (D.c₂.val ⟨p, hp⟩) = D.seamInvFun x₀ (collarShift N p) := by
  have hp1 : p.2.1 0 < 1 := hp
  have h2' : (collarShift N p).2.1 0 < 2 := by
    change max (1 + p.2.1 0) 0 < 2; rw [max_eq_left (add_nonneg zero_le_one p.2.2)]; linarith
  by_cases hz : p.2.1 0 = 0
  · have h1' : (0 : ℝ) < (collarShift N p).2.1 0 := by change 0 < max (1 + p.2.1 0) 0; rw [hz]; norm_num
    have hle : (collarShift N p).2.1 0 ≤ 1 := by change max (1 + p.2.1 0) 0 ≤ 1; rw [hz]; norm_num
    rcases D.seamInvFun_of_le x₀ (p := collarShift N p) h1' hle with ⟨hlt', hEq⟩
    rw [hEq]
    have hpair : (⟨((collarShift N p).1, mkHalfClamped (1 - (collarShift N p).2.1 0)), hlt'⟩ : collarOpen N) =
        ⟨(p.1, 0), mem_collarDomain_zero _⟩ := by
      apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      change max (1 - max (1 + p.2.1 0) 0) 0 = 0; rw [hz]; norm_num
    rw [hpair]; change D.ι₂ (D.c₂.val ⟨p, hp⟩) = D.ι₁ (D.c₁.bdy p.1); rw [D.ι₁_bdy_eq_ι₂_bdy]
    congr 1; apply congrArg D.c₂.val
    apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; exact hz
  · have hpos : 0 < p.2.1 0 := lt_of_le_of_ne p.2.2 (Ne.symm hz)
    have hgt : 1 < (collarShift N p).2.1 0 := by change 1 < max (1 + p.2.1 0) 0; rw [max_eq_left (by linarith)]; linarith
    rcases D.seamInvFun_of_gt x₀ (p := collarShift N p) hgt h2' with ⟨hlt', hEq⟩
    rw [hEq]; congr 1; apply congrArg D.c₂.val; apply Subtype.ext; refine Prod.ext rfl ?_
    ext i; rw [Subsingleton.elim i 0]
    change p.2.1 0 = max (max (1 + p.2.1 0) 0 - 1) 0
    rw [max_eq_left (add_nonneg zero_le_one p.2.2), add_sub_cancel_left, max_eq_left p.2.2]

private lemma ι₁_eventuallyEq_target {w : W₁} (hw : w ∈ D.c₁.target) :
    let p := D.c₁.symmVal ⟨w, hw⟩
    D.ι₁ =ᶠ[𝓝 w] D.seamInvFun p.1 ∘ (collarFlip N ∘ D.c₁.extendSymmVal p) := by
  intro p
  filter_upwards [D.c₁.isOpen_target.mem_nhds hw] with w' hw'
  change D.ι₁ w' = D.seamInvFun p.1 (collarFlip N (D.c₁.extendSymmVal p w'))
  rw [D.c₁.extendSymmVal_of_mem _ hw', ← ι₁_eq_seamInv_collarFlip D p.1 (D.c₁.symmVal_mem_collar ⟨w', hw'⟩),
    D.c₁.val_symmVal]

private lemma ι₂_eventuallyEq_target {w : W₂} (hw : w ∈ D.c₂.target) :
    let p := D.c₂.symmVal ⟨w, hw⟩
    D.ι₂ =ᶠ[𝓝 w] D.seamInvFun p.1 ∘ (collarShift N ∘ D.c₂.extendSymmVal p) := by
  intro p
  filter_upwards [D.c₂.isOpen_target.mem_nhds hw] with w' hw'
  change D.ι₂ w' = D.seamInvFun p.1 (collarShift N (D.c₂.extendSymmVal p w'))
  rw [D.c₂.extendSymmVal_of_mem _ hw', ← ι₂_eq_seamInv_collarShift D p.1 (D.c₂.symmVal_mem_collar ⟨w', hw'⟩),
    D.c₂.val_symmVal]

lemma contMDiff_ι₁ : ContMDiff J2 J2 ∞ D.ι₁ := fun w ↦ by
  by_cases hw : w ∈ D.c₁.target
  · let p := D.c₁.symmVal ⟨w, hw⟩
    have hp_col : p ∈ collarDomain N := D.c₁.symmVal_mem_collar ⟨w, hw⟩
    have hp1 : p.2.1 0 < 1 := hp_col
    have hp_seam : collarFlip N p ∈ seamDomain N :=
      ⟨by change 0 < max (1 - p.2.1 0) 0; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith,
       by change max (1 - p.2.1 0) 0 < 2; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith [p.2.2]⟩
    have h1 := (D.c₁.contMDiffOn_extendSymmVal p).contMDiffAt (D.c₁.isOpen_target.mem_nhds hw)
    have h2 : ContMDiffAt J2 J2 ∞ (collarFlip N) (D.c₁.extendSymmVal p w) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw]; exact contMDiffAt_collarFlip hp_col
    have h3 : ContMDiffAt J2 J2 ∞ (D.seamInvFun p.1) (collarFlip N (D.c₁.extendSymmVal p w)) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw]
      exact (contMDiffOn_seamInvFun D p.1 _ hp_seam).contMDiffAt ((isOpen_seamDomain N).mem_nhds hp_seam)
    exact (h3.comp w (h2.comp w h1)).congr_of_eventuallyEq (ι₁_eventuallyEq_target D hw)
  · have hnb : w ∉ Set.range D.c₁.bdy := fun ⟨x, hx⟩ ↦ hw (hx ▸ D.c₁.bdy_mem_target x)
    exact (contMDiffAt_subtype_iff (U := D.complBdy₁Open) (x := ⟨w, hnb⟩)).mp
      (contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.contMDiff).contMDiffAt

lemma contMDiff_ι₂ : ContMDiff J2 J2 ∞ D.ι₂ := fun w ↦ by
  by_cases hw : w ∈ D.c₂.target
  · let p := D.c₂.symmVal ⟨w, hw⟩
    have hp_col : p ∈ collarDomain N := D.c₂.symmVal_mem_collar ⟨w, hw⟩
    have hp1 : p.2.1 0 < 1 := hp_col
    have hp_seam : collarShift N p ∈ seamDomain N :=
      ⟨by change 0 < max (1 + p.2.1 0) 0; rw [max_eq_left (add_nonneg zero_le_one p.2.2)]; linarith [p.2.2],
       by change max (1 + p.2.1 0) 0 < 2; rw [max_eq_left (add_nonneg zero_le_one p.2.2)]; linarith⟩
    have h1 := (D.c₂.contMDiffOn_extendSymmVal p).contMDiffAt (D.c₂.isOpen_target.mem_nhds hw)
    have h2 : ContMDiffAt J2 J2 ∞ (collarShift N) (D.c₂.extendSymmVal p w) := contMDiffAt_collarShift _
    have h3 : ContMDiffAt J2 J2 ∞ (D.seamInvFun p.1) (collarShift N (D.c₂.extendSymmVal p w)) := by
      rw [D.c₂.extendSymmVal_of_mem _ hw]
      exact (contMDiffOn_seamInvFun D p.1 _ hp_seam).contMDiffAt ((isOpen_seamDomain N).mem_nhds hp_seam)
    exact (h3.comp w (h2.comp w h1)).congr_of_eventuallyEq (ι₂_eventuallyEq_target D hw)
  · have hnb : w ∉ Set.range D.c₂.bdy := fun ⟨x, hx⟩ ↦ hw (hx ▸ D.c₂.bdy_mem_target x)
    exact (contMDiffAt_subtype_iff (U := D.complBdy₂Open) (x := ⟨w, hnb⟩)).mp
      (contMDiff_subtype_val.comp D.openEmbedRightDiffeo.contMDiff).contMDiffAt

lemma mfderiv_ι₁_injective (w : W₁) : Injective (mfderiv J2 J2 D.ι₁ w) := by
  by_cases hw : w ∈ D.c₁.target
  · let p := D.c₁.symmVal ⟨w, hw⟩
    have hp_col : p ∈ collarDomain N := D.c₁.symmVal_mem_collar ⟨w, hw⟩
    have hp1 : p.2.1 0 < 1 := hp_col
    have hp_seam : collarFlip N p ∈ seamDomain N :=
      ⟨by change 0 < max (1 - p.2.1 0) 0; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith,
       by change max (1 - p.2.1 0) 0 < 2; rw [max_eq_left (sub_nonneg.mpr hp1.le)]; linarith [p.2.2]⟩
    have h1 := ((D.c₁.contMDiffOn_extendSymmVal p).contMDiffAt (D.c₁.isOpen_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt J2 J2 (collarFlip N) (D.c₁.extendSymmVal p w) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw]; exact (hasMFDerivAt_collarFlip hp_col).mdifferentiableAt
    have h3 : MDifferentiableAt J2 J2 (D.seamInvFun p.1) (collarFlip N (D.c₁.extendSymmVal p w)) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw]
      exact ((contMDiffOn_seamInvFun D p.1 _ hp_seam).contMDiffAt ((isOpen_seamDomain N).mem_nhds hp_seam)).mdifferentiableAt (by simp)
    have h1_inj : Injective (mfderiv J2 J2 (D.c₁.extendSymmVal p) w) :=
      mfderiv_injective_of_leftInv h1 (by
        rw [D.c₁.extendSymmVal_of_mem _ hw]
        exact ((D.c₁.contMDiffOn_extendVal w).contMDiffAt ((isOpen_collarDomain N).mem_nhds hp_col)).mdifferentiableAt (by simp)) (by
        filter_upwards [D.c₁.isOpen_target.mem_nhds hw] with w' hw'
        simp [D.c₁.extendSymmVal_of_mem _ hw', D.c₁.extendVal_of_lt _ (D.c₁.symmVal_mem_collar ⟨w', hw'⟩), D.c₁.val_symmVal])
    have h2_inj : Injective (mfderiv J2 J2 (collarFlip N) (D.c₁.extendSymmVal p w)) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw, (hasMFDerivAt_collarFlip hp_col).mfderiv]
      exact prodMapDiag_injective one_ne_zero (by norm_num)
    have h3_inj : Injective (mfderiv J2 J2 (D.seamInvFun p.1) (collarFlip N (D.c₁.extendSymmVal p w))) := by
      rw [D.c₁.extendSymmVal_of_mem _ hw]; exact mfderiv_seamInvFun_injective D p.1 hp_seam
    rw [(ι₁_eventuallyEq_target D hw).mfderiv_eq, mfderiv_comp w h3 (h2.comp w h1), mfderiv_comp w h2 h1]
    exact h3_inj.comp (h2_inj.comp h1_inj)
  · have hnb : w ∉ Set.range D.c₁.bdy := fun ⟨x, hx⟩ ↦ hw (hx ▸ D.c₁.bdy_mem_target x)
    refine mfderiv_injective_of_leftInv (g := (D.openEmbedLeft w).symm) ((contMDiff_ι₁ D w).mdifferentiableAt (by simp)) ?_ ?_
    · have hcmd : ContMDiffAt J2 J2 ∞ (fun z : D.U₁Open ↦ (D.openEmbedLeftDiffeo.symm z).1) ⟨D.ι₁ w, ⟨w, hnb, rfl⟩⟩ :=
        (contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.symm.contMDiff).contMDiffAt
      exact ((contMDiffAt_subtype_iff (U := D.U₁Open) (x := ⟨D.ι₁ w, ⟨w, hnb, rfl⟩⟩)).mp
        (hcmd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
          change (D.openEmbedLeft w).symm (D.ι₁ a) = (D.openEmbedLeftDiffeo.symm ⟨D.ι₁ a, ⟨a, ha, rfl⟩⟩).1
          rw [D.openEmbedLeft_symm_ι₁ w a ha]
          exact (D.ι₁_injective (⟨a, ha, rfl⟩ : D.ι₁ a ∈ D.U₁).choose_spec.2).symm))).mdifferentiableAt (by simp)
    · filter_upwards [D.hclosed₁.isOpen_compl.mem_nhds hnb] with a ha; exact D.openEmbedLeft_symm_ι₁ w a ha

lemma mfderiv_ι₂_injective (w : W₂) : Injective (mfderiv J2 J2 D.ι₂ w) := by
  by_cases hw : w ∈ D.c₂.target
  · let p := D.c₂.symmVal ⟨w, hw⟩
    have hp_col : p ∈ collarDomain N := D.c₂.symmVal_mem_collar ⟨w, hw⟩
    have hp1 : p.2.1 0 < 1 := hp_col
    have hp_seam : collarShift N p ∈ seamDomain N :=
      ⟨by change 0 < max (1 + p.2.1 0) 0; rw [max_eq_left (add_nonneg zero_le_one p.2.2)]; linarith [p.2.2],
       by change max (1 + p.2.1 0) 0 < 2; rw [max_eq_left (add_nonneg zero_le_one p.2.2)]; linarith⟩
    have h1 := ((D.c₂.contMDiffOn_extendSymmVal p).contMDiffAt (D.c₂.isOpen_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt J2 J2 (collarShift N) (D.c₂.extendSymmVal p w) := (hasMFDerivAt_collarShift _).mdifferentiableAt
    have h3 : MDifferentiableAt J2 J2 (D.seamInvFun p.1) (collarShift N (D.c₂.extendSymmVal p w)) := by
      rw [D.c₂.extendSymmVal_of_mem _ hw]
      exact ((contMDiffOn_seamInvFun D p.1 _ hp_seam).contMDiffAt ((isOpen_seamDomain N).mem_nhds hp_seam)).mdifferentiableAt (by simp)
    have h1_inj : Injective (mfderiv J2 J2 (D.c₂.extendSymmVal p) w) :=
      mfderiv_injective_of_leftInv h1 (by
        rw [D.c₂.extendSymmVal_of_mem _ hw]
        exact ((D.c₂.contMDiffOn_extendVal w).contMDiffAt ((isOpen_collarDomain N).mem_nhds hp_col)).mdifferentiableAt (by simp)) (by
        filter_upwards [D.c₂.isOpen_target.mem_nhds hw] with w' hw'
        simp [D.c₂.extendSymmVal_of_mem _ hw', D.c₂.extendVal_of_lt _ (D.c₂.symmVal_mem_collar ⟨w', hw'⟩), D.c₂.val_symmVal])
    have h2_inj : Injective (mfderiv J2 J2 (collarShift N) (D.c₂.extendSymmVal p w)) := by
      rw [(hasMFDerivAt_collarShift _).mfderiv]; exact prodMapDiag_injective one_ne_zero one_ne_zero
    have h3_inj : Injective (mfderiv J2 J2 (D.seamInvFun p.1) (collarShift N (D.c₂.extendSymmVal p w))) := by
      rw [D.c₂.extendSymmVal_of_mem _ hw]; exact mfderiv_seamInvFun_injective D p.1 hp_seam
    rw [(ι₂_eventuallyEq_target D hw).mfderiv_eq, mfderiv_comp w h3 (h2.comp w h1), mfderiv_comp w h2 h1]
    exact h3_inj.comp (h2_inj.comp h1_inj)
  · have hnb : w ∉ Set.range D.c₂.bdy := fun ⟨x, hx⟩ ↦ hw (hx ▸ D.c₂.bdy_mem_target x)
    refine mfderiv_injective_of_leftInv (g := (D.openEmbedRight w).symm) ((contMDiff_ι₂ D w).mdifferentiableAt (by simp)) ?_ ?_
    · have hcmd : ContMDiffAt J2 J2 ∞ (fun z : D.U₂Open ↦ (D.openEmbedRightDiffeo.symm z).1) ⟨D.ι₂ w, ⟨w, hnb, rfl⟩⟩ :=
        (contMDiff_subtype_val.comp D.openEmbedRightDiffeo.symm.contMDiff).contMDiffAt
      exact ((contMDiffAt_subtype_iff (U := D.U₂Open) (x := ⟨D.ι₂ w, ⟨w, hnb, rfl⟩⟩)).mp
        (hcmd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
          change (D.openEmbedRight w).symm (D.ι₂ a) = (D.openEmbedRightDiffeo.symm ⟨D.ι₂ a, ⟨a, ha, rfl⟩⟩).1
          rw [D.openEmbedRight_symm_ι₂ w a ha]
          exact (D.ι₂_injective (⟨a, ha, rfl⟩ : D.ι₂ a ∈ D.U₂).choose_spec.2).symm))).mdifferentiableAt (by simp)
    · filter_upwards [D.hclosed₂.isOpen_compl.mem_nhds hnb] with a ha; exact D.openEmbedRight_symm_ι₂ w a ha

lemma continuous_pushUT_ι₁ : Continuous (pushUT D.ι₁) := by
  rw [← continuousOn_univ]
  exact continuousOn_pushUT isOpen_univ (contMDiff_ι₁ D).contMDiffOn (fun w _ ↦ mfderiv_ι₁_injective D w)

lemma continuous_pushUT_ι₂ : Continuous (pushUT D.ι₂) := by
  rw [← continuousOn_univ]
  exact continuousOn_pushUT isOpen_univ (contMDiff_ι₂ D).contMDiffOn (fun w _ ↦ mfderiv_ι₂_injective D w)

lemma injective_pushUT_ι₁ : Injective (pushUT D.ι₁) :=
  pushUT_injective_of_mfderiv D.ι₁_injective (mfderiv_ι₁_injective D)

lemma injective_pushUT_ι₂ : Injective (pushUT D.ι₂) :=
  pushUT_injective_of_mfderiv D.ι₂_injective (mfderiv_ι₂_injective D)

lemma range_pushUT_ι₁ : Set.range (pushUT D.ι₁) = UnitTangentBundle2.baseProj ⁻¹' Set.range D.ι₁ :=
  range_pushUT_of_mfderiv (mfderiv_ι₁_injective D)

lemma range_pushUT_ι₂ : Set.range (pushUT D.ι₂) = UnitTangentBundle2.baseProj ⁻¹' Set.range D.ι₂ :=
  range_pushUT_of_mfderiv (mfderiv_ι₂_injective D)

lemma pushUT_ι₁_collarInward (x₀ x : N) :
    pushUT D.ι₁ (collarInwardSection D.c₁ x) = pushUT (D.seamInvFun x₀) ⟨(x, halfOne), seamUnitNeg⟩ := by
  have hc1 := ((D.c₁.contMDiffOn_extendVal (D.c₁.bdy x)).contMDiffAt
    ((isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
  have h0val : D.c₁.extendVal (D.c₁.bdy x) (x, 0) = D.c₁.bdy x := D.c₁.extendVal_of_lt _ (mem_collarDomain_zero x)
  have hι1 : MDifferentiableAt J2 J2 D.ι₁ (D.c₁.extendVal (D.c₁.bdy x) (x, 0)) := (contMDiff_ι₁ D _).mdifferentiableAt (by simp)
  have hinj_c1 : Injective (mfderiv J2 J2 (D.c₁.extendVal (D.c₁.bdy x)) (x, 0)) :=
    mfderiv_injective_of_leftInv hc1 (h0val.symm ▸ ((D.c₁.contMDiffOn_extendSymmVal (x, 0)).contMDiffAt
      (D.c₁.isOpen_target.mem_nhds (D.c₁.bdy_mem_target x))).mdifferentiableAt (by simp)) (by
      filter_upwards [(isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x)] with p hp
      simp [D.c₁.extendVal_of_lt _ hp, D.c₁.extendSymmVal_of_mem _ (D.c₁.val_mem_target _), D.c₁.symmVal_val])
  have heq : D.ι₁ ∘ D.c₁.extendVal (D.c₁.bdy x) =ᶠ[𝓝 (x, 0)] D.seamInvFun x₀ ∘ collarFlip N := by
    filter_upwards [(isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x)] with p hp
    change D.ι₁ (D.c₁.extendVal (D.c₁.bdy x) p) = D.seamInvFun x₀ (collarFlip N p)
    rw [D.c₁.extendVal_of_lt _ hp]; exact ι₁_eq_seamInv_collarFlip D x₀ hp
  have hflip_md := (hasMFDerivAt_collarFlip (mem_collarDomain_zero x)).mdifferentiableAt
  have hseam_md := ((contMDiffOn_seamInvFun D x₀ _ (mem_seamDomain_halfOne x)).contMDiffAt
    ((isOpen_seamDomain N).mem_nhds (mem_seamDomain_halfOne x))).mdifferentiableAt (by simp)
  have hflip_0 : collarFlip N (x, 0) = (x, halfOne) := by
    refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; change max (1 - (0 : ℝ)) 0 = 1; norm_num
  have hflip_inj : Injective (mfderiv J2 J2 (collarFlip N) (x, 0)) := by
    rw [(hasMFDerivAt_collarFlip (mem_collarDomain_zero x)).mfderiv]
    exact prodMapDiag_injective one_ne_zero (by norm_num)
  let z0 : UnitTangentBundle2 (N × EuclideanHalfSpace 1) :=
    ⟨(x, 0), normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single 0 1))⟩
  have hcol : collarInwardSection D.c₁ x = pushUT (D.c₁.extendVal (D.c₁.bdy x)) z0 :=
    Bundle.TotalSpace.ext h0val.symm HEq.rfl
  have hstep1 : pushUT D.ι₁ (collarInwardSection D.c₁ x) =
      pushUT (D.ι₁ ∘ D.c₁.extendVal (D.c₁.bdy x)) z0 := by
    rw [hcol]; exact (pushUT_comp (z := z0) hc1 hι1 hinj_c1).symm
  rw [hstep1, pushUT_congr heq, pushUT_comp (z := z0) hflip_md (hflip_0.symm ▸ hseam_md) hflip_inj]
  congr 1; refine Bundle.TotalSpace.ext hflip_0 (heq_of_eq ?_)
  change actUnit (mfderiv J2 J2 (collarFlip N) (x, 0) : E2 →L[ℝ] E2)
    (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single 0 1))) = seamUnitNeg
  rw [(hasMFDerivAt_collarFlip (mem_collarDomain_zero x)).mfderiv, actUnit_prodMapDiag]
  unfold diagRayAct
  have hvec : WithLp.toLp 2 ![(1 : ℝ) * (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1 0,
      (-1 : ℝ) * (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1 1] = seamUnitNeg.1 := by
    rw [seamUnitPos_val, seamUnitNeg_val]; ext i; fin_cases i <;> simp
  rw [hvec]; exact normalizeR2_unit seamUnitNeg

lemma pushUT_ι₂_collarOutward (x₀ x : N) :
    pushUT D.ι₂ (collarOutwardSection D.c₂ x) = pushUT (D.seamInvFun x₀) ⟨(x, halfOne), seamUnitNeg⟩ := by
  have hc2 := ((D.c₂.contMDiffOn_extendVal (D.c₂.bdy x)).contMDiffAt
    ((isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
  have h0val : D.c₂.extendVal (D.c₂.bdy x) (x, 0) = D.c₂.bdy x := D.c₂.extendVal_of_lt _ (mem_collarDomain_zero x)
  have hι2 : MDifferentiableAt J2 J2 D.ι₂ (D.c₂.extendVal (D.c₂.bdy x) (x, 0)) := (contMDiff_ι₂ D _).mdifferentiableAt (by simp)
  have hinj_c2 : Injective (mfderiv J2 J2 (D.c₂.extendVal (D.c₂.bdy x)) (x, 0)) :=
    mfderiv_injective_of_leftInv hc2 (h0val.symm ▸ ((D.c₂.contMDiffOn_extendSymmVal (x, 0)).contMDiffAt
      (D.c₂.isOpen_target.mem_nhds (D.c₂.bdy_mem_target x))).mdifferentiableAt (by simp)) (by
      filter_upwards [(isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x)] with p hp
      simp [D.c₂.extendVal_of_lt _ hp, D.c₂.extendSymmVal_of_mem _ (D.c₂.val_mem_target _), D.c₂.symmVal_val])
  have heq : D.ι₂ ∘ D.c₂.extendVal (D.c₂.bdy x) =ᶠ[𝓝 (x, 0)] D.seamInvFun x₀ ∘ collarShift N := by
    filter_upwards [(isOpen_collarDomain N).mem_nhds (mem_collarDomain_zero x)] with p hp
    change D.ι₂ (D.c₂.extendVal (D.c₂.bdy x) p) = D.seamInvFun x₀ (collarShift N p)
    rw [D.c₂.extendVal_of_lt _ hp]; exact ι₂_eq_seamInv_collarShift D x₀ hp
  have hsh_md := (hasMFDerivAt_collarShift (x, 0)).mdifferentiableAt
  have hseam_md := ((contMDiffOn_seamInvFun D x₀ _ (mem_seamDomain_halfOne x)).contMDiffAt
    ((isOpen_seamDomain N).mem_nhds (mem_seamDomain_halfOne x))).mdifferentiableAt (by simp)
  have hsh_0 : collarShift N (x, 0) = (x, halfOne) := by
    refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; change max (1 + (0 : ℝ)) 0 = 1; norm_num
  have hsh_inj : Injective (mfderiv J2 J2 (collarShift N) (x, 0)) := by
    rw [(hasMFDerivAt_collarShift (x, 0)).mfderiv]; exact prodMapDiag_injective one_ne_zero one_ne_zero
  let z0 : UnitTangentBundle2 (N × EuclideanHalfSpace 1) := ⟨(x, 0), seamUnitNeg⟩
  have hcol : collarOutwardSection D.c₂ x = pushUT (D.c₂.extendVal (D.c₂.bdy x)) z0 :=
    Bundle.TotalSpace.ext h0val.symm HEq.rfl
  have hstep1 : pushUT D.ι₂ (collarOutwardSection D.c₂ x) =
      pushUT (D.ι₂ ∘ D.c₂.extendVal (D.c₂.bdy x)) z0 := by
    rw [hcol]; exact (pushUT_comp (z := z0) hc2 hι2 hinj_c2).symm
  rw [hstep1, pushUT_congr heq, pushUT_comp (z := z0) hsh_md (hsh_0.symm ▸ hseam_md) hsh_inj]
  congr 1; refine Bundle.TotalSpace.ext hsh_0 (heq_of_eq ?_)
  change actUnit (mfderiv J2 J2 (collarShift N) (x, 0) : E2 →L[ℝ] E2) seamUnitNeg = seamUnitNeg
  rw [(hasMFDerivAt_collarShift (x, 0)).mfderiv, actUnit_prodMapDiag]
  unfold diagRayAct
  have h1 : WithLp.toLp 2 ![(1 : ℝ) * seamUnitNeg.1 0, (1 : ℝ) * seamUnitNeg.1 1] = seamUnitNeg.1 := by
    ext i; fin_cases i <;> simp
  rw [h1]; exact normalizeR2_unit seamUnitNeg

lemma pushUT_ι₁_collarInward_eq_pushUT_ι₂_collarOutward (x : N) :
    pushUT D.ι₁ (collarInwardSection D.c₁ x) = pushUT D.ι₂ (collarOutwardSection D.c₂ x) :=
  (pushUT_ι₁_collarInward D x x).trans (pushUT_ι₂_collarOutward D x x).symm

end SeamPushUT

end SymmetryPhysics.Topology.GeometricBordism
