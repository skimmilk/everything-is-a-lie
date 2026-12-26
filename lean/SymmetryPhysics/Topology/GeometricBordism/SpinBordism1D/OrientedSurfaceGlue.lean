/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedSurfaceOps
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarGluing

/-!
# Oriented Collar Gluing of 2-Manifolds

Constructs `OrientedSmoothManifold2.glue` (positively oriented smooth atlas on `D.GluedManifold`)
and proves collar orientation preservation `isOrientCollarSign_pushCollarLeft` and
`isOrientCollarSign_pushCollarRight`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

namespace OrientedSmoothManifold2

private lemma leftChart_mem_maximalAtlas {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W) (w₀ : Y₁.W) {e₁ : OpenPartialHomeomorph Y₁.W H2}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ Y₁.W) :
    D.leftChart w₀ e₁ ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, he⟩
    have hw' : w ∈ e₁.source := by
      change (D.openEmbedLeft w₀).symm (D.ι₁ w) ∈ e₁.source at he
      rwa [D.openEmbedLeft_symm_ι₁ w₀ w hw] at he
    have hsym : (D.openEmbedLeftDiffeo.symm ⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩).1 = w :=
      D.ι₁_injective (⟨w, hw, rfl⟩ : D.ι₁ w ∈ D.U₁).choose_spec.2
    have h1 : ContMDiffAt J2 J2 ∞ (fun z : D.U₁Open ↦ e₁ (D.openEmbedLeftDiffeo.symm z).1) ⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩ :=
      (hsym.symm ▸ (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hw')).comp
        (⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩ : D.U₁Open) (contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.symm.contMDiff).contMDiffAt
    exact ((contMDiffAt_subtype_iff (U := D.U₁Open) (x := ⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩)).mp (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
        change D.leftChart w₀ e₁ (D.ι₁ a) = e₁ (D.openEmbedLeftDiffeo.symm ⟨D.ι₁ a, ⟨a, ha, rfl⟩⟩).1
        rw [D.leftChart_apply_ι₁ ha]; congr 1
        exact (D.ι₁_injective (⟨a, ha, rfl⟩ : D.ι₁ a ∈ D.U₁).choose_spec.2).symm))).contMDiffWithinAt
  · intro p hp
    have hAt : ContMDiffAt J2 J2 ∞ (fun y : D.complBdy₁Open ↦ D.ι₁ y.1) ⟨e₁.symm p, hp.2⟩ :=
      (contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.contMDiff).contMDiffAt
    have hsub : ContMDiffAt J2 J2 ∞ D.ι₁ (e₁.symm p) :=
      (contMDiffAt_subtype_iff (U := D.complBdy₁Open) (x := ⟨e₁.symm p, hp.2⟩)).mp hAt
    exact (hsub.comp p ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds hp.1))).contMDiffWithinAt

private lemma rightChart_mem_maximalAtlas {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W) (w₀ : Y₂.W) {e₂ : OpenPartialHomeomorph Y₂.W H2}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ Y₂.W) :
    D.rightChart w₀ e₂ ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, he⟩
    have hw' : w ∈ e₂.source := by
      change (D.openEmbedRight w₀).symm (D.ι₂ w) ∈ e₂.source at he
      rwa [D.openEmbedRight_symm_ι₂ w₀ w hw] at he
    have hsym : (D.openEmbedRightDiffeo.symm ⟨D.ι₂ w, ⟨w, hw, rfl⟩⟩).1 = w :=
      D.ι₂_injective (⟨w, hw, rfl⟩ : D.ι₂ w ∈ D.U₂).choose_spec.2
    have h1 : ContMDiffAt J2 J2 ∞ (fun z : D.U₂Open ↦ e₂ (D.openEmbedRightDiffeo.symm z).1) ⟨D.ι₂ w, ⟨w, hw, rfl⟩⟩ :=
      (hsym.symm ▸ (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hw')).comp
        (⟨D.ι₂ w, ⟨w, hw, rfl⟩⟩ : D.U₂Open) (contMDiff_subtype_val.comp D.openEmbedRightDiffeo.symm.contMDiff).contMDiffAt
    exact ((contMDiffAt_subtype_iff (U := D.U₂Open) (x := ⟨D.ι₂ w, ⟨w, hw, rfl⟩⟩)).mp (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
        change D.rightChart w₀ e₂ (D.ι₂ a) = e₂ (D.openEmbedRightDiffeo.symm ⟨D.ι₂ a, ⟨a, ha, rfl⟩⟩).1
        rw [D.rightChart_apply_ι₂ ha]; congr 1
        exact (D.ι₂_injective (⟨a, ha, rfl⟩ : D.ι₂ a ∈ D.U₂).choose_spec.2).symm))).contMDiffWithinAt
  · intro p hp
    have hAt : ContMDiffAt J2 J2 ∞ (fun y : D.complBdy₂Open ↦ D.ι₂ y.1) ⟨e₂.symm p, hp.2⟩ :=
      (contMDiff_subtype_val.comp D.openEmbedRightDiffeo.contMDiff).contMDiffAt
    have hsub : ContMDiffAt J2 J2 ∞ D.ι₂ (e₂.symm p) :=
      (contMDiffAt_subtype_iff (U := D.complBdy₂Open) (x := ⟨e₂.symm p, hp.2⟩)).mp hAt
    exact (hsub.comp p ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds hp.1))).contMDiffWithinAt

private lemma contMDiffAt_H2_fst {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {p : H2}
    (hf : ContMDiffAt (𝓡 1) (𝓡 1) ∞ f p.1) :
    @ContMDiffAt ℝ _ E2 _ _ H2 _ J2 H2 _ (chartedSpaceSelf H2) E2 _ _ H2 _ J2 H2 _ (chartedSpaceSelf H2) ∞
      (fun q : H2 ↦ ((f q.1, q.2) : H2)) p := by
  refine contMDiffAt_iff.mpr ⟨(hf.continuousAt.comp (continuous_fst (X := EuclideanSpace ℝ (Fin 1))
      (Y := EuclideanHalfSpace 1)).continuousAt).prodMk
      (continuous_snd (X := EuclideanSpace ℝ (Fin 1)) (Y := EuclideanHalfSpace 1)).continuousAt, ?_⟩
  simp only [extChartAt, chartAt_self_eq]
  have hcd := (contMDiffAt_iff_contDiffAt.mp hf).comp (J2 p) contDiffAt_fst
  exact (hcd.prodMk contDiffAt_snd).contDiffWithinAt.congr_of_eventuallyEq (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨h1', h2', _⟩ := J2_symm_eq_of_mem_range (by simpa [OpenPartialHomeomorph.extend_target] using hq)
    exact Prod.ext (congrArg f h1') h2') (by
    obtain ⟨h1', h2', _⟩ := J2_symm_eq_of_mem_range (mem_range_self _)
    exact Prod.ext (congrArg f h1') h2')

private lemma seamChart_mem_maximalAtlas {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W) (x₀ : X.M) {eN : OpenPartialHomeomorph X.M (EuclideanSpace ℝ (Fin 1))}
    (heN : eN ∈ IsManifold.maximalAtlas (𝓡 1) ∞ X.M) :
    D.seamChart x₀ eN ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro z hz
    let e0 := chartAt (EuclideanSpace ℝ (Fin 1)) (D.seamToFun x₀ z).1
    have h0_mem : D.seamChart x₀ e0 ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, e0, chart_mem_atlas _ _, rfl⟩)
    have h1 : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (eN ∘ e0.symm) (e0.target ∩ e0.symm ⁻¹' eN.source) :=
      (contMDiffOn_of_mem_maximalAtlas heN).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).mono inter_subset_left)
        fun _ h ↦ h.2
    have hfst : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (eN ∘ e0.symm) (D.seamChart x₀ e0 z).1 :=
      h1.contMDiffAt ((e0.continuousOn_invFun.isOpen_inter_preimage e0.open_target eN.open_source).mem_nhds
        ⟨e0.map_source (mem_chart_source _ _), by
          change e0.symm (e0 (D.seamToFun x₀ z).1) ∈ eN.source; rw [e0.left_inv (mem_chart_source _ _)]; exact hz.2.1⟩)
    have htr := contMDiffAt_H2_fst hfst
    have hch : ContMDiffAt J2 J2 ∞ (D.seamChart x₀ e0 : D.GluedManifold → H2) z :=
      (contMDiffOn_of_mem_maximalAtlas h0_mem).contMDiffAt ((D.seamChart x₀ e0).open_source.mem_nhds ⟨hz.1, mem_chart_source _ _, mem_univ _⟩)
    refine ((htr.comp z hch).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(D.seamChart x₀ e0).open_source.mem_nhds ⟨hz.1, mem_chart_source _ _, mem_univ _⟩] with w hw
    exact Prod.ext (congrArg eN (e0.left_inv hw.2.1)).symm rfl
  · intro p hp
    let e0 := chartAt (EuclideanSpace ℝ (Fin 1)) (eN.symm p.1)
    have h0_mem : D.seamChart x₀ e0 ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, e0, chart_mem_atlas _ _, rfl⟩)
    have h1 : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e0 ∘ eN.symm) (eN.target ∩ eN.symm ⁻¹' e0.source) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas heN).mono inter_subset_left) fun _ h ↦ h.2
    have hfst : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (e0 ∘ eN.symm) p.1 :=
      h1.contMDiffAt ((eN.continuousOn_invFun.isOpen_inter_preimage eN.open_target e0.open_source).mem_nhds
        ⟨hp.1.1, mem_chart_source _ _⟩)
    have htr := contMDiffAt_H2_fst hfst
    have hinv : ContMDiffAt J2 J2 ∞ ((D.seamChart x₀ e0).symm : H2 → D.GluedManifold) ((e0 (eN.symm p.1), p.2) : H2) :=
      (contMDiffOn_symm_of_mem_maximalAtlas h0_mem).contMDiffAt ((D.seamChart x₀ e0).open_target.mem_nhds
        ⟨⟨e0.map_source (mem_chart_source _ _), mem_univ _⟩, by
          change (e0.symm (e0 (eN.symm p.1)), p.2) ∈ seamDomain X.M; rw [e0.left_inv (mem_chart_source _ _)]; exact hp.2⟩)
    refine ((hinv.comp p htr).congr_of_eventuallyEq ?_).contMDiffWithinAt
    let O := (eN.continuousOn_invFun.isOpen_inter_preimage eN.open_target e0.open_source).preimage
      (continuous_fst (X := EuclideanSpace ℝ (Fin 1)) (Y := EuclideanHalfSpace 1))
    filter_upwards [O.mem_nhds ⟨hp.1.1, mem_chart_source _ _⟩] with q hq
    change (D.seamHomeo x₀).symm (eN.symm q.1, q.2) = (D.seamHomeo x₀).symm (e0.symm (e0 (eN.symm q.1)), q.2)
    have hq2 : eN.symm q.1 ∈ e0.source := hq.2
    rw [e0.left_inv hq2]

private lemma glue_det2_seam_left {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W) (h₁ : IsOrientReversingCollar X Y₁ D.c₁)
    (x₀ : X.M) {eN : OpenPartialHomeomorph X.M (EuclideanSpace ℝ (Fin 1))} (heN : eN ∈ X.orientAtlas)
    (w₀ : Y₁.W) {e₁ : OpenPartialHomeomorph Y₁.W H2} (he₁ : e₁ ∈ Y₁.orientAtlas) {x : E2}
    (hx : x ∈ J2.symm ⁻¹' ((D.seamChart x₀ eN).symm.trans (D.leftChart w₀ e₁)).source ∩ range J2) :
    0 < det2 (fderivWithin ℝ (J2 ∘ ((D.seamChart x₀ eN).symm.trans (D.leftChart w₀ e₁)) ∘ J2.symm) (range J2) x) := by
  let px : X.M × EuclideanHalfSpace 1 := (eN.symm (J2.symm x).1, (J2.symm x).2)
  have hpx_dom : px ∈ seamDomain X.M := hx.1.1.2
  have hlt1 : (J2.symm x).2.1 0 < 1 := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq1
    · rcases D.seamInvFun_of_gt x₀ (p := px) hgt hpx_dom.2 with ⟨hlt, hEq⟩
      have hU₂ : D.seamInvFun x₀ px ∈ D.U₂ := by
        rw [hEq]; refine ⟨_, ?_, rfl⟩; rintro ⟨y, hy⟩
        have h0 := congrArg (fun w ↦ (D.c₂.symmVal w).2.1 0)
          (Subtype.ext hy : (⟨D.c₂.bdy y, D.c₂.bdy_mem_target y⟩ : D.c₂.targetOpen) = ⟨D.c₂.val _, D.c₂.val_mem_target _⟩)
        simp [D.c₂.symmVal_bdy, D.c₂.symmVal_val] at h0; linarith
      exact Set.disjoint_left.mp D.disjoint_U₁_U₂ hx.1.2.1 hU₂
    · rcases D.seamInvFun_of_le x₀ (p := px) hpx_dom.1 heq1.symm.le with ⟨hlt, hEq⟩
      rcases hx.1.2.1 with ⟨w₁, hw₁, hEq1⟩
      have hEq1' : D.ι₁ w₁ = D.seamInvFun x₀ px := hEq1
      rw [hEq] at hEq1'
      have hzero : mkHalfClamped (1 - (J2.symm x).2.1 0) = 0 := by rw [← heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
      have hpair : (⟨(px.1, mkHalfClamped (1 - px.2.1 0)), hlt⟩ : collarOpen X.M) =
          ⟨(px.1, 0), mem_collarDomain_zero _⟩ := Subtype.ext (Prod.ext rfl hzero)
      rw [hpair] at hEq1'; exact hw₁ ⟨_, (D.ι₁_injective hEq1').symm⟩
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hx.2
  have hxr2_0 : (J2.symm x).2.1 0 = x.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxr2
  have hx2_pos : 0 < x.2 0 := by have h := hpx_dom.1; change 0 < (J2.symm x).2.1 0 at h; linarith
  have hx2_lt : x.2 0 < 1 := by linarith
  let flip : E2 → E2 := fun p ↦ (p.1, EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - (1 : ℝ) • p.2)
  have hflip_val : ∀ p : E2, (flip p).2 0 = 1 - p.2 0 := fun p ↦ by simp [flip]
  have hflip_x : flip x ∈ range J2 := ⟨(x.1, mkHalf (1 - x.2 0) (by linarith)), Prod.ext rfl (by
    ext i; rw [Subsingleton.elim i 0]; simp [flip])⟩
  have hflip_symm : J2.symm (flip x) = ((J2.symm x).1, mkHalfClamped (1 - (J2.symm x).2.1 0)) := by
    obtain ⟨hf1, hf2, _⟩ := J2_symm_eq_of_mem_range hflip_x
    refine Prod.ext (hf1.trans hxr1.symm) ?_
    ext i; rw [Subsingleton.elim i 0]
    have h2' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf2
    change (J2.symm (flip x)).2.1 0 = max (1 - (J2.symm x).2.1 0) 0
    rw [h2', hflip_val, hxr2_0, max_eq_left (by linarith)]
  rcases D.seamInvFun_of_le x₀ (p := px) hpx_dom.1 hlt1.le with ⟨hlt, hEq⟩
  have hnotbdy : D.c₁.val ⟨(px.1, mkHalfClamped (1 - px.2.1 0)), hlt⟩ ∉ Set.range D.c₁.bdy := by
    rintro ⟨y, hy⟩
    have h0 := congrArg (fun w ↦ (D.c₁.symmVal w).2.1 0)
      (Subtype.ext hy : (⟨D.c₁.bdy y, D.c₁.bdy_mem_target y⟩ : D.c₁.targetOpen) = ⟨D.c₁.val _, D.c₁.val_mem_target _⟩)
    have h0' : (0 : ℝ) = max (1 - (J2.symm x).2.1 0) 0 := by simpa [D.c₁.symmVal_bdy, D.c₁.symmVal_val, px, mkHalfClamped] using h0
    rw [max_eq_left (by linarith)] at h0'; linarith
  have he1s : D.c₁.val ⟨(px.1, mkHalfClamped (1 - px.2.1 0)), hlt⟩ ∈ e₁.source := by
    have h2 : (D.openEmbedLeft w₀).symm (D.seamInvFun x₀ px) ∈ e₁.source := hx.1.2.2
    rwa [hEq, D.openEmbedLeft_symm_ι₁ w₀ _ hnotbdy] at h2
  have hmem_flip : (eN.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm (flip x)) ∈ collarDomain X.M := by
    rw [hflip_symm]; exact hlt
  have hfx_mem : flip x ∈ J2.symm ⁻¹' ((eN.prod (OpenPartialHomeomorph.refl _)).target ∩
      (eN.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X.M) ∩ range J2 :=
    ⟨⟨by rw [hflip_symm]; exact hx.1.1.1, hmem_flip⟩, hflip_x⟩
  have hsub_eq : (⟨(eN.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm (flip x)), hmem_flip⟩ : collarOpen X.M) =
      ⟨(px.1, mkHalfClamped (1 - px.2.1 0)), hlt⟩ :=
    Subtype.ext (by change (eN.symm (J2.symm (flip x)).1, (J2.symm (flip x)).2) = _; rw [hflip_symm])
  have hw_e1 : D.c₁.val ⟨_, hmem_flip⟩ ∈ e₁.source := hsub_eq.symm ▸ he1s
  have hpos1 := h₁ eN heN e₁ he₁ (flip x) hfx_mem hmem_flip hw_e1
  let w := D.c₁.val ⟨_, hmem_flip⟩
  let g := collarChartMap D.c₁ eN e₁ w
  have hg_at := hasFDerivWithinAt_collarChartMap D.c₁ (X.orientAtlas_subset heN) (Y₁.orientAtlas_subset he₁) hfx_mem hmem_flip hw_e1
  have hflip_at : HasFDerivWithinAt flip (prodMapDiag 1 (-1)) (range J2) x := by
    have h1' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v) ((1 : ℝ) • ContinuousLinearMap.id ℝ _) x.1 := by
      rw [one_smul]; exact hasFDerivAt_id x.1
    exact (hasFDerivAt_prod_diag h1' (hasFDerivAt_one_sub_fin1 1 x.2)).hasFDerivWithinAt
  let U : Set E2 := {p : E2 | 0 < p.2 0 ∧ p.2 0 < 1} ∩ J2.symm ⁻¹' ((D.seamChart x₀ eN).symm.trans (D.leftChart w₀ e₁)).source
  have hUo : IsOpen U := ((isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).inter
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd) continuous_const)).inter
    (((D.seamChart x₀ eN).symm.trans (D.leftChart w₀ e₁)).open_source.preimage J2.continuous_symm)
  have hcongr : (J2 ∘ ((D.seamChart x₀ eN).symm.trans (D.leftChart w₀ e₁)) ∘ J2.symm) =ᶠ[𝓝[range J2] x] g ∘ flip := by
    filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds ⟨⟨hx2_pos, hx2_lt⟩, hx.1⟩)] with p ⟨hp_rg, ⟨hp0, hp1⟩, hps⟩
    obtain ⟨hpr1, hpr2, _⟩ := J2_symm_eq_of_mem_range hp_rg
    have hpr2_0 : (J2.symm p).2.1 0 = p.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hpr2
    have hltp : (J2.symm p).2.1 0 < 1 := by linarith
    rcases D.seamInvFun_of_le x₀ (p := (eN.symm (J2.symm p).1, (J2.symm p).2)) hps.1.2.1 hltp.le with ⟨hlt', hEq'⟩
    have hnb : D.c₁.val ⟨(eN.symm (J2.symm p).1, mkHalfClamped (1 - (J2.symm p).2.1 0)), hlt'⟩ ∉ Set.range D.c₁.bdy := by
      rintro ⟨y, hy⟩
      have h0 := congrArg (fun w ↦ (D.c₁.symmVal w).2.1 0)
        (Subtype.ext hy : (⟨D.c₁.bdy y, D.c₁.bdy_mem_target y⟩ : D.c₁.targetOpen) = ⟨D.c₁.val _, D.c₁.val_mem_target _⟩)
      have h0' : (0 : ℝ) = max (1 - (J2.symm p).2.1 0) 0 := by simpa [D.c₁.symmVal_bdy, D.c₁.symmVal_val, mkHalfClamped] using h0
      rw [max_eq_left (by linarith)] at h0'; linarith
    have hfs : J2.symm (flip p) = ((J2.symm p).1, mkHalfClamped (1 - (J2.symm p).2.1 0)) := by
      have hfrg : flip p ∈ range J2 := ⟨(p.1, mkHalf (1 - p.2 0) (by linarith)), Prod.ext rfl (by
        ext i; rw [Subsingleton.elim i 0]; simp [flip])⟩
      obtain ⟨hf1, hf2, _⟩ := J2_symm_eq_of_mem_range hfrg
      refine Prod.ext (hf1.trans hpr1.symm) ?_
      ext i; rw [Subsingleton.elim i 0]
      have h2' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf2
      change (J2.symm (flip p)).2.1 0 = max (1 - (J2.symm p).2.1 0) 0
      rw [h2', hflip_val, hpr2_0, max_eq_left (by linarith)]
    change J2 (D.leftChart w₀ e₁ (D.seamInvFun x₀ (eN.symm (J2.symm p).1, (J2.symm p).2))) =
      J2 (e₁ (D.c₁.extendVal w (eN.symm (J2.symm (flip p)).1, (J2.symm (flip p)).2)))
    rw [hEq', D.leftChart_apply_ι₁ hnb, hfs, D.c₁.extendVal_of_lt w hlt']
  have hmaps : MapsTo flip (range J2 ∩ U) (range J2) := fun p ⟨_, ⟨_, hp1⟩, _⟩ ↦
    ⟨(p.1, mkHalf (1 - p.2 0) (by linarith)), Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; simp [flip])⟩
  have hcomp1 := hg_at.comp x (hflip_at.mono inter_subset_left) hmaps
  have hcomp2 := (hcomp1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hUo.mem_nhds ⟨⟨hx2_pos, hx2_lt⟩, hx.1⟩))).congr_of_eventuallyEq
    hcongr (hcongr.self_of_nhdsWithin hx.2)
  rw [hcomp2.fderivWithin (J2.uniqueDiffOn x hx.2), det2_comp, det2_prodMapDiag]; linarith

private lemma glue_det2_seam_right {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W) (h₂ : IsOrientPreservingCollar X Y₂ D.c₂)
    (x₀ : X.M) {eN : OpenPartialHomeomorph X.M (EuclideanSpace ℝ (Fin 1))} (heN : eN ∈ X.orientAtlas)
    (w₀ : Y₂.W) {e₂ : OpenPartialHomeomorph Y₂.W H2} (he₂ : e₂ ∈ Y₂.orientAtlas) {x : E2}
    (hx : x ∈ J2.symm ⁻¹' ((D.seamChart x₀ eN).symm.trans (D.rightChart w₀ e₂)).source ∩ range J2) :
    0 < det2 (fderivWithin ℝ (J2 ∘ ((D.seamChart x₀ eN).symm.trans (D.rightChart w₀ e₂)) ∘ J2.symm) (range J2) x) := by
  let px : X.M × EuclideanHalfSpace 1 := (eN.symm (J2.symm x).1, (J2.symm x).2)
  have hpx_dom : px ∈ seamDomain X.M := hx.1.1.2
  have hgt1 : 1 < (J2.symm x).2.1 0 := by
    by_contra hle; push Not at hle
    rcases D.seamInvFun_of_le x₀ (p := px) hpx_dom.1 hle with ⟨hlt, hEq⟩
    rcases lt_or_eq_of_le hle with hlt1 | heq1
    · have hU₁ : D.seamInvFun x₀ px ∈ D.U₁ := by
        rw [hEq]; refine ⟨_, ?_, rfl⟩; rintro ⟨y, hy⟩
        have h0 := congrArg (fun w ↦ (D.c₁.symmVal w).2.1 0)
          (Subtype.ext hy : (⟨D.c₁.bdy y, D.c₁.bdy_mem_target y⟩ : D.c₁.targetOpen) = ⟨D.c₁.val _, D.c₁.val_mem_target _⟩)
        have h0' : (0 : ℝ) = max (1 - (J2.symm x).2.1 0) 0 := by simpa [D.c₁.symmVal_bdy, D.c₁.symmVal_val, px, mkHalfClamped] using h0
        rw [max_eq_left (by linarith)] at h0'; linarith
      exact Set.disjoint_left.mp D.disjoint_U₁_U₂ hU₁ hx.1.2.1
    · rcases hx.1.2.1 with ⟨w₂, hw₂, hEq2⟩
      have hEq2' : D.ι₂ w₂ = D.seamInvFun x₀ px := hEq2
      rw [hEq] at hEq2'
      have hzero : mkHalfClamped (1 - (J2.symm x).2.1 0) = 0 := by rw [heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
      have hpair : (⟨(px.1, mkHalfClamped (1 - px.2.1 0)), hlt⟩ : collarOpen X.M) =
          ⟨(px.1, 0), mem_collarDomain_zero _⟩ := Subtype.ext (Prod.ext rfl hzero)
      rw [hpair] at hEq2'; exact hw₂ ⟨_, D.ι₂_injective ((D.ι₁_bdy_eq_ι₂_bdy _).symm.trans hEq2'.symm)⟩
  obtain ⟨hxr1, hxr2, _⟩ := J2_symm_eq_of_mem_range hx.2
  have hxr2_0 : (J2.symm x).2.1 0 = x.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxr2
  have hx2_gt : 1 < x.2 0 := by linarith
  have hx2_lt : x.2 0 < 2 := by have h := hpx_dom.2; change (J2.symm x).2.1 0 < 2 at h; linarith
  let shift : E2 → E2 := fun p ↦ (p.1, p.2 - EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hsh_val : ∀ p : E2, (shift p).2 0 = p.2 0 - 1 := fun p ↦ by simp [shift]
  have hsh_x : shift x ∈ range J2 := ⟨(x.1, mkHalf (x.2 0 - 1) (by linarith)), Prod.ext rfl (by
    ext i; rw [Subsingleton.elim i 0]; simp [shift])⟩
  have hsh_symm : J2.symm (shift x) = ((J2.symm x).1, mkHalfClamped ((J2.symm x).2.1 0 - 1)) := by
    obtain ⟨hf1, hf2, _⟩ := J2_symm_eq_of_mem_range hsh_x
    refine Prod.ext (hf1.trans hxr1.symm) ?_
    ext i; rw [Subsingleton.elim i 0]
    have h2' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf2
    change (J2.symm (shift x)).2.1 0 = max ((J2.symm x).2.1 0 - 1) 0
    rw [h2', hsh_val, hxr2_0, max_eq_left (by linarith)]
  rcases D.seamInvFun_of_gt x₀ (p := px) hgt1 hpx_dom.2 with ⟨hlt, hEq⟩
  have hnotbdy : D.c₂.val ⟨(px.1, mkHalfClamped (px.2.1 0 - 1)), hlt⟩ ∉ Set.range D.c₂.bdy := by
    rintro ⟨y, hy⟩
    have h0 := congrArg (fun w ↦ (D.c₂.symmVal w).2.1 0)
      (Subtype.ext hy : (⟨D.c₂.bdy y, D.c₂.bdy_mem_target y⟩ : D.c₂.targetOpen) = ⟨D.c₂.val _, D.c₂.val_mem_target _⟩)
    have h0' : (0 : ℝ) = max ((J2.symm x).2.1 0 - 1) 0 := by simpa [D.c₂.symmVal_bdy, D.c₂.symmVal_val, px, mkHalfClamped] using h0
    rw [max_eq_left (by linarith)] at h0'; linarith
  have he2s : D.c₂.val ⟨(px.1, mkHalfClamped (px.2.1 0 - 1)), hlt⟩ ∈ e₂.source := by
    have h2 : (D.openEmbedRight w₀).symm (D.seamInvFun x₀ px) ∈ e₂.source := hx.1.2.2
    rwa [hEq, D.openEmbedRight_symm_ι₂ w₀ _ hnotbdy] at h2
  have hmem_sh : (eN.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm (shift x)) ∈ collarDomain X.M := by
    rw [hsh_symm]; exact hlt
  have hsx_mem : shift x ∈ J2.symm ⁻¹' ((eN.prod (OpenPartialHomeomorph.refl _)).target ∩
      (eN.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X.M) ∩ range J2 :=
    ⟨⟨by rw [hsh_symm]; exact hx.1.1.1, hmem_sh⟩, hsh_x⟩
  have hsub_eq : (⟨(eN.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm (shift x)), hmem_sh⟩ : collarOpen X.M) =
      ⟨(px.1, mkHalfClamped (px.2.1 0 - 1)), hlt⟩ :=
    Subtype.ext (by change (eN.symm (J2.symm (shift x)).1, (J2.symm (shift x)).2) = _; rw [hsh_symm])
  have hw_e2 : D.c₂.val ⟨_, hmem_sh⟩ ∈ e₂.source := hsub_eq.symm ▸ he2s
  have hpos2 := h₂ eN heN e₂ he₂ (shift x) hsx_mem hmem_sh hw_e2
  let w := D.c₂.val ⟨_, hmem_sh⟩
  let g := collarChartMap D.c₂ eN e₂ w
  have hg_at := hasFDerivWithinAt_collarChartMap D.c₂ (X.orientAtlas_subset heN) (Y₂.orientAtlas_subset he₂) hsx_mem hmem_sh hw_e2
  have hsh_at : HasFDerivWithinAt shift (prodMapDiag 1 1) (range J2) x := by
    have h1' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v) ((1 : ℝ) • ContinuousLinearMap.id ℝ _) x.1 := by
      rw [one_smul]; exact hasFDerivAt_id x.1
    have h2' : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) ↦ t - EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((1 : ℝ) • ContinuousLinearMap.id ℝ _) x.2 := by
      have hsub := (hasFDerivAt_id (𝕜 := ℝ) x.2).sub (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x.2)
      rw [sub_zero, ← one_smul ℝ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))] at hsub
      exact hsub
    exact (hasFDerivAt_prod_diag h1' h2').hasFDerivWithinAt
  let U : Set E2 := {p : E2 | 1 < p.2 0 ∧ p.2 0 < 2} ∩ J2.symm ⁻¹' ((D.seamChart x₀ eN).symm.trans (D.rightChart w₀ e₂)).source
  have hUo : IsOpen U := ((isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).inter
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd) continuous_const)).inter
    (((D.seamChart x₀ eN).symm.trans (D.rightChart w₀ e₂)).open_source.preimage J2.continuous_symm)
  have hcongr : (J2 ∘ ((D.seamChart x₀ eN).symm.trans (D.rightChart w₀ e₂)) ∘ J2.symm) =ᶠ[𝓝[range J2] x] g ∘ shift := by
    filter_upwards [inter_mem_nhdsWithin _ (hUo.mem_nhds ⟨⟨hx2_gt, hx2_lt⟩, hx.1⟩)] with p ⟨hp_rg, ⟨hp1, hp2⟩, hps⟩
    obtain ⟨hpr1, hpr2, _⟩ := J2_symm_eq_of_mem_range hp_rg
    have hpr2_0 : (J2.symm p).2.1 0 = p.2 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hpr2
    have hgtp : 1 < (J2.symm p).2.1 0 := by linarith
    rcases D.seamInvFun_of_gt x₀ (p := (eN.symm (J2.symm p).1, (J2.symm p).2)) hgtp hps.1.2.2 with ⟨hlt', hEq'⟩
    have hnb : D.c₂.val ⟨(eN.symm (J2.symm p).1, mkHalfClamped ((J2.symm p).2.1 0 - 1)), hlt'⟩ ∉ Set.range D.c₂.bdy := by
      rintro ⟨y, hy⟩
      have h0 := congrArg (fun w ↦ (D.c₂.symmVal w).2.1 0)
        (Subtype.ext hy : (⟨D.c₂.bdy y, D.c₂.bdy_mem_target y⟩ : D.c₂.targetOpen) = ⟨D.c₂.val _, D.c₂.val_mem_target _⟩)
      have h0' : (0 : ℝ) = max ((J2.symm p).2.1 0 - 1) 0 := by simpa [D.c₂.symmVal_bdy, D.c₂.symmVal_val, mkHalfClamped] using h0
      rw [max_eq_left (by linarith)] at h0'; linarith
    have hfs : J2.symm (shift p) = ((J2.symm p).1, mkHalfClamped ((J2.symm p).2.1 0 - 1)) := by
      have hfrg : shift p ∈ range J2 := ⟨(p.1, mkHalf (p.2 0 - 1) (by linarith)), Prod.ext rfl (by
        ext i; rw [Subsingleton.elim i 0]; simp [shift])⟩
      obtain ⟨hf1, hf2, _⟩ := J2_symm_eq_of_mem_range hfrg
      refine Prod.ext (hf1.trans hpr1.symm) ?_
      ext i; rw [Subsingleton.elim i 0]
      have h2' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf2
      change (J2.symm (shift p)).2.1 0 = max ((J2.symm p).2.1 0 - 1) 0
      rw [h2', hsh_val, hpr2_0, max_eq_left (by linarith)]
    change J2 (D.rightChart w₀ e₂ (D.seamInvFun x₀ (eN.symm (J2.symm p).1, (J2.symm p).2))) =
      J2 (e₂ (D.c₂.extendVal w (eN.symm (J2.symm (shift p)).1, (J2.symm (shift p)).2)))
    rw [hEq', D.rightChart_apply_ι₂ hnb, hfs, D.c₂.extendVal_of_lt w hlt']
  have hmaps : MapsTo shift (range J2 ∩ U) (range J2) := fun p ⟨_, ⟨hp1, _⟩, _⟩ ↦
    ⟨(p.1, mkHalf (p.2 0 - 1) (by linarith)), Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; simp [shift])⟩
  have hcomp1 := hg_at.comp x (hsh_at.mono inter_subset_left) hmaps
  have hcomp2 := (hcomp1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hUo.mem_nhds ⟨⟨hx2_gt, hx2_lt⟩, hx.1⟩))).congr_of_eventuallyEq
    hcongr (hcongr.self_of_nhdsWithin hx.2)
  rw [hcomp2.fderivWithin (J2.uniqueDiffOn x hx.2), det2_comp, det2_prodMapDiag]; linarith

/-- Collar gluing of two oriented 2-manifolds along an orientation-reversing collar on `Y₁` and an
orientation-preserving collar on `Y₂`. -/
def glue (X : OrientedSmoothManifold1.{u}) (Y₁ Y₂ : OrientedSmoothManifold2.{u})
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W)
    (h₁ : IsOrientReversingCollar X Y₁ D.c₁) (h₂ : IsOrientPreservingCollar X Y₂ D.c₂) :
    OrientedSmoothManifold2.{u} where
  W := D.GluedManifold
  orientAtlas :=
    {φ | ∃ w₀ : Y₁.W, ∃ e₁ ∈ Y₁.orientAtlas, φ = D.leftChart w₀ e₁} ∪
    {φ | ∃ w₀ : Y₂.W, ∃ e₂ ∈ Y₂.orientAtlas, φ = D.rightChart w₀ e₂} ∪
    {φ | ∃ x₀ : X.M, ∃ eN ∈ X.orientAtlas, φ = D.seamChart x₀ eN}
  orientAtlas_subset := by
    rintro _ ((⟨w₀, e₁, he₁, rfl⟩ | ⟨w₀, e₂, he₂, rfl⟩) | ⟨x₀, eN, heN, rfl⟩)
    · exact leftChart_mem_maximalAtlas D w₀ (Y₁.orientAtlas_subset he₁)
    · exact rightChart_mem_maximalAtlas D w₀ (Y₂.orientAtlas_subset he₂)
    · exact seamChart_mem_maximalAtlas D x₀ (X.orientAtlas_subset heN)
  orientAtlas_cover z := by
    rcases D.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · let x₀ := (D.nonempty_N_of_mem_U_seam hz).some
      obtain ⟨eN, heN, hx⟩ := X.orientAtlas_cover (D.seamToFun x₀ z).1
      exact ⟨D.seamChart x₀ eN, Or.inr ⟨x₀, eN, heN, rfl⟩, ⟨hz, hx, mem_univ _⟩⟩
    · obtain ⟨e₁, he₁, hw⟩ := Y₁.orientAtlas_cover w₁
      exact ⟨D.leftChart w₁ e₁, Or.inl (Or.inl ⟨w₁, e₁, he₁, rfl⟩), D.mem_leftChart_source hw₁ hw⟩
    · obtain ⟨e₂, he₂, hw⟩ := Y₂.orientAtlas_cover w₂
      exact ⟨D.rightChart w₂ e₂, Or.inl (Or.inr ⟨w₂, e₂, he₂, rfl⟩), D.mem_rightChart_source hw₂ hw⟩
  orientAtlas_pos := by
    rintro _ ((⟨w₀, e₁, he₁, rfl⟩ | ⟨w₀, e₂, he₂, rfl⟩) | ⟨x₀, eN, heN, rfl⟩)
      _ ((⟨w₀', e₁', he₁', rfl⟩ | ⟨w₀', e₂', he₂', rfl⟩) | ⟨x₀', eN', heN', rfl⟩) x hx
    · have hcongr : (J2 ∘ ((D.leftChart w₀ e₁).symm.trans (D.leftChart w₀' e₁')) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          (J2 ∘ (e₁.symm.trans e₁') ∘ J2.symm) := by
        filter_upwards [inter_mem_nhdsWithin _ ((((D.leftChart w₀ e₁).symm.trans (D.leftChart w₀' e₁')).open_source.preimage
          J2.continuous_symm).mem_nhds hx.1)] with q ⟨_, hq1, _⟩
        change J2 (D.leftChart w₀' e₁' (D.ι₁ (e₁.symm (J2.symm q)))) = _
        rw [D.leftChart_apply_ι₁ hq1.2]; rfl
      rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]
      have h2 := hx.1.2.2; change (D.openEmbedLeft w₀').symm (D.ι₁ (e₁.symm (J2.symm x))) ∈ e₁'.source at h2
      rw [D.openEmbedLeft_symm_ι₁ w₀' _ hx.1.1.2] at h2
      exact Y₁.orientAtlas_pos e₁ he₁ e₁' he₁' x ⟨⟨hx.1.1.1, h2⟩, hx.2⟩
    · exact False.elim (Set.disjoint_left.mp D.disjoint_U₁_U₂ ((D.leftChart w₀ e₁).map_target hx.1.1).1 hx.1.2.1)
    · refine det2_pos_of_inv_chartTrans (leftChart_mem_maximalAtlas D w₀ (Y₁.orientAtlas_subset he₁))
        (seamChart_mem_maximalAtlas D x₀' (X.orientAtlas_subset heN')) hx (glue_det2_seam_left D h₁ x₀' heN' w₀ he₁ ⟨?_, mem_range_self _⟩)
      change J2.symm (J2 (((D.leftChart w₀ e₁).symm.trans (D.seamChart x₀' eN')) (J2.symm x))) ∈
        ((D.seamChart x₀' eN').symm.trans (D.leftChart w₀ e₁)).source
      rw [J2.left_inv]; exact ((D.leftChart w₀ e₁).symm.trans (D.seamChart x₀' eN')).map_source hx.1
    · exact False.elim (Set.disjoint_left.mp D.disjoint_U₁_U₂ hx.1.2.1 ((D.rightChart w₀ e₂).map_target hx.1.1).1)
    · have hcongr : (J2 ∘ ((D.rightChart w₀ e₂).symm.trans (D.rightChart w₀' e₂')) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          (J2 ∘ (e₂.symm.trans e₂') ∘ J2.symm) := by
        filter_upwards [inter_mem_nhdsWithin _ ((((D.rightChart w₀ e₂).symm.trans (D.rightChart w₀' e₂')).open_source.preimage
          J2.continuous_symm).mem_nhds hx.1)] with q ⟨_, hq1, _⟩
        change J2 (D.rightChart w₀' e₂' (D.ι₂ (e₂.symm (J2.symm q)))) = _
        rw [D.rightChart_apply_ι₂ hq1.2]; rfl
      rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]
      have h2 := hx.1.2.2; change (D.openEmbedRight w₀').symm (D.ι₂ (e₂.symm (J2.symm x))) ∈ e₂'.source at h2
      rw [D.openEmbedRight_symm_ι₂ w₀' _ hx.1.1.2] at h2
      exact Y₂.orientAtlas_pos e₂ he₂ e₂' he₂' x ⟨⟨hx.1.1.1, h2⟩, hx.2⟩
    · refine det2_pos_of_inv_chartTrans (rightChart_mem_maximalAtlas D w₀ (Y₂.orientAtlas_subset he₂))
        (seamChart_mem_maximalAtlas D x₀' (X.orientAtlas_subset heN')) hx (glue_det2_seam_right D h₂ x₀' heN' w₀ he₂ ⟨?_, mem_range_self _⟩)
      change J2.symm (J2 (((D.rightChart w₀ e₂).symm.trans (D.seamChart x₀' eN')) (J2.symm x))) ∈
        ((D.seamChart x₀' eN').symm.trans (D.rightChart w₀ e₂)).source
      rw [J2.left_inv]; exact ((D.rightChart w₀ e₂).symm.trans (D.seamChart x₀' eN')).map_source hx.1
    · exact glue_det2_seam_left D h₁ x₀ heN w₀' he₁' hx
    · exact glue_det2_seam_right D h₂ x₀ heN w₀' he₂' hx
    · have hseam_eq : ∀ z ∈ D.U_seam, D.seamToFun x₀' z = D.seamToFun x₀ z := fun z hz ↦ by
        rcases hz with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
        · simp [GluingData.seamToFun, hw₁]
        · simp [GluingData.seamToFun, hw₂]
      obtain ⟨hxr1, _, _⟩ := J2_symm_eq_of_mem_range hx.2
      have hpx_dom : (eN.symm (J2.symm x).1, (J2.symm x).2) ∈ seamDomain X.M := hx.1.1.2
      have hmem_tr : x.1 ∈ (eN.symm.trans eN').source := by
        have h2 := hx.1.2.2
        have hrinv : D.seamToFun x₀ ((D.seamHomeo x₀).symm (eN.symm (J2.symm x).1, (J2.symm x).2)) =
            (eN.symm (J2.symm x).1, (J2.symm x).2) := (D.seamHomeo x₀).right_inv hpx_dom
        change D.seamToFun x₀' ((D.seamHomeo x₀).symm (eN.symm (J2.symm x).1, (J2.symm x).2)) ∈
          (eN'.prod (OpenPartialHomeomorph.refl _)).source at h2
        rw [hseam_eq _ ((D.seamHomeo x₀).map_target hpx_dom), hrinv] at h2
        exact ⟨hxr1 ▸ hx.1.1.1.1, by change eN.symm x.1 ∈ eN'.source; rw [← hxr1]; exact h2.1⟩
      have hcongr : (J2 ∘ ((D.seamChart x₀ eN).symm.trans (D.seamChart x₀' eN')) ∘ J2.symm) =ᶠ[𝓝[range J2] x]
          fun p : E2 ↦ ((eN.symm.trans eN') p.1, (1 : ℝ) • p.2) := by
        filter_upwards [inter_mem_nhdsWithin _ ((((D.seamChart x₀ eN).symm.trans (D.seamChart x₀' eN')).open_source.preimage
          J2.continuous_symm).mem_nhds hx.1)] with p ⟨hp_rg, hp1, _⟩
        obtain ⟨hpr1, hpr2, _⟩ := J2_symm_eq_of_mem_range hp_rg
        have hpp_dom : (eN.symm (J2.symm p).1, (J2.symm p).2) ∈ seamDomain X.M := hp1.2
        have hrinv : D.seamToFun x₀ ((D.seamHomeo x₀).symm (eN.symm (J2.symm p).1, (J2.symm p).2)) =
            (eN.symm (J2.symm p).1, (J2.symm p).2) := (D.seamHomeo x₀).right_inv hpp_dom
        change J2 ((eN'.prod (OpenPartialHomeomorph.refl _))
          (D.seamToFun x₀' ((D.seamHomeo x₀).symm (eN.symm (J2.symm p).1, (J2.symm p).2)))) = _
        rw [hseam_eq _ ((D.seamHomeo x₀).map_target hpp_dom), hrinv]
        refine Prod.ext (by change eN' (eN.symm (J2.symm p).1) = eN' (eN.symm p.1); rw [hpr1])
          (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 = 1 * p.2 0; rw [hpr2, one_mul])
      have hfd := fderivWithin_J2_prod_diag hx.2
        (hasFDerivAt_of_contMDiffOn_1D (eN.symm.trans eN').open_source
          (deriv1_chartTrans_contMDiff (X.orientAtlas_subset heN) (X.orientAtlas_subset heN')) hmem_tr)
        (hasFDerivAt_smul_fin1 1 x.2) hcongr
      rw [hfd, det2_prodMapDiag, mul_one]; exact X.orientAtlas_pos eN heN eN' heN' x.1 hmem_tr

lemma isOrientCollarSign_pushCollarLeft {s : ℝ} {M₁ : OrientedSmoothManifold1.{u}}
    {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W)
    (h₁ : IsOrientReversingCollar X Y₁ D.c₁) (h₂ : IsOrientPreservingCollar X Y₂ D.c₂)
    (cL : BoundaryCollar (𝓡 1) ∞ M₁.M Y₁.W) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy))
    (hcL : IsOrientCollarSign s M₁ Y₁ cL) :
    IsOrientCollarSign s M₁ (glue X Y₁ Y₂ D h₁ h₂) (D.pushCollarLeft cL hdisj) := by
  refine isOrientCollarSign_of_exists_chart M₁ (glue X Y₁ Y₂ D h₁ h₂) (D.pushCollarLeft cL hdisj) fun eM heM x hx hmem ↦ ?_
  let w := cL.val ⟨_, hmem⟩
  have hnb : w ∉ Set.range D.c₁.bdy := hdisj.subset_compl_right (cL.val_mem_target _)
  obtain ⟨e₁, he₁, hw⟩ := Y₁.orientAtlas_cover w
  refine ⟨D.leftChart w e₁, Or.inl (Or.inl ⟨w, e₁, he₁, rfl⟩), D.mem_leftChart_source hnb hw, ?_⟩
  let fL := collarChartMap (W := D.GluedManifold) (D.pushCollarLeft cL hdisj) eM (D.leftChart w e₁)
    ((D.pushCollarLeft cL hdisj).val ⟨_, hmem⟩)
  have hcongr : fL =ᶠ[𝓝[range J2] x] collarChartMap cL eM e₁ w := by
    let eProd : OpenPartialHomeomorph (M₁.M × EuclideanHalfSpace 1) H2 := eM.prod (OpenPartialHomeomorph.refl _)
    have hOo : IsOpen (J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' collarDomain M₁.M)) :=
      (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target (isOpen_collarDomain M₁.M)).preimage J2.continuous_symm
    filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem⟩)] with q ⟨_, _, hqm⟩
    change J2 (D.leftChart w e₁ ((D.pushCollarLeft cL hdisj).extendVal _ (eProd.symm (J2.symm q)))) =
      J2 (e₁ (cL.extendVal w (eProd.symm (J2.symm q))))
    rw [(D.pushCollarLeft cL hdisj).extendVal_of_lt _ hqm, cL.extendVal_of_lt _ hqm]
    exact congrArg J2 (D.leftChart_apply_ι₁ (hdisj.subset_compl_right (cL.val_mem_target _)) e₁)
  change 0 < s * det2 (fderivWithin ℝ fL (range J2) x)
  rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]
  exact hcL eM heM e₁ he₁ x hx hmem hw

lemma isOrientCollarSign_pushCollarRight {s : ℝ} {M₂ : OrientedSmoothManifold1.{u}}
    {X : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    (D : GluingData (𝓡 1) ∞ X.M Y₁.W Y₂.W)
    (h₁ : IsOrientReversingCollar X Y₁ D.c₁) (h₂ : IsOrientPreservingCollar X Y₂ D.c₂)
    (cR : BoundaryCollar (𝓡 1) ∞ M₂.M Y₂.W) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy))
    (hcR : IsOrientCollarSign s M₂ Y₂ cR) :
    IsOrientCollarSign s M₂ (glue X Y₁ Y₂ D h₁ h₂) (D.pushCollarRight cR hdisj) := by
  refine isOrientCollarSign_of_exists_chart M₂ (glue X Y₁ Y₂ D h₁ h₂) (D.pushCollarRight cR hdisj) fun eM heM x hx hmem ↦ ?_
  let w := cR.val ⟨_, hmem⟩
  have hnb : w ∉ Set.range D.c₂.bdy := hdisj.subset_compl_right (cR.val_mem_target _)
  obtain ⟨e₂, he₂, hw⟩ := Y₂.orientAtlas_cover w
  refine ⟨D.rightChart w e₂, Or.inl (Or.inr ⟨w, e₂, he₂, rfl⟩), D.mem_rightChart_source hnb hw, ?_⟩
  let fR := collarChartMap (W := D.GluedManifold) (D.pushCollarRight cR hdisj) eM (D.rightChart w e₂)
    ((D.pushCollarRight cR hdisj).val ⟨_, hmem⟩)
  have hcongr : fR =ᶠ[𝓝[range J2] x] collarChartMap cR eM e₂ w := by
    let eProd : OpenPartialHomeomorph (M₂.M × EuclideanHalfSpace 1) H2 := eM.prod (OpenPartialHomeomorph.refl _)
    have hOo : IsOpen (J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' collarDomain M₂.M)) :=
      (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target (isOpen_collarDomain M₂.M)).preimage J2.continuous_symm
    filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem⟩)] with q ⟨_, _, hqm⟩
    change J2 (D.rightChart w e₂ ((D.pushCollarRight cR hdisj).extendVal _ (eProd.symm (J2.symm q)))) =
      J2 (e₂ (cR.extendVal w (eProd.symm (J2.symm q))))
    rw [(D.pushCollarRight cR hdisj).extendVal_of_lt _ hqm, cR.extendVal_of_lt _ hqm]
    exact congrArg J2 (D.rightChart_apply_ι₂ (hdisj.subset_compl_right (cR.val_mem_target _)) e₂)
  change 0 < s * det2 (fderivWithin ℝ fR (range J2) x)
  rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]
  exact hcR eM heM e₂ he₂ x hx hmem hw

end OrientedSmoothManifold2

end SymmetryPhysics.Topology.GeometricBordism
