/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TopCoverAndPushUT

/-!
# Oriented 2-Manifold Helpers, Orientation Reversal, and Disjoint Union

Constructs:
1. Derivative and determinant helpers for chart transitions and boundary collars
   (`hasFDerivWithinAt_chartTrans`, `det2_pos_of_inv_chartTrans`,
   `hasFDerivWithinAt_collarChartMap`, `isOrientCollarSign_of_exists_chart`).
2. `OrientedSmoothManifold2.empty`, `OrientedSmoothManifold2.reverse` with
   `isOrientCollarSign_reverseW`, and `OrientedSmoothManifold2.sum` with
   `isOrientCollarSign_sum`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Determinant and Collar Derivative Helpers -/

section OrientHelpers

lemma hasFDerivWithinAt_chartTrans {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {e₁ e₂ : OpenPartialHomeomorph W H2} (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ W)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ W) {x : E2}
    (hx : x ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2) :
    HasFDerivWithinAt (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm)
      (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x) (range J2) x := by
  have hcd := ((contDiffGroupoid ∞ J2).compatible_of_mem_maximalAtlas he₁ he₂).1
  have hnb : J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2 ∈ 𝓝[range J2] x := by
    rw [inter_comm]; exact inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hx.1)
  exact ((hcd.differentiableOn (by simp) x hx).mono_of_mem_nhdsWithin hnb).hasFDerivWithinAt

lemma det2_pos_of_inv_chartTrans {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    {e₁ e₂ : OpenPartialHomeomorph W H2} (he₁ : e₁ ∈ IsManifold.maximalAtlas J2 ∞ W)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas J2 ∞ W) {x : E2}
    (hx : x ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2)
    (hinv : 0 < det2 (fderivWithin ℝ (J2 ∘ (e₂.symm.trans e₁) ∘ J2.symm) (range J2)
      ((J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) x))) :
    0 < det2 (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x) := by
  let f := J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm
  let g := J2 ∘ (e₂.symm.trans e₁) ∘ J2.symm
  have hfx : f x ∈ J2.symm ⁻¹' (e₂.symm.trans e₁).source ∩ range J2 := by
    refine ⟨?_, mem_range_self _⟩
    change J2.symm (J2 ((e₁.symm.trans e₂) (J2.symm x))) ∈ (e₂.symm.trans e₁).source
    rw [J2.left_inv]; exact (e₁.symm.trans e₂).map_source hx.1
  have hf := hasFDerivWithinAt_chartTrans he₁ he₂ hx
  have hg := hasFDerivWithinAt_chartTrans he₂ he₁ hfx
  have hcongr : id =ᶠ[𝓝[range J2] x] g ∘ f := by
    filter_upwards [inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨hq_rg, hq⟩
    have h2 : e₁.symm (J2.symm q) ∈ e₂.source := hq.2
    change q = J2 (e₁ (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm q)))))))
    rw [J2.left_inv, e₂.left_inv h2, e₁.right_inv hq.1, J2.right_inv hq_rg]
  have hcomp := (hg.comp x hf (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq hcongr (hcongr.self_of_nhdsWithin hx.2)
  have hEq := (J2.uniqueDiffOn x hx.2).eq hcomp (hasFDerivWithinAt_id x (range J2))
  have hmul : det2 (fderivWithin ℝ g (range J2) (f x)) * det2 (fderivWithin ℝ f (range J2) x) = 1 := by
    rw [← det2_comp, hEq, det2_id]
  exact pos_of_mul_pos_right (by rw [hmul]; exact zero_lt_one) hinv.le

lemma hasFDerivWithinAt_collarChartMap {M W : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W)
    {eM : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 1))} (heM : eM ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M)
    {eW : OpenPartialHomeomorph W H2} (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ W)
    {x : E2} (hx : x ∈ J2.symm ⁻¹' ((eM.prod (OpenPartialHomeomorph.refl _)).target ∩
      (eM.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain M) ∩ range J2)
    (hmem : (eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain M)
    (hw : c.val ⟨_, hmem⟩ ∈ eW.source) :
    let w := c.val ⟨_, hmem⟩
    HasFDerivWithinAt (OrientedSmoothManifold2.collarChartMap c eM eW w)
      (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM eW w) (range J2) x) (range J2) x := by
  intro w
  let eProd : OpenPartialHomeomorph (M × EuclideanHalfSpace 1) H2 :=
    eM.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  have heProd_mem : eProd ∈ IsManifold.maximalAtlas J2 ∞ (M × EuclideanHalfSpace 1) :=
    IsManifold.mem_maximalAtlas_prod heM (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
  have hS_open : IsOpen (J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain M ∩ c.extendVal w ⁻¹' eW.source))) :=
    (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target
      ((c.contMDiffOn_extendVal w).continuousOn.isOpen_inter_preimage (isOpen_collarDomain M) eW.open_source)).preimage J2.continuous_symm
  have hxS : x ∈ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain M ∩ c.extendVal w ⁻¹' eW.source)) :=
    ⟨hx.1.1, hmem, by change c.extendVal w _ ∈ eW.source; rw [c.extendVal_of_lt w hmem]; exact hw⟩
  have hcd_f : ContDiffOn ℝ ∞ (OrientedSmoothManifold2.collarChartMap c eM eW w)
      (range J2 ∩ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain M ∩ c.extendVal w ⁻¹' eW.source))) := by
    let S : Set (M × EuclideanHalfSpace 1) := eProd.source ∩ (collarDomain M ∩ c.extendVal w ⁻¹' eW.source)
    have h1 := (contMDiffOn_iff_of_mem_maximalAtlas' (f := c.extendVal w) (e := eProd) (e' := eW) (s := S)
      heProd_mem heW inter_subset_left fun _ hp ↦ hp.2.2).mp
      ((c.contMDiffOn_extendVal w).mono fun _ hp ↦ hp.2.1)
    rwa [show eProd.extend J2 '' S = range J2 ∩ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain M ∩ c.extendVal w ⁻¹' eW.source)) from by
      ext q; constructor
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        exact ⟨mem_range_self _, by change J2.symm (J2 (eProd p)) ∈ eProd.target; rw [J2.left_inv]; exact eProd.map_source hp1,
          by change eProd.symm (J2.symm (J2 (eProd p))) ∈ collarDomain M ∩ c.extendVal w ⁻¹' eW.source
             rw [J2.left_inv, eProd.left_inv hp1]; exact hp2⟩
      · rintro ⟨hq, h1', h2'⟩; refine ⟨eProd.symm (J2.symm q), ⟨eProd.map_target h1', h2'⟩, ?_⟩
        change J2 (eProd (eProd.symm (J2.symm q))) = q; rw [eProd.right_inv h1', J2.right_inv hq]] at h1
  exact ((hcd_f.differentiableOn (by simp) x ⟨hx.2, hxS⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hS_open.mem_nhds hxS))).hasFDerivWithinAt

lemma isOrientCollarSign_of_exists_chart {s : ℝ} (X : OrientedSmoothManifold1.{u}) (Y : OrientedSmoothManifold2.{u})
    (c : BoundaryCollar (𝓡 1) ∞ X.M Y.W)
    (h : ∀ eM ∈ X.orientAtlas,
      ∀ x ∈ J2.symm ⁻¹' ((eM.prod (OpenPartialHomeomorph.refl _)).target ∩
        (eM.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X.M) ∩ range J2,
      ∀ (hmem : (eM.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X.M),
      ∃ eW ∈ Y.orientAtlas, c.val ⟨_, hmem⟩ ∈ eW.source ∧
        0 < s * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c eM eW (c.val ⟨_, hmem⟩)) (range J2) x)) :
    OrientedSmoothManifold2.IsOrientCollarSign s X Y c := by
  intro eM heM eW' heW' x hx hmem hw'
  obtain ⟨eW, heW, hw, hpos⟩ := h eM heM x hx hmem
  let eProd : OpenPartialHomeomorph (X.M × EuclideanHalfSpace 1) H2 :=
    eM.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let w := c.val ⟨_, hmem⟩
  let f := OrientedSmoothManifold2.collarChartMap c eM eW w
  let g := J2 ∘ (eW.symm.trans eW') ∘ J2.symm
  have hf_at := hasFDerivWithinAt_collarChartMap c (X.orientAtlas_subset heM) (Y.orientAtlas_subset heW) hx hmem hw
  have hfx : f x ∈ J2.symm ⁻¹' (eW.symm.trans eW').source ∩ range J2 := by
    refine ⟨?_, mem_range_self _⟩
    have hli : eW.symm (eW w) = w := eW.left_inv hw
    change J2.symm (J2 (eW (c.extendVal w (eProd.symm (J2.symm x))))) ∈ (eW.symm.trans eW').source
    rw [J2.left_inv, c.extendVal_of_lt w hmem]
    exact ⟨eW.map_source hw, by change eW.symm (eW w) ∈ eW'.source; rw [hli]; exact hw'⟩
  have hg_at := hasFDerivWithinAt_chartTrans (Y.orientAtlas_subset heW) (Y.orientAtlas_subset heW') hfx
  have hS_open : IsOpen (J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain X.M ∩ c.extendVal w ⁻¹' eW.source))) :=
    (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target
      ((c.contMDiffOn_extendVal w).continuousOn.isOpen_inter_preimage (isOpen_collarDomain X.M) eW.open_source)).preimage J2.continuous_symm
  have hxS : x ∈ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' (collarDomain X.M ∩ c.extendVal w ⁻¹' eW.source)) :=
    ⟨hx.1.1, hmem, by change c.extendVal w _ ∈ eW.source; rw [c.extendVal_of_lt w hmem]; exact hw⟩
  have hcongr : OrientedSmoothManifold2.collarChartMap c eM eW' w =ᶠ[𝓝[range J2] x] g ∘ f := by
    filter_upwards [inter_mem_nhdsWithin _ (hS_open.mem_nhds hxS)] with q ⟨_, _, _, hq3⟩
    change J2 (eW' (c.extendVal w (eProd.symm (J2.symm q)))) =
      J2 (eW' (eW.symm (J2.symm (J2 (eW (c.extendVal w (eProd.symm (J2.symm q))))))))
    rw [J2.left_inv, eW.left_inv hq3]
  have hfd_eq := ((hg_at.comp x hf_at (fun _ _ ↦ mem_range_self _)).congr_of_eventuallyEq hcongr
    (hcongr.self_of_nhdsWithin hx.2)).fderivWithin (J2.uniqueDiffOn x hx.2)
  rw [hfd_eq, det2_comp]
  have hpos_g : 0 < det2 (fderivWithin ℝ g (range J2) (f x)) := Y.orientAtlas_pos eW heW eW' heW' (f x) hfx
  have : s * (det2 (fderivWithin ℝ g (range J2) (f x)) * det2 (fderivWithin ℝ f (range J2) x)) =
      det2 (fderivWithin ℝ g (range J2) (f x)) * (s * det2 (fderivWithin ℝ f (range J2) x)) := by ring
  rw [this]; exact mul_pos hpos_g hpos

end OrientHelpers

/-! ### 2. `OrientedSmoothManifold2` Operations: `empty`, `reverse`, `sum` -/

namespace OrientedSmoothManifold2

/-- The empty oriented 2-manifold. -/
def empty : OrientedSmoothManifold2.{u} where
  W := PEmpty.{u + 1}
  orientAtlas := ∅
  orientAtlas_subset := empty_subset _
  orientAtlas_cover w := w.elim
  orientAtlas_pos _ h := h.elim

private def negH2 : H2 ≃ₜ H2 :=
  Homeomorph.prodCongr (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))) (Homeomorph.refl _)

/-- Negate the first coordinate of a 2-manifold chart to reverse orientation. -/
def negChart2 {W : Type u} [TopologicalSpace W] (e : OpenPartialHomeomorph W H2) :
    OpenPartialHomeomorph W H2 := e.trans negH2.toOpenPartialHomeomorph

private lemma negH2_J2_eq (p : E2) (hp : p ∈ range J2) :
    (J2 ∘ negH2 ∘ J2.symm) p = ((-1 : ℝ) • p.1, (1 : ℝ) • p.2) := by
  obtain ⟨h1, h2, _⟩ := J2_symm_eq_of_mem_range hp
  refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change -(J2.symm p).1 0 = (-1 : ℝ) * p.1 0; rw [h1]; ring)
    (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm p).2.1 0 = 1 * p.2 0; rw [h2, one_mul])

private lemma hasFDerivWithinAt_negH2 {x : E2} (hx : x ∈ range J2) :
    HasFDerivWithinAt (J2 ∘ negH2 ∘ J2.symm) (prodMapDiag (-1) 1) (range J2) x :=
  ((hasFDerivAt_smul_fin1 (-1) x.1).prodMap x (hasFDerivAt_smul_fin1 1 x.2)).hasFDerivWithinAt.congr
    (fun p hp ↦ negH2_J2_eq p hp) (negH2_J2_eq x hx)

/-- Orientation reversal of an oriented 2-manifold with boundary. -/
def reverse (Y : OrientedSmoothManifold2.{u}) : OrientedSmoothManifold2.{u} where
  W := Y.W
  orientAtlas := negChart2 '' Y.orientAtlas
  orientAtlas_subset := by
    rintro _ ⟨e, he, rfl⟩
    have hneg_md : ContMDiff J2 J2 ∞ negH2 := contMDiff_iff.mpr ⟨negH2.continuous, fun _ _ ↦ by
      simp only [extChartAt, chartAt_self_eq]
      refine ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn.congr fun p hp ↦ ?_
      have hp_rg : p ∈ range J2 := by
        rcases (by simpa [OpenPartialHomeomorph.extend_target] using hp.1 : ∃ y : EuclideanHalfSpace 1, y.1 = p.2) with ⟨y, hy⟩
        exact ⟨(p.1, y), Prod.ext rfl hy⟩
      have h := negH2_J2_eq p hp_rg
      simp only [neg_one_smul, one_smul] at h; exact h⟩
    have hinv_md : ContMDiffOn J2 J2 ∞ (negChart2 e).symm (negChart2 e).target := by
      have h1 : ContMDiffOn J2 J2 ∞ (e.symm ∘ negH2) (negChart2 e).target :=
        (contMDiffOn_symm_of_mem_maximalAtlas (Y.orientAtlas_subset he)).comp hneg_md.contMDiffOn
          (fun _ h ↦ h.2)
      exact h1.congr fun _ _ ↦ rfl
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (negChart2 e)
      (hneg_md.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas (Y.orientAtlas_subset he)).mono fun _ h ↦ h.1)) hinv_md
  orientAtlas_cover w := let ⟨e, he, hw⟩ := Y.orientAtlas_cover w; ⟨negChart2 e, ⟨e, he, rfl⟩, ⟨hw, mem_univ _⟩⟩
  orientAtlas_pos := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ x hx
    let f := J2 ∘ negH2 ∘ J2.symm
    let g := J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm
    have hfx : f x ∈ J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2 := by
      refine ⟨?_, mem_range_self _⟩
      change J2.symm (J2 (negH2 (J2.symm x))) ∈ (e₁.symm.trans e₂).source
      rw [J2.left_inv]; exact ⟨hx.1.1.2, hx.1.2.1⟩
    have h1 := hasFDerivWithinAt_negH2 hx.2
    have h2 := hasFDerivWithinAt_chartTrans (Y.orientAtlas_subset he₁) (Y.orientAtlas_subset he₂) hfx
    have h3 := hasFDerivWithinAt_negH2 (show g (f x) ∈ range J2 from mem_range_self _)
    have hcongr : EqOn (J2 ∘ ((negChart2 e₁).symm.trans (negChart2 e₂)) ∘ J2.symm) (f ∘ g ∘ f) (range J2) := by
      intro p _; simp only [negChart2, f, g, comp_apply, OpenPartialHomeomorph.trans_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, J2.left_inv]; rfl
    have hfd := ((h3.comp (f x) h2 (fun _ _ ↦ mem_range_self _)).comp x h1 (fun _ _ ↦ mem_range_self _)).congr
      hcongr (hcongr hx.2) |>.fderivWithin (J2.uniqueDiffOn x hx.2)
    rw [hfd, det2_comp, det2_comp, det2_prodMapDiag]
    have hpos := Y.orientAtlas_pos e₁ he₁ e₂ he₂ (f x) hfx; nlinarith

lemma isOrientCollarSign_reverseW {s : ℝ} {X : OrientedSmoothManifold1.{u}} {Y : OrientedSmoothManifold2.{u}}
    {c : BoundaryCollar (𝓡 1) ∞ X.M Y.W} (h : IsOrientCollarSign s X Y c) :
    IsOrientCollarSign (-s) X Y.reverse c := by
  refine isOrientCollarSign_of_exists_chart X Y.reverse c fun eM heM x hx hmem ↦ ?_
  obtain ⟨eW, heW, hw⟩ := Y.orientAtlas_cover (c.val ⟨_, hmem⟩)
  refine ⟨negChart2 eW, ⟨eW, heW, rfl⟩, ⟨hw, mem_univ _⟩, ?_⟩
  have hpos := h eM heM eW heW x hx hmem hw
  let w := c.val ⟨_, hmem⟩
  let f := collarChartMap c eM eW w
  have hf_at := hasFDerivWithinAt_collarChartMap c (X.orientAtlas_subset heM) (Y.orientAtlas_subset heW) hx hmem hw
  have hneg := hasFDerivWithinAt_negH2 (show f x ∈ range J2 from mem_range_self _)
  have hcongr : EqOn (collarChartMap c eM (negChart2 eW) w) ((J2 ∘ negH2 ∘ J2.symm) ∘ f) (range J2) := by
    intro q _; simp only [collarChartMap, negChart2, f, comp_apply, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, J2.left_inv]
  have hfd := (hneg.comp x hf_at (fun _ _ ↦ mem_range_self _)).congr hcongr (hcongr hx.2) |>.fderivWithin
    (J2.uniqueDiffOn x hx.2)
  change 0 < -s * det2 (fderivWithin ℝ (collarChartMap c eM (negChart2 eW) w) (range J2) x)
  rw [hfd, det2_comp, det2_prodMapDiag]; linarith

private def sumLeftChart2 {W₁ W₂ : Type u} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (e : OpenPartialHomeomorph W₁ H2) : OpenPartialHomeomorph (W₁ ⊕ W₂) H2 where
  toFun := Sum.elim e (fun _ ↦ (0, 0))
  invFun := Sum.inl ∘ e.symm
  source := Sum.inl '' e.source; target := e.target
  map_source' := by rintro _ ⟨w, hw, rfl⟩; exact e.map_source hw
  map_target' y hy := ⟨e.symm y, e.map_target hy, rfl⟩
  left_inv' := by rintro _ ⟨w, hw, rfl⟩; exact congrArg Sum.inl (e.left_inv hw)
  right_inv' y hy := e.right_inv hy
  open_source := isOpenMap_inl _ e.open_source; open_target := e.open_target
  continuousOn_toFun := by
    rintro _ ⟨w, hw, rfl⟩
    refine (((e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hw)).comp
      (continuous_id.sumElim (continuous_const (y := w))).continuousAt).congr ?_).continuousWithinAt
    filter_upwards [isOpen_range_inl.mem_nhds ⟨w, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
  continuousOn_invFun := continuous_inl.comp_continuousOn e.continuousOn_invFun

private def sumRightChart2 {W₁ W₂ : Type u} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (e : OpenPartialHomeomorph W₂ H2) : OpenPartialHomeomorph (W₁ ⊕ W₂) H2 where
  toFun := Sum.elim (fun _ ↦ (0, 0)) e
  invFun := Sum.inr ∘ e.symm
  source := Sum.inr '' e.source; target := e.target
  map_source' := by rintro _ ⟨w, hw, rfl⟩; exact e.map_source hw
  map_target' y hy := ⟨e.symm y, e.map_target hy, rfl⟩
  left_inv' := by rintro _ ⟨w, hw, rfl⟩; exact congrArg Sum.inr (e.left_inv hw)
  right_inv' y hy := e.right_inv hy
  open_source := isOpenMap_inr _ e.open_source; open_target := e.open_target
  continuousOn_toFun := by
    rintro _ ⟨w, hw, rfl⟩
    refine (((e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hw)).comp
      ((continuous_const (y := w)).sumElim continuous_id).continuousAt).congr ?_).continuousWithinAt
    filter_upwards [isOpen_range_inr.mem_nhds ⟨w, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
  continuousOn_invFun := continuous_inr.comp_continuousOn e.continuousOn_invFun

/-- Disjoint union of two oriented 2-manifolds with boundary. -/
def sum (Y₁ Y₂ : OrientedSmoothManifold2.{u}) : OrientedSmoothManifold2.{u} where
  W := Y₁.W ⊕ Y₂.W
  orientAtlas := (sumLeftChart2 (W₂ := Y₂.W) '' Y₁.orientAtlas) ∪ (sumRightChart2 (W₁ := Y₁.W) '' Y₂.orientAtlas)
  orientAtlas_subset := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_
        (ContMDiff.inl.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (Y₁.orientAtlas_subset he)))
      rintro _ ⟨w, hw, rfl⟩
      have h1 := ((contMDiffOn_of_mem_maximalAtlas (Y₁.orientAtlas_subset he)).contMDiffAt (e.open_source.mem_nhds hw)).comp
        (Sum.inl w) ((contMDiff_id (I := J2)).sumElim (contMDiff_const : ContMDiff J2 J2 ∞ (fun _ : Y₂.W ↦ w))).contMDiffAt
      refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_range_inl.mem_nhds ⟨w, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_
        (ContMDiff.inr.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (Y₂.orientAtlas_subset he)))
      rintro _ ⟨w, hw, rfl⟩
      have h1 := ((contMDiffOn_of_mem_maximalAtlas (Y₂.orientAtlas_subset he)).contMDiffAt (e.open_source.mem_nhds hw)).comp
        (Sum.inr w) ((contMDiff_const : ContMDiff J2 J2 ∞ (fun _ : Y₁.W ↦ w)).sumElim (contMDiff_id (I := J2))).contMDiffAt
      refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_range_inr.mem_nhds ⟨w, rfl⟩] with z hz; rcases hz with ⟨_, rfl⟩; rfl
  orientAtlas_cover := fun
    | .inl w => let ⟨e, he, hw⟩ := Y₁.orientAtlas_cover w; ⟨sumLeftChart2 e, Or.inl ⟨e, he, rfl⟩, ⟨w, hw, rfl⟩⟩
    | .inr w => let ⟨e, he, hw⟩ := Y₂.orientAtlas_cover w; ⟨sumRightChart2 e, Or.inr ⟨e, he, rfl⟩, ⟨w, hw, rfl⟩⟩
  orientAtlas_pos := by
    rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) _ (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) x hx
    · rcases hx.1.2 with ⟨w, hw, hEq⟩
      exact Y₁.orientAtlas_pos e₁ he₁ e₂ he₂ x ⟨⟨hx.1.1, by change e₁.symm (J2.symm x) ∈ e₂.source; rwa [← Sum.inl_injective hEq]⟩, hx.2⟩
    · rcases hx.1.2 with ⟨_, _, hEq⟩; exact (Sum.inr_ne_inl hEq).elim
    · rcases hx.1.2 with ⟨_, _, hEq⟩; exact (Sum.inl_ne_inr hEq).elim
    · rcases hx.1.2 with ⟨w, hw, hEq⟩
      exact Y₂.orientAtlas_pos e₁ he₁ e₂ he₂ x ⟨⟨hx.1.1, by change e₁.symm (J2.symm x) ∈ e₂.source; rwa [← Sum.inr_injective hEq]⟩, hx.2⟩

lemma isOrientCollarSign_sum {s : ℝ} {X₁ X₂ : OrientedSmoothManifold1.{u}} {Y₁ Y₂ : OrientedSmoothManifold2.{u}}
    {c₁ : BoundaryCollar (𝓡 1) ∞ X₁.M Y₁.W} {c₂ : BoundaryCollar (𝓡 1) ∞ X₂.M Y₂.W}
    (h₁ : IsOrientCollarSign s X₁ Y₁ c₁) (h₂ : IsOrientCollarSign s X₂ Y₂ c₂) :
    IsOrientCollarSign s (X₁.sum X₂) (Y₁.sum Y₂) (c₁.sum c₂) := by
  refine isOrientCollarSign_of_exists_chart (X₁.sum X₂) (Y₁.sum Y₂) (c₁.sum c₂) fun eM heM x hx hmem ↦ ?_
  rcases heM with ⟨e₁, he₁, hEqM⟩ | ⟨e₂, he₂, hEqM⟩
  · have hmem1 : (e₁.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X₁.M := by subst hEqM; exact hmem
    obtain ⟨eW, heW, hw⟩ := Y₁.orientAtlas_cover (c₁.val ⟨_, hmem1⟩)
    refine ⟨sumLeftChart2 eW, Or.inl ⟨eW, heW, rfl⟩, ⟨c₁.val ⟨_, hmem1⟩, hw, by subst hEqM; rfl⟩, ?_⟩
    have hpos := h₁ e₁ he₁ eW heW x ⟨⟨by subst hEqM; exact hx.1.1, hmem1⟩, hx.2⟩ hmem1 hw
    have hcongr : collarChartMap (c₁.sum c₂) eM (sumLeftChart2 eW) ((c₁.sum c₂).val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        collarChartMap c₁ e₁ eW (c₁.val ⟨_, hmem1⟩) := by
      subst hEqM
      let O := J2.symm ⁻¹' ((e₁.prod (OpenPartialHomeomorph.refl _)).target ∩
        (e₁.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X₁.M)
      have hOo : IsOpen O := ((e₁.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
        (e₁.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain X₁.M)).preimage J2.continuous_symm
      filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem1⟩)] with q ⟨_, _, hqm⟩
      have hqm1 : (e₁.symm (J2.symm q).1, (J2.symm q).2) ∈ collarDomain X₁.M := hqm
      have hqm' : ((Sum.inl (e₁.symm (J2.symm q).1), (J2.symm q).2) : (X₁.M ⊕ X₂.M) × EuclideanHalfSpace 1) ∈
          collarDomain (X₁.M ⊕ X₂.M) := hqm
      change J2 (sumLeftChart2 eW ((c₁.sum c₂).extendVal _ (.inl (e₁.symm (J2.symm q).1), (J2.symm q).2))) =
        J2 (eW (c₁.extendVal _ (e₁.symm (J2.symm q).1, (J2.symm q).2)))
      rw [(c₁.sum c₂).extendVal_of_lt _ hqm', c₁.extendVal_of_lt _ hqm1]; rfl
    change 0 < s * det2 (fderivWithin ℝ (collarChartMap (c₁.sum c₂) eM (sumLeftChart2 eW) ((c₁.sum c₂).val ⟨_, hmem⟩)) (range J2) x)
    rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]; exact hpos
  · have hmem2 : (e₂.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X₂.M := by subst hEqM; exact hmem
    obtain ⟨eW, heW, hw⟩ := Y₂.orientAtlas_cover (c₂.val ⟨_, hmem2⟩)
    refine ⟨sumRightChart2 eW, Or.inr ⟨eW, heW, rfl⟩, ⟨c₂.val ⟨_, hmem2⟩, hw, by subst hEqM; rfl⟩, ?_⟩
    have hpos := h₂ e₂ he₂ eW heW x ⟨⟨by subst hEqM; exact hx.1.1, hmem2⟩, hx.2⟩ hmem2 hw
    have hcongr : collarChartMap (c₁.sum c₂) eM (sumRightChart2 eW) ((c₁.sum c₂).val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        collarChartMap c₂ e₂ eW (c₂.val ⟨_, hmem2⟩) := by
      subst hEqM
      let O := J2.symm ⁻¹' ((e₂.prod (OpenPartialHomeomorph.refl _)).target ∩
        (e₂.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X₂.M)
      have hOo : IsOpen O := ((e₂.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
        (e₂.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain X₂.M)).preimage J2.continuous_symm
      filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem2⟩)] with q ⟨_, _, hqm⟩
      have hqm2 : (e₂.symm (J2.symm q).1, (J2.symm q).2) ∈ collarDomain X₂.M := hqm
      have hqm' : ((Sum.inr (e₂.symm (J2.symm q).1), (J2.symm q).2) : (X₁.M ⊕ X₂.M) × EuclideanHalfSpace 1) ∈
          collarDomain (X₁.M ⊕ X₂.M) := hqm
      change J2 (sumRightChart2 eW ((c₁.sum c₂).extendVal _ (.inr (e₂.symm (J2.symm q).1), (J2.symm q).2))) =
        J2 (eW (c₂.extendVal _ (e₂.symm (J2.symm q).1, (J2.symm q).2)))
      rw [(c₁.sum c₂).extendVal_of_lt _ hqm', c₂.extendVal_of_lt _ hqm2]; rfl
    change 0 < s * det2 (fderivWithin ℝ (collarChartMap (c₁.sum c₂) eM (sumRightChart2 eW) ((c₁.sum c₂).val ⟨_, hmem⟩)) (range J2) x)
    rw [hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)]; exact hpos

end OrientedSmoothManifold2

end SymmetryPhysics.Topology.GeometricBordism
