/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.GluedSpaceTopology

/-!
# Smooth Manifold Structure on Collar-Glued Manifolds

This file constructs the `ChartedSpace` and `IsManifold (I.prod (𝓡∂ 1)) k` structures on
`D.GluedManifold` (`W₁ ∪_N W₂`), proves that the open embeddings of `W₁ \ range c₁.bdy`
and `W₂ \ range c₂.bdy` are `C^k` diffeomorphisms onto `U₁` and `U₂`, lifts disjoint collars
on the remaining boundary components into `W₁ ∪_N W₂`, and proves that for `k ≠ 0` the glued
seam lies in the interior while `∂(W₁ ∪_N W₂)` is the union of the remaining boundaries.

## Main definitions

- `GluingData.instChartedSpaceGluedManifold`: smooth atlas on `W₁ ∪_N W₂` built from
  left charts, right charts, and seam charts.
- `GluingData.openEmbedLeftDiffeo`, `GluingData.openEmbedRightDiffeo`: `C^k` diffeomorphisms
  from the unglued complements onto `U₁` and `U₂`.
- `GluingData.pushCollarLeft`, `GluingData.pushCollarRight`: push disjoint boundary collars
  from `W₁` and `W₂` into `W₁ ∪_N W₂`.

## Main results

- `GluingData.instIsManifoldGluedManifold`: `W₁ ∪_N W₂` is a `C^k` manifold with boundary.
- `GluingData.boundary_gluedManifold`: for `k ≠ 0`, `∂(W₁ ∪_N W₂)` equals the union of the
  images of `∂W₁ \ range c₁.bdy` and `∂W₂ \ range c₂.bdy`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

namespace GluingData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : WithTop ℕ∞}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I k N]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (I.prod (𝓡∂ 1)) k W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (I.prod (𝓡∂ 1)) k W₂]
  (D : GluingData I k N W₁ W₂)

/-! ### Smooth Atlas on `W₁ ∪_N W₂` -/

/-- A chart of `W₁` transferred to `U₁ ⊆ W₁ ∪_N W₂`. -/
def leftChart (w₀ : W₁) (e : OpenPartialHomeomorph W₁ (ModelProd H (EuclideanHalfSpace 1))) :
    OpenPartialHomeomorph D.GluedManifold (ModelProd H (EuclideanHalfSpace 1)) :=
  (D.openEmbedLeft w₀).symm.trans e
/-- A chart of `W₂` transferred to `U₂ ⊆ W₁ ∪_N W₂`. -/
def rightChart (w₀ : W₂) (e : OpenPartialHomeomorph W₂ (ModelProd H (EuclideanHalfSpace 1))) :
    OpenPartialHomeomorph D.GluedManifold (ModelProd H (EuclideanHalfSpace 1)) :=
  (D.openEmbedRight w₀).symm.trans e
/-- A chart of `N × EuclideanHalfSpace 1` transferred to `U_seam ⊆ W₁ ∪_N W₂`. -/
def seamChart (x₀ : N) (eN : OpenPartialHomeomorph N H) :
    OpenPartialHomeomorph D.GluedManifold (ModelProd H (EuclideanHalfSpace 1)) :=
  (D.seamHomeo x₀).trans (eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)))

lemma mem_leftChart_source {w₀ w : W₁} (hw : w ∉ Set.range D.c₁.bdy)
    {e : OpenPartialHomeomorph W₁ (ModelProd H (EuclideanHalfSpace 1))} (he : w ∈ e.source) :
    D.ι₁ w ∈ (D.leftChart w₀ e).source :=
  ⟨⟨w, hw, rfl⟩, by change (D.openEmbedLeft w₀).symm (D.ι₁ w) ∈ e.source; rwa [D.openEmbedLeft_symm_ι₁ w₀ w hw]⟩
lemma mem_rightChart_source {w₀ w : W₂} (hw : w ∉ Set.range D.c₂.bdy)
    {e : OpenPartialHomeomorph W₂ (ModelProd H (EuclideanHalfSpace 1))} (he : w ∈ e.source) :
    D.ι₂ w ∈ (D.rightChart w₀ e).source :=
  ⟨⟨w, hw, rfl⟩, by change (D.openEmbedRight w₀).symm (D.ι₂ w) ∈ e.source; rwa [D.openEmbedRight_symm_ι₂ w₀ w hw]⟩
lemma leftChart_apply_ι₁ {w₀ w : W₁} (hw : w ∉ Set.range D.c₁.bdy)
    (e : OpenPartialHomeomorph W₁ (ModelProd H (EuclideanHalfSpace 1))) :
    D.leftChart w₀ e (D.ι₁ w) = e w := by
  change e ((D.openEmbedLeft w₀).symm (D.ι₁ w)) = e w; rw [D.openEmbedLeft_symm_ι₁ w₀ w hw]
lemma rightChart_apply_ι₂ {w₀ w : W₂} (hw : w ∉ Set.range D.c₂.bdy)
    (e : OpenPartialHomeomorph W₂ (ModelProd H (EuclideanHalfSpace 1))) :
    D.rightChart w₀ e (D.ι₂ w) = e w := by
  change e ((D.openEmbedRight w₀).symm (D.ι₂ w)) = e w; rw [D.openEmbedRight_symm_ι₂ w₀ w hw]

/-- The three-family atlas of `W₁ ∪_N W₂`. -/
def gluedAtlas : Set (OpenPartialHomeomorph D.GluedManifold (ModelProd H (EuclideanHalfSpace 1))) :=
  {φ | ∃ w₀ : W₁, ∃ e ∈ atlas (ModelProd H (EuclideanHalfSpace 1)) W₁, φ = D.leftChart w₀ e} ∪
  {φ | ∃ w₀ : W₂, ∃ e ∈ atlas (ModelProd H (EuclideanHalfSpace 1)) W₂, φ = D.rightChart w₀ e} ∪
  {φ | ∃ x₀ : N, ∃ eN ∈ atlas H N, φ = D.seamChart x₀ eN}

instance instChartedSpaceGluedManifold :
    ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) D.GluedManifold where
  atlas := D.gluedAtlas
  chartAt z := open Classical in
    if hz : z ∈ D.U_seam then
      let x₀ := (D.nonempty_N_of_mem_U_seam hz).some
      D.seamChart x₀ (chartAt H (D.seamToFun x₀ z).1)
    else if hz₁ : z ∈ D.U₁ then
      D.leftChart hz₁.choose (chartAt (ModelProd H (EuclideanHalfSpace 1)) hz₁.choose)
    else
      have hz₂ : z ∈ D.U₂ := (D.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz |>.resolve_left hz₁
      D.rightChart hz₂.choose (chartAt (ModelProd H (EuclideanHalfSpace 1)) hz₂.choose)
  mem_chart_source z := by
    classical
    by_cases hz : z ∈ D.U_seam
    · simp only [hz, ↓reduceDIte]; exact ⟨hz, ⟨mem_chart_source H _, mem_univ _⟩⟩
    · by_cases hz₁ : z ∈ D.U₁
      · simp only [hz, hz₁, ↓reduceDIte]
        have hw := hz₁.choose_spec; convert D.mem_leftChart_source hw.1 (mem_chart_source _ hz₁.choose); exact hw.2.symm
      · simp only [hz, hz₁, ↓reduceDIte]
        have hz₂ : z ∈ D.U₂ := (D.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz |>.resolve_left hz₁
        have hw := hz₂.choose_spec; convert D.mem_rightChart_source hw.1 (mem_chart_source _ hz₂.choose); exact hw.2.symm
  chart_mem_atlas z := by
    classical
    by_cases hz : z ∈ D.U_seam
    · simp only [hz, ↓reduceDIte]; exact Or.inr ⟨_, chartAt H _, chart_mem_atlas H _, rfl⟩
    · by_cases hz₁ : z ∈ D.U₁
      · simp only [hz, hz₁, ↓reduceDIte]; exact Or.inl (Or.inl ⟨_, chartAt _ _, chart_mem_atlas _ _, rfl⟩)
      · simp only [hz, hz₁, ↓reduceDIte]; exact Or.inl (Or.inr ⟨_, chartAt _ _, chart_mem_atlas _ _, rfl⟩)

/-! ### Smoothness of Chart Transitions -/

private lemma contDiff_affine1D (a b : ℝ) :
    ContDiff ℝ k (fun x : E × EuclideanSpace ℝ (Fin 1) ↦
      (x.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ a + b * x.2 0))) :=
  contDiff_fst.prodMk (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦
    contDiff_const.add (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 0).comp (PiLp.contDiff_ofLp.comp contDiff_snd)))))

private lemma seamInvFun_lt_one_of_mem_U₁ {x₀ : N} {p : N × EuclideanHalfSpace 1}
    (hp : p ∈ seamDomain N) (hU₁ : D.seamInvFun x₀ p ∈ D.U₁) : p.2.1 0 < 1 := by
  by_contra hge; push Not at hge
  rcases lt_or_eq_of_le hge with hgt | heq1
  · rcases D.seamInvFun_of_gt x₀ hgt hp.2 with ⟨hlt, hEq⟩
    have hU₂ : D.seamInvFun x₀ p ∈ D.U₂ := by
      rw [hEq]; refine ⟨_, ?_, rfl⟩; rintro ⟨y, hy⟩
      have h' : (⟨D.c₂.bdy y, D.c₂.bdy_mem_target y⟩ : D.c₂.targetOpen) =
          ⟨D.c₂.val _, D.c₂.val_mem_target _⟩ := Subtype.ext hy
      have h0 := congrArg (fun w ↦ (D.c₂.symmVal w).2.1 0) h'
      simp [D.c₂.symmVal_bdy, D.c₂.symmVal_val, max_eq_left (sub_nonneg.mpr hgt.le)] at h0
      linarith
    exact Set.disjoint_left.mp D.disjoint_U₁_U₂ hU₁ hU₂
  · rcases D.seamInvFun_of_le x₀ hp.1 heq1.symm.le with ⟨hlt, hEq⟩
    rcases hU₁ with ⟨w₁, hw₁, hEq1⟩
    rw [hEq] at hEq1
    have hzero : mkHalfClamped (1 - p.2.1 0) = 0 := by
      rw [← heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
    have hpair : (⟨(p.1, mkHalfClamped (1 - p.2.1 0)), hlt⟩ : collarOpen N) =
        ⟨(p.1, 0), mem_collarDomain_zero p.1⟩ := by ext1; simp [hzero]
    rw [hpair] at hEq1
    exact hw₁ ⟨p.1, (D.ι₁_injective hEq1).symm⟩

private lemma seamInvFun_gt_one_of_mem_U₂ {x₀ : N} {p : N × EuclideanHalfSpace 1}
    (hp : p ∈ seamDomain N) (hU₂ : D.seamInvFun x₀ p ∈ D.U₂) : 1 < p.2.1 0 := by
  by_contra hle; push Not at hle
  rcases D.seamInvFun_of_le x₀ hp.1 hle with ⟨hlt, hEq⟩
  rcases lt_or_eq_of_le hle with hlt1 | heq1
  · have hU₁ : D.seamInvFun x₀ p ∈ D.U₁ := by
      rw [hEq]; refine ⟨_, ?_, rfl⟩; rintro ⟨y, hy⟩
      have h' : (⟨D.c₁.bdy y, D.c₁.bdy_mem_target y⟩ : D.c₁.targetOpen) =
          ⟨D.c₁.val _, D.c₁.val_mem_target _⟩ := Subtype.ext hy
      have h0 := congrArg (fun w ↦ (D.c₁.symmVal w).2.1 0) h'
      simp [D.c₁.symmVal_bdy, D.c₁.symmVal_val, max_eq_left (sub_nonneg.mpr hlt1.le)] at h0
      linarith
    exact Set.disjoint_left.mp D.disjoint_U₁_U₂ hU₁ hU₂
  · rcases hU₂ with ⟨w₂, hw₂, hEq2⟩
    rw [hEq] at hEq2
    have hzero : mkHalfClamped (1 - p.2.1 0) = 0 := by
      rw [heq1, sub_self, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]
    have hpair : (⟨(p.1, mkHalfClamped (1 - p.2.1 0)), hlt⟩ : collarOpen N) =
        ⟨(p.1, 0), mem_collarDomain_zero p.1⟩ := by ext1; simp [hzero]
    rw [hpair] at hEq2
    exact hw₂ ⟨p.1, D.ι₂_injective ((D.ι₁_bdy_eq_ι₂_bdy p.1).symm.trans hEq2.symm)⟩

private lemma contDiffOn_seam_left {x₀ : N} {eN : OpenPartialHomeomorph N H} (heN : eN ∈ atlas H N)
    {w₀ : W₁} {e₁ : OpenPartialHomeomorph W₁ (ModelProd H (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ atlas _ W₁) :
    ContDiffOn ℝ k
      ((I.prod (𝓡∂ 1)) ∘ (D.seamChart x₀ eN).symm ≫ₕ D.leftChart w₀ e₁ ∘ (I.prod (𝓡∂ 1)).symm)
      ((I.prod (𝓡∂ 1)).symm ⁻¹' ((D.seamChart x₀ eN).symm ≫ₕ D.leftChart w₀ e₁).source ∩
        range (I.prod (𝓡∂ 1))) := by
  let J := I.prod (𝓡∂ 1)
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) (ModelProd H (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let f₁ := D.c₁.extendVal (D.c₁.bdy x₀)
  let s : Set (N × EuclideanHalfSpace 1) := eProd.source ∩ collarDomain N ∩ f₁ ⁻¹' e₁.source
  have hcd : ContDiffOn ℝ k (e₁.extend J ∘ f₁ ∘ (eProd.extend J).symm) (eProd.extend J '' s) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := f₁) (e := eProd) (e' := e₁)
      (IsManifold.subset_maximalAtlas (mem_image2_of_mem heN (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
      (IsManifold.subset_maximalAtlas he₁) (inter_subset_left.trans inter_subset_left)
      (fun _ hp ↦ hp.2)).mp ((D.c₁.contMDiffOn_extendVal _).mono (inter_subset_left.trans inter_subset_right))
  let flip : E × EuclideanSpace ℝ (Fin 1) → E × EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (x.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + (-1 : ℝ) * x.2 0))
  have hmem : ∀ x ∈ J.symm ⁻¹' ((D.seamChart x₀ eN).symm ≫ₕ D.leftChart w₀ e₁).source ∩ range J,
      ∃ (hlt : (mkHalfClamped (1 - (J.symm x).2.1 0)).1 0 < 1), (J.symm x).2.1 0 < 1 ∧
        D.c₁.val ⟨(eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)), hlt⟩ ∉ Set.range D.c₁.bdy ∧
        D.c₁.val ⟨(eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)), hlt⟩ ∈ e₁.source := by
    rintro x ⟨⟨hx1, hx2⟩, _⟩
    have hlt1 : (J.symm x).2.1 0 < 1 := D.seamInvFun_lt_one_of_mem_U₁ hx1.2 hx2.1
    rcases D.seamInvFun_of_le x₀ (p := (eN.symm (J.symm x).1, (J.symm x).2)) hx1.2.1 hlt1.le with ⟨hlt, hEq⟩
    have hnotbdy : D.c₁.val ⟨(eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)), hlt⟩ ∉
        Set.range D.c₁.bdy := by
      rintro ⟨y, hy⟩
      have h0 := congrArg (fun w ↦ (D.c₁.symmVal w).2.1 0)
        (Subtype.ext hy : (⟨D.c₁.bdy y, D.c₁.bdy_mem_target y⟩ : D.c₁.targetOpen) = ⟨D.c₁.val _, D.c₁.val_mem_target _⟩)
      simp [D.c₁.symmVal_bdy, D.c₁.symmVal_val] at h0; linarith
    have he₁s : D.c₁.val ⟨(eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)), hlt⟩ ∈ e₁.source := by
      have h2 : (D.openEmbedLeft w₀).symm (D.seamInvFun x₀ (eN.symm (J.symm x).1, (J.symm x).2)) ∈ e₁.source := hx2.2
      rwa [hEq, D.openEmbedLeft_symm_ι₁ w₀ _ hnotbdy] at h2
    exact ⟨hlt, hlt1, hnotbdy, he₁s⟩
  refine (hcd.comp (contDiff_affine1D (E := E) (k := k) 1 (-1)).contDiffOn fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · rcases hmem x hx with ⟨hlt, hlt1, _, he₁s⟩; rcases hx with ⟨⟨hx1, _⟩, hxr⟩
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    refine ⟨(eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)),
      ⟨⟨⟨eN.map_target hx1.1.1, mem_univ _⟩, hlt⟩, by
        rw [mem_preimage]; dsimp only [f₁]; rw [D.c₁.extendVal_of_lt _ hlt]; exact he₁s⟩, ?_⟩
    ext1
    · change I (eN (eN.symm (J.symm x).1)) = x.1; rw [eN.right_inv hx1.1.1]; exact congrArg Prod.fst hx_eq
    · ext i; rw [Subsingleton.elim i 0]
      have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : E × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
      change (mkHalfClamped (1 - (J.symm x).2.1 0)).1 0 = 1 + (-1 : ℝ) * x.2 0
      rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hlt1.le), hx2eq]; ring
  · rcases hmem x hx with ⟨hlt, hlt1, hnotbdy, _⟩; rcases hx with ⟨⟨hx1, _⟩, hxr⟩
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : E × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
    rcases D.seamInvFun_of_le x₀ (p := (eN.symm (J.symm x).1, (J.symm x).2)) hx1.2.1 hlt1.le with ⟨_, hEq⟩
    have hflip : (eProd.extend J).symm (flip x) = (eN.symm (J.symm x).1, mkHalfClamped (1 - (J.symm x).2.1 0)) := by
      ext1; · rfl
      · ext i; rw [Subsingleton.elim i 0]
        change max (1 + (-1 : ℝ) * x.2 0) 0 = max (1 - (J.symm x).2.1 0) 0
        rw [hx2eq]; ring_nf
    change J (D.leftChart w₀ e₁ (D.seamInvFun x₀ (eN.symm (J.symm x).1, (J.symm x).2))) =
      e₁.extend J (D.c₁.extendVal (D.c₁.bdy x₀) ((eProd.extend J).symm (flip x)))
    rw [hEq, D.leftChart_apply_ι₁ hnotbdy, hflip, D.c₁.extendVal_of_lt _ hlt]; rfl

private lemma contDiffOn_left_seam {w₀ : W₁}
    {e₁ : OpenPartialHomeomorph W₁ (ModelProd H (EuclideanHalfSpace 1))} (he₁ : e₁ ∈ atlas _ W₁)
    {x₀ : N} {eN : OpenPartialHomeomorph N H} (heN : eN ∈ atlas H N) :
    ContDiffOn ℝ k
      ((I.prod (𝓡∂ 1)) ∘ (D.leftChart w₀ e₁).symm ≫ₕ D.seamChart x₀ eN ∘ (I.prod (𝓡∂ 1)).symm)
      ((I.prod (𝓡∂ 1)).symm ⁻¹' ((D.leftChart w₀ e₁).symm ≫ₕ D.seamChart x₀ eN).source ∩
        range (I.prod (𝓡∂ 1))) := by
  let J := I.prod (𝓡∂ 1)
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) (ModelProd H (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let g₁ := D.c₁.extendSymmVal (x₀, 0)
  let s : Set W₁ := e₁.source ∩ D.c₁.target ∩ g₁ ⁻¹' eProd.source
  have hcd : ContDiffOn ℝ k (eProd.extend J ∘ g₁ ∘ (e₁.extend J).symm) (e₁.extend J '' s) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := g₁) (e := e₁) (e' := eProd)
      (IsManifold.subset_maximalAtlas he₁)
      (IsManifold.subset_maximalAtlas (mem_image2_of_mem heN (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
      (inter_subset_left.trans inter_subset_left) (fun _ hw ↦ hw.2)).mp
      ((D.c₁.contMDiffOn_extendSymmVal _).mono (inter_subset_left.trans inter_subset_right))
  have hsub : J.symm ⁻¹' ((D.leftChart w₀ e₁).symm ≫ₕ D.seamChart x₀ eN).source ∩ range J ⊆
      e₁.extend J '' s := by
    rintro x ⟨⟨hx1, hx2⟩, hxr⟩
    have hw : e₁.symm (J.symm x) ∈ D.c₁.target := D.preimage_ι₁_U_seam ▸ hx2.1
    refine ⟨e₁.symm (J.symm x), ⟨⟨e₁.map_target hx1.1, hw⟩, ?_⟩, ?_⟩
    · refine ⟨?_, mem_univ _⟩
      have h2 : (D.seamToFun x₀ (D.ι₁ (e₁.symm (J.symm x)))).1 ∈ eN.source := hx2.2.1
      simp only [seamToFun, liftMap_ι₁, dif_pos hw] at h2
      show (D.c₁.extendSymmVal (x₀, 0) (e₁.symm (J.symm x))).1 ∈ eN.source
      rwa [D.c₁.extendSymmVal_of_mem _ hw]
    · change J (e₁ (e₁.symm (J.symm x))) = x; rw [e₁.right_inv hx1.1, J.right_inv (J.range_eq_target ▸ hxr)]
  refine ((contDiff_affine1D (E := E) (k := k) 1 (-1)).contDiffOn.comp (hcd.mono hsub) (mapsTo_univ _ _)).congr ?_
  rintro x ⟨⟨_, hx2⟩, _⟩
  have hw : e₁.symm (J.symm x) ∈ D.c₁.target := D.preimage_ι₁_U_seam ▸ hx2.1
  have h0 : 0 ≤ 1 - (D.c₁.symmVal ⟨e₁.symm (J.symm x), hw⟩).2.1 0 :=
    sub_nonneg.mpr (D.c₁.symmVal_mem_collar ⟨_, hw⟩).le
  change J (eProd (D.seamToFun x₀ (D.ι₁ (e₁.symm (J.symm x))))) =
    ((J (eProd (D.c₁.extendSymmVal (x₀, 0) (e₁.symm (J.symm x))))).1,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + (-1 : ℝ) * (J (eProd (D.c₁.extendSymmVal (x₀, 0) (e₁.symm (J.symm x))))).2 0))
  simp only [seamToFun, liftMap_ι₁, dif_pos hw, D.c₁.extendSymmVal_of_mem _ hw]
  ext1; · rfl
  · ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (1 - (D.c₁.symmVal ⟨e₁.symm (J.symm x), hw⟩).2.1 0)).1 0 =
      1 + (-1 : ℝ) * (D.c₁.symmVal ⟨e₁.symm (J.symm x), hw⟩).2.1 0
    rw [mkHalfClamped_val_zero, max_eq_left h0]; ring

private lemma contDiffOn_seam_right {x₀ : N} {eN : OpenPartialHomeomorph N H} (heN : eN ∈ atlas H N)
    {w₀ : W₂} {e₂ : OpenPartialHomeomorph W₂ (ModelProd H (EuclideanHalfSpace 1))}
    (he₂ : e₂ ∈ atlas _ W₂) :
    ContDiffOn ℝ k
      ((I.prod (𝓡∂ 1)) ∘ (D.seamChart x₀ eN).symm ≫ₕ D.rightChart w₀ e₂ ∘ (I.prod (𝓡∂ 1)).symm)
      ((I.prod (𝓡∂ 1)).symm ⁻¹' ((D.seamChart x₀ eN).symm ≫ₕ D.rightChart w₀ e₂).source ∩
        range (I.prod (𝓡∂ 1))) := by
  let J := I.prod (𝓡∂ 1)
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) (ModelProd H (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let f₂ := D.c₂.extendVal (D.c₂.bdy x₀)
  let s : Set (N × EuclideanHalfSpace 1) := eProd.source ∩ collarDomain N ∩ f₂ ⁻¹' e₂.source
  have hcd : ContDiffOn ℝ k (e₂.extend J ∘ f₂ ∘ (eProd.extend J).symm) (eProd.extend J '' s) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := f₂) (e := eProd) (e' := e₂)
      (IsManifold.subset_maximalAtlas (mem_image2_of_mem heN (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
      (IsManifold.subset_maximalAtlas he₂) (inter_subset_left.trans inter_subset_left)
      (fun _ hp ↦ hp.2)).mp ((D.c₂.contMDiffOn_extendVal _).mono (inter_subset_left.trans inter_subset_right))
  let shift : E × EuclideanSpace ℝ (Fin 1) → E × EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (x.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ) + 1 * x.2 0))
  have hmem : ∀ x ∈ J.symm ⁻¹' ((D.seamChart x₀ eN).symm ≫ₕ D.rightChart w₀ e₂).source ∩ range J,
      ∃ (hlt : (mkHalfClamped ((J.symm x).2.1 0 - 1)).1 0 < 1), 1 < (J.symm x).2.1 0 ∧
        D.c₂.val ⟨(eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)), hlt⟩ ∉ Set.range D.c₂.bdy ∧
        D.c₂.val ⟨(eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)), hlt⟩ ∈ e₂.source := by
    rintro x ⟨⟨hx1, hx2⟩, _⟩
    have hgt1 : 1 < (J.symm x).2.1 0 := D.seamInvFun_gt_one_of_mem_U₂ hx1.2 hx2.1
    rcases D.seamInvFun_of_gt x₀ (p := (eN.symm (J.symm x).1, (J.symm x).2)) hgt1 hx1.2.2 with ⟨hlt, hEq⟩
    have hnotbdy : D.c₂.val ⟨(eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)), hlt⟩ ∉
        Set.range D.c₂.bdy := by
      rintro ⟨y, hy⟩
      have h0 := congrArg (fun w ↦ (D.c₂.symmVal w).2.1 0)
        (Subtype.ext hy : (⟨D.c₂.bdy y, D.c₂.bdy_mem_target y⟩ : D.c₂.targetOpen) = ⟨D.c₂.val _, D.c₂.val_mem_target _⟩)
      simp [D.c₂.symmVal_bdy, D.c₂.symmVal_val] at h0; linarith
    have he₂s : D.c₂.val ⟨(eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)), hlt⟩ ∈ e₂.source := by
      have h2 : (D.openEmbedRight w₀).symm (D.seamInvFun x₀ (eN.symm (J.symm x).1, (J.symm x).2)) ∈ e₂.source := hx2.2
      rwa [hEq, D.openEmbedRight_symm_ι₂ w₀ _ hnotbdy] at h2
    exact ⟨hlt, hgt1, hnotbdy, he₂s⟩
  refine (hcd.comp (contDiff_affine1D (E := E) (k := k) (-1) 1).contDiffOn fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · rcases hmem x hx with ⟨hlt, hgt1, _, he₂s⟩; rcases hx with ⟨⟨hx1, _⟩, hxr⟩
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    refine ⟨(eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)),
      ⟨⟨⟨eN.map_target hx1.1.1, mem_univ _⟩, hlt⟩, by
        rw [mem_preimage]; dsimp only [f₂]; rw [D.c₂.extendVal_of_lt _ hlt]; exact he₂s⟩, ?_⟩
    ext1
    · change I (eN (eN.symm (J.symm x).1)) = x.1; rw [eN.right_inv hx1.1.1]; exact congrArg Prod.fst hx_eq
    · ext i; rw [Subsingleton.elim i 0]
      have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : E × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
      change (mkHalfClamped ((J.symm x).2.1 0 - 1)).1 0 = (-1 : ℝ) + 1 * x.2 0
      rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hgt1.le), hx2eq]; ring
  · rcases hmem x hx with ⟨hlt, hgt1, hnotbdy, _⟩; rcases hx with ⟨⟨hx1, _⟩, hxr⟩
    have hx_eq : J (J.symm x) = x := J.right_inv (J.range_eq_target ▸ hxr)
    have hx2eq : (J.symm x).2.1 0 = x.2 0 := congrArg (fun v : E × EuclideanSpace ℝ (Fin 1) ↦ v.2 0) hx_eq
    rcases D.seamInvFun_of_gt x₀ (p := (eN.symm (J.symm x).1, (J.symm x).2)) hgt1 hx1.2.2 with ⟨_, hEq⟩
    have hshift : (eProd.extend J).symm (shift x) = (eN.symm (J.symm x).1, mkHalfClamped ((J.symm x).2.1 0 - 1)) := by
      ext1; · rfl
      · ext i; rw [Subsingleton.elim i 0]
        change max ((-1 : ℝ) + 1 * x.2 0) 0 = max ((J.symm x).2.1 0 - 1) 0
        rw [hx2eq]; ring_nf
    change J (D.rightChart w₀ e₂ (D.seamInvFun x₀ (eN.symm (J.symm x).1, (J.symm x).2))) =
      e₂.extend J (D.c₂.extendVal (D.c₂.bdy x₀) ((eProd.extend J).symm (shift x)))
    rw [hEq, D.rightChart_apply_ι₂ hnotbdy, hshift, D.c₂.extendVal_of_lt _ hlt]; rfl

private lemma contDiffOn_right_seam {w₀ : W₂}
    {e₂ : OpenPartialHomeomorph W₂ (ModelProd H (EuclideanHalfSpace 1))} (he₂ : e₂ ∈ atlas _ W₂)
    {x₀ : N} {eN : OpenPartialHomeomorph N H} (heN : eN ∈ atlas H N) :
    ContDiffOn ℝ k
      ((I.prod (𝓡∂ 1)) ∘ (D.rightChart w₀ e₂).symm ≫ₕ D.seamChart x₀ eN ∘ (I.prod (𝓡∂ 1)).symm)
      ((I.prod (𝓡∂ 1)).symm ⁻¹' ((D.rightChart w₀ e₂).symm ≫ₕ D.seamChart x₀ eN).source ∩
        range (I.prod (𝓡∂ 1))) := by
  let J := I.prod (𝓡∂ 1)
  let eProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) (ModelProd H (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let g₂ := D.c₂.extendSymmVal (x₀, 0)
  let s : Set W₂ := e₂.source ∩ D.c₂.target ∩ g₂ ⁻¹' eProd.source
  have hcd : ContDiffOn ℝ k (eProd.extend J ∘ g₂ ∘ (e₂.extend J).symm) (e₂.extend J '' s) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := g₂) (e := e₂) (e' := eProd)
      (IsManifold.subset_maximalAtlas he₂)
      (IsManifold.subset_maximalAtlas (mem_image2_of_mem heN (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))))
      (inter_subset_left.trans inter_subset_left) (fun _ hw ↦ hw.2)).mp
      ((D.c₂.contMDiffOn_extendSymmVal _).mono (inter_subset_left.trans inter_subset_right))
  have hsub : J.symm ⁻¹' ((D.rightChart w₀ e₂).symm ≫ₕ D.seamChart x₀ eN).source ∩ range J ⊆
      e₂.extend J '' s := by
    rintro x ⟨⟨hx1, hx2⟩, hxr⟩
    have hw : e₂.symm (J.symm x) ∈ D.c₂.target := D.preimage_ι₂_U_seam ▸ hx2.1
    refine ⟨e₂.symm (J.symm x), ⟨⟨e₂.map_target hx1.1, hw⟩, ?_⟩, ?_⟩
    · refine ⟨?_, mem_univ _⟩
      have h2 : (D.seamToFun x₀ (D.ι₂ (e₂.symm (J.symm x)))).1 ∈ eN.source := hx2.2.1
      simp only [seamToFun, liftMap_ι₂, dif_pos hw] at h2
      show (D.c₂.extendSymmVal (x₀, 0) (e₂.symm (J.symm x))).1 ∈ eN.source
      rwa [D.c₂.extendSymmVal_of_mem _ hw]
    · change J (e₂ (e₂.symm (J.symm x))) = x; rw [e₂.right_inv hx1.1, J.right_inv (J.range_eq_target ▸ hxr)]
  refine ((contDiff_affine1D (E := E) (k := k) 1 1).contDiffOn.comp (hcd.mono hsub) (mapsTo_univ _ _)).congr ?_
  rintro x ⟨⟨_, hx2⟩, _⟩
  have hw : e₂.symm (J.symm x) ∈ D.c₂.target := D.preimage_ι₂_U_seam ▸ hx2.1
  have h0 : 0 ≤ 1 + (D.c₂.symmVal ⟨e₂.symm (J.symm x), hw⟩).2.1 0 :=
    add_nonneg zero_le_one (D.c₂.symmVal ⟨_, hw⟩).2.2
  change J (eProd (D.seamToFun x₀ (D.ι₂ (e₂.symm (J.symm x))))) =
    ((J (eProd (D.c₂.extendSymmVal (x₀, 0) (e₂.symm (J.symm x))))).1,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + (1 : ℝ) * (J (eProd (D.c₂.extendSymmVal (x₀, 0) (e₂.symm (J.symm x))))).2 0))
  simp only [seamToFun, liftMap_ι₂, dif_pos hw, D.c₂.extendSymmVal_of_mem _ hw]
  ext1; · rfl
  · ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (1 + (D.c₂.symmVal ⟨e₂.symm (J.symm x), hw⟩).2.1 0)).1 0 =
      1 + (1 : ℝ) * (D.c₂.symmVal ⟨e₂.symm (J.symm x), hw⟩).2.1 0
    rw [mkHalfClamped_val_zero, max_eq_left h0]; ring

/-- The glued manifold `W₁ ∪_N W₂` is a `C^k` manifold with boundary modelled on `I.prod (𝓡∂ 1)`. -/
instance instIsManifoldGluedManifold : IsManifold (I.prod (𝓡∂ 1)) k D.GluedManifold := by
  let J := I.prod (𝓡∂ 1)
  apply isManifold_of_contDiffOn
  intro φ ψ hφ hψ
  rcases hφ with (⟨w₀, e, he, rfl⟩ | ⟨w₀, e, he, rfl⟩) | ⟨x₀, eN, heN, rfl⟩ <;>
  rcases hψ with (⟨w₀', e', he', rfl⟩ | ⟨w₀', e', he', rfl⟩) | ⟨x₀', eN', heN', rfl⟩
  · have hc := (StructureGroupoid.compatible (contDiffGroupoid k J) he he').1
    refine (hc.mono ?_).congr ?_
    · rintro x ⟨⟨hx1, hx2⟩, hxr⟩
      refine ⟨⟨hx1.1, ?_⟩, hxr⟩
      have h2 := hx2.2; change (D.openEmbedLeft w₀').symm (D.ι₁ (e.symm (J.symm x))) ∈ e'.source at h2
      rwa [D.openEmbedLeft_symm_ι₁ w₀' _ hx1.2] at h2
    · rintro x ⟨⟨hx1, _⟩, _⟩
      change J (D.leftChart w₀' e' (D.ι₁ (e.symm (J.symm x)))) = _; rw [D.leftChart_apply_ι₁ hx1.2]; rfl
  · have hemp : ((D.leftChart w₀ e).symm ≫ₕ D.rightChart w₀' e').source = ∅ := by
      ext y; simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hy1 hy2 ↦ Set.disjoint_left.mp D.disjoint_U₁_U₂
        ((D.leftChart w₀ e).map_target hy1).1 hy2.1
    rw [hemp, preimage_empty, empty_inter]; exact contDiffOn_empty
  · exact D.contDiffOn_left_seam he heN'
  · have hemp : ((D.rightChart w₀ e).symm ≫ₕ D.leftChart w₀' e').source = ∅ := by
      ext y; simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hy1 hy2 ↦ Set.disjoint_left.mp D.disjoint_U₁_U₂
        hy2.1 ((D.rightChart w₀ e).map_target hy1).1
    rw [hemp, preimage_empty, empty_inter]; exact contDiffOn_empty
  · have hc := (StructureGroupoid.compatible (contDiffGroupoid k J) he he').1
    refine (hc.mono ?_).congr ?_
    · rintro x ⟨⟨hx1, hx2⟩, hxr⟩
      refine ⟨⟨hx1.1, ?_⟩, hxr⟩
      have h2 := hx2.2; change (D.openEmbedRight w₀').symm (D.ι₂ (e.symm (J.symm x))) ∈ e'.source at h2
      rwa [D.openEmbedRight_symm_ι₂ w₀' _ hx1.2] at h2
    · rintro x ⟨⟨hx1, _⟩, _⟩
      change J (D.rightChart w₀' e' (D.ι₂ (e.symm (J.symm x)))) = _; rw [D.rightChart_apply_ι₂ hx1.2]; rfl
  · exact D.contDiffOn_right_seam he heN'
  · exact D.contDiffOn_seam_left heN he'
  · exact D.contDiffOn_seam_right heN he'
  · have hmem : eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)) ∈
        atlas (ModelProd H (EuclideanHalfSpace 1)) (N × EuclideanHalfSpace 1) :=
      mem_image2_of_mem heN (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
    have hmem' : eN'.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)) ∈
        atlas (ModelProd H (EuclideanHalfSpace 1)) (N × EuclideanHalfSpace 1) :=
      mem_image2_of_mem heN' (chart_mem_atlas _ (0 : EuclideanHalfSpace 1))
    have hc := (StructureGroupoid.compatible (contDiffGroupoid k J) hmem hmem').1
    have hseam_eq : ∀ z ∈ D.U_seam, D.seamToFun x₀' z = D.seamToFun x₀ z := fun z hz ↦ by
      rcases hz with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
      · simp [seamToFun, hw₁]
      · simp [seamToFun, hw₂]
    refine (hc.mono ?_).congr ?_
    · rintro x ⟨⟨hx1, hx2⟩, hxr⟩
      refine ⟨⟨hx1.1, ?_⟩, hxr⟩
      have h2 := hx2.2
      have hmemU : (D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2) ∈ D.U_seam :=
        (D.seamHomeo x₀).map_target hx1.2
      change D.seamToFun x₀' ((D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2)) ∈
        (eN'.prod (OpenPartialHomeomorph.refl _)).source at h2
      rw [hseam_eq _ hmemU] at h2
      have hrinv : D.seamToFun x₀ ((D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2)) =
          (eN.symm (J.symm x).1, (J.symm x).2) := (D.seamHomeo x₀).right_inv hx1.2
      rwa [hrinv] at h2
    · rintro x ⟨⟨hx1, _⟩, _⟩
      have hmemU : (D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2) ∈ D.U_seam :=
        (D.seamHomeo x₀).map_target hx1.2
      have hrinv : D.seamToFun x₀ ((D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2)) =
          (eN.symm (J.symm x).1, (J.symm x).2) := (D.seamHomeo x₀).right_inv hx1.2
      change J ((eN'.prod (OpenPartialHomeomorph.refl _))
        (D.seamToFun x₀' ((D.seamHomeo x₀).symm (eN.symm (J.symm x).1, (J.symm x).2)))) = _
      rw [hseam_eq _ hmemU, hrinv]; rfl

/-! ### Open Diffeomorphisms, Collar Pushforwards, and Boundary Characterization -/

private def openEmbedDiffeoAux {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] [IsManifold (I.prod (𝓡∂ 1)) k W]
    (ι : W → D.GluedManifold) (hι : Injective ι) (B : Set W) (hB : IsClosed B)
    (hopen : IsOpen (ι '' Bᶜ))
    (oe : W → OpenPartialHomeomorph W D.GluedManifold)
    (hoe : ∀ w₀ w, w ∉ B → (oe w₀).symm (ι w) = w)
    (hatlas : ∀ w₀ e, e ∈ atlas (ModelProd H (EuclideanHalfSpace 1)) W →
      (oe w₀).symm.trans e ∈ atlas (ModelProd H (EuclideanHalfSpace 1)) D.GluedManifold)
    (hsrc : ∀ w₀ w (e : OpenPartialHomeomorph W (ModelProd H (EuclideanHalfSpace 1))),
      w ∉ B → w ∈ e.source → ι w ∈ ((oe w₀).symm.trans e).source)
    (happ : ∀ w₀ w (e : OpenPartialHomeomorph W (ModelProd H (EuclideanHalfSpace 1))),
      w ∉ B → ((oe w₀).symm.trans e) (ι w) = e w) :
    Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1))
      (⟨Bᶜ, hB.isOpen_compl⟩ : Opens W) (⟨ι '' Bᶜ, hopen⟩ : Opens D.GluedManifold) k where
  toEquiv :=
    { toFun := fun w ↦ ⟨ι w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
      left_inv := fun w ↦ Subtype.ext (hι (⟨w.1, w.2, rfl⟩ : ι w.1 ∈ ι '' Bᶜ).choose_spec.2)
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec.2 }
  contMDiff_toFun := by
    let J := I.prod (𝓡∂ 1)
    rw [BoundaryCollar.contMDiff_opens_iff]
    intro w
    let e := chartAt (ModelProd H (EuclideanHalfSpace 1)) w.1
    have hcmd : ContMDiffOn J J k ι (e.source ∩ Bᶜ) := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := ι) (e := e) (e' := (oe w.1).symm.trans e)
        (s := e.source ∩ Bᶜ) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w.1))
        (IsManifold.subset_maximalAtlas (hatlas w.1 e (chart_mem_atlas _ w.1)))
        inter_subset_left (fun _ h ↦ hsrc w.1 _ e h.2 h.1)]
      refine contDiffOn_id.congr ?_
      rintro _ ⟨w', ⟨hw'e, hw'c⟩, rfl⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv e hw'e, id_eq]
      exact congrArg J (happ w.1 w' e hw'c)
    have hAt : ContMDiffAt J J k ι w.1 :=
      (hcmd w.1 ⟨mem_chart_source _ w.1, w.2⟩).contMDiffAt
        ((e.open_source.inter hB.isOpen_compl).mem_nhds ⟨mem_chart_source _ w.1, w.2⟩)
    exact (contMDiffAt_subtype_iff (U := ⟨Bᶜ, hB.isOpen_compl⟩) (f := ι) (x := w)).mpr hAt
  contMDiff_invFun := by
    let J := I.prod (𝓡∂ 1)
    rw [BoundaryCollar.contMDiff_opens_iff]
    intro z
    rcases z with ⟨zval, ⟨w, hw, rfl⟩⟩
    let e := chartAt (ModelProd H (EuclideanHalfSpace 1)) w
    have hcmd : ContMDiffOn J J k (oe w).symm ((oe w).symm.trans e).source := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := (oe w).symm) (e := (oe w).symm.trans e) (e' := e)
        (s := ((oe w).symm.trans e).source)
        (IsManifold.subset_maximalAtlas (hatlas w e (chart_mem_atlas _ w)))
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w)) Subset.rfl (fun _ hz ↦ hz.2)]
      refine contDiffOn_id.congr ?_
      rintro _ ⟨z', hz', rfl⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hz', id_eq]; rfl
    have hAt : ContMDiffAt J J k (oe w).symm (ι w) :=
      (hcmd (ι w) (hsrc w w e hw (mem_chart_source _ w))).contMDiffAt
        (((oe w).symm.trans e).open_source.mem_nhds (hsrc w w e hw (mem_chart_source _ w)))
    have hsub := (contMDiffAt_subtype_iff (U := ⟨ι '' Bᶜ, hopen⟩) (f := (oe w).symm)
      (x := ⟨ι w, ⟨w, hw, rfl⟩⟩)).mpr hAt
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' ↦ ?_)
    have hspec := z'.2.choose_spec
    exact (hoe w _ hspec.1).symm.trans (congrArg (oe w).symm hspec.2)

/-- `C^k` diffeomorphism `W₁ \ range c₁.bdy ≃ₘ^k U₁`. -/
def openEmbedLeftDiffeo : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) D.complBdy₁Open D.U₁Open k :=
  D.openEmbedDiffeoAux D.ι₁ D.ι₁_injective (Set.range D.c₁.bdy) D.hclosed₁ D.isOpen_U₁
    D.openEmbedLeft D.openEmbedLeft_symm_ι₁ (fun w₀ e he ↦ Or.inl (Or.inl ⟨w₀, e, he, rfl⟩))
    (fun _ _ _ hw he ↦ D.mem_leftChart_source hw he) (fun _ _ e hw ↦ D.leftChart_apply_ι₁ hw e)
/-- `C^k` diffeomorphism `W₂ \ range c₂.bdy ≃ₘ^k U₂`. -/
def openEmbedRightDiffeo : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) D.complBdy₂Open D.U₂Open k :=
  D.openEmbedDiffeoAux D.ι₂ D.ι₂_injective (Set.range D.c₂.bdy) D.hclosed₂ D.isOpen_U₂
    D.openEmbedRight D.openEmbedRight_symm_ι₂ (fun w₀ e he ↦ Or.inl (Or.inr ⟨w₀, e, he, rfl⟩))
    (fun _ _ _ hw he ↦ D.mem_rightChart_source hw he) (fun _ _ e hw ↦ D.rightChart_apply_ι₂ hw e)

/-- Push a collar on `W₁` whose target avoids `range c₁.bdy` into `W₁ ∪_N W₂`. -/
def pushCollarLeft {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    (cL : BoundaryCollar I k M₁ W₁) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy)) :
    BoundaryCollar I k M₁ D.GluedManifold :=
  cL.postCompOpen D.openEmbedLeftDiffeo hdisj.subset_compl_right
/-- Push a collar on `W₂` whose target avoids `range c₂.bdy` into `W₁ ∪_N W₂`. -/
def pushCollarRight {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    (cR : BoundaryCollar I k M₂ W₂) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy)) :
    BoundaryCollar I k M₂ D.GluedManifold :=
  cR.postCompOpen D.openEmbedRightDiffeo hdisj.subset_compl_right
@[simp] lemma pushCollarLeft_bdy {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    (cL : BoundaryCollar I k M₁ W₁) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy)) (x : M₁) :
    (D.pushCollarLeft cL hdisj).bdy x = D.ι₁ (cL.bdy x) := rfl
@[simp] lemma pushCollarRight_bdy {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    (cR : BoundaryCollar I k M₂ W₂) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy)) (x : M₂) :
    (D.pushCollarRight cR hdisj).bdy x = D.ι₂ (cR.bdy x) := rfl
lemma pushCollarLeft_target_subset_U₁ {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    (cL : BoundaryCollar I k M₁ W₁) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy)) :
    (D.pushCollarLeft cL hdisj).target ⊆ D.U₁ :=
  cL.postCompOpen_target_subset D.openEmbedLeftDiffeo hdisj.subset_compl_right
lemma pushCollarRight_target_subset_U₂ {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    (cR : BoundaryCollar I k M₂ W₂) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy)) :
    (D.pushCollarRight cR hdisj).target ⊆ D.U₂ :=
  cR.postCompOpen_target_subset D.openEmbedRightDiffeo hdisj.subset_compl_right

lemma isInteriorPoint_of_mem_U_seam (hk : k ≠ 0) {z : D.GluedManifold} (hz : z ∈ D.U_seam) :
    (I.prod (𝓡∂ 1)).IsInteriorPoint z := by
  let J := I.prod (𝓡∂ 1)
  let x₀ := (D.nonempty_N_of_mem_U_seam hz).some
  let eN := chartAt H (D.seamToFun x₀ z).1
  let φ := D.seamChart x₀ eN
  have hφ : φ ∈ atlas (ModelProd H (EuclideanHalfSpace 1)) D.GluedManifold :=
    Or.inr ⟨x₀, eN, chart_mem_atlas H _, rfl⟩
  have hzφ : z ∈ φ.source := ⟨hz, ⟨mem_chart_source H _, mem_univ _⟩⟩
  rw [J.isInteriorPoint_iff_of_mem_atlas hk hφ hzφ]
  refine φ.mem_interior_extend_target (φ.map_source hzφ) ?_
  have hrange : interior (range J) = interior (range I) ×ˢ interior (range (𝓡∂ 1)) := by
    rw [← interior_prod_eq, ← range_prodMap, modelWithCorners_prod_coe]
  rw [hrange]
  exact ⟨by rw [I.range_eq_univ, interior_univ]; exact mem_univ _,
    by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact ((D.seamHomeo x₀).map_source hz).1⟩

/-- For `k ≠ 0`, the glued seam lies in the interior of `W₁ ∪_N W₂`, so `∂(W₁ ∪_N W₂)` is the
union of the remaining boundaries of `W₁` and `W₂`. -/
lemma boundary_gluedManifold (hk : k ≠ 0) :
    (I.prod (𝓡∂ 1)).boundary D.GluedManifold =
      D.ι₁ '' ((I.prod (𝓡∂ 1)).boundary W₁ \ Set.range D.c₁.bdy) ∪
      D.ι₂ '' ((I.prod (𝓡∂ 1)).boundary W₂ \ Set.range D.c₂.bdy) := by
  let J := I.prod (𝓡∂ 1)
  ext z; constructor
  · intro hz
    have hnotseam : z ∉ D.U_seam := fun hs ↦
      (J.isBoundaryPoint_iff_not_isInteriorPoint z).mp hz (D.isInteriorPoint_of_mem_U_seam hk hs)
    rcases (D.mem_U_seam_or_U₁_or_U₂ z).resolve_left hnotseam with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · refine Or.inl ⟨w₁, ⟨?_, hw₁⟩, rfl⟩
      have hpre : (⟨w₁, hw₁⟩ : D.complBdy₁Open) ∈ J.boundary D.complBdy₁Open := by
        rw [← D.openEmbedLeftDiffeo.preimage_boundary hk, mem_preimage, ModelWithCorners.boundary_open]; exact hz
      rwa [ModelWithCorners.boundary_open] at hpre
    · refine Or.inr ⟨w₂, ⟨?_, hw₂⟩, rfl⟩
      have hpre : (⟨w₂, hw₂⟩ : D.complBdy₂Open) ∈ J.boundary D.complBdy₂Open := by
        rw [← D.openEmbedRightDiffeo.preimage_boundary hk, mem_preimage, ModelWithCorners.boundary_open]; exact hz
      rwa [ModelWithCorners.boundary_open] at hpre
  · rintro (⟨w₁, ⟨hb₁, hw₁⟩, rfl⟩ | ⟨w₂, ⟨hb₂, hw₂⟩, rfl⟩)
    · have himg : D.openEmbedLeftDiffeo ⟨w₁, hw₁⟩ ∈ J.boundary D.U₁Open := by
        rw [← D.openEmbedLeftDiffeo.image_boundary hk]
        exact mem_image_of_mem _ (by rw [ModelWithCorners.boundary_open]; exact hb₁)
      rwa [ModelWithCorners.boundary_open] at himg
    · have himg : D.openEmbedRightDiffeo ⟨w₂, hw₂⟩ ∈ J.boundary D.U₂Open := by
        rw [← D.openEmbedRightDiffeo.image_boundary hk]
        exact mem_image_of_mem _ (by rw [ModelWithCorners.boundary_open]; exact hb₂)
      rwa [ModelWithCorners.boundary_open] at himg

end GluingData

end SymmetryPhysics.Topology.GeometricBordism
