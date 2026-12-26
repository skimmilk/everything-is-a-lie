/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.CylSpinRayBundle

/-!
# Product Cylinder Spin Structure and Boundary Restrictions

Equips `CylSpinRayTotal X` with the `SmoothDoubleCover` structure `CylSpinRay.toDoubleCover X`,
proves fiber connectedness (`CylSpinRay.fiber_connected`), constructs the product 2-dimensional
spin structure `cylinderSpinStructure X P` via `SmoothDoubleCover.tensor`, and proves boundary
restriction isomorphisms to `P` along `cylLeftCollar` and `cylRightCollar`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

namespace CylSpinRay

variable {X : OrientedSmoothManifold1.{u}}

private lemma rayChart_mem_maximalAtlas (e : X.orientAtlas) (fI : atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
    {f : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))} (hf : f ∈ atlas _ (SmoothSphere 1)) :
    rayChart e fI f ∈ (contDiffGroupoid ∞ I_UT).maximalAtlas (CylSpinRayTotal X) :=
  IsManifold.subset_maximalAtlas (show rayChart e fI f ∈ atlas H_UT (CylSpinRayTotal X) from ⟨e, fI, f, hf, rfl⟩)

private lemma utChart_mem_maximalAtlas {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (iW : atlas H2 W) {f : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (hf : f ∈ atlas _ (SmoothSphere 1)) :
    UnitTangentBundle2.utChart iW f ∈ (contDiffGroupoid ∞ I_UT).maximalAtlas (UnitTangentBundle2 W) :=
  IsManifold.subset_maximalAtlas (show UnitTangentBundle2.utChart iW f ∈ atlas H_UT (UnitTangentBundle2 W) from ⟨iW, f, hf, rfl⟩)

private lemma contMDiff_deck (X : OrientedSmoothManifold1.{u}) :
    ContMDiff I_UT I_UT ∞ (deck (X := X)) := fun q₀ ↦ by
  let e := (cylSpinRayCore X).indexAt q₀.proj
  let fI := achart (EuclideanHalfSpace 1) q₀.proj.2
  let z₀ : SmoothSphere 1 := ((cylSpinRayCore X).localTriv e q₀).2
  let f₁ := chartAt (EuclideanSpace ℝ (Fin 1)) z₀
  let f₂ := chartAt (EuclideanSpace ℝ (Fin 1)) (-z₀)
  have htriv : ∀ q, q.proj ∈ (cylSpinRayCore X).baseSet e →
      ((cylSpinRayCore X).localTriv e (deck q)).2 = -(((cylSpinRayCore X).localTriv e q).2) := fun q hq ↦ by
    have hpos := X.orientAtlas_pos _ ((cylSpinRayCore X).indexAt q.proj).2 e.1 e.2 _
      ⟨((cylSpinRayCore X).indexAt q.proj).1.map_source ((cylSpinRayCore X).mem_baseSet_at q.proj).1,
        by simp [((cylSpinRayCore X).indexAt q.proj).1.left_inv ((cylSpinRayCore X).mem_baseSet_at q.proj).1, hq.1]⟩
    exact spinScale_neg hpos (q.2 : SmoothSphere 1)
  let O : Set (CylSpinRayTotal X) := (rayChart e fI f₁).source ∩ deck ⁻¹' (rayChart e fI f₂).source
  have hOo : IsOpen O := by
    have hsrc : O = (((cylSpinRayCore X).localTriv e).source ∩ (fun q ↦ q.proj.2) ⁻¹' fI.1.source) ∩
        (((cylSpinRayCore X).localTriv e).source ∩
          (fun q ↦ ((cylSpinRayCore X).localTriv e q).2) ⁻¹' (f₁.source ∩ (fun z : SmoothSphere 1 ↦ -z) ⁻¹' f₂.source)) := by
      ext q; simp only [O, rayChart, rayRearrange, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.prod_source, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, and_true]
      exact ⟨fun ⟨⟨hq1, ⟨⟨_, hqI⟩, hq2⟩⟩, ⟨_, ⟨⟨_, _⟩, hq3⟩⟩⟩ ↦
          ⟨⟨hq1, hqI⟩, hq1, hq2, by rw [← htriv q hq1]; exact hq3⟩,
        fun ⟨⟨hq1, hqI⟩, _, hq2, hq3⟩ ↦
          ⟨⟨hq1, ⟨⟨hq1.1, hqI⟩, hq2⟩⟩, ⟨hq1, ⟨⟨hq1.1, hqI⟩, by
            change ((cylSpinRayCore X).localTriv e (deck q)).2 ∈ f₂.source; rw [htriv q hq1]; exact hq3⟩⟩⟩⟩
    rw [hsrc]
    exact (((cylSpinRayCore X).localTriv e).open_source.inter
      (fI.1.open_source.preimage (continuous_snd.comp (cylSpinRayCore X).continuous_proj))).inter
      ((continuous_snd.comp_continuousOn ((cylSpinRayCore X).localTriv e).continuousOn_toFun).isOpen_inter_preimage
        ((cylSpinRayCore X).localTriv e).open_source (f₁.open_source.inter (f₂.open_source.preimage continuous_neg)))
  have hq₀O : q₀ ∈ O :=
    ⟨⟨⟨(cylSpinRayCore X).mem_baseSet_at q₀.proj, ⟨⟨((cylSpinRayCore X).mem_baseSet_at q₀.proj).1,
      mem_chart_source _ q₀.proj.2⟩, mem_chart_source _ z₀⟩⟩, mem_univ _⟩,
     ⟨⟨(cylSpinRayCore X).mem_baseSet_at q₀.proj, ⟨⟨((cylSpinRayCore X).mem_baseSet_at q₀.proj).1,
      mem_chart_source _ q₀.proj.2⟩, by change ((cylSpinRayCore X).localTriv e (deck q₀)).2 ∈ f₂.source
                                        rw [htriv q₀ ((cylSpinRayCore X).mem_baseSet_at q₀.proj)]; exact mem_chart_source _ (-z₀)⟩⟩, mem_univ _⟩⟩
  have hmd_on : ContMDiffOn I_UT I_UT ∞ deck O := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := deck) (e := rayChart e fI f₁) (e' := rayChart e fI f₂)
      (rayChart_mem_maximalAtlas e fI (chart_mem_atlas _ z₀))
      (rayChart_mem_maximalAtlas e fI (chart_mem_atlas _ (-z₀))) inter_subset_left fun _ h ↦ h.2).mpr ?_
    have hneg_cd : ContDiffOn ℝ ∞ (fun θ ↦ f₂ (-(f₁.symm θ)))
        (f₁.target ∩ f₁.symm ⁻¹' ((fun z : SmoothSphere 1 ↦ -z) ⁻¹' f₂.source)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (-z₀)))).comp
        ((antipodalSphereDiffeomorph 1).contMDiff.comp_contMDiffOn
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ z₀))).mono
            inter_subset_left)) fun _ h ↦ h.2)
    have hmaps : MapsTo (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦ p.1.2)
        ((rayChart e fI f₁).extend I_UT '' O) (f₁.target ∩ f₁.symm ⁻¹' ((fun z : SmoothSphere 1 ↦ -z) ⁻¹' f₂.source)) := by
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1' : ((cylSpinRayCore X).localTriv e q).2 ∈ f₁.source := hq1.1.2.2
      refine ⟨f₁.map_source h1', ?_⟩
      change -f₁.symm (f₁ ((cylSpinRayCore X).localTriv e q).2) ∈ f₂.source
      rw [f₁.left_inv h1', ← htriv q hq1.1.1]; exact hq2.1.2.2
    refine (((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      (hneg_cd.comp (contDiff_snd.comp contDiff_fst).contDiffOn hmaps)).prodMk contDiff_snd.contDiffOn).congr ?_
    rintro _ ⟨q, ⟨hq1, _⟩, rfl⟩
    have h1' : ((cylSpinRayCore X).localTriv e q).2 ∈ f₁.source := hq1.1.2.2
    have hinv : ((rayChart e fI f₁).extend I_UT).symm (I_UT (rayChart e fI f₁ q)) = q :=
      (rayChart e fI f₁).extend_left_inv (I := I_UT) hq1
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]
    change I_UT (((e.1 q.proj.1, f₂ ((cylSpinRayCore X).localTriv e (deck q)).2), fI.1 q.proj.2)) =
      (((e.1 q.proj.1, f₂ (-f₁.symm (f₁ ((cylSpinRayCore X).localTriv e q).2))), (𝓡∂ 1) (fI.1 q.proj.2)))
    rw [htriv q hq1.1.1, f₁.left_inv h1']; rfl
  exact (hmd_on q₀ hq₀O).contMDiffAt (hOo.mem_nhds hq₀O)

private lemma isLocalDiffeomorph_proj (X : OrientedSmoothManifold1.{u}) :
    IsLocalDiffeomorph I_UT I_UT ∞ (proj (X := X)) := fun q₀ ↦ by
  classical
  let e := (cylSpinRayCore X).indexAt q₀.proj
  let cM : atlas (EuclideanSpace ℝ (Fin 1)) X.M := achart (EuclideanSpace ℝ (Fin 1)) q₀.proj.1
  let cI : atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := achart (EuclideanHalfSpace 1) q₀.proj.2
  have hcI : cI.1 = IccLeftChart (0 : ℝ) 1 ∨ cI.1 = IccRightChart (0 : ℝ) 1 := by
    by_cases hr : (q₀.proj.2 : ℝ) < 1
    · exact Or.inl (Icc_chartedSpaceChartAt_of_le_top hr)
    · exact Or.inr (Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt hr))
  let iW : atlas H2 (X.M × Icc (0 : ℝ) 1) := ⟨cM.1.prod cI.1, mem_image2_of_mem cM.2 cI.2⟩
  let ε : ℝ := if cI.1 = IccLeftChart (0 : ℝ) 1 then 1 else -1
  have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  have hε2 : ε * ε = 1 := by dsimp [ε]; split_ifs <;> norm_num
  let z₀ : SmoothSphere 1 := ((cylSpinRayCore X).localTriv e q₀).2
  obtain ⟨hS, hz₀hS, hhS_eq⟩ := boundingSpinCircle.isLocalDiffeomorph_proj z₀
  let hSinv : SmoothSphere 1 → SmoothSphere 1 := fun w ↦ hS.symm w
  let a : X.M → ℝ := fun x ↦ deriv1 (e.1.symm.trans cM.1) (e.1 x)
  let O_M : Set X.M := e.1.source ∩ cM.1.source
  have hOMo : IsOpen O_M := e.1.open_source.inter cM.1.open_source
  have ha_ne : ∀ x ∈ O_M, a x ≠ 0 := fun x hx ↦
    deriv1_chartTrans_ne_zero (X.orientAtlas_subset e.2) (IsManifold.subset_maximalAtlas cM.2)
      ⟨e.1.map_source hx.1, by simp [e.1.left_inv hx.1, hx.2]⟩
  have ha_cd : ContDiffOn ℝ ∞ (fun y ↦ deriv1 (e.1.symm.trans cM.1) y) (e.1.symm.trans cM.1).source :=
    contDiffOn_deriv1 (e.1.symm.trans cM.1).open_source
      (contMDiffOn_iff_contDiffOn.mp (deriv1_chartTrans_contMDiff (X.orientAtlas_subset e.2)
        (IsManifold.subset_maximalAtlas cM.2)))
  have ha_cont : ContinuousOn a O_M := ha_cd.continuousOn.comp (e.1.continuousOn_toFun.mono inter_subset_left)
    fun x hx ↦ ⟨e.1.map_source hx.1, by simp [e.1.left_inv hx.1, hx.2]⟩
  let trivR := (cylSpinRayCore X).localTriv e
  let trivU := (unitTangentCore (X.M × Icc (0 : ℝ) 1)).localTriv iW
  let src : Set (CylSpinRayTotal X) := trivR.source ∩
    (fun q ↦ q.proj.1) ⁻¹' O_M ∩ (fun q ↦ q.proj.2) ⁻¹' cI.1.source ∩ (fun q ↦ (trivR q).2) ⁻¹' hS.source
  let unact : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) → SmoothSphere 1 :=
    fun z ↦ diagRayAct (a z.proj.1)⁻¹ ε (trivU z).2
  let tgt : Set (UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1)) := trivU.source ∩
    (fun z ↦ z.proj.1) ⁻¹' O_M ∩ (fun z ↦ z.proj.2) ⁻¹' cI.1.source ∩ unact ⁻¹' hS.target
  have hsrc_o : IsOpen src := by
    rw [show src = ((trivR.source ∩ (fun q ↦ q.proj.1) ⁻¹' O_M) ∩ (fun q ↦ q.proj.2) ⁻¹' cI.1.source) ∩
        (trivR.source ∩ (fun q ↦ (trivR q).2) ⁻¹' hS.source) by
      ext q; exact ⟨fun h ↦ ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.1.1.1, h.2⟩, fun h ↦ ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2.2⟩⟩]
    exact ((trivR.open_source.inter (hOMo.preimage (continuous_fst.comp (cylSpinRayCore X).continuous_proj))).inter
      (cI.1.open_source.preimage (continuous_snd.comp (cylSpinRayCore X).continuous_proj))).inter
      ((continuous_snd.comp_continuousOn trivR.continuousOn_toFun).isOpen_inter_preimage trivR.open_source hS.open_source)
  have hunact_cont : ContinuousOn unact (trivU.source ∩ (fun z ↦ z.proj.1) ⁻¹' O_M) :=
    (contMDiffOn_diagRayAct hε).continuousOn.comp
      (((ha_cont.inv₀ fun x hx ↦ ha_ne x hx).comp (continuous_fst.comp UnitTangentBundle2.continuous_baseProj).continuousOn
        fun _ h ↦ h.2).prodMk (continuous_snd.comp_continuousOn (trivU.continuousOn_toFun.mono inter_subset_left)))
      fun z hz ↦ ⟨inv_ne_zero (ha_ne z.proj.1 hz.2), mem_univ _⟩
  have htgt_o : IsOpen tgt := by
    rw [show tgt = ((trivU.source ∩ (fun z ↦ z.proj.1) ⁻¹' O_M) ∩ unact ⁻¹' hS.target) ∩
        (fun z ↦ z.proj.2) ⁻¹' cI.1.source by ext z; exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩]
    exact (hunact_cont.isOpen_inter_preimage
      (trivU.open_source.inter (hOMo.preimage (continuous_fst.comp UnitTangentBundle2.continuous_baseProj)))
      hS.open_target).inter (cI.1.open_source.preimage (continuous_snd.comp UnitTangentBundle2.continuous_baseProj))
  let invF : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) → CylSpinRayTotal X :=
    fun z ↦ trivR.toOpenPartialHomeomorph.symm (z.proj, hSinv (unact z))
  have hproj_eq : ∀ q ∈ src, (trivU (proj q)).2 = diagRayAct (a q.proj.1) ε (sqS1 (trivR q).2) :=
    fun q hq ↦ proj_localTriv e cM cI hcI q hq.1.1.2 hq.1.2
  have hmap_s : MapsTo proj src tgt := fun q hq ↦ by
    refine ⟨⟨⟨⟨hq.1.1.2.2, hq.1.2⟩, hq.1.1.2⟩, hq.1.2⟩, ?_⟩
    have hsq : sqS1 (trivR q).2 = hS (trivR q).2 := hhS_eq hq.2
    change diagRayAct (a q.proj.1)⁻¹ ε (trivU (proj q)).2 ∈ hS.target
    rw [hproj_eq q hq, diagRayAct_comp (ha_ne _ hq.1.1.2) hε, inv_mul_cancel₀ (ha_ne _ hq.1.1.2),
      hε2, diagRayAct_one_one, hsq]
    exact hS.map_source hq.2
  have hmap_t : MapsTo invF tgt src := fun z hz ↦ by
    have hp : z.proj ∈ (cylSpinRayCore X).baseSet e := ⟨hz.1.1.2.1, mem_univ _⟩
    have hsymm : invF z ∈ trivR.source := trivR.map_target ⟨hp, mem_univ _⟩
    have htr : trivR (invF z) = (z.proj, hSinv (unact z)) := trivR.right_inv ⟨hp, mem_univ _⟩
    have hpr : (invF z).proj = z.proj := by
      have h := trivR.proj_toFun (invF z) hsymm; change (trivR (invF z)).1 = (invF z).proj at h
      rw [htr] at h; exact h.symm
    refine ⟨⟨⟨hsymm, by change (invF z).proj.1 ∈ O_M; rw [hpr]; exact hz.1.1.2⟩,
      by change (invF z).proj.2 ∈ cI.1.source; rw [hpr]; exact hz.1.2⟩, ?_⟩
    change (trivR (invF z)).2 ∈ hS.source; rw [htr]; exact hS.map_target hz.2
  have hlinv : LeftInvOn invF proj src := fun q hq ↦ by
    have hsq : sqS1 (trivR q).2 = hS (trivR q).2 := hhS_eq hq.2
    have hun : unact (proj q) = hS (trivR q).2 := by
      change diagRayAct (a q.proj.1)⁻¹ ε (trivU (proj q)).2 = _
      rw [hproj_eq q hq, diagRayAct_comp (ha_ne _ hq.1.1.2) hε, inv_mul_cancel₀ (ha_ne _ hq.1.1.2),
        hε2, diagRayAct_one_one, hsq]
    have hli : hSinv (hS (trivR q).2) = (trivR q).2 := hS.left_inv hq.2
    have hpr : (trivR q).1 = q.proj := trivR.proj_toFun q hq.1.1.1
    change trivR.toOpenPartialHomeomorph.symm (q.proj, hSinv (unact (proj q))) = q
    rw [hun, hli, ← hpr]; exact trivR.left_inv hq.1.1.1
  have hrinv : RightInvOn invF proj tgt := fun z hz ↦ by
    have hq : invF z ∈ src := hmap_t hz
    have htr : trivR (invF z) = (z.proj, hSinv (unact z)) := trivR.right_inv ⟨⟨hz.1.1.2.1, mem_univ _⟩, mem_univ _⟩
    have hpr : (invF z).proj = z.proj := by
      have h := trivR.proj_toFun (invF z) hq.1.1.1; change (trivR (invF z)).1 = (invF z).proj at h
      rw [htr] at h; exact h.symm
    apply trivU.injOn (hmap_s hq).1.1.1 hz.1.1.1
    refine Prod.ext (by rw [trivU.proj_toFun _ (hmap_s hq).1.1.1, trivU.proj_toFun _ hz.1.1.1]; exact hpr) ?_
    change (trivU (proj (invF z))).2 = (trivU z).2; rw [hproj_eq _ hq, hpr, htr]
    have hsq : sqS1 (hSinv (unact z)) = unact z := by
      have h1 : sqS1 (hSinv (unact z)) = hS (hSinv (unact z)) := hhS_eq (hS.map_target hz.2)
      rw [h1]; exact hS.right_inv hz.2
    change diagRayAct (a z.proj.1) ε (sqS1 (hSinv (unact z))) = (trivU z).2
    rw [hsq]; dsimp only [unact]
    rw [diagRayAct_comp (inv_ne_zero (ha_ne _ hz.1.1.2)) hε, mul_inv_cancel₀ (ha_ne _ hz.1.1.2), hε2, diagRayAct_one_one]
  have hmd_to : ContMDiffOn I_UT I_UT ∞ proj src := fun q hq ↦ by
    let f₁ := chartAt (EuclideanSpace ℝ (Fin 1)) (trivR q).2
    let f₂ := chartAt (EuclideanSpace ℝ (Fin 1)) (trivU (proj q)).2
    let U : Set (CylSpinRayTotal X) := src ∩ (rayChart e cI f₁).source ∩ proj ⁻¹' (UnitTangentBundle2.utChart iW f₂).source
    have hUo : IsOpen U := by
      have hcont : ContinuousOn (fun q' ↦ (trivU (proj q')).2) src :=
        ((contMDiffOn_diagRayAct hε).continuousOn.comp
          ((ha_cont.comp (continuous_fst.comp (cylSpinRayCore X).continuous_proj).continuousOn fun _ h ↦ h.1.1.2).prodMk
            (boundingSpinCircle.continuous_proj.comp_continuousOn
              (continuous_snd.comp_continuousOn (trivR.continuousOn_toFun.mono fun _ h ↦ h.1.1.1))))
          fun q' hq' ↦ ⟨ha_ne _ hq'.1.1.2, mem_univ _⟩).congr hproj_eq
      rw [show U = (src ∩ (fun q' ↦ (trivU (proj q')).2) ⁻¹' f₂.source) ∩
          (src ∩ (fun q' ↦ (trivR q').2) ⁻¹' f₁.source) by
        ext q'; simp only [U, rayChart, rayRearrange, UnitTangentBundle2.utChart, mem_inter_iff, mem_preimage,
          OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source, Homeomorph.toOpenPartialHomeomorph_source,
          mem_univ, and_true]
        exact ⟨fun ⟨⟨h1, ⟨_, ⟨_, h2⟩⟩⟩, ⟨_, ⟨_, h3⟩⟩⟩ ↦ ⟨⟨h1, h3⟩, h1, h2⟩,
          fun ⟨⟨h1, h3⟩, _, h2⟩ ↦ ⟨⟨h1, ⟨⟨h1.1.1.2.1, trivial⟩, ⟨⟨h1.1.1.2.1, h1.1.2⟩, h2⟩⟩⟩,
            ⟨⟨h1.1.1.2.2, h1.1.2⟩, ⟨⟨h1.1.1.2.2, h1.1.2⟩, h3⟩⟩⟩⟩]
      exact (hcont.isOpen_inter_preimage hsrc_o f₂.open_source).inter
        ((continuous_snd.comp_continuousOn (trivR.continuousOn_toFun.mono fun _ h ↦ h.1.1.1)).isOpen_inter_preimage hsrc_o f₁.open_source)
    have hqU : q ∈ U :=
      ⟨⟨hq, ⟨⟨hq.1.1.1, ⟨⟨hq.1.1.2.1, hq.1.2⟩, mem_chart_source _ _⟩⟩, mem_univ _⟩⟩,
       ⟨⟨⟨hq.1.1.2.2, hq.1.2⟩, ⟨⟨hq.1.1.2.2, hq.1.2⟩, mem_chart_source _ _⟩⟩, mem_univ _⟩⟩
    have hmdU : ContMDiffOn I_UT I_UT ∞ proj U := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := proj) (e := rayChart e cI f₁)
        (e' := UnitTangentBundle2.utChart iW f₂)
        (rayChart_mem_maximalAtlas e cI (chart_mem_atlas _ _)) (utChart_mem_maximalAtlas iW (chart_mem_atlas _ _))
        (inter_subset_left.trans inter_subset_right) fun _ h ↦ h.2).mpr ?_
      let img := (rayChart e cI f₁).extend I_UT '' U
      have hrc : ∀ q' ∈ U, (e.1.symm.trans cM.1).source (e.1 q'.proj.1) ∧
          (I_UT (rayChart e cI f₁ q')).1.1 = e.1 q'.proj.1 ∧
          (I_UT (rayChart e cI f₁ q')).1.2 = f₁ (trivR q').2 ∧
          f₁.symm (f₁ (trivR q').2) = (trivR q').2 := fun q' hq' ↦
        ⟨⟨e.1.map_source hq'.1.1.1.1.2.1, by simp [e.1.left_inv hq'.1.1.1.1.2.1, hq'.1.1.1.1.2.2]⟩, rfl, rfl,
          f₁.left_inv hq'.1.2.1.2.2⟩
      have hM_cd : ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
          (e.1.symm.trans cM.1) p.1.1) img :=
        (contMDiffOn_iff_contDiffOn.mp (deriv1_chartTrans_contMDiff (X.orientAtlas_subset e.2)
          (IsManifold.subset_maximalAtlas cM.2))).comp (contDiff_fst.comp contDiff_fst).contDiffOn
          (by rintro _ ⟨q', hq', rfl⟩; exact (hrc q' hq').1)
      have hS_md : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
          (𝓡 1) ∞ (fun p ↦ diagRayAct (deriv1 (e.1.symm.trans cM.1) p.1.1) ε (sqS1 (f₁.symm p.1.2))) img :=
        (contMDiffOn_diagRayAct hε).comp
          ((contMDiffOn_iff_contDiffOn.mpr (ha_cd.comp (contDiff_fst.comp contDiff_fst).contDiffOn
            (by rintro _ ⟨q', hq', rfl⟩; exact (hrc q' hq').1))).prodMk
          (boundingSpinCircle.contMDiff_proj.comp_contMDiffOn
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).comp
              (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn
              (by rintro _ ⟨q', hq', rfl⟩; exact f₁.map_source hq'.1.2.1.2.2))))
          (by rintro _ ⟨q', hq', rfl⟩; exact ⟨ha_ne q'.proj.1 hq'.1.1.1.1.2, mem_univ _⟩)
      have hf₂_cd : ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
          f₂ (diagRayAct (deriv1 (e.1.symm.trans cM.1) p.1.1) ε (sqS1 (f₁.symm p.1.2)))) img :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).comp hS_md
          (by rintro _ ⟨q', hq', rfl⟩
              change diagRayAct (a q'.proj.1) ε (sqS1 (f₁.symm (f₁ (trivR q').2))) ∈ f₂.source
              rw [(hrc q' hq').2.2.2, ← hproj_eq q' hq'.1.1]; exact hq'.2.1.2.2))
      refine ((hM_cd.prodMk hf₂_cd).prodMk contDiff_snd.contDiffOn).congr ?_
      rintro _ ⟨q', hq', rfl⟩
      have hinv : ((rayChart e cI f₁).extend I_UT).symm (I_UT (rayChart e cI f₁ q')) = q' :=
        (rayChart e cI f₁).extend_left_inv (I := I_UT) hq'.1.2
      simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]
      change (((cM.1 q'.proj.1, f₂ (trivU (proj q')).2), (𝓡∂ 1) (cI.1 q'.proj.2))) =
        (((cM.1 (e.1.symm (e.1 q'.proj.1)), f₂ (diagRayAct (a q'.proj.1) ε (sqS1 (f₁.symm (f₁ (trivR q').2))))), (𝓡∂ 1) (cI.1 q'.proj.2)))
      rw [e.1.left_inv hq'.1.1.1.1.2.1, (hrc q' hq').2.2.2, hproj_eq q' hq'.1.1]
    exact (hmdU q hqU).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hUo.mem_nhds hqU))
  have hmd_inv : ContMDiffOn I_UT I_UT ∞ invF tgt := fun z hz ↦ by
    let f₁ := chartAt (EuclideanSpace ℝ (Fin 1)) (trivU z).2
    let f₂ := chartAt (EuclideanSpace ℝ (Fin 1)) (trivR (invF z)).2
    let U : Set (UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1)) :=
      tgt ∩ (UnitTangentBundle2.utChart iW f₁).source ∩ invF ⁻¹' (rayChart e cI f₂).source
    have hinv_cont : ContinuousOn (fun z' ↦ (trivR (invF z')).2) tgt :=
      ((show ContinuousOn hSinv hS.target from hS.contMDiffOn_invFun.continuousOn).comp
        (hunact_cont.mono fun _ h ↦ ⟨h.1.1.1, h.1.1.2⟩) fun _ h ↦ h.2).congr fun z' hz' ↦
          congrArg Prod.snd (trivR.right_inv ⟨⟨hz'.1.1.2.1, mem_univ _⟩, mem_univ _⟩)
    have hUo : IsOpen U := by
      rw [show U = (tgt ∩ (fun z' ↦ (trivR (invF z')).2) ⁻¹' f₂.source) ∩
          (tgt ∩ (fun z' ↦ (trivU z').2) ⁻¹' f₁.source) by
        ext z'; simp only [U, rayChart, rayRearrange, UnitTangentBundle2.utChart, mem_inter_iff, mem_preimage,
          OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source, Homeomorph.toOpenPartialHomeomorph_source,
          mem_univ, and_true]
        exact ⟨fun ⟨⟨h1, ⟨_, ⟨_, h2⟩⟩⟩, ⟨_, ⟨_, h3⟩⟩⟩ ↦ ⟨⟨h1, h3⟩, h1, h2⟩, fun ⟨⟨h1, h3⟩, _, h2⟩ ↦ by
          have hq' := hmap_t h1
          exact ⟨⟨h1, ⟨⟨h1.1.1.2.2, h1.1.2⟩, ⟨⟨h1.1.1.2.2, h1.1.2⟩, h2⟩⟩⟩,
            ⟨⟨hq'.1.1.2.1, trivial⟩, ⟨⟨hq'.1.1.2.1, hq'.1.2⟩, h3⟩⟩⟩⟩]
      exact (hinv_cont.isOpen_inter_preimage htgt_o f₂.open_source).inter
        ((continuous_snd.comp_continuousOn (trivU.continuousOn_toFun.mono fun _ h ↦ h.1.1.1)).isOpen_inter_preimage htgt_o f₁.open_source)
    have hzU : z ∈ U := by
      have hqz := hmap_t hz
      exact ⟨⟨hz, ⟨⟨hz.1.1.1, ⟨hz.1.1.1, mem_chart_source _ _⟩⟩, mem_univ _⟩⟩,
        ⟨⟨hqz.1.1.1, ⟨⟨hqz.1.1.2.1, hqz.1.2⟩, mem_chart_source _ _⟩⟩, mem_univ _⟩⟩
    have hmdU : ContMDiffOn I_UT I_UT ∞ invF U := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := invF) (e := UnitTangentBundle2.utChart iW f₁)
        (e' := rayChart e cI f₂)
        (utChart_mem_maximalAtlas iW (chart_mem_atlas _ _)) (rayChart_mem_maximalAtlas e cI (chart_mem_atlas _ _))
        (inter_subset_left.trans inter_subset_right) fun _ h ↦ h.2).mpr ?_
      let img := (UnitTangentBundle2.utChart iW f₁).extend I_UT '' U
      have hut : ∀ z' ∈ U, (cM.1.symm.trans e.1) (cM.1 z'.proj.1) = e.1 z'.proj.1 ∧
          f₁.symm (f₁ (trivU z').2) = (trivU z').2 := fun z' hz' ↦
        ⟨by change e.1 (cM.1.symm (cM.1 z'.proj.1)) = _; rw [cM.1.left_inv hz'.1.1.1.1.2.2],
          f₁.left_inv hz'.1.2.1.2.2⟩
      have hM_cd : ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
          (cM.1.symm.trans e.1) p.1.1) img :=
        (contMDiffOn_iff_contDiffOn.mp (deriv1_chartTrans_contMDiff (IsManifold.subset_maximalAtlas cM.2)
          (X.orientAtlas_subset e.2))).comp (contDiff_fst.comp contDiff_fst).contDiffOn
          (by rintro _ ⟨z', hz', rfl⟩
              exact ⟨cM.1.map_source hz'.1.1.1.1.2.2, by change cM.1.symm (cM.1 z'.proj.1) ∈ e.1.source; rw [cM.1.left_inv hz'.1.1.1.1.2.2]; exact hz'.1.1.1.1.2.1⟩)
      have hS_md : ContMDiffOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
          (𝓡 1) ∞ (fun p ↦ hSinv (diagRayAct (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) p.1.1))⁻¹ ε
            (f₁.symm p.1.2))) img :=
        hS.contMDiffOn_invFun.comp ((contMDiffOn_diagRayAct hε).comp
          ((contMDiffOn_iff_contDiffOn.mpr ((ha_cd.comp hM_cd (by
            rintro _ ⟨z', hz', rfl⟩; change (e.1.symm.trans cM.1).source ((cM.1.symm.trans e.1) (cM.1 z'.proj.1))
            rw [(hut z' hz').1]; exact ⟨e.1.map_source hz'.1.1.1.1.2.1, by simp [e.1.left_inv hz'.1.1.1.1.2.1, hz'.1.1.1.1.2.2]⟩)).inv
            (by rintro _ ⟨z', hz', rfl⟩; change deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) (cM.1 z'.proj.1)) ≠ 0
                rw [(hut z' hz').1]; exact ha_ne z'.proj.1 hz'.1.1.1.1.2))).prodMk
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).comp
            (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn
            (by rintro _ ⟨z', hz', rfl⟩; exact f₁.map_source hz'.1.2.1.2.2)))
          (by rintro _ ⟨z', hz', rfl⟩; change (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) (cM.1 z'.proj.1)))⁻¹ ≠ 0 ∧ _
              rw [(hut z' hz').1]; exact ⟨inv_ne_zero (ha_ne z'.proj.1 hz'.1.1.1.1.2), mem_univ _⟩))
          (by rintro _ ⟨z', hz', rfl⟩
              change diagRayAct (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) (cM.1 z'.proj.1)))⁻¹ ε (f₁.symm (f₁ (trivU z').2)) ∈ hS.target
              rw [(hut z' hz').1, (hut z' hz').2]; exact hz'.1.1.2)
      have hf₂_cd : ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
          f₂ (hSinv (diagRayAct (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) p.1.1))⁻¹ ε (f₁.symm p.1.2)))) img :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).comp hS_md
          (by rintro _ ⟨z', hz', rfl⟩
              change hSinv (diagRayAct (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) (cM.1 z'.proj.1)))⁻¹ ε (f₁.symm (f₁ (trivU z').2))) ∈ f₂.source
              rw [(hut z' hz').1, (hut z' hz').2]
              have htr : (trivR (invF z')).2 = hSinv (unact z') :=
                congrArg Prod.snd (trivR.right_inv ⟨⟨hz'.1.1.1.1.2.1, mem_univ _⟩, mem_univ _⟩)
              change hSinv (unact z') ∈ f₂.source; rw [← htr]; exact hz'.2.1.2.2))
      refine ((hM_cd.prodMk hf₂_cd).prodMk contDiff_snd.contDiffOn).congr ?_
      rintro _ ⟨z', hz', rfl⟩
      have hinv : ((UnitTangentBundle2.utChart iW f₁).extend I_UT).symm (I_UT (UnitTangentBundle2.utChart iW f₁ z')) = z' :=
        (UnitTangentBundle2.utChart iW f₁).extend_left_inv (I := I_UT) hz'.1.2
      simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]
      have htr : trivR (invF z') = (z'.proj, hSinv (unact z')) :=
        trivR.right_inv ⟨⟨hz'.1.1.1.1.2.1, mem_univ _⟩, mem_univ _⟩
      have hpr : (invF z').proj = z'.proj := by
        have h := trivR.proj_toFun (invF z') (hmap_t hz'.1.1).1.1.1; change (trivR (invF z')).1 = (invF z').proj at h
        rw [htr] at h; exact h.symm
      change (((e.1 (invF z').proj.1, f₂ (trivR (invF z')).2), (𝓡∂ 1) (cI.1 (invF z').proj.2))) =
        ((((cM.1.symm.trans e.1) (cM.1 z'.proj.1),
          f₂ (hSinv (diagRayAct (deriv1 (e.1.symm.trans cM.1) ((cM.1.symm.trans e.1) (cM.1 z'.proj.1)))⁻¹ ε (f₁.symm (f₁ (trivU z').2))))),
          (𝓡∂ 1) (cI.1 z'.proj.2)))
      rw [hpr, htr, (hut z' hz').1, (hut z' hz').2]
    exact (hmdU z hzU).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hUo.mem_nhds hzU))
  refine ⟨{
    toFun := proj, invFun := invF, source := src, target := tgt
    map_source' := hmap_s, map_target' := hmap_t, left_inv' := hlinv, right_inv' := hrinv
    open_source := hsrc_o, open_target := htgt_o
    contMDiffOn_toFun := hmd_to, contMDiffOn_invFun := hmd_inv },
    ⟨⟨⟨(cylSpinRayCore X).mem_baseSet_at q₀.proj,
      ⟨((cylSpinRayCore X).mem_baseSet_at q₀.proj).1, mem_chart_source _ q₀.proj.1⟩⟩,
      mem_chart_source _ q₀.proj.2⟩, hz₀hS⟩, fun _ _ ↦ rfl⟩

/-- The canonical fiberwise-connected double cover `CylSpinRay.toDoubleCover X` of
`UnitTangentBundle2 (X.M × [0, 1])`. -/
def toDoubleCover (X : OrientedSmoothManifold1.{u}) :
    SmoothDoubleCover.{u} I_UT (UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1)) where
  Total := CylSpinRayTotal X
  proj := proj
  deck := deck
  deck_deck q := by
    cases q with | mk p z => let z' : SmoothSphere 1 := z; change (⟨p, -(-z')⟩ : CylSpinRayTotal X) = ⟨p, z'⟩; simp
  deck_ne q h := by
    let z : SmoothSphere 1 := q.2
    have hz : (-z : SmoothSphere 1) = z := by
      simpa [deck] using congrArg (fun r : CylSpinRayTotal X ↦ (r.2 : SmoothSphere 1)) h
    exact boundingSpinCircle.deck_ne z hz
  proj_deck q := by
    cases q with | mk p z =>
      let z' : SmoothSphere 1 := z
      have hsq : sqS1 (-z') = sqS1 z' := boundingSpinCircle.proj_deck z'
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (by
        dsimp only [proj, deck]; rw [hsq]))
  proj_surjective := fun ⟨⟨x, r⟩, u⟩ ↦ by
    let u' : SmoothSphere 1 := u; let e₀ := (cylSpinRayCore X).indexAt (x, r)
    let c : ℝ := deriv1 (e₀.1.symm.trans (chartAt (EuclideanSpace ℝ (Fin 1)) x)) (e₀.1 x)
    let ε : ℝ := if (r : ℝ) < 1 then 1 else -1
    have hc : c ≠ 0 := deriv1_chartTrans_ne_zero (X.orientAtlas_subset e₀.2)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
      ⟨e₀.1.map_source ((cylSpinRayCore X).mem_baseSet_at (x, r)).1,
        by simp [e₀.1.left_inv ((cylSpinRayCore X).mem_baseSet_at (x, r)).1, mem_chart_source]⟩
    have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
    obtain ⟨z, hz⟩ := boundingSpinCircle.proj_surjective (diagRayAct c⁻¹ ε u')
    have hsq : sqS1 (z : SmoothSphere 1) = diagRayAct c⁻¹ ε u' := hz
    refine ⟨⟨(x, r), z⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    change diagRayAct c ε (sqS1 (z : SmoothSphere 1)) = u'
    rw [hsq, diagRayAct_comp (inv_ne_zero hc) hε, mul_inv_cancel₀ hc,
      show ε * ε = 1 by dsimp [ε]; split_ifs <;> norm_num, diagRayAct_one_one]
  fiber_two q₁ q₂ h := by
    have hp : (proj q₁).proj = (proj q₂).proj := congrArg Bundle.TotalSpace.proj h
    cases q₁ with | mk p₁ z₁ =>
    cases q₂ with | mk p₂ z₂ =>
    change p₁ = p₂ at hp; subst hp
    let z₁' : SmoothSphere 1 := z₁; let z₂' : SmoothSphere 1 := z₂
    let e₀ := (cylSpinRayCore X).indexAt p₁
    let c : ℝ := deriv1 (e₀.1.symm.trans (chartAt (EuclideanSpace ℝ (Fin 1)) p₁.1)) (e₀.1 p₁.1)
    let ε : ℝ := if (p₁.2 : ℝ) < 1 then 1 else -1
    have hc : c ≠ 0 := deriv1_chartTrans_ne_zero (X.orientAtlas_subset e₀.2)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ p₁.1))
      ⟨e₀.1.map_source ((cylSpinRayCore X).mem_baseSet_at p₁).1,
        by simp [e₀.1.left_inv ((cylSpinRayCore X).mem_baseSet_at p₁).1, mem_chart_source]⟩
    have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
    have hu : diagRayAct c ε (sqS1 z₁') = diagRayAct c ε (sqS1 z₂') :=
      congrArg (fun r : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) ↦ (r.2 : SmoothSphere 1)) h
    have hsq : sqS1 z₁' = sqS1 z₂' := by
      have h1 := congrArg (diagRayAct c⁻¹ ε) hu
      rw [diagRayAct_comp hc hε, diagRayAct_comp hc hε, inv_mul_cancel₀ hc,
        show ε * ε = 1 by dsimp [ε]; split_ifs <;> norm_num, diagRayAct_one_one, diagRayAct_one_one] at h1
      exact h1
    rcases boundingSpinCircle.fiber_two z₁' z₂' hsq with heq | heq
    · exact Or.inl (Bundle.TotalSpace.ext rfl (heq_of_eq (show z₂' = z₁' from heq)))
    · exact Or.inr (Bundle.TotalSpace.ext rfl (heq_of_eq (show z₂' = -z₁' from heq)))
  contMDiff_deck := contMDiff_deck X
  isLocalDiffeomorph_proj := isLocalDiffeomorph_proj X

lemma fiber_connected (X : OrientedSmoothManifold1.{u}) (p : X.M × Icc (0 : ℝ) 1) :
    IsConnected ((toDoubleCover X).proj ⁻¹' {z : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) | z.proj = p}) := by
  let ψ : SmoothSphere 1 → CylSpinRayTotal X := fun z ↦ ⟨p, z⟩
  have hψ : Continuous ψ := by
    let triv := (cylSpinRayCore X).localTriv ((cylSpinRayCore X).indexAt p)
    refine (triv.continuousOn_invFun.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨(cylSpinRayCore X).mem_baseSet_at p, mem_univ _⟩).congr fun z ↦ ?_
    have h1 : triv ⟨p, z⟩ = (p, z) := Prod.ext rfl
      ((cylSpinRayCore X).coordChange_self ((cylSpinRayCore X).indexAt p) p ((cylSpinRayCore X).mem_baseSet_at p) z)
    change triv.toOpenPartialHomeomorph.symm (p, z) = ⟨p, z⟩
    rw [← h1]; exact triv.left_inv ((cylSpinRayCore X).mem_baseSet_at p)
  have himg : Set.range ψ = (toDoubleCover X).proj ⁻¹' {z | z.proj = p} := by
    ext ⟨p', z⟩; exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun hp ↦ by cases (show p' = p from hp); exact ⟨z, rfl⟩⟩
  rw [← himg, ← Set.image_univ]; exact isConnected_univ.image ψ hψ.continuousOn

end CylSpinRay

/-- The product 2-dimensional spin structure on `X.M × [0, 1]` induced by `P : SpinStructure1 X.M`,
defined as `(π₁* P) ⊗ CylSpinRay.toDoubleCover X`. -/
def cylinderSpinStructure (X : OrientedSmoothManifold1.{u}) (P : SpinStructure1.{u} X.M) :
    SpinStructure2.{u} (X.M × Icc (0 : ℝ) 1) where
  toCover := (P.pullback (contMDiff_fst.comp UnitTangentBundle2.contMDiff_baseProj)).tensor
    (CylSpinRay.toDoubleCover X)
  fiber_connected p := by
    obtain ⟨a₀, ha₀⟩ := P.proj_surjective p.1
    let σ : ({z : UnitTangentBundle2 (X.M × Icc (0 : ℝ) 1) | z.proj = p} : Set _) →
        (P.pullback (contMDiff_fst.comp UnitTangentBundle2.contMDiff_baseProj)).Total :=
      fun z ↦ ⟨(z.1, a₀), by change z.1.proj.1 = P.proj a₀; rw [z.2, ha₀]⟩
    exact SmoothDoubleCover.tensor_fiber_connected_of_section_left _ _ σ
      (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _) (fun _ ↦ rfl)
      (CylSpinRay.fiber_connected X p)

private lemma diagRayAct_vert (c ε s : ℝ) (hs : s ≠ 0) :
    diagRayAct c ε (normalizeR2 (WithLp.toLp 2 ![0, s])) = normalizeR2 (WithLp.toLp 2 ![0, ε * s]) := by
  have hv : (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦
    hs (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0)
  unfold diagRayAct; rw [normalizeR2_of_ne_zero hv]
  have heq : WithLp.toLp 2 ![c * (‖(WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
      WithLp.toLp 2 ![0, s]) 0, ε * (‖(WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
      WithLp.toLp 2 ![0, s]) 1] =
      ‖(WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • WithLp.toLp 2 ![0, ε * s] := by
    ext i; fin_cases i <;> [simp; (simp; ring)]
  rw [heq]; by_cases hεs : (WithLp.toLp 2 ![0, ε * s] : EuclideanSpace ℝ (Fin 2)) = 0
  · simp [hεs]
  · exact normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) hεs

private lemma cylCollar_normal_eq (X : OrientedSmoothManifold1.{u}) (isRight : Bool) {s : ℝ} (hs : s ≠ 0) (x : X.M) :
    let c := if isRight then cylRightCollar (𝓡 1) ∞ X.M else cylLeftCollar (𝓡 1) ∞ X.M
    collarNormalSection c s x = ⟨c.bdy x, normalizeR2 (WithLp.toLp 2 ![0, (2⁻¹ : ℝ) * s])⟩ := by
  classical
  intro c
  have hfd : mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0) = prodMapDiag 1 (2⁻¹) := by
    have hcongr : writtenInExtChartAt J2 J2 (x, (0 : EuclideanHalfSpace 1)) (c.extendVal (c.bdy x)) =ᶠ[𝓝[range J2]
        J2 (chartAt (EuclideanSpace ℝ (Fin 1)) x x, (0 : EuclideanHalfSpace 1))]
        fun p : E2 ↦ ((1 : ℝ) • p.1, (2⁻¹ : ℝ) • p.2) := by
      have hO : IsOpen {p : E2 | p.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).target ∧ p.2 0 < 1} :=
        ((chartAt (EuclideanSpace ℝ (Fin 1)) x).open_target.preimage continuous_fst).inter
          (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd) continuous_const)
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds ⟨mem_chart_target _ x, by norm_num⟩)] with p ⟨hp_rg, hp1, hp2⟩
      obtain ⟨hpr1, hpr2, _⟩ := J2_symm_eq_of_mem_range hp_rg
      have hpm : ((chartAt _ x).symm p.1, (J2.symm p).2) ∈ collarDomain X.M := by change (J2.symm p).2.1 0 < 1; rwa [hpr2]
      have hsymm : ((chartAt H2 (x, (0 : EuclideanHalfSpace 1))).extend J2).symm p =
          ((chartAt _ x).symm p.1, (J2.symm p).2) := Prod.ext (congrArg (chartAt _ x).symm hpr1) rfl
      cases isRight <;>
      · simp only [c, Bool.false_eq_true, ↓reduceIte, writtenInExtChartAt, extChartAt, comp_apply, OpenPartialHomeomorph.extend_coe]
        rw [hsymm, BoundaryCollar.extendVal_of_lt _ _ hpm, BoundaryCollar.extendVal_of_lt _ _ (mem_collarDomain_zero x)]
        refine Prod.ext (by change (chartAt _ x) ((chartAt _ x).symm p.1) = 1 • p.1; rw [(chartAt _ x).right_inv hp1, one_smul]) ?_
        ext i; rw [Subsingleton.elim i 0]
        first
        | (change (chartAt (EuclideanHalfSpace 1) ((cylLeftCollar (𝓡 1) ∞ X.M).bdy x).2 ((cylLeftCollar (𝓡 1) ∞ X.M).val ⟨_, hpm⟩).2).1 0 = 2⁻¹ * p.2 0
           rw [show chartAt (EuclideanHalfSpace 1) ((cylLeftCollar (𝓡 1) ∞ X.M).bdy x).2 = IccLeftChart (0 : ℝ) 1 by
             rw [cylLeftCollar_bdy]; exact Icc_chartedSpaceChartAt_of_le_top (by norm_num)]
           change (J2.symm p).2.1 0 / 2 - 0 = 2⁻¹ * p.2 0; rw [hpr2]; ring)
        | (change (chartAt (EuclideanHalfSpace 1) ((cylRightCollar (𝓡 1) ∞ X.M).bdy x).2 ((cylRightCollar (𝓡 1) ∞ X.M).val ⟨_, hpm⟩).2).1 0 = 2⁻¹ * p.2 0
           rw [show chartAt (EuclideanHalfSpace 1) ((cylRightCollar (𝓡 1) ∞ X.M).bdy x).2 = IccRightChart (0 : ℝ) 1 by
             rw [cylRightCollar_bdy]; exact Icc_chartedSpaceChartAt_of_top_le (by norm_num)]
           change 1 - (1 - (J2.symm p).2.1 0 / 2) = 2⁻¹ * p.2 0; rw [hpr2]; ring)
    have hmd : MDifferentiableAt J2 J2 (c.extendVal (c.bdy x)) (x, 0) :=
      ((c.contMDiffOn_extendVal (c.bdy x)).contMDiffAt
        ((isOpen_collarDomain X.M).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
    change (if MDifferentiableAt J2 J2 (c.extendVal (c.bdy x)) (x, 0) then
      fderivWithin ℝ (writtenInExtChartAt J2 J2 (x, (0 : EuclideanHalfSpace 1)) (c.extendVal (c.bdy x)))
        (range J2) (J2 (chartAt (EuclideanSpace ℝ (Fin 1)) x x, (0 : EuclideanHalfSpace 1))) else 0) = prodMapDiag 1 (2⁻¹)
    rw [if_pos hmd]
    exact fderivWithin_J2_prod_diag (mem_range_self _) (hasFDerivAt_smul_fin1 1 _) (hasFDerivAt_smul_fin1 (2⁻¹) _) hcongr
  change (⟨c.bdy x, actUnit (mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0))
    (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))⟩ : UnitTangentBundle2 _) = _
  rw [hfd, actUnit_prodMapDiag]
  have he2 : e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = WithLp.toLp 2 ![0, s] := by
    ext i; fin_cases i <;> [ (change (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0; simp); (change (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = s; simp) ]
  rw [he2, diagRayAct_vert 1 (2⁻¹) s hs]

private def cylSpinConstantSection (X : OrientedSmoothManifold1.{u}) (r : Icc (0 : ℝ) 1) (z₀ : SmoothSphere 1)
    (hfix : ∀ a : ℝ, 0 < a → spinScale a z₀ = z₀) :
    { σ : X.M → CylSpinRayTotal X // Continuous σ ∧ ∀ x, σ x = ⟨(x, r), z₀⟩ } := by
  let σ : X.M → CylSpinRayTotal X := fun x ↦ ⟨(x, r), z₀⟩
  have hcont : Continuous σ := by
    rw [continuous_iff_continuousAt]; intro x₀
    obtain ⟨e, he, hx₀⟩ := X.orientAtlas_cover x₀
    let triv := (cylSpinRayCore X).localTriv ⟨e, he⟩
    have h1 : ContinuousAt (fun x : X.M ↦ triv.toOpenPartialHomeomorph.symm ((x, r), z₀)) x₀ :=
      (triv.continuousOn_invFun.continuousAt (triv.open_target.mem_nhds ⟨⟨hx₀, mem_univ _⟩, mem_univ _⟩)).comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
    refine h1.congr ?_
    filter_upwards [e.open_source.mem_nhds hx₀] with x hx
    have hx0 : x ∈ ((cylSpinRayCore X).indexAt (x, r)).1.source := ((cylSpinRayCore X).mem_baseSet_at (x, r)).1
    have htr : triv (σ x) = ((x, r), z₀) := Prod.ext rfl (hfix _ (X.orientAtlas_pos _
      ((cylSpinRayCore X).indexAt (x, r)).2 e he _
      ⟨((cylSpinRayCore X).indexAt (x, r)).1.map_source hx0,
        by change ((cylSpinRayCore X).indexAt (x, r)).1.symm (((cylSpinRayCore X).indexAt (x, r)).1 x) ∈ e.source
           rw [((cylSpinRayCore X).indexAt (x, r)).1.left_inv hx0]; exact hx⟩))
    rw [← htr]; exact triv.left_inv ⟨hx, mem_univ _⟩
  exact ⟨σ, hcont, fun _ ↦ rfl⟩

private def cylinderSpinStructure_restrict_iso_aux (X : OrientedSmoothManifold1.{u}) (P : SpinStructure1.{u} X.M)
    (isRight sPos : Bool) :
    let c := if isRight then cylRightCollar (𝓡 1) ∞ X.M else cylLeftCollar (𝓡 1) ∞ X.M
    let s : ℝ := if sPos then 1 else -1
    SpinStructure1Iso ((cylinderSpinStructure X P).toCover.pullback
      (contMDiff_collarNormalSection c (show s ≠ 0 by dsimp [s]; cases sPos <;> norm_num))) P := by
  intro c s
  have hs0 : s ≠ 0 := by dsimp [s]; cases sPos <;> norm_num
  let r : Icc (0 : ℝ) 1 := if isRight then ⊤ else ⊥
  let z₀ : SmoothSphere 1 := if xor isRight sPos then spinInwardPt else spinOutwardPt
  have hfix : ∀ a : ℝ, 0 < a → spinScale a z₀ = z₀ := fun a ha ↦ by
    dsimp [z₀]; split_ifs <;> [exact spinScale_inward ha; exact spinScale_outward ha]
  obtain ⟨σ, hσ_cont, hσ_eq⟩ := cylSpinConstantSection X r z₀ hfix
  have hσ_proj : ∀ x : X.M, (CylSpinRay.toDoubleCover X).proj (σ x) = collarNormalSection c s x := fun x ↦ by
    rw [hσ_eq x, cylCollar_normal_eq X isRight hs0 x]
    have hbdy : c.bdy x = (x, r) := by cases isRight <;> simp [c, r, cylLeftCollar_bdy, cylRightCollar_bdy]
    rw [hbdy]; change (⟨(x, r), diagRayAct _ (if (r : ℝ) < 1 then 1 else -1) (sqS1 z₀)⟩ : UnitTangentBundle2 _) = _
    congr 1
    have hhalf : normalizeR2 (WithLp.toLp 2 ![0, (2⁻¹ : ℝ) * s]) = normalizeR2 (WithLp.toLp 2 ![0, s]) := by
      rw [show (WithLp.toLp 2 ![0, (2⁻¹ : ℝ) * s] : EuclideanSpace ℝ (Fin 2)) = (2⁻¹ : ℝ) • WithLp.toLp 2 ![0, s] by
        ext i; fin_cases i <;> simp]
      exact normalizeR2_smul_pos (by norm_num) (fun h0 ↦ by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0; cases sPos <;> norm_num [s] at this)
    rw [hhalf]; cases isRight <;> cases sPos <;>
      first | (simp [r, s, z₀, sqS1_spinOutwardPt, diagRayAct_vert _ 1 (-1) (by norm_num)]; rfl)
            | (simp [r, s, z₀, sqS1_spinInwardPt, diagRayAct_vert _ 1 1 one_ne_zero]; rfl)
            | (simp [r, s, z₀, sqS1_spinInwardPt, diagRayAct_vert _ (-1) 1 one_ne_zero]; rfl)
            | (simp [r, s, z₀, sqS1_spinOutwardPt, diagRayAct_vert _ (-1) (-1) (by norm_num)]; rfl)
  let P1 := P.pullback (contMDiff_fst.comp (UnitTangentBundle2.contMDiff_baseProj (W := X.M × Icc (0 : ℝ) 1)))
  exact SmoothDoubleCover.isoTrans
    (SmoothDoubleCover.isoSymm (SmoothDoubleCover.tensor_pullback_iso_left_of_section
      P1 (CylSpinRay.toDoubleCover X) (contMDiff_collarNormalSection c hs0) σ hσ_cont hσ_proj))
    (SmoothDoubleCover.isoOfContinuousMap (fun p ↦ p.1.2.1.2)
      (continuous_snd.comp ((continuous_subtype_val : Continuous (fun q : P1.Total ↦ q.1)).comp
        (continuous_snd.comp (continuous_subtype_val : Continuous (fun p : (P1.pullback (contMDiff_collarNormalSection c hs0)).Total ↦ p.1)))))
      (fun p ↦ by
        have hEq1 : collarNormalSection c s p.1.1 = p.1.2.1.1 := p.2
        have hEq2 : p.1.2.1.1.proj.1 = P.proj p.1.2.1.2 := p.1.2.2
        rw [← hEq2, ← hEq1]; change (c.bdy p.1.1).1 = p.1.1
        cases isRight <;> [simp [c, cylLeftCollar_bdy]; simp [c, cylRightCollar_bdy]])
      (fun _ ↦ rfl))

/-- Restricting `cylinderSpinStructure X P` to `cylLeftCollar` recovers `P`. -/
def cylinderSpinStructure_restrictLeft_iso (X : OrientedSmoothManifold1.{u}) (P : SpinStructure1.{u} X.M) :
    SpinStructure1Iso ((cylinderSpinStructure X P).restrictLeft (cylLeftCollar (𝓡 1) ∞ X.M)) P :=
  cylinderSpinStructure_restrict_iso_aux X P false false

/-- Restricting `cylinderSpinStructure X P` to `cylRightCollar` (inward normal) recovers `P`. -/
def cylinderSpinStructure_restrictRight_iso (X : OrientedSmoothManifold1.{u}) (P : SpinStructure1.{u} X.M) :
    SpinStructure1Iso ((cylinderSpinStructure X P).restrictRight (cylRightCollar (𝓡 1) ∞ X.M)) P :=
  cylinderSpinStructure_restrict_iso_aux X P true true

/-- Restricting `cylinderSpinStructure X P` to `cylRightCollar` as a left collar (outward normal) recovers `P`. -/
def cylinderSpinStructure_restrictLeft_rightCollar_iso (X : OrientedSmoothManifold1.{u}) (P : SpinStructure1.{u} X.M) :
    SpinStructure1Iso ((cylinderSpinStructure X P).restrictLeft (cylRightCollar (𝓡 1) ∞ X.M)) P :=
  cylinderSpinStructure_restrict_iso_aux X P true false

end SymmetryPhysics.Topology.GeometricBordism
