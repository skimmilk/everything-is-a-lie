/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismCutBdy
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDoubleNull

/-!
# Cut-and-Paste Relation and Collar Independence for Glued Bordism Classes

Completes the smoothness of the inverse boundary map to construct
`cutBdyDiffeo : ((P ∪_N Q) ⊕ (Q ∪_N R)) ⊕ (P ∪_N R) ≃ₘ^∞ ∂(CutSpace cP cQ cR)`, and deduces:

1. `glued_add_glued_eq_glued`: in `UnorientedBordismGroup (d + 1) X`,
   `[P ∪_N Q] + [Q ∪_N R] = [P ∪_N R]`.
2. `glued_collar_indep`: the bordism class `[P ∪_N Q]` is independent of the choice of boundary
   collars `cP, cQ` (depending only on their boundary identifications `cP.bdy, cQ.bdy`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section CutAndPaste

variable {d : ℕ} {N P Q R : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  [TopologicalSpace Q] [T2Space Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
  [TopologicalSpace R] [T2Space R] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) R] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ R]
  (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q) (cR : BoundaryCollar (𝓡 d) ∞ N R)
  (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
  (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
  (hR : Set.range cR.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary R)

/-! ### 1. Smoothness of `cutToBdy` / `cutFromBdy` and `cutBdyDiffeo` -/

private lemma contMDiffAt_fromCore {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    {c₁ : BoundaryCollar (𝓡 d) ∞ N M₁} {c₂ : BoundaryCollar (𝓡 d) ∞ N M₂}
    {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₁} {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₂}
    (U : Opens (((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)))
    (hU : ∀ q : U, q.1.1 ∈ (cutStarData cP cQ cR hP hQ hR).coreOpen)
    (emb : EmptyBdyClosed d (fullGluingData c₁ c₂ h₁ h₂).GluedManifold (boundary_fullGluingData c₁ c₂ h₁ h₂) → CutBdySum cP cQ cR hP hQ hR)
    (hemb : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ emb) (κ : ℝ × ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hκ_mem : ∀ q : U, κ ((cutStarData cP cQ cR hP hQ hR).openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).snd.1 ∈ Ioo 0 2)
    (hEq : ∀ q : U, cutFromBdy cP cQ cR hP hQ hR q.1 = emb ⟨(fullGluingData c₁ c₂ h₁ h₂).seamInvFun
      ((cutStarData cP cQ cR hP hQ hR).openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).fst
      (((cutStarData cP cQ cR hP hQ hR).openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).fst,
        mkHalfClamped (κ ((cutStarData cP cQ cR hP hQ hR).openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).snd.1))⟩)
    {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)} (hw : w ∈ U) :
    ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (cutFromBdy cP cQ cR hP hQ hR) w := by
  let D := cutStarData cP cQ cR hP hQ hR; let G := fullGluingData c₁ c₂ h₁ h₂
  let x₀ := (D.openEmbedCoreDiffeo.symm ⟨w.1, hU ⟨w, hw⟩⟩).fst
  have hCore : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod ((𝓡 1).prod (𝓡∂ 1))) ∞ (fun q : U ↦
      ((D.openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).fst, (D.openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).snd)) :=
    (CutCore.contMDiff_toProd (d := d) (N := N)).comp (D.openEmbedCoreDiffeo.symm.contMDiff.comp
      ((BoundaryCollar.contMDiff_opens_iff (f := fun q : U ↦ (⟨q.1.1, hU q⟩ : D.coreOpen))).mpr
        (contMDiff_boundary_val.comp contMDiff_subtype_val)))
  have hκ_cd : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ κ (D.openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).snd.1) :=
    hκ.contMDiff.comp (TJunction2D.contMDiff_val.comp (contMDiff_snd.comp hCore))
  let gSeam : U → seamOpen N := fun q ↦ ⟨((D.openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).fst,
    mkHalfClamped (κ (D.openEmbedCoreDiffeo.symm ⟨q.1.1, hU q⟩).snd.1)), by
    change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left (hκ_mem q).1.le]; exact hκ_mem q⟩
  have hgSeam : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ gSeam :=
    (BoundaryCollar.contMDiff_opens_iff).mpr ((contMDiff_fst.comp hCore).prodMk
      (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped hκ_cd.contMDiffOn fun q _ ↦ (hκ_mem q).1.le)))
  exact (contMDiffAt_subtype_iff (U := U) (f := cutFromBdy cP cQ cR hP hQ hR) (x := ⟨w, hw⟩)).mp
    ((hemb.comp (EmptyBdyClosed.contMDiff_to_iff.mpr (contMDiff_subtype_val.comp ((seamDiffeo G x₀).symm.contMDiff.comp hgSeam)))).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (hEq q).trans (congrArg (fun z ↦ emb ⟨z⟩) (seamInvFun_indep G _ x₀ _ (gSeam q).2))))

private lemma contMDiffAt_fromArm {M M₁ M₂ : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (i : Fin 3) (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (c₁ : BoundaryCollar (𝓡 d) ∞ N M₁) (c₂ : BoundaryCollar (𝓡 d) ∞ N M₂)
    (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₁) (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₂)
    (armD : Diffeomorph ((𝓡 (d + 1)).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) (CutArm c hM) ((cutStarData cP cQ cR hP hQ hR).armOpen i) ∞)
    {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)}
    (hi : w.1 ∈ (cutStarData cP cQ cR hP hQ hR).armOpen i)
    (t₀ : Icc (0 : ℝ) 1) (ht₀ : (armD.symm ⟨w.1, hi⟩).2 = t₀) (hfar : (armD.symm ⟨w.1, hi⟩).1.val.1 ∈ collarFarOpen c)
    (toG : complOpen c → (fullGluingData c₁ c₂ h₁ h₂).GluedManifold)
    (htoG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ toG)
    (emb : EmptyBdyClosed d (fullGluingData c₁ c₂ h₁ h₂).GluedManifold (boundary_fullGluingData c₁ c₂ h₁ h₂) → CutBdySum cP cQ cR hP hQ hR)
    (hemb : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ emb)
    (hEq : ∀ p : complOpen c, p.1 ∈ collarFarOpen c → ∀ hb, cutFromBdy cP cQ cR hP hQ hR ⟨(armD (⟨p⟩, t₀)).1, hb⟩ = emb ⟨toG p⟩) :
    ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (cutFromBdy cP cQ cR hP hQ hR) w := by
  let D := cutStarData cP cQ cR hP hQ hR; let B := ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)
  let U : Opens B := ⟨{q | ∃ h : q.1 ∈ D.armOpen i, (armD.symm ⟨q.1, h⟩).1.val.1 ∈ collarFarOpen c ∧ |(armD.symm ⟨q.1, h⟩).2.1 - t₀.1| < 1 / 2}, by
    let V0 : Opens B := ⟨{q : B | q.1 ∈ D.armOpen i}, (D.armOpen i).isOpen.preimage continuous_subtype_val⟩
    have hA_cont : Continuous (fun q : V0 ↦ armD.symm ⟨q.1.1, q.2⟩) :=
      armD.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hEqU : {q : B | ∃ h : q.1 ∈ D.armOpen i, (armD.symm ⟨q.1, h⟩).1.val.1 ∈ collarFarOpen c ∧ |(armD.symm ⟨q.1, h⟩).2.1 - t₀.1| < 1 / 2} =
        Subtype.val '' ((fun q : V0 ↦ armD.symm ⟨q.1.1, q.2⟩) ⁻¹' {a : CutArm c hM | a.1.val.1 ∈ collarFarOpen c ∧ |a.2.1 - t₀.1| < 1 / 2}) := by
      ext q; exact ⟨fun ⟨h, h1', h2'⟩ ↦ ⟨⟨q, h⟩, ⟨h1', h2'⟩, rfl⟩, fun ⟨⟨_, h⟩, ⟨h1', h2'⟩, hq⟩ ↦ hq ▸ ⟨h, h1', h2'⟩⟩
    rw [hEqU]; exact V0.isOpen.isOpenMap_subtype_val _
      ((((collarFarOpen c).isOpen.preimage (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))).inter
        (isOpen_Iio.preimage ((continuous_subtype_val.comp continuous_snd).sub continuous_const |>.abs))).preimage hA_cont)⟩
  have hwU : w ∈ U := ⟨hi, hfar, by rw [ht₀, sub_self, abs_zero]; norm_num⟩
  have hArmIn : ContMDiff (𝓡 (d + 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (fun q : U ↦ (⟨q.1.1, q.2.1⟩ : D.armOpen i)) :=
    (BoundaryCollar.contMDiff_opens_iff (f := fun q : U ↦ (⟨q.1.1, q.2.1⟩ : D.armOpen i))).mpr (contMDiff_boundary_val.comp contMDiff_subtype_val)
  have hP_cd : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : U ↦ (armD.symm ⟨q.1.1, q.2.1⟩).1.val) :=
    (EmptyBdyClosed.contMDiff_from_iff.mpr contMDiff_id).comp (contMDiff_fst.comp (armD.symm.contMDiff.comp hArmIn))
  have hMain : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (fun q : U ↦ emb ⟨toG (armD.symm ⟨q.1.1, q.2.1⟩).1.val⟩) :=
    hemb.comp (EmptyBdyClosed.contMDiff_to_iff.mpr (htoG.comp hP_cd))
  refine (contMDiffAt_subtype_iff (U := U) (f := cutFromBdy cP cQ cR hP hQ hR) (x := ⟨w, hwU⟩)).mp
    (hMain.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_))
  have hwA : (armD (armD.symm ⟨w.1, hi⟩)).1 = w.1 := congrArg Subtype.val (armD.apply_symm_apply ⟨w.1, hi⟩)
  have ht01 : t₀.1 = 0 ∨ t₀.1 = 1 := by
    rw [← ht₀]; exact (mem_boundary_cutArm_iff (c := c) (hM := hM) _).mp
      ((armD.preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (armD (armD.symm ⟨w.1, hi⟩)).1 ∈ _ by rw [hwA]; exact w.2)))
  have hqA : (armD (armD.symm ⟨q.1.1, q.2.1⟩)).1 = q.1.1 := congrArg Subtype.val (armD.apply_symm_apply ⟨q.1.1, q.2.1⟩)
  have hq01 : (armD.symm ⟨q.1.1, q.2.1⟩).2.1 = 0 ∨ (armD.symm ⟨q.1.1, q.2.1⟩).2.1 = 1 :=
    (mem_boundary_cutArm_iff (c := c) (hM := hM) _).mp
      ((armD.preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (armD (armD.symm ⟨q.1.1, q.2.1⟩)).1 ∈ _ by rw [hqA]; exact q.1.2)))
  have hdist : |(armD.symm ⟨q.1.1, q.2.1⟩).2.1 - t₀.1| < 1 / 2 := q.2.2.2
  have hqt : (armD.symm ⟨q.1.1, q.2.1⟩).2 = t₀ := Subtype.ext (by rcases ht01 with h | h <;> rcases hq01 with h' | h' <;> rw [h, h'] at hdist ⊢ <;> first | rfl | (exfalso; norm_num at hdist))
  have hqVal : (armD (⟨(armD.symm ⟨q.1.1, q.2.1⟩).1.val⟩, t₀)).1 = q.1.1 := by
    have : (⟨(armD.symm ⟨q.1.1, q.2.1⟩).1.val⟩, t₀) = armD.symm ⟨q.1.1, q.2.1⟩ := Prod.ext rfl hqt.symm
    rw [this]; exact hqA
  have hqSub : q.1 = ⟨(armD (⟨(armD.symm ⟨q.1.1, q.2.1⟩).1.val⟩, t₀)).1, by rw [hqVal]; exact q.1.2⟩ := Subtype.ext hqVal.symm
  exact (congrArg (cutFromBdy cP cQ cR hP hQ hR) hqSub).trans (hEq _ q.2.2.1 _)

private lemma contMDiff_cutToBdy :
    ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (cutToBdy cP cQ cR hP hQ hR) := by
  rw [contMDiff_mk_boundary]
  have hEq : Subtype.val ∘ cutToBdy cP cQ cR hP hQ hR =
      Sum.elim (Sum.elim (fun z ↦ (bdySpecPQ cP cQ cR hP hQ hR).toCut z.val)
        (fun z ↦ (bdySpecQR cP cQ cR hP hQ hR).toCut z.val)) (fun z ↦ (bdySpecPR cP cQ cR hP hQ hR).toCut z.val) := by
    ext ((z | z) | z) <;> rfl
  rw [hEq]
  exact ((EmptyBdyClosed.contMDiff_from_iff.mpr (bdySpecPQ cP cQ cR hP hQ hR).contMDiff_toCut).sumElim
    (EmptyBdyClosed.contMDiff_from_iff.mpr (bdySpecQR cP cQ cR hP hQ hR).contMDiff_toCut)).sumElim
    (EmptyBdyClosed.contMDiff_from_iff.mpr (bdySpecPR cP cQ cR hP hQ hR).contMDiff_toCut)

private lemma contMDiff_cutFromBdy :
    ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (cutFromBdy cP cQ cR hP hQ hR) := fun w ↦ by
  let D := cutStarData cP cQ cR hP hQ hR; let B := ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)
  let DPQ := fullGluingData cP cQ hP hQ; let DQR := fullGluingData cQ cR hQ hR; let DPR := fullGluingData cP cR hP hR
  have hBdyCore : ∀ {q : B} (hq : q.1 ∈ D.coreOpen), (D.openEmbedCoreDiffeo.symm ⟨q.1, hq⟩).snd ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D :=
    fun {q} hq ↦ (CutCore.mem_boundary_iff (d := d) (N := N) _).mp ((D.openEmbedCoreDiffeo.preimage_boundary (by simp)).subset
      (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedCoreDiffeo (D.openEmbedCoreDiffeo.symm ⟨q.1, hq⟩)).1 ∈ _ by rw [congrArg Subtype.val (D.openEmbedCoreDiffeo.apply_symm_apply ⟨q.1, hq⟩)]; exact q.2)))
  by_cases hc : w.1 ∈ D.coreOpen
  · set p := D.openEmbedCoreDiffeo.symm ⟨w.1, hc⟩
    have hpb := hBdyCore hc
    have hOpenC : ∀ (S : Set (ℝ × ℝ)), IsOpen S → IsOpen {q : B | ∃ h : q.1 ∈ D.coreOpen, (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1 ∈ S} := fun S hS ↦ by
      have hCore_c : Continuous (fun q : (⟨{q : B | q.1 ∈ D.coreOpen}, D.coreOpen.isOpen.preimage continuous_subtype_val⟩ : Opens B) ↦ (D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2⟩).snd.1) :=
        continuous_subtype_val.comp (continuous_snd.comp (CutCore.contMDiff_toProd.continuous.comp
          (D.openEmbedCoreDiffeo.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))))
      rw [show {q : B | ∃ h : q.1 ∈ D.coreOpen, (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1 ∈ S} =
          Subtype.val '' ((fun q : (⟨{q : B | q.1 ∈ D.coreOpen}, D.coreOpen.isOpen.preimage continuous_subtype_val⟩ : Opens B) ↦ (D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2⟩).snd.1) ⁻¹' S) by
        ext q; exact ⟨fun ⟨h, hs⟩ ↦ ⟨⟨q, h⟩, hs, rfl⟩, fun ⟨⟨_, h⟩, hs, hq⟩ ↦ hq ▸ ⟨h, hs⟩⟩]
      exact (D.coreOpen.isOpen.preimage continuous_subtype_val).isOpenMap_subtype_val _ (hS.preimage hCore_c)
    by_cases hy0 : p.snd.1.2 = 0
    · let U : Opens B := ⟨{q | ∃ h : q.1 ∈ D.coreOpen, (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1.2 < tjL / 2}, hOpenC _ (isOpen_Iio.preimage continuous_snd)⟩
      refine contMDiffAt_fromCore cP cQ cR hP hQ hR U (fun q ↦ q.2.1) Sum.inr ContMDiff.inr (fun v ↦ doubleKappa (-v.1)) (contDiff_doubleKappa.comp contDiff_fst.neg)
        (fun q ↦ doubleKappa_mapsTo ⟨by linarith [(D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2.1⟩).snd.2.1.2, two_mul_tjL],
          by linarith [(D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2.1⟩).snd.2.1.1, two_mul_tjL]⟩) (fun q ↦ ?_) ⟨hc, by change p.snd.1.2 < tjL / 2; linarith [tjL_pos]⟩
      unfold cutFromBdy; rw [dif_pos q.2.1]
      have hqb := hBdyCore q.2.1
      have hqy : (D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2.1⟩).snd.1.2 = 0 := by
        by_contra hne; rcases lt_or_ge (D.openEmbedCoreDiffeo.symm ⟨q.1.1, q.2.1⟩).snd.1.1 0 with hl | hr
        · linarith [(tjBdy_side_bounds hqb hne).1 hl |>.2.1, q.2.2, tjL_pos]
        · linarith [(tjBdy_side_bounds hqb hne).2 hr |>.2.1, q.2.2, tjL_pos]
      rw [if_pos hqy]
    · by_cases hx0 : p.snd.1.1 < 0
      · let U : Opens B := ⟨{q | ∃ h : q.1 ∈ D.coreOpen, (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1.1 < 0 ∧ tjL / 2 < (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1.2},
          hOpenC _ ((isOpen_Iio.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd))⟩
        refine contMDiffAt_fromCore cP cQ cR hP hQ hR U (fun q ↦ q.2.1) (Sum.inl ∘ Sum.inl) (ContMDiff.inl.comp ContMDiff.inl) (fun v ↦ sideKappa (-v.1 - v.2))
          (contDiff_sideKappa.comp (contDiff_fst.neg.sub contDiff_snd)) (fun q ↦ ?_) (fun q ↦ ?_) ⟨hc, hx0, by linarith [(tjBdy_side_bounds hpb hy0).1 hx0 |>.2.1, tjL_pos]⟩
        · exact sideKappa_mapsTo ((tjBdy_side_bounds (hBdyCore q.2.1) (by linarith [q.2.2.2, tjL_pos])).1 q.2.2.1).2.2.1
        · unfold cutFromBdy; rw [dif_pos q.2.1, if_neg (by linarith [q.2.2.2, tjL_pos]), if_pos q.2.2.1]; rfl
      · let U : Opens B := ⟨{q | ∃ h : q.1 ∈ D.coreOpen, 0 < (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1.1 ∧ tjL / 2 < (D.openEmbedCoreDiffeo.symm ⟨q.1, h⟩).snd.1.2},
          hOpenC _ ((isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd))⟩
        refine contMDiffAt_fromCore cP cQ cR hP hQ hR U (fun q ↦ q.2.1) (Sum.inl ∘ Sum.inr) (ContMDiff.inl.comp ContMDiff.inr) (fun v ↦ sideKappa (v.2 - v.1))
          (contDiff_sideKappa.comp (contDiff_snd.sub contDiff_fst)) (fun q ↦ ?_) (fun q ↦ ?_)
          ⟨hc, lt_of_lt_of_le tjL_pos ((tjBdy_side_bounds hpb hy0).2 (not_lt.mp hx0)).1, by linarith [(tjBdy_side_bounds hpb hy0).2 (not_lt.mp hx0) |>.2.1, tjL_pos]⟩
        · exact sideKappa_mapsTo ((tjBdy_side_bounds (hBdyCore q.2.1) (by linarith [q.2.2.2, tjL_pos])).2 q.2.2.1.le).2.2.1
        · unfold cutFromBdy; rw [dif_pos q.2.1, if_neg (by linarith [q.2.2.2, tjL_pos]), if_neg (not_lt.mpr q.2.2.1.le)]; rfl
  · have hEx : ∃ i : Fin 3, w.1 ∈ D.armOpen i :=
      Quotient.inductionOn' w.1 (fun | .inr c => fun hc' ↦ absurd ⟨c, rfl⟩ hc' | .inl ⟨i, a⟩ => fun _ ↦ ⟨i, a, rfl⟩) hc
    obtain ⟨i, hi⟩ := hEx
    have hFar : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
        (c : BoundaryCollar (𝓡 d) ∞ N M) {x : M}, x ∉ c.target → x ∈ collarFarOpen c := fun c _ hx ⟨r, _, hr⟩ ↦ hx (hr ▸ c.val_mem_target r)
    fin_cases i
    · set a := (D.openEmbedArmDiffeo 0).symm ⟨w.1, hi⟩
      have hwA : (D.openEmbedArmDiffeo 0 a).1 = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 0).apply_symm_apply ⟨w.1, hi⟩)
      have hnt : a.1.val.1 ∉ cP.target := fun hp ↦ hc ⟨_, (D.ιArm_eq_ιCore 0 ⟨a, hp⟩).symm.trans hwA⟩
      rcases (mem_boundary_cutArm_iff (c := cP) (hM := hP) a).mp (((D.openEmbedArmDiffeo 0).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 0 a).1 ∈ _ by rw [hwA]; exact w.2))) with ha0 | ha1
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 0 cP hP cP cR hP hR (D.openEmbedArmDiffeo 0) hi ⊥ (Subtype.ext ha0) (hFar cP hnt) (fun p ↦ DPR.ι₁ p.1) (contMDiff_subtype_val.comp DPR.openEmbedLeftDiffeo.contMDiff) Sum.inr ContMDiff.inr fun p hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecPR cP cQ cR hP hQ hR).toCut_far₁ (h₁ := hP) (h₂ := hR) p hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inr ⟨DPR.ι₁ p.1⟩))
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 0 cP hP cP cQ hP hQ (D.openEmbedArmDiffeo 0) hi ⊤ (Subtype.ext ha1) (hFar cP hnt) (fun p ↦ DPQ.ι₁ p.1) (contMDiff_subtype_val.comp DPQ.openEmbedLeftDiffeo.contMDiff) (Sum.inl ∘ Sum.inl) (ContMDiff.inl.comp ContMDiff.inl) fun p hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecPQ cP cQ cR hP hQ hR).toCut_far₁ (h₁ := hP) (h₂ := hQ) p hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inl (.inl ⟨DPQ.ι₁ p.1⟩)))
    · set a := (D.openEmbedArmDiffeo 1).symm ⟨w.1, hi⟩
      have hwA : (D.openEmbedArmDiffeo 1 a).1 = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 1).apply_symm_apply ⟨w.1, hi⟩)
      have hnt : a.1.val.1 ∉ cR.target := fun hr ↦ hc ⟨_, (D.ιArm_eq_ιCore 1 ⟨a, hr⟩).symm.trans hwA⟩
      rcases (mem_boundary_cutArm_iff (c := cR) (hM := hR) a).mp (((D.openEmbedArmDiffeo 1).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 1 a).1 ∈ _ by rw [hwA]; exact w.2))) with ha0 | ha1
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 1 cR hR cP cR hP hR (D.openEmbedArmDiffeo 1) hi ⊥ (Subtype.ext ha0) (hFar cR hnt) (fun r ↦ DPR.ι₂ r.1) (contMDiff_subtype_val.comp DPR.openEmbedRightDiffeo.contMDiff) Sum.inr ContMDiff.inr fun r hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecPR cP cQ cR hP hQ hR).toCut_far₂ (h₁ := hP) (h₂ := hR) r hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inr ⟨DPR.ι₂ r.1⟩))
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 1 cR hR cQ cR hQ hR (D.openEmbedArmDiffeo 1) hi ⊤ (Subtype.ext ha1) (hFar cR hnt) (fun r ↦ DQR.ι₂ r.1) (contMDiff_subtype_val.comp DQR.openEmbedRightDiffeo.contMDiff) (Sum.inl ∘ Sum.inr) (ContMDiff.inl.comp ContMDiff.inr) fun r hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecQR cP cQ cR hP hQ hR).toCut_far₂ (h₁ := hQ) (h₂ := hR) r hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inl (.inr ⟨DQR.ι₂ r.1⟩)))
    · set a := (D.openEmbedArmDiffeo 2).symm ⟨w.1, hi⟩
      have hwA : (D.openEmbedArmDiffeo 2 a).1 = w.1 := congrArg Subtype.val ((D.openEmbedArmDiffeo 2).apply_symm_apply ⟨w.1, hi⟩)
      have hnt : a.1.val.1 ∉ cQ.target := fun hq ↦ hc ⟨_, (D.ιArm_eq_ιCore 2 ⟨a, hq⟩).symm.trans hwA⟩
      rcases (mem_boundary_cutArm_iff (c := cQ) (hM := hQ) a).mp (((D.openEmbedArmDiffeo 2).preimage_boundary (by simp)).subset (mem_preimage.mpr (by rw [ModelWithCorners.boundary_open]; exact show (D.openEmbedArmDiffeo 2 a).1 ∈ _ by rw [hwA]; exact w.2))) with ha0 | ha1
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 2 cQ hQ cP cQ hP hQ (D.openEmbedArmDiffeo 2) hi ⊥ (Subtype.ext ha0) (hFar cQ hnt) (fun q ↦ DPQ.ι₂ q.1) (contMDiff_subtype_val.comp DPQ.openEmbedRightDiffeo.contMDiff) (Sum.inl ∘ Sum.inl) (ContMDiff.inl.comp ContMDiff.inl) fun q hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecPQ cP cQ cR hP hQ hR).toCut_far₂ (h₁ := hP) (h₂ := hQ) q hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inl (.inl ⟨DPQ.ι₂ q.1⟩)))
      · exact contMDiffAt_fromArm cP cQ cR hP hQ hR 2 cQ hQ cQ cR hQ hR (D.openEmbedArmDiffeo 2) hi ⊤ (Subtype.ext ha1) (hFar cQ hnt) (fun q ↦ DQR.ι₁ q.1) (contMDiff_subtype_val.comp DQR.openEmbedLeftDiffeo.contMDiff) (Sum.inl ∘ Sum.inr) (ContMDiff.inl.comp ContMDiff.inr) fun q hf _ ↦
          (congrArg (cutFromBdy cP cQ cR hP hQ hR) (Subtype.ext ((bdySpecQR cP cQ cR hP hQ hR).toCut_far₁ (h₁ := hQ) (h₂ := hR) q hf).symm)).trans (cutFromBdy_toCut cP cQ cR hP hQ hR (.inl (.inr ⟨DQR.ι₁ q.1⟩)))

/-- `C^∞` boundary diffeomorphism `((P ∪_N Q) ⊕ (Q ∪_N R)) ⊕ (P ∪_N R) ≃ₘ^∞ ∂(CutSpace cP cQ cR)`. -/
def cutBdyDiffeo :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) (CutBdySum cP cQ cR hP hQ hR)
      (((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (CutSpace cP cQ cR hP hQ hR)) ∞ where
  toEquiv := ⟨cutToBdy cP cQ cR hP hQ hR, cutFromBdy cP cQ cR hP hQ hR,
    cutFromBdy_toCut cP cQ cR hP hQ hR, cutToBdy_fromBdy cP cQ cR hP hQ hR⟩
  contMDiff_toFun := contMDiff_cutToBdy cP cQ cR hP hQ hR
  contMDiff_invFun := contMDiff_cutFromBdy cP cQ cR hP hQ hR

/-! ### 2. Cut-and-Paste Additivity and Collar Independence -/

private def sSidePos (s : ℝ) : ℝ := max (filletX (sideKappaInv (1 - s)) - 2 * tjL) 0
private def sSideNeg (s : ℝ) : ℝ := max (filletY (sideKappaInv (1 + s)) - 2 * tjL) 0
private def sBotPos (s : ℝ) : ℝ := max (doubleKappaInv (1 - s) - 2 * tjL) 0
private def sBotNeg (s : ℝ) : ℝ := max (-doubleKappaInv (1 + s) - 2 * tjL) 0

private lemma filletX_zero_lt : filletX 0 < 2 * tjL := by
  by_contra hge; push Not at hge
  have heq := fillet_curve_eq 0
  rw [filletY, neg_zero, expNegInvGlue.zero_of_nonpos (by linarith), zero_add] at heq
  unfold tjC0 at heq; linarith [expNegInvGlue.pos_of_pos tjL_pos]

private lemma filletY_le_of_nonneg {lam : ℝ} (h : 0 ≤ lam) : filletY lam ≤ 2 * tjL := by
  by_contra hgt; push Not at hgt
  have heq := fillet_curve_eq lam
  have hz : expNegInvGlue (2 * tjL - filletY lam) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  rw [hz, add_zero] at heq
  have hx : filletX lam = tjL := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hl | hg
    · linarith [filletX_ge_tjL lam]
    · unfold tjC0 at heq; linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - filletX lam < tjL by linarith)]
  linarith [filletX_sub_filletY lam, tjL_pos]

private lemma filletX_le_of_nonpos {lam : ℝ} (h : lam ≤ 0) : filletX lam ≤ 2 * tjL := by
  have := filletY_le_of_nonneg (lam := -lam) (by linarith); rwa [filletY, neg_neg] at this

private lemma sideKappaInv_nonneg {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 ≤ sideKappaInv (1 - s) := by
  by_contra hlt; push Not at hlt
  have h1 : sideKappa (sideKappaInv (1 - s)) > sideKappa 0 := strictAnti_sideKappa hlt
  rw [sideKappa_sideKappaInv ⟨by linarith [hs.2], by linarith [hs.1]⟩, sideKappa_zero] at h1; linarith [hs.1]

private lemma sideKappaInv_nonpos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : sideKappaInv (1 + s) ≤ 0 := by
  by_contra hgt; push Not at hgt
  have h1 : sideKappa (sideKappaInv (1 + s)) < sideKappa 0 := strictAnti_sideKappa hgt
  rw [sideKappa_sideKappaInv ⟨by linarith [hs.1], by linarith [hs.2]⟩, sideKappa_zero] at h1; linarith [hs.1]

/-- **Cut-and-Paste Additivity:** In `UnorientedBordismGroup (d + 1) X`, gluing three manifolds
with common boundary `N` satisfies `[P ∪_N Q] + [Q ∪_N R] = [P ∪_N R]`. -/
theorem glued_add_glued_eq_glued [CompactSpace P] [CompactSpace Q] [CompactSpace R]
    {X : Type*} [TopologicalSpace X]
    (fP : P → X) (fQ : Q → X) (fR : R → X)
    (hfP : Continuous fP) (hfQ : Continuous fQ) (hfR : Continuous fR)
    (hPQ : ∀ x, fP (cP.bdy x) = fQ (cQ.bdy x)) (hQR : ∀ x, fQ (cQ.bdy x) = fR (cR.bdy x)) :
    gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hPQ +
    gluedClosedClass cQ cR hQ hR fQ fR hfQ hfR hQR =
    gluedClosedClass cP cR hP hR fP fR hfP hfR (fun x ↦ (hPQ x).trans (hQR x)) := by
  have hSP_C : ContinuousOn sSidePos (Ico 0 1) :=
    ((contDiff_filletX.continuous.comp_continuousOn (contDiffOn_sideKappaInv.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by change (0 : ℝ) < 1 - s; linarith [hs.2], by change 1 - s < 2; linarith [hs.1]⟩)).sub continuousOn_const).sup continuousOn_const
  have hSP_R : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ sSidePos s ∧ sSidePos s < 1 := fun s hs ↦
    ⟨le_max_right _ _, max_lt (by linarith [filletX_lt_of_lt (sideKappaInv_mapsTo (x := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2]) one_pos⟩
  have hSP_F : ∀ s ∈ Ico (1 / 2 : ℝ) 1, sSidePos s = s := fun s hs ↦ by
    have hlam : sideKappaInv (1 - s) = s + tjL := by rw [show 1 - s = sideKappa (s + tjL) by rw [sideKappa_of_ge (by linarith [hs.1])]; ring, sideKappaInv_sideKappa]
    unfold sSidePos; rw [hlam, filletX_of_ge (by linarith [hs.1, tjL_pos]), max_eq_left (by linarith [hs.1])]; ring
  have hSP_0 : sSidePos 0 = 0 := by unfold sSidePos; rw [sub_zero, sideKappaInv_one]; exact max_eq_right (by linarith [filletX_zero_lt])
  have hSN_C : ContinuousOn sSideNeg (Ico 0 1) :=
    ((contDiff_filletY.continuous.comp_continuousOn (contDiffOn_sideKappaInv.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by change (0 : ℝ) < 1 + s; linarith [hs.1], by change 1 + s < 2; linarith [hs.2]⟩)).sub continuousOn_const).sup continuousOn_const
  have hSN_R : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ sSideNeg s ∧ sSideNeg s < 1 := fun s hs ↦
    ⟨le_max_right _ _, max_lt (by linarith [filletY_lt_of_gt (sideKappaInv_mapsTo (x := 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1]) one_pos⟩
  have hSN_F : ∀ s ∈ Ico (1 / 2 : ℝ) 1, sSideNeg s = s := fun s hs ↦ by
    have hlam : sideKappaInv (1 + s) = -(s + tjL) := by rw [show 1 + s = sideKappa (-(s + tjL)) by rw [sideKappa_of_le (by linarith [hs.1])]; ring, sideKappaInv_sideKappa]
    unfold sSideNeg; rw [hlam, filletY, neg_neg, filletX_of_ge (by linarith [hs.1, tjL_pos]), max_eq_left (by linarith [hs.1])]; ring
  have hSN_0 : sSideNeg 0 = 0 := by unfold sSideNeg; rw [add_zero, sideKappaInv_one, filletY, neg_zero]; exact max_eq_right (by linarith [filletX_zero_lt])
  have hBP_C : ContinuousOn sBotPos (Ico 0 1) :=
    ((contDiffOn_doubleKappaInv.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by change (0 : ℝ) < 1 - s; linarith [hs.2], by change 1 - s < 2; linarith [hs.1]⟩).sub continuousOn_const).sup continuousOn_const
  have hBP_R : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ sBotPos s ∧ sBotPos s < 1 := fun s hs ↦
    ⟨le_max_right _ _, max_lt (by linarith [(doubleKappaInv_mapsTo (x := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2, two_mul_tjL]) one_pos⟩
  have hBP_F : ∀ s ∈ Ico (1 / 2 : ℝ) 1, sBotPos s = s := fun s hs ↦ by
    have hlam : doubleKappaInv (1 - s) = s + doubleL := by rw [show 1 - s = doubleKappa (s + doubleL) by rw [doubleKappa_of_ge (by linarith [hs.1])]; ring, doubleKappaInv_doubleKappa]
    unfold sBotPos; rw [hlam, ← two_mul_tjL, max_eq_left (by linarith [hs.1])]; ring
  have hBP_0 : sBotPos 0 = 0 := by unfold sBotPos; rw [sub_zero, doubleKappaInv_one]; exact max_eq_right (by linarith [tjL_pos])
  have hBN_C : ContinuousOn sBotNeg (Ico 0 1) :=
    (((contDiffOn_doubleKappaInv.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by change (0 : ℝ) < 1 + s; linarith [hs.1], by change 1 + s < 2; linarith [hs.2]⟩).neg).sub continuousOn_const).sup continuousOn_const
  have hBN_R : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ sBotNeg s ∧ sBotNeg s < 1 := fun s hs ↦
    ⟨le_max_right _ _, max_lt (by linarith [(doubleKappaInv_mapsTo (x := 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1, two_mul_tjL]) one_pos⟩
  have hBN_F : ∀ s ∈ Ico (1 / 2 : ℝ) 1, sBotNeg s = s := fun s hs ↦ by
    have hlam : doubleKappaInv (1 + s) = -(s + doubleL) := by rw [show 1 + s = doubleKappa (-(s + doubleL)) by rw [doubleKappa_of_le (by linarith [hs.1])]; ring, doubleKappaInv_doubleKappa]
    unfold sBotNeg; rw [hlam, neg_neg, ← two_mul_tjL, max_eq_left (by linarith [hs.1])]; ring
  have hBN_0 : sBotNeg 0 = 0 := by unfold sBotNeg; rw [add_zero, doubleKappaInv_one, neg_zero]; exact max_eq_right (by linarith [tjL_pos])
  obtain ⟨HP1, hHP1C, hHP10, hHP11, hHP1b⟩ := exists_collarHomotopy fP hfP cP sSidePos hSP_C hSP_R hSP_F hSP_0
  obtain ⟨HQ1, hHQ1C, hHQ10, hHQ11, hHQ1b⟩ := exists_collarHomotopy fQ hfQ cQ sSideNeg hSN_C hSN_R hSN_F hSN_0
  obtain ⟨HQ2, hHQ2C, hHQ20, hHQ21, hHQ2b⟩ := exists_collarHomotopy fQ hfQ cQ sSidePos hSP_C hSP_R hSP_F hSP_0
  obtain ⟨HR1, hHR1C, hHR10, hHR11, hHR1b⟩ := exists_collarHomotopy fR hfR cR sSideNeg hSN_C hSN_R hSN_F hSN_0
  obtain ⟨HP2, hHP2C, hHP20, hHP21, hHP2b⟩ := exists_collarHomotopy fP hfP cP sBotPos hBP_C hBP_R hBP_F hBP_0
  obtain ⟨HR2, hHR2C, hHR20, hHR21, hHR2b⟩ := exists_collarHomotopy fR hfR cR sBotNeg hBN_C hBN_R hBN_F hBN_0
  let fP₁ := fun p ↦ HP1 (⊥, p); let fQ₁ := fun q ↦ HQ1 (⊥, q)
  let fQ₂ := fun q ↦ HQ2 (⊥, q); let fR₁ := fun r ↦ HR1 (⊥, r)
  let fP₂ := fun p ↦ HP2 (⊥, p); let fR₂ := fun r ↦ HR2 (⊥, r)
  have hfP₁ : Continuous fP₁ := hHP1C.comp (continuous_const.prodMk continuous_id)
  have hfQ₁ : Continuous fQ₁ := hHQ1C.comp (continuous_const.prodMk continuous_id)
  have hfQ₂ : Continuous fQ₂ := hHQ2C.comp (continuous_const.prodMk continuous_id)
  have hfR₁ : Continuous fR₁ := hHR1C.comp (continuous_const.prodMk continuous_id)
  have hfP₂ : Continuous fP₂ := hHP2C.comp (continuous_const.prodMk continuous_id)
  have hfR₂ : Continuous fR₂ := hHR2C.comp (continuous_const.prodMk continuous_id)
  have hPQ' : ∀ x, fP₁ (cP.bdy x) = fQ₁ (cQ.bdy x) := fun x ↦ by dsimp [fP₁, fQ₁]; rw [hHP1b, hHQ1b, hPQ x]
  have hQR' : ∀ x, fQ₂ (cQ.bdy x) = fR₁ (cR.bdy x) := fun x ↦ by dsimp [fQ₂, fR₁]; rw [hHQ2b, hHR1b, hQR x]
  have hPR' : ∀ x, fP₂ (cP.bdy x) = fR₂ (cR.bdy x) := fun x ↦ by dsimp [fP₂, fR₂]; rw [hHP2b, hHR2b, hPQ x, hQR x]
  rw [← gluedClosedClass_of_homotopy cP cQ hP hQ hfP₁ hfP hfQ₁ hfQ hPQ' hPQ HP1 HQ1 hHP1C hHQ1C (fun _ ↦ rfl) hHP11 (fun _ ↦ rfl) hHQ11 (fun r x ↦ by rw [hHP1b, hHQ1b, hPQ x]),
      ← gluedClosedClass_of_homotopy cQ cR hQ hR hfQ₂ hfQ hfR₁ hfR hQR' hQR HQ2 HR1 hHQ2C hHR1C (fun _ ↦ rfl) hHQ21 (fun _ ↦ rfl) hHR11 (fun r x ↦ by rw [hHQ2b, hHR1b, hQR x]),
      ← gluedClosedClass_of_homotopy cP cR hP hR hfP₂ hfP hfR₂ hfR hPR' (fun x ↦ (hPQ x).trans (hQR x)) HP2 HR2 hHP2C hHR2C (fun _ ↦ rfl) hHP21 (fun _ ↦ rfl) hHR21 (fun r x ↦ by rw [hHP2b, hHR2b, hPQ x, hQR x])]
  have : CompactSpace (CutSpace cP cQ cR hP hQ hR) := compactSpace_cutSpace cP cQ cR hP hQ hR
  let sL := (gluedClosedSingularManifold cP cQ hP hQ fP₁ fQ₁ hfP₁ hfQ₁ hPQ').sum
    (gluedClosedSingularManifold cQ cR hQ hR fQ₂ fR₁ hfQ₂ hfR₁ hQR')
  let sR := gluedClosedSingularManifold cP cR hP hR fP₂ fR₂ hfP₂ hfR₂ hPR'
  have hBord : UncollaredSmoothBordism sL sR :=
    { W := CutSpace cP cQ cR hP hQ hR, F := cutMap cP cQ cR hP hQ hR fP fQ fR
      hF := continuous_cutMap cP cQ cR hP hQ hR hfP hfQ hfR hPQ hQR
      bdyDiffeo := cutBdyDiffeo cP cQ cR hP hQ hR
      left_compat := by
        rintro (z | z)
        · rcases z with ⟨z⟩
          refine Quotient.inductionOn' z fun | .inl p => ?_ | .inr q => ?_
          · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toLeft _ p) = fP₁ p; dsimp only [fP₁]; rw [hHP10]; unfold SideBdySpec.toLeft; split_ifs with hp
            · set q := cP.symmVal ⟨p, hp⟩; set lam := sideKappaInv (1 - q.2.1 0)
              have hnn : 0 ≤ lam := sideKappaInv_nonneg ⟨q.2.2, cP.symmVal_mem_collar ⟨p, hp⟩⟩
              have h0 : ¬ 2 * tjL < -filletX lam := by linarith [filletX_ge_tjL lam, tjL_pos]
              have h2 : ¬ 2 * tjL < filletY lam := not_lt.mpr (filletY_le_of_nonneg hnn)
              change (if h : -filletX lam < -2 * tjL then _ else if h1 : 2 * tjL < -filletX lam then _ else if h2 : 2 * tjL < filletY lam then _ else _) = _
              by_cases hlt : -filletX lam < -2 * tjL
              · rw [dif_pos hlt]; exact congrArg fP (congrArg cP.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change -2 * tjL - -filletX lam = sSidePos _; unfold sSidePos; rw [max_eq_left (by linarith)]; ring)))))
              · rw [dif_neg hlt, dif_neg h0, dif_neg h2]; exact (congrArg fP (collar_val_eq_bdy cP _ rfl (by unfold sSidePos; exact max_eq_right (by linarith)))).symm
            · rfl
          · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toRight _ q) = fQ₁ q; dsimp only [fQ₁]; rw [hHQ10]; unfold SideBdySpec.toRight; split_ifs with hq
            · set r := cQ.symmVal ⟨q, hq⟩; set lam := sideKappaInv (1 + r.2.1 0)
              have hnp : lam ≤ 0 := sideKappaInv_nonpos ⟨r.2.2, cQ.symmVal_mem_collar ⟨q, hq⟩⟩
              have h0 : ¬ -filletX lam < -2 * tjL := by linarith [filletX_le_of_nonpos hnp]
              have h1 : ¬ 2 * tjL < -filletX lam := by linarith [filletX_ge_tjL lam, tjL_pos]
              change (if h : -filletX lam < -2 * tjL then _ else if h1 : 2 * tjL < -filletX lam then _ else if h2 : 2 * tjL < filletY lam then _ else _) = _
              rw [dif_neg h0, dif_neg h1]
              by_cases hgt : 2 * tjL < filletY lam
              · rw [dif_pos hgt]; exact congrArg fQ (congrArg cQ.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change filletY lam - 2 * tjL = sSideNeg _; unfold sSideNeg; rw [max_eq_left (by linarith)])))))
              · rw [dif_neg hgt]; exact (hPQ r.1).trans (congrArg fQ (collar_val_eq_bdy cQ _ rfl (by unfold sSideNeg; exact max_eq_right (by linarith)))).symm
            · rfl
        · rcases z with ⟨z⟩
          refine Quotient.inductionOn' z fun | .inl q => ?_ | .inr r => ?_
          · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toLeft _ q) = fQ₂ q; dsimp only [fQ₂]; rw [hHQ20]; unfold SideBdySpec.toLeft; split_ifs with hq
            · set r := cQ.symmVal ⟨q, hq⟩; set lam := -sideKappaInv (1 - r.2.1 0)
              have hnp : lam ≤ 0 := neg_nonpos.mpr (sideKappaInv_nonneg ⟨r.2.2, cQ.symmVal_mem_collar ⟨q, hq⟩⟩)
              have h0 : ¬ filletX lam < -2 * tjL := by linarith [filletX_ge_tjL lam, tjL_pos]
              have h1 : ¬ 2 * tjL < filletX lam := not_lt.mpr (filletX_le_of_nonpos hnp)
              change (if h : filletX lam < -2 * tjL then _ else if h1 : 2 * tjL < filletX lam then _ else if h2 : 2 * tjL < filletY lam then _ else _) = _
              rw [dif_neg h0, dif_neg h1]
              have hfy : filletY lam = filletX (sideKappaInv (1 - r.2.1 0)) := by unfold filletY; rw [neg_neg]
              by_cases hgt : 2 * tjL < filletY lam
              · rw [dif_pos hgt]; exact congrArg fQ (congrArg cQ.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change filletY lam - 2 * tjL = sSidePos _; unfold sSidePos; rw [← hfy, max_eq_left (by linarith)])))))
              · rw [dif_neg hgt]; exact (hPQ r.1).trans (congrArg fQ (collar_val_eq_bdy cQ _ rfl (by unfold sSidePos; exact max_eq_right (by linarith)))).symm
            · rfl
          · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toRight _ r) = fR₁ r; dsimp only [fR₁]; rw [hHR10]; unfold SideBdySpec.toRight; split_ifs with hr
            · set q := cR.symmVal ⟨r, hr⟩; set lam := -sideKappaInv (1 + q.2.1 0)
              have hnn : 0 ≤ lam := neg_nonneg.mpr (sideKappaInv_nonpos ⟨q.2.2, cR.symmVal_mem_collar ⟨r, hr⟩⟩)
              have h0 : ¬ filletX lam < -2 * tjL := by linarith [filletX_ge_tjL lam, tjL_pos]
              have h2 : ¬ 2 * tjL < filletY lam := not_lt.mpr (filletY_le_of_nonneg hnn)
              have hfx : filletX lam = filletY (sideKappaInv (1 + q.2.1 0)) := rfl
              change (if h : filletX lam < -2 * tjL then _ else if h1 : 2 * tjL < filletX lam then _ else if h2 : 2 * tjL < filletY lam then _ else _) = _
              rw [dif_neg h0]; by_cases hgt : 2 * tjL < filletX lam
              · rw [dif_pos hgt]; exact congrArg fR (congrArg cR.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change filletX lam - 2 * tjL = sSideNeg _; unfold sSideNeg; rw [← hfx, max_eq_left (by linarith)])))))
              · rw [dif_neg hgt, dif_neg h2]; exact ((hPQ q.1).trans (hQR q.1)).trans (congrArg fR (collar_val_eq_bdy cR _ rfl (by unfold sSideNeg; exact max_eq_right (by linarith)))).symm
            · rfl
      right_compat := fun ⟨z⟩ ↦ by
        refine Quotient.inductionOn' z fun | .inl p => ?_ | .inr r => ?_
        · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toLeft _ p) = fP₂ p; dsimp only [fP₂]; rw [hHP20]; unfold SideBdySpec.toLeft; split_ifs with hp
          · set q := cP.symmVal ⟨p, hp⟩; set lam := doubleKappaInv (1 - q.2.1 0)
            have hnn : 0 ≤ lam := doubleKappaInv_nonneg_of_le_one ⟨by linarith [cP.symmVal_mem_collar ⟨p, hp⟩], by linarith [q.2.2]⟩ (by linarith [q.2.2])
            have h1 : ¬ 2 * tjL < -lam := by linarith [tjL_pos]
            have h2 : ¬ 2 * tjL < (0 : ℝ) := by linarith [tjL_pos]
            change (if h : -lam < -2 * tjL then _ else if h1 : 2 * tjL < -lam then _ else if h2 : 2 * tjL < (0 : ℝ) then _ else _) = _
            by_cases hlt : -lam < -2 * tjL
            · rw [dif_pos hlt]; exact congrArg fP (congrArg cP.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change -2 * tjL - -lam = sBotPos _; unfold sBotPos; rw [max_eq_left (by linarith)]; ring)))))
            · rw [dif_neg hlt, dif_neg h1, dif_neg h2]; exact (congrArg fP (collar_val_eq_bdy cP _ rfl (by unfold sBotPos; exact max_eq_right (by linarith)))).symm
          · rfl
        · change cutMap cP cQ cR hP hQ hR fP fQ fR (SideBdySpec.toRight _ r) = fR₂ r; dsimp only [fR₂]; rw [hHR20]; unfold SideBdySpec.toRight; split_ifs with hr
          · set q := cR.symmVal ⟨r, hr⟩; set lam := doubleKappaInv (1 + q.2.1 0)
            have hnp : lam ≤ 0 := doubleKappaInv_nonpos_of_ge_one ⟨by linarith [q.2.2], by linarith [cR.symmVal_mem_collar ⟨r, hr⟩]⟩ (by linarith [q.2.2])
            have h0 : ¬ -lam < -2 * tjL := by linarith [tjL_pos]
            have h2 : ¬ 2 * tjL < (0 : ℝ) := by linarith [tjL_pos]
            change (if h : -lam < -2 * tjL then _ else if h1 : 2 * tjL < -lam then _ else if h2 : 2 * tjL < (0 : ℝ) then _ else _) = _
            rw [dif_neg h0]; by_cases hgt : 2 * tjL < -lam
            · rw [dif_pos hgt]; exact congrArg fR (congrArg cR.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by change -lam - 2 * tjL = sBotNeg _; unfold sBotNeg; rw [max_eq_left (by linarith)])))))
            · rw [dif_neg hgt, dif_neg h2]; exact ((hPQ q.1).trans (hQR q.1)).trans (congrArg fR (collar_val_eq_bdy cR _ rfl (by unfold sBotNeg; exact max_eq_right (by linarith)))).symm
          · rfl }
  exact Quotient.sound hBord.exists_smoothBordism

/-- **Collar Independence:** The bordism class `[P ∪_N Q]` depends only on the boundary
identifications `cP.bdy` and `cQ.bdy`, not on the choice of smooth collars `cP, cQ`. -/
theorem glued_collar_indep [CompactSpace P] [CompactSpace Q] {X : Type*} [TopologicalSpace X]
    (cP' : BoundaryCollar (𝓡 d) ∞ N P) (cQ' : BoundaryCollar (𝓡 d) ∞ N Q)
    (hP' : Set.range cP'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
    (hQ' : Set.range cQ'.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
    (hbP : cP.bdy = cP'.bdy) (hbQ : cQ.bdy = cQ'.bdy)
    (fP : P → X) (fQ : Q → X) (hfP : Continuous fP) (hfQ : Continuous fQ)
    (hPQ : ∀ x, fP (cP.bdy x) = fQ (cQ.bdy x)) :
    gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hPQ =
    gluedClosedClass cP' cQ' hP' hQ' fP fQ hfP hfQ (fun x ↦ hbP ▸ hbQ ▸ hPQ x) := by
  have h1 : gluedClosedClass cP cP' hP hP' fP fP hfP hfP (fun x ↦ by rw [hbP]) +
      gluedClosedClass cP' cQ hP' hQ fP fQ hfP hfQ (fun x ↦ hbP ▸ hPQ x) =
      gluedClosedClass cP cQ hP hQ fP fQ hfP hfQ hPQ :=
    glued_add_glued_eq_glued cP cP' cQ hP hP' hQ fP fP fQ hfP hfP hfQ (fun x ↦ by rw [hbP]) (fun x ↦ hbP ▸ hPQ x)
  rw [double_nullBordant_anyCollars cP cP' hP hP' hbP fP hfP, zero_add] at h1
  have h2 : gluedClosedClass cP' cQ hP' hQ fP fQ hfP hfQ (fun x ↦ hbP ▸ hPQ x) +
      gluedClosedClass cQ cQ' hQ hQ' fQ fQ hfQ hfQ (fun x ↦ by rw [hbQ]) =
      gluedClosedClass cP' cQ' hP' hQ' fP fQ hfP hfQ (fun x ↦ hbP ▸ hbQ ▸ hPQ x) :=
    glued_add_glued_eq_glued cP' cQ cQ' hP' hQ hQ' fP fQ fQ hfP hfQ hfQ (fun x ↦ hbP ▸ hPQ x) (fun x ↦ by rw [hbQ])
  rw [double_nullBordant_anyCollars cQ cQ' hQ hQ' hbQ fQ hfQ, add_zero] at h2
  exact h1.symm.trans h2

end CutAndPaste
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
