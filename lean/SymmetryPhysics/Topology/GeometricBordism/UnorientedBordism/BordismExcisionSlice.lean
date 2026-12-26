/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismExcisionZero

/-!
# Regular-Level Slicing for Positive-Dimensional Bordism Excision

Constructs a `TwoSidedCollarData` decomposition `D_S` of a regular level hypersurface `S` inside
a relative null-bordism `B.W` of `M₁ ∪_{N₁} V` together with a `C^∞` diffeomorphism
`Φ_M₁ : CutLo D_S ≃ₘ^∞ s₁.M`, keeping `CutHi D_S` disjoint from the interior `U₁` of `M₁`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section ExcisionSlice

variable {d : ℕ} {N₁ M₁ V W S : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁] [IsManifold (𝓡 d) ∞ N₁]
  [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
  [TopologicalSpace V] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ V]
  [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) W] [IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ W]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) S] [IsManifold (𝓡 (d + 1)) ∞ S] [T2Space S]
  (c₁ : BoundaryCollar (𝓡 d) ∞ N₁ M₁) (cV : BoundaryCollar (𝓡 d) ∞ N₁ V)
  (h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M₁) (hVr : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V)
  (cW : BoundaryCollar (𝓡 (d + 1)) ∞ (EmptyBdyClosed d (fullGluingData c₁ cV h1r hVr).GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)) W)
  {δ_s c₀ s₀ : ℝ} (hδ0 : 0 < δ_s) (hδ4 : δ_s < 1 / 4) (hs₀ : s₀ ∈ Ioo ((1 : ℝ) / 32) (1 / 16))
  (hstep_s₀ : smoothStep (1 / 32) (1 / 16) s₀ = c₀) (hstep_uniq : ∀ s : ℝ, smoothStep (1 / 32) (1 / 16) s = c₀ ↔ s = s₀)
  {ρ : W → ℝ} {O₂ : Set W} (hρO₂ : ∀ w ∈ O₂, ρ w = 1)
  (hMext_O₂ : ∀ (z : EmptyBdyClosed d (fullGluingData c₁ cV h1r hVr).GluedManifold (boundary_fullGluingData c₁ cV h1r hVr))
      (t : EuclideanHalfSpace 1) (ht : t.1 0 < 1),
      z.val ∈ (fullGluingData c₁ cV h1r hVr).ι₁ '' Set.univ ∪ (fullGluingData c₁ cV h1r hVr).ι₂ '' collarSlab cV δ_s →
      t.1 0 ≤ 1 / 8 → cW.val ⟨(z, t), ht⟩ ∈ O₂)
  (ιS : S → W) (hιS_inj : Function.Injective ιS) (hS_G : ∀ p : S, collarStep cW (ιS p) * ρ (ιS p) = c₀)
  (hS_surj : ∀ w : W, w ∉ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary W → collarStep cW w * ρ w = c₀ → ∃ p : S, ιS p = w)
  (D_W : TwoSidedCollarData (d + 1) S W)
  (hDψ : ∀ p : S, (D_W.ψ ⟨(p, mkHalfClamped 1), by change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1 = ιS p)

include hδ4 hstep_uniq hρO₂ hMext_O₂ hιS_inj hS_G D_W hDψ in
omit [CompactSpace M₁] [T2Space S] in
private lemma buildSliceSeamDiffeo
    (q₀ : N₁) (scaleSeam : seamOpen N₁ → seamOpen N₁)
    (hsc_eq : ∀ p : seamOpen N₁, scaleSeam p = ⟨(p.1.1, mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))), by
      have h1 : 1 - δ_s < 1 + δ_s * (p.1.2.1 0 - 1) := by linarith [mul_lt_mul_of_pos_left (show (-1 : ℝ) < p.1.2.1 0 - 1 by linarith [p.2.1]) hδ0]
      have h2 : 1 + δ_s * (p.1.2.1 0 - 1) < 1 + δ_s := by linarith [mul_lt_mul_of_pos_left (show p.1.2.1 0 - 1 < 1 by linarith [p.2.2]) hδ0]
      change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩⟩)
    (hscaleSeam_Mext : ∀ p : seamOpen N₁, ((seamDiffeo (fullGluingData c₁ cV h1r hVr) q₀).symm (scaleSeam p)).1 ∈
      (fullGluingData c₁ cV h1r hVr).ι₁ '' Set.univ ∪ (fullGluingData c₁ cV h1r hVr).ι₂ '' collarSlab cV δ_s)
    (toF_raw : seamOpen N₁ → ClosedAsHalf d S)
    (htoF_val : ∀ p : seamOpen N₁, ιS (toF_raw p).val = cW.val ⟨(⟨((seamDiffeo (fullGluingData c₁ cV h1r hVr) q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀), by
      change (mkHalfClamped s₀).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]⟩) :
    ∃ (U_S : Opens (ClosedAsHalf d S))
      (ψ_S : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen N₁) U_S ∞),
      ∀ p : seamOpen N₁, (ψ_S p).1 = toF_raw p := by
  let D_Z := fullGluingData c₁ cV h1r hVr
  let Z := EmptyBdyClosed d D_Z.GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)
  have hιS_sm : ContMDiff (𝓡 (d + 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ ιS :=
    (contMDiff_into_twoSidedSeam_iff D_W hDψ (h := id)).mp contMDiff_id
  have hstep_val : ∀ p : collarOpen Z, collarStep cW (cW.val p) = smoothStep (1 / 32) (1 / 16) (p.1.2.1 0) :=
    fun p ↦ by unfold collarStep; rw [dif_pos (cW.val_mem_target p), cW.symmVal_val p]
  have hs₀_lt : (mkHalfClamped s₀).1 0 < 1 := by rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]
  have hsc_bounds : ∀ p : seamOpen N₁, 1 - δ_s < 1 + δ_s * (p.1.2.1 0 - 1) ∧ 1 + δ_s * (p.1.2.1 0 - 1) < 1 + δ_s := fun p ↦
    ⟨by linarith [mul_lt_mul_of_pos_left (show (-1 : ℝ) < p.1.2.1 0 - 1 by linarith [p.2.1]) hδ0],
     by linarith [mul_lt_mul_of_pos_left (show p.1.2.1 0 - 1 < 1 by linarith [p.2.2]) hδ0]⟩
  let U_S_set : Set (ClosedAsHalf d S) :=
    {p | ∃ (hw : ιS p.val ∈ cW.target) (hs : (cW.symmVal ⟨ιS p.val, hw⟩).1.val ∈ D_Z.U_seam),
      (cW.symmVal ⟨ιS p.val, hw⟩).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧
      (seamDiffeo D_Z q₀ ⟨(cW.symmVal ⟨ιS p.val, hw⟩).1.val, hs⟩).1.2.1 0 ∈ Ioo (1 - δ_s) (1 + δ_s)}
  have hU_S_open : IsOpen U_S_set := by
    let g : ClosedAsHalf d S → W := fun p ↦ ιS p.val
    have hg : Continuous g := hιS_sm.continuous.comp ClosedAsHalf.toHomeomorph.continuous
    let W₁ : Set cW.targetOpen :=
      {u | (cW.symmVal u).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧
        ∃ hs : (cW.symmVal u).1.val ∈ D_Z.U_seam, (seamDiffeo D_Z q₀ ⟨(cW.symmVal u).1.val, hs⟩).1.2.1 0 ∈ Ioo (1 - δ_s) (1 + δ_s)}
    have hW₁ : IsOpen W₁ := by
      let prZ : cW.targetOpen → D_Z.GluedManifold := fun u ↦ (cW.symmVal u).1.val
      have hprZ : Continuous prZ := EmptyBdyClosed.toHomeomorph.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp cW.toDiffeomorph.symm.continuous))
      let Wseam : Set (gluedSeamOpen D_Z) := {z | (seamDiffeo D_Z q₀ z).1.2.1 0 ∈ Ioo (1 - δ_s) (1 + δ_s)}
      have hWseam : IsOpen Wseam := isOpen_Ioo.preimage
        (continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp (seamDiffeo D_Z q₀).continuous)))
      have hW₁_eq : W₁ = {u | (cW.symmVal u).2.1 0 ∈ Ioo (1 / 32) (1 / 16)} ∩ prZ ⁻¹' (Subtype.val '' Wseam) := by
        ext u; simp only [W₁, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
        exact ⟨fun ⟨h1, hs, h2⟩ ↦ ⟨h1, prZ u, hs, h2, rfl⟩,
          fun ⟨h1, _, hs, h2, hEq⟩ ↦ by change _ = (cW.symmVal u).1.val at hEq; exact ⟨h1, hEq ▸ hs, hEq ▸ h2⟩⟩
      rw [hW₁_eq]
      exact (isOpen_Ioo.preimage (continuous_halfCoord.comp (continuous_snd.comp
        (continuous_subtype_val.comp cW.toDiffeomorph.symm.continuous)))).inter
        ((D_Z.isOpen_U_seam.isOpenMap_subtype_val _ hWseam).preimage hprZ)
    have hEq : U_S_set = g ⁻¹' (Subtype.val '' W₁) := by
      ext p; simp only [U_S_set, W₁, mem_ofPred_eq, mem_preimage, mem_image, Subtype.exists]
      exact ⟨fun ⟨hw, hs, h1, h2⟩ ↦ ⟨ιS p.val, hw, ⟨h1, hs, h2⟩, rfl⟩,
        fun ⟨_, hw, ⟨h1, hs, h2⟩, hEq⟩ ↦ by change _ = ιS p.val at hEq; exact hEq ▸ ⟨hw, hs, h1, h2⟩⟩
    rw [hEq]; exact (cW.isOpen_target.isOpenMap_subtype_val _ hW₁).preimage hg
  let U_S : Opens (ClosedAsHalf d S) := ⟨U_S_set, hU_S_open⟩
  have htoF_mem : ∀ p : seamOpen N₁, toF_raw p ∈ U_S := fun p ↦ by
    have hw : ιS (toF_raw p).val ∈ cW.target := htoF_val p ▸ cW.val_mem_target _
    have hsy : cW.symmVal ⟨ιS (toF_raw p).val, hw⟩ = (⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀) := by
      have := cW.symmVal_val ⟨(⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀), hs₀_lt⟩
      convert this using 2; exact Subtype.ext (htoF_val p)
    refine ⟨hw, by rw [hsy]; exact ((seamDiffeo D_Z q₀).symm (scaleSeam p)).2, ?_, ?_⟩
    · rw [hsy, mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; exact hs₀
    · have hsub : (⟨(cW.symmVal ⟨ιS (toF_raw p).val, hw⟩).1.val,
          by rw [hsy]; exact ((seamDiffeo D_Z q₀).symm (scaleSeam p)).2⟩ : gluedSeamOpen D_Z) =
          (seamDiffeo D_Z q₀).symm (scaleSeam p) :=
        Subtype.ext (congrArg (fun q : Z × EuclideanHalfSpace 1 ↦ q.1.val) hsy)
      rw [hsub, (seamDiffeo D_Z q₀).apply_symm_apply, hsc_eq p]
      change (mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))).1 0 ∈ Ioo (1 - δ_s) (1 + δ_s)
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(hsc_bounds p).1])]; exact hsc_bounds p
  let invF : U_S → seamOpen N₁ := fun w ↦
    let q := seamDiffeo D_Z q₀ ⟨(cW.symmVal ⟨ιS w.1.val, w.2.1⟩).1.val, w.2.2.choose⟩
    ⟨(q.1.1, mkHalfClamped (1 + (q.1.2.1 0 - 1) / δ_s)), by
      have hqI := w.2.2.choose_spec.2
      change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2
      have h1 : 0 < 1 + (q.1.2.1 0 - 1) / δ_s := by
        have := (div_lt_div_iff_of_pos_right hδ0).mpr (by linarith [hqI.1] : -δ_s < q.1.2.1 0 - 1)
        rw [neg_div, div_self hδ0.ne'] at this; linarith
      have h2 : 1 + (q.1.2.1 0 - 1) / δ_s < 2 := by
        have := (div_lt_div_iff_of_pos_right hδ0).mpr (by linarith [hqI.2] : q.1.2.1 0 - 1 < δ_s)
        rw [div_self hδ0.ne'] at this; linarith
      rw [mkHalfClamped_val_zero, max_eq_left h1.le]; exact ⟨h1, h2⟩⟩
  refine ⟨U_S,
    { toEquiv :=
        { toFun := fun p ↦ ⟨toF_raw p, htoF_mem p⟩, invFun := invF
          left_inv := fun p ↦ by
            have hw := (htoF_mem p).1
            have hsy : cW.symmVal ⟨ιS (toF_raw p).val, hw⟩ = (⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀) := by
              have := cW.symmVal_val ⟨(⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀), hs₀_lt⟩
              convert this using 2; exact Subtype.ext (htoF_val p)
            have hq : seamDiffeo D_Z q₀ ⟨(cW.symmVal ⟨ιS (toF_raw p).val, hw⟩).1.val, (htoF_mem p).2.choose⟩ = scaleSeam p := by
              have hsub : (⟨(cW.symmVal ⟨ιS (toF_raw p).val, hw⟩).1.val, (htoF_mem p).2.choose⟩ : gluedSeamOpen D_Z) =
                  (seamDiffeo D_Z q₀).symm (scaleSeam p) :=
                Subtype.ext (congrArg (fun q : Z × EuclideanHalfSpace 1 ↦ q.1.val) hsy)
              rw [hsub, (seamDiffeo D_Z q₀).apply_symm_apply]
            apply Subtype.ext; refine Prod.ext (by change (seamDiffeo D_Z q₀ _).1.1 = p.1.1; rw [hq, hsc_eq p]) ?_
            ext i; rw [Subsingleton.elim i 0]
            change (mkHalfClamped (1 + ((seamDiffeo D_Z q₀ _).1.2.1 0 - 1) / δ_s)).1 0 = p.1.2.1 0
            rw [hq, hsc_eq p]
            change (mkHalfClamped (1 + ((mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))).1 0 - 1) / δ_s)).1 0 = p.1.2.1 0
            have hinner : (mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))).1 0 = 1 + δ_s * (p.1.2.1 0 - 1) := by
              rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(hsc_bounds p).1])]
            rw [hinner, show 1 + (1 + δ_s * (p.1.2.1 0 - 1) - 1) / δ_s = p.1.2.1 0 by field_simp [hδ0.ne']; ring,
              mkHalfClamped_val_zero, max_eq_left p.2.1.le]
          right_inv := fun w ↦ by
            apply Subtype.ext; apply ClosedAsHalf.ext; apply hιS_inj; rw [htoF_val (invF w)]
            set r := cW.symmVal ⟨ιS w.1.val, w.2.1⟩
            set q := seamDiffeo D_Z q₀ ⟨r.1.val, w.2.2.choose⟩
            have hqI := w.2.2.choose_spec.2
            have hsc : scaleSeam (invF w) = q := by
              rw [hsc_eq (invF w)]; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
              have h1 : 0 < 1 + (q.1.2.1 0 - 1) / δ_s := by
                have := (div_lt_div_iff_of_pos_right hδ0).mpr (by linarith [hqI.1] : -δ_s < q.1.2.1 0 - 1)
                rw [neg_div, div_self hδ0.ne'] at this; linarith
              change (mkHalfClamped (1 + δ_s * ((mkHalfClamped (1 + (q.1.2.1 0 - 1) / δ_s)).1 0 - 1))).1 0 = q.1.2.1 0
              rw [mkHalfClamped_val_zero, mkHalfClamped_val_zero, max_eq_left h1.le,
                show 1 + δ_s * (1 + (q.1.2.1 0 - 1) / δ_s - 1) = q.1.2.1 0 by field_simp [hδ0.ne']; ring,
                max_eq_left q.1.2.2]
            have hzEq : (⟨((seamDiffeo D_Z q₀).symm (scaleSeam (invF w))).1⟩ : Z) = r.1 := by
              rw [hsc, (seamDiffeo D_Z q₀).symm_apply_apply]
            have hwEq : ιS w.1.val = cW.val ⟨r, cW.symmVal_mem_collar ⟨ιS w.1.val, w.2.1⟩⟩ :=
              (cW.val_symmVal ⟨ιS w.1.val, w.2.1⟩).symm
            have hrM : r.1.val ∈ D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s := by
              rw [← congrArg EmptyBdyClosed.val hzEq]; exact hscaleSeam_Mext (invF w)
            have hO₂ : ιS w.1.val ∈ O₂ := hwEq ▸ hMext_O₂ r.1 r.2 (cW.symmVal_mem_collar _) hrM
              (by linarith [w.2.2.choose_spec.1.2])
            have hGp := hS_G w.1.val; rw [hρO₂ _ hO₂, mul_one, hwEq, hstep_val] at hGp
            have hrs₀ : r.2.1 0 = s₀ := (hstep_uniq (r.2.1 0)).mp hGp
            rw [hwEq]; congr 1; apply Subtype.ext; refine Prod.ext hzEq ?_
            ext i; rw [Subsingleton.elim i 0]; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1]), hrs₀] }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff, contMDiff_into_closedAsHalf_iff,
          contMDiff_into_twoSidedSeam_iff D_W hDψ]
        have hsc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ scaleSeam := by
          rw [BoundaryCollar.contMDiff_opens_iff]
          exact ((contMDiff_fst.comp contMDiff_subtype_val).prodMk
            (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
              (contMDiff_const.add (contMDiff_const.mul ((contMDiff_halfCoord.comp
                (contMDiff_snd.comp contMDiff_subtype_val)).sub contMDiff_const))).contMDiffOn
              fun p _ ↦ by change 0 ≤ 1 + δ_s * (p.1.2.1 0 - 1); linarith [(hsc_bounds p).1]))).congr fun p ↦ congrArg Subtype.val (hsc_eq p)
        have hz : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞
            (fun p : seamOpen N₁ ↦ (⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩ : Z)) :=
          EmptyBdyClosed.contMDiff_to_iff.mpr (contMDiff_subtype_val.comp ((seamDiffeo D_Z q₀).symm.contMDiff.comp hsc))
        have hc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
            (fun p : seamOpen N₁ ↦ cW.val ⟨(⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀), hs₀_lt⟩) :=
          contMDiff_subtype_val.comp (cW.toDiffeomorph.contMDiff.comp
            (BoundaryCollar.contMDiff_opens_iff.mpr (hz.prodMk contMDiff_const)))
        exact hc.congr fun p ↦ htoF_val p
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hιS_half : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
            (fun p : ClosedAsHalf d S ↦ ιS p.val) :=
          contMDiff_from_closedAsHalf_iff.mpr hιS_sm
        have hW : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
            (fun w : U_S ↦ (⟨ιS w.1.val, w.2.1⟩ : cW.targetOpen)) :=
          BoundaryCollar.contMDiff_opens_iff.mpr (hιS_half.comp contMDiff_subtype_val)
        have hZ : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
            (fun w : U_S ↦ (⟨(cW.symmVal ⟨ιS w.1.val, w.2.1⟩).1.val, w.2.2.choose⟩ : gluedSeamOpen D_Z)) :=
          BoundaryCollar.contMDiff_opens_iff.mpr (EmptyBdyClosed.contMDiff_to_iff.mp
            (contMDiff_fst.comp (contMDiff_subtype_val.comp (cW.toDiffeomorph.symm.contMDiff.comp hW))))
        have hq := contMDiff_subtype_val.comp ((seamDiffeo D_Z q₀).contMDiff.comp hZ)
        exact (contMDiff_fst.comp hq).prodMk
          (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
            (contMDiff_const.add (((contMDiff_halfCoord.comp (contMDiff_snd.comp hq)).sub contMDiff_const).div_const δ_s)).contMDiffOn
            fun w _ ↦ by
              have hqI := w.2.2.choose_spec.2
              have hdiv := (div_lt_div_iff_of_pos_right hδ0).mpr
                (show -δ_s < (seamDiffeo D_Z q₀ ⟨(cW.symmVal ⟨ιS w.1.val, w.2.1⟩).1.val, w.2.2.choose⟩).1.2.1 0 - 1 by linarith [hqI.1])
              rw [neg_div, div_self hδ0.ne'] at hdiv; linarith)) },
    fun _ ↦ rfl⟩

include hδ4 hstep_s₀ hstep_uniq hρO₂ hMext_O₂ hιS_inj hS_G hS_surj D_W hDψ in
private lemma buildSliceTwoSided_D :
    ∃ (D_S : TwoSidedCollarData d N₁ (ClosedAsHalf d S)) (sliceM₁ : M₁ → ClosedAsHalf d S) (U_int₁ : Opens (ClosedAsHalf d S)),
      (∀ x : M₁, ιS (sliceM₁ x).val = cW.val ⟨(⟨(fullGluingData c₁ cV h1r hVr).ι₁ x⟩, mkHalfClamped s₀), by
          change (mkHalfClamped s₀).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]⟩) ∧
      Function.Injective sliceM₁ ∧
      (∀ p : ClosedAsHalf d S, p ∈ U_int₁ ↔ ∃ hw : ιS p.val ∈ cW.target,
        (cW.symmVal ⟨ιS p.val, hw⟩).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧ (cW.symmVal ⟨ιS p.val, hw⟩).1.val ∈ (fullGluingData c₁ cV h1r hVr).U₁) ∧
      (∀ p : ClosedAsHalf d S, p ∈ U_int₁ ↔ ∃ x : M₁, x ∉ Set.range c₁.bdy ∧ sliceM₁ x = p) ∧
      D_S.P_lo = Set.range sliceM₁ ∧ D_S.P_hi = (U_int₁ : Set (ClosedAsHalf d S))ᶜ ∧
      ∀ p : collarOpen N₁, ((CutHi.collar D_S.flip).val p).val = sliceM₁ ((shrinkCollar c₁ δ_s hδ0 (by linarith)).val p) := by
  let D_Z := fullGluingData c₁ cV h1r hVr
  let Z := EmptyBdyClosed d D_Z.GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)
  have hιS_sm : ContMDiff (𝓡 (d + 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ ιS :=
    (contMDiff_into_twoSidedSeam_iff D_W hDψ (h := id)).mp contMDiff_id
  have hstep_val : ∀ p : collarOpen Z, collarStep cW (cW.val p) = smoothStep (1 / 32) (1 / 16) (p.1.2.1 0) :=
    fun p ↦ by unfold collarStep; rw [dif_pos (cW.val_mem_target p), cW.symmVal_val p]
  have hs₀_lt : (mkHalfClamped s₀).1 0 < 1 := by
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]
  have hs₀_pos : 0 < (mkHalfClamped s₀).1 0 := by
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.1]
  have hs₀_le8 : (mkHalfClamped s₀).1 0 ≤ 1 / 8 := by
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]
  have hslice_ex : ∀ z : Z, z.val ∈ D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s →
      ∃ p : S, ιS p = cW.val ⟨(z, mkHalfClamped s₀), hs₀_lt⟩ := fun z hz ↦ by
    refine hS_surj _ (collar_val_notMem_bdy_of_pos cW hs₀_pos) ?_
    rw [hρO₂ _ (hMext_O₂ z (mkHalfClamped s₀) hs₀_lt hz hs₀_le8), mul_one, hstep_val,
      mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]
    exact hstep_s₀
  -- Slice embedding `M₁ → ClosedAsHalf d S`.
  let sliceM₁ : M₁ → ClosedAsHalf d S := fun x ↦
    ⟨Classical.choose (hslice_ex ⟨D_Z.ι₁ x⟩ (Or.inl ⟨x, mem_univ _, rfl⟩))⟩
  have hsliceM₁_val : ∀ x : M₁, ιS (sliceM₁ x).val = cW.val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩ :=
    fun x ↦ Classical.choose_spec (hslice_ex ⟨D_Z.ι₁ x⟩ (Or.inl ⟨x, mem_univ _, rfl⟩))
  have hsliceM₁_inj : Function.Injective sliceM₁ := fun x₁ x₂ h ↦ by
    have hv : cW.val ⟨(⟨D_Z.ι₁ x₁⟩, mkHalfClamped s₀), hs₀_lt⟩ =
        cW.val ⟨(⟨D_Z.ι₁ x₂⟩, mkHalfClamped s₀), hs₀_lt⟩ := by
      rw [← hsliceM₁_val x₁, ← hsliceM₁_val x₂, h]
    have hz : (⟨D_Z.ι₁ x₁⟩ : Z) = ⟨D_Z.ι₁ x₂⟩ :=
      congrArg Prod.fst (congrArg Subtype.val (cW.toDiffeomorph.injective (Subtype.ext hv)))
    exact D_Z.ι₁_injective (congrArg EmptyBdyClosed.val hz)
  have hsliceM₁_cont : Continuous sliceM₁ := by
    refine ClosedAsHalf.toHomeomorph.symm.continuous.comp ?_
    have h1mem : ∀ p : S, (p, mkHalfClamped 1) ∈ seamOpen S := fun _ ↦ by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]
    have hmemU : ∀ x : M₁, cW.val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩ ∈ D_W.U := fun x ↦ by
      rw [← hsliceM₁_val x, ← hDψ (sliceM₁ x).val]; exact (D_W.ψ _).2
    have hcontW : Continuous (fun x : M₁ ↦ (⟨cW.val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩, hmemU x⟩ : D_W.U)) :=
      ((continuous_subtype_val.comp cW.toDiffeomorph.continuous).comp
        (((EmptyBdyClosed.toHomeomorph.symm.continuous.comp D_Z.continuous_ι₁).prodMk continuous_const).subtype_mk _)).subtype_mk _
    exact (continuous_fst.comp (continuous_subtype_val.comp (D_W.ψ.symm.continuous.comp hcontW))).congr fun x ↦ by
      have hEq : (⟨cW.val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩, hmemU x⟩ : D_W.U) =
          D_W.ψ ⟨((sliceM₁ x).val, mkHalfClamped 1), h1mem _⟩ := Subtype.ext ((hsliceM₁_val x).symm.trans (hDψ _).symm)
      dsimp only [Function.comp_apply]; rw [hEq, D_W.ψ.symm_apply_apply]
  -- Open set `U_int₁` of interior `M₁` slice points in `ClosedAsHalf d S`.
  have hU₁_open : IsOpen {p : ClosedAsHalf d S | ∃ hw : ιS p.val ∈ cW.target,
      (cW.symmVal ⟨ιS p.val, hw⟩).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧ (cW.symmVal ⟨ιS p.val, hw⟩).1.val ∈ D_Z.U₁} := by
    let g : ClosedAsHalf d S → W := fun p ↦ ιS p.val
    have hg : Continuous g := hιS_sm.continuous.comp ClosedAsHalf.toHomeomorph.continuous
    let V₀ : Set cW.targetOpen :=
      {u | (cW.symmVal u).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧ (cW.symmVal u).1.val ∈ D_Z.U₁}
    have hV₀ : IsOpen V₀ :=
      (isOpen_Ioo.preimage (continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp cW.toDiffeomorph.symm.continuous)))).inter
        (D_Z.isOpen_U₁.preimage (EmptyBdyClosed.toHomeomorph.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp cW.toDiffeomorph.symm.continuous))))
    have hEq : {p : ClosedAsHalf d S | ∃ hw : ιS p.val ∈ cW.target,
        (cW.symmVal ⟨ιS p.val, hw⟩).2.1 0 ∈ Ioo (1 / 32) (1 / 16) ∧ (cW.symmVal ⟨ιS p.val, hw⟩).1.val ∈ D_Z.U₁} =
        g ⁻¹' (Subtype.val '' V₀) := by
      ext p; simp only [mem_ofPred_eq, mem_preimage, mem_image, Subtype.exists]
      exact ⟨fun ⟨hw, h1, h2⟩ ↦ ⟨ιS p.val, hw, ⟨h1, h2⟩, rfl⟩,
        fun ⟨_, hw, ⟨h1, h2⟩, hEq⟩ ↦ by change _ = ιS p.val at hEq; exact hEq ▸ ⟨hw, h1, h2⟩⟩
    rw [hEq]; exact (cW.isOpen_target.isOpenMap_subtype_val _ hV₀).preimage hg
  let U_int₁ : Opens (ClosedAsHalf d S) := ⟨_, hU₁_open⟩
  let P_lo : Set (ClosedAsHalf d S) := Set.range sliceM₁
  let P_hi : Set (ClosedAsHalf d S) := (U_int₁ : Set (ClosedAsHalf d S))ᶜ
  have hP_lo_cl : IsClosed P_lo := (isCompact_range hsliceM₁_cont).isClosed
  have hP_hi_cl : IsClosed P_hi := U_int₁.isOpen.isClosed_compl
  have hU_int₁_eq : ∀ p : ClosedAsHalf d S, p ∈ U_int₁ ↔ ∃ x : M₁, x ∉ Set.range c₁.bdy ∧ sliceM₁ x = p := fun p ↦ by
    constructor
    · rintro ⟨hw, hs_Ioo, ⟨x, hx, hιx⟩⟩
      set r := cW.symmVal ⟨ιS p.val, hw⟩
      have hr1 : r.1 = ⟨D_Z.ι₁ x⟩ := EmptyBdyClosed.ext hιx.symm
      have hwEq : ιS p.val = cW.val ⟨r, cW.symmVal_mem_collar ⟨ιS p.val, hw⟩⟩ := (cW.val_symmVal ⟨ιS p.val, hw⟩).symm
      have hO₂ : ιS p.val ∈ O₂ := hwEq ▸ hMext_O₂ r.1 r.2 (cW.symmVal_mem_collar _)
        (hr1 ▸ Or.inl ⟨x, mem_univ _, rfl⟩) (by linarith [hs_Ioo.2])
      have hGp := hS_G p.val; rw [hρO₂ _ hO₂, mul_one, hwEq, hstep_val] at hGp
      have hrs₀ : r.2.1 0 = s₀ := (hstep_uniq (r.2.1 0)).mp hGp
      refine ⟨x, hx, ClosedAsHalf.ext (hιS_inj ?_)⟩
      rw [hsliceM₁_val x, hwEq]; congr 1; apply Subtype.ext; refine Prod.ext hr1.symm ?_
      ext i; rw [Subsingleton.elim i 0]; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1]), hrs₀]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hsliceM₁_val x ▸ cW.val_mem_target _, ?_, ?_⟩
      · have hsy : cW.symmVal ⟨ιS (sliceM₁ x).val, hsliceM₁_val x ▸ cW.val_mem_target _⟩ = (⟨D_Z.ι₁ x⟩, mkHalfClamped s₀) := by
          have := cW.symmVal_val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩; convert this using 2; exact Subtype.ext (hsliceM₁_val x)
        rw [hsy, mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; exact hs₀
      · have hsy : cW.symmVal ⟨ιS (sliceM₁ x).val, hsliceM₁_val x ▸ cW.val_mem_target _⟩ = (⟨D_Z.ι₁ x⟩, mkHalfClamped s₀) := by
          have := cW.symmVal_val ⟨(⟨D_Z.ι₁ x⟩, mkHalfClamped s₀), hs₀_lt⟩; convert this using 2; exact Subtype.ext (hsliceM₁_val x)
        rw [hsy]; exact ⟨x, hx, rfl⟩
  have hunion : P_lo ∪ P_hi = Set.univ := by
    ext p; simp only [mem_union, mem_univ, iff_true]; by_cases hp : p ∈ U_int₁
    · obtain ⟨x, _, rfl⟩ := (hU_int₁_eq p).mp hp; exact Or.inl ⟨x, rfl⟩
    · exact Or.inr hp
  -- Construct `D_S` by splitting on `Nonempty N₁` vs `IsEmpty N₁`.
  by_cases hN : Nonempty N₁
  ·
      obtain ⟨q₀⟩ := hN
      have hsc_bounds : ∀ p : seamOpen N₁,
          1 - δ_s < 1 + δ_s * (p.1.2.1 0 - 1) ∧ 1 + δ_s * (p.1.2.1 0 - 1) < 1 + δ_s := fun p ↦
        ⟨by linarith [mul_lt_mul_of_pos_left (show (-1 : ℝ) < p.1.2.1 0 - 1 by linarith [p.2.1]) hδ0],
         by linarith [mul_lt_mul_of_pos_left (show p.1.2.1 0 - 1 < 1 by linarith [p.2.2]) hδ0]⟩
      have hseam_mem : ∀ p : seamOpen N₁, (p.1.1, mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))) ∈ seamOpen N₁ := fun p ↦ by
        change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2
        rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(hsc_bounds p).1])]
        exact ⟨by linarith [(hsc_bounds p).1], by linarith [(hsc_bounds p).2]⟩
      let scaleSeam : seamOpen N₁ → seamOpen N₁ := fun p ↦ ⟨(p.1.1, mkHalfClamped (1 + δ_s * (p.1.2.1 0 - 1))), hseam_mem p⟩
      have hscaleSeam_Mext : ∀ p : seamOpen N₁, ((seamDiffeo D_Z q₀).symm (scaleSeam p)).1 ∈
          D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s := fun p ↦ by
        change D_Z.seamInvFun q₀ (scaleSeam p).1 ∈ _
        have hτ : (scaleSeam p).1.2.1 0 = 1 + δ_s * (p.1.2.1 0 - 1) := by
          change (mkHalfClamped _).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(hsc_bounds p).1])]
        by_cases hle : (scaleSeam p).1.2.1 0 ≤ 1
        · obtain ⟨_, hEq⟩ := D_Z.seamInvFun_of_le q₀ (scaleSeam p).2.1 hle
          rw [hEq]; exact Or.inl ⟨_, mem_univ _, rfl⟩
        · obtain ⟨_, hEq⟩ := D_Z.seamInvFun_of_gt q₀ (lt_of_not_ge hle) (scaleSeam p).2.2
          rw [hEq]; refine Or.inr ⟨_, ⟨cV.val_mem_target _, ?_⟩, rfl⟩
          rw [cV.symmVal_val]; change (mkHalfClamped ((scaleSeam p).1.2.1 0 - 1)).1 0 ≤ δ_s
          rw [mkHalfClamped_val_zero, max_eq_left (by linarith [lt_of_not_ge hle]), hτ]; linarith [(hsc_bounds p).2]
      let toF_raw : seamOpen N₁ → ClosedAsHalf d S := fun p ↦
        ⟨Classical.choose (hslice_ex ⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩ (hscaleSeam_Mext p))⟩
      have htoF_val : ∀ p : seamOpen N₁, ιS (toF_raw p).val =
          cW.val ⟨(⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩, mkHalfClamped s₀), hs₀_lt⟩ :=
        fun p ↦ Classical.choose_spec (hslice_ex ⟨((seamDiffeo D_Z q₀).symm (scaleSeam p)).1⟩ (hscaleSeam_Mext p))
      obtain ⟨U_S, ψ_S, hψ_S_coe⟩ := buildSliceSeamDiffeo c₁ cV h1r hVr cW hδ0 hδ4 hs₀
        hstep_uniq hρO₂ hMext_O₂ ιS hιS_inj hS_G D_W hDψ q₀ scaleSeam (fun _ ↦ rfl) hscaleSeam_Mext toF_raw htoF_val
      have htoF_one : ∀ (q : N₁) (h1 : (q, mkHalfClamped 1) ∈ seamOpen N₁),
          toF_raw ⟨(q, mkHalfClamped 1), h1⟩ = sliceM₁ (c₁.bdy q) := fun q h1 ↦ by
        apply ClosedAsHalf.ext; apply hιS_inj; rw [htoF_val, hsliceM₁_val]
        have hτ1 : (scaleSeam ⟨(q, mkHalfClamped 1), h1⟩).1.2.1 0 = 1 := by
          change (mkHalfClamped (1 + δ_s * ((mkHalfClamped 1).1 0 - 1))).1 0 = 1; simp [mkHalfClamped_val_zero]
        obtain ⟨hlt, hSe⟩ := D_Z.seamInvFun_of_le q₀ (by linarith) hτ1.le
        have hcb : c₁.val ⟨(q, mkHalfClamped (1 - (scaleSeam ⟨(q, mkHalfClamped 1), h1⟩).1.2.1 0)), hlt⟩ = c₁.bdy q := by
          change c₁.val _ = c₁.val ⟨(q, 0), mem_collarDomain_zero q⟩
          congr 1; apply Subtype.ext; refine Prod.ext rfl ?_
          ext i; rw [Subsingleton.elim i 0]; rw [mkHalfClamped_val_zero, hτ1]; norm_num
        have hzEq : (⟨((seamDiffeo D_Z q₀).symm (scaleSeam ⟨(q, mkHalfClamped 1), h1⟩)).1⟩ : Z) = ⟨D_Z.ι₁ (c₁.bdy q)⟩ :=
          EmptyBdyClosed.ext (hSe.trans (congrArg D_Z.ι₁ hcb))
        congr 1; exact Subtype.ext (Prod.ext hzEq rfl)
      have htau_eq : ∀ p : seamOpen N₁, (scaleSeam p).1.2.1 0 = 1 + δ_s * (p.1.2.1 0 - 1) := fun p ↦ by
        change (mkHalfClamped _).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [(hsc_bounds p).1])]
      have hmem_lo : ∀ p : seamOpen N₁, (ψ_S p).1 ∈ P_lo ↔ p.1.2.1 0 ≤ 1 := fun p ↦ by
        rw [hψ_S_coe p]; have hτ := htau_eq p
        constructor
        · rintro ⟨x, hx⟩
          have hv : ((seamDiffeo D_Z q₀).symm (scaleSeam p)).1 = D_Z.ι₁ x := by
            have := (htoF_val p).symm.trans (congrArg (fun u : ClosedAsHalf d S ↦ ιS u.val) hx.symm)
            rw [hsliceM₁_val x] at this
            exact congrArg EmptyBdyClosed.val (congrArg Prod.fst (congrArg Subtype.val
              (cW.toDiffeomorph.injective (Subtype.ext this))))
          by_contra hgt
          have hgt_τ : 1 < (scaleSeam p).1.2.1 0 := by
            rw [hτ]; linarith [mul_pos hδ0 (sub_pos.mpr (not_le.mp hgt))]
          obtain ⟨hlt, hEq⟩ := D_Z.seamInvFun_of_gt q₀ hgt_τ (scaleSeam p).2.2
          have hpos : 0 < (mkHalfClamped ((scaleSeam p).1.2.1 0 - 1)).1 0 := by
            rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith
          have hnb : cV.val ⟨(p.1.1, mkHalfClamped ((scaleSeam p).1.2.1 0 - 1)), hlt⟩ ∉ Set.range cV.bdy := by
            rw [hVr]; exact collar_val_notMem_bdy_of_pos cV hpos
          rcases D_Z.ι₁_eq_ι₂_iff.mp (hv.symm.trans hEq) with ⟨n, _, hn⟩
          exact hnb ⟨n, hn.symm⟩
        · intro hle
          have hle_τ : (scaleSeam p).1.2.1 0 ≤ 1 := by
            rw [hτ]; linarith [mul_nonpos_of_nonneg_of_nonpos hδ0.le (sub_nonpos.mpr hle)]
          obtain ⟨hlt, hEq⟩ := D_Z.seamInvFun_of_le q₀ (scaleSeam p).2.1 hle_τ
          refine ⟨c₁.val ⟨(p.1.1, mkHalfClamped (1 - (scaleSeam p).1.2.1 0)), hlt⟩, ClosedAsHalf.ext (hιS_inj ?_)⟩
          rw [hsliceM₁_val, htoF_val p]
          exact congrArg cW.val (Subtype.ext (Prod.ext (EmptyBdyClosed.ext hEq.symm) rfl))
      have hmem_hi : ∀ p : seamOpen N₁, (ψ_S p).1 ∈ P_hi ↔ 1 ≤ p.1.2.1 0 := fun p ↦ by
        rw [hψ_S_coe p]; have hτ := htau_eq p
        change toF_raw p ∉ U_int₁ ↔ 1 ≤ p.1.2.1 0
        rw [hU_int₁_eq, not_exists]; constructor
        · intro hnot; by_contra hlt1
          have hlt_τ : (scaleSeam p).1.2.1 0 < 1 := by
            rw [hτ]; linarith [mul_neg_of_pos_of_neg hδ0 (sub_neg.mpr (not_le.mp hlt1))]
          obtain ⟨hlt, hEq⟩ := D_Z.seamInvFun_of_le q₀ (scaleSeam p).2.1 hlt_τ.le
          have hpos : 0 < (mkHalfClamped (1 - (scaleSeam p).1.2.1 0)).1 0 := by
            rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith
          refine hnot (c₁.val ⟨(p.1.1, mkHalfClamped (1 - (scaleSeam p).1.2.1 0)), hlt⟩)
            ⟨by rw [h1r]; exact collar_val_notMem_bdy_of_pos c₁ hpos, ClosedAsHalf.ext (hιS_inj ?_)⟩
          rw [hsliceM₁_val, htoF_val p]
          exact congrArg cW.val (Subtype.ext (Prod.ext (EmptyBdyClosed.ext hEq.symm) rfl))
        · rintro hge x ⟨hx, hxEq⟩
          have hv : ((seamDiffeo D_Z q₀).symm (scaleSeam p)).1 = D_Z.ι₁ x := by
            have := (htoF_val p).symm.trans (congrArg (fun u : ClosedAsHalf d S ↦ ιS u.val) hxEq.symm)
            rw [hsliceM₁_val x] at this
            exact congrArg EmptyBdyClosed.val (congrArg Prod.fst (congrArg Subtype.val
              (cW.toDiffeomorph.injective (Subtype.ext this))))
          rcases eq_or_lt_of_le hge with h1 | hgt1
          · obtain ⟨hlt, hEq⟩ := D_Z.seamInvFun_of_le q₀ (scaleSeam p).2.1 (by rw [hτ, ← h1]; linarith)
            have h0 : mkHalfClamped (1 - (scaleSeam p).1.2.1 0) = 0 := by
              ext i; rw [Subsingleton.elim i 0]; rw [mkHalfClamped_val_zero, hτ, ← h1]; norm_num
            have hcb : c₁.val ⟨(p.1.1, mkHalfClamped (1 - (scaleSeam p).1.2.1 0)), hlt⟩ = c₁.bdy p.1.1 := by
              change c₁.val _ = c₁.val ⟨(p.1.1, 0), mem_collarDomain_zero p.1.1⟩
              congr 1; exact Subtype.ext (Prod.ext rfl h0)
            exact hx ⟨p.1.1, D_Z.ι₁_injective ((congrArg D_Z.ι₁ hcb).symm.trans (hEq.symm.trans hv))⟩
          · have hgt_τ : 1 < (scaleSeam p).1.2.1 0 := by
              rw [hτ]; linarith [mul_pos hδ0 (sub_pos.mpr hgt1)]
            obtain ⟨_, hEq⟩ := D_Z.seamInvFun_of_gt q₀ hgt_τ (scaleSeam p).2.2
            rcases D_Z.ι₁_eq_ι₂_iff.mp (hv.symm.trans hEq) with ⟨n, hn, _⟩
            exact hx ⟨n, hn.symm⟩
      let D_S : TwoSidedCollarData d N₁ (ClosedAsHalf d S) :=
        { U := U_S, ψ := ψ_S, P_lo := P_lo, P_hi := P_hi
          isClosed_lo := hP_lo_cl, isClosed_hi := hP_hi_cl, union_eq := hunion
          U_disj_bdy := by rw [ClosedAsHalf.boundary_eq_empty]; exact disjoint_empty _
          mem_lo_iff := hmem_lo, mem_hi_iff := hmem_hi
          inter_eq := by
            ext p; constructor
            · rintro ⟨⟨x, rfl⟩, hhi⟩
              have hx : x ∈ Set.range c₁.bdy := by
                by_contra hnot; exact hhi ((hU_int₁_eq _).mpr ⟨x, hnot, rfl⟩)
              rcases hx with ⟨q, rfl⟩; exact ⟨q, (hψ_S_coe _).trans (htoF_one q _)⟩
            · rintro ⟨q, rfl⟩
              dsimp only; rw [hψ_S_coe, htoF_one q _]
              refine ⟨⟨c₁.bdy q, rfl⟩, fun hU ↦ ?_⟩
              obtain ⟨x, hx, hxEq⟩ := (hU_int₁_eq _).mp hU; exact hx ⟨q, hsliceM₁_inj hxEq.symm⟩ }
      refine ⟨D_S, sliceM₁, U_int₁, hsliceM₁_val, hsliceM₁_inj, fun _ ↦ Iff.rfl, hU_int₁_eq, rfl, rfl, fun p ↦ ?_⟩
      apply ClosedAsHalf.ext; apply hιS_inj
      change ιS (ψ_S (seamFlipDiffeo (d := d) N₁ (CutHi.shiftToSeam p))).1.val = _
      rw [hψ_S_coe, htoF_val, hsliceM₁_val]
      have hδp : δ_s * p.1.2.1 0 < δ_s := by linarith [mul_lt_mul_of_pos_left (show p.1.2.1 0 < 1 from p.2) hδ0]
      have hδp0 : 0 ≤ δ_s * p.1.2.1 0 := mul_nonneg hδ0.le p.1.2.2
      have hτ : (scaleSeam (seamFlipDiffeo (d := d) N₁ (CutHi.shiftToSeam p))).1.2.1 0 = 1 - δ_s * p.1.2.1 0 := by
        change (mkHalfClamped (1 + δ_s * ((mkHalfClamped (2 - (mkHalfClamped (1 + p.1.2.1 0)).1 0)).1 0 - 1))).1 0 = _
        have hp0 := p.1.2.2; have hp1 : p.1.2.1 0 < 1 := p.2
        simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 1 + p.1.2.1 0),
          max_eq_left (by linarith : (0 : ℝ) ≤ 2 - (1 + p.1.2.1 0))]
        rw [show 1 + δ_s * (2 - (1 + p.1.2.1 0) - 1) = 1 - δ_s * p.1.2.1 0 by ring, max_eq_left (by linarith)]
      obtain ⟨hlt, hSe⟩ := D_Z.seamInvFun_of_le q₀ (by rw [hτ]; linarith) (by rw [hτ]; linarith)
      have hcb : c₁.val ⟨(p.1.1, mkHalfClamped (1 - (scaleSeam (seamFlipDiffeo (d := d) N₁ (CutHi.shiftToSeam p))).1.2.1 0)), hlt⟩ =
          (shrinkCollar c₁ δ_s hδ0 (by linarith)).val p := by
        change c₁.val _ = c₁.val _
        congr 1; apply Subtype.ext; refine Prod.ext rfl ?_
        ext i; rw [Subsingleton.elim i 0]
        change (mkHalfClamped (1 - (scaleSeam (seamFlipDiffeo (d := d) N₁ (CutHi.shiftToSeam p))).1.2.1 0)).1 0 =
          (mkHalfClamped (δ_s * p.1.2.1 0)).1 0
        rw [hτ, show 1 - (1 - δ_s * p.1.2.1 0) = δ_s * p.1.2.1 0 by ring]
      have hSe' : ((seamDiffeo D_Z q₀).symm (scaleSeam (seamFlipDiffeo (d := d) N₁ (CutHi.shiftToSeam p)))).1 =
          D_Z.ι₁ ((shrinkCollar c₁ δ_s hδ0 (by linarith)).val p) :=
        hSe.trans (congrArg D_Z.ι₁ hcb)
      congr 1; exact Subtype.ext (Prod.ext (EmptyBdyClosed.ext hSe') rfl)
  ·
      have _ : IsEmpty N₁ := not_nonempty_iff.mp hN
      let ψ_E : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (seamOpen N₁) (⊥ : Opens (ClosedAsHalf d S)) ∞ :=
        ⟨⟨fun p ↦ isEmptyElim p.1.1, fun w ↦ False.elim w.2, fun p ↦ isEmptyElim p.1.1, fun w ↦ False.elim w.2⟩,
          fun p ↦ isEmptyElim p.1.1, fun w ↦ False.elim w.2⟩
      let D_E : TwoSidedCollarData d N₁ (ClosedAsHalf d S) :=
        { U := ⊥, ψ := ψ_E, P_lo := P_lo, P_hi := P_hi, isClosed_lo := hP_lo_cl, isClosed_hi := hP_hi_cl
          union_eq := hunion, U_disj_bdy := disjoint_bot_left
          mem_lo_iff := fun p ↦ isEmptyElim p.1.1, mem_hi_iff := fun p ↦ isEmptyElim p.1.1
          inter_eq := by
            ext p; simp only [mem_inter_iff, mem_range, IsEmpty.exists_iff, iff_false, not_and]
            rintro ⟨x, rfl⟩; exact not_not.mpr ((hU_int₁_eq _).mpr ⟨x, fun ⟨q, _⟩ ↦ isEmptyElim q, rfl⟩) }
      exact ⟨D_E, sliceM₁, U_int₁, hsliceM₁_val, hsliceM₁_inj, fun _ ↦ Iff.rfl, hU_int₁_eq, rfl, rfl,
        fun p ↦ isEmptyElim p.1.1⟩

include hδ4 hstep_s₀ hstep_uniq hρO₂ hMext_O₂ hιS_inj hS_G hS_surj D_W hDψ in
/-- Decompose a regular level hypersurface `S ⊆ W` into `CutLo D_S ≃ₘ^∞ M₁` and a
complementary piece `CutHi D_S` avoiding the interior `U₁` of `M₁`. -/
lemma buildSliceTwoSided :
    ∃ (D_S : TwoSidedCollarData d N₁ (ClosedAsHalf d S))
      (Φ_M₁ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (CutLo D_S) M₁ ∞),
      (∀ p : CutLo D_S, ιS p.val.val = cW.val ⟨(⟨(fullGluingData c₁ cV h1r hVr).ι₁ (Φ_M₁ p)⟩, mkHalfClamped s₀), by
          change (mkHalfClamped s₀).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]⟩) ∧
      (∀ q : N₁, Φ_M₁ ((CutHi.collar D_S.flip).bdy q) = c₁.bdy q) ∧
      (∀ p : CutHi D_S, ∀ hw : ιS p.val.val ∈ cW.target,
        (cW.symmVal ⟨ιS p.val.val, hw⟩).2.1 0 ∈ Ioo (1 / 32) (1 / 16) →
        (cW.symmVal ⟨ιS p.val.val, hw⟩).1.val ∉ (fullGluingData c₁ cV h1r hVr).U₁) := by
  let D_Z := fullGluingData c₁ cV h1r hVr
  let Z := EmptyBdyClosed d D_Z.GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)
  have hιS_sm : ContMDiff (𝓡 (d + 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ ιS :=
    (contMDiff_into_twoSidedSeam_iff D_W hDψ (h := id)).mp contMDiff_id
  have hs₀_lt : (mkHalfClamped s₀).1 0 < 1 := by
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]
  obtain ⟨D_S, sliceM₁, U_int₁, hsliceM₁_val, hsliceM₁_inj, hU_int₁_def, hU_int₁_eq, hD_lo, hD_hi, hD_col⟩ :=
    buildSliceTwoSided_D c₁ cV h1r hVr cW hδ0 hδ4 hs₀ hstep_s₀ hstep_uniq hρO₂ hMext_O₂ ιS hιS_inj hS_G hS_surj D_W hDψ
  -- Construct `Φ_M₁ : CutLo D_S ≃ₘ^∞ M₁`.
  have hlo_mem : ∀ p : CutLo D_S, ∃ x : M₁, sliceM₁ x = p.val := fun p ↦ by
    have := p.mem; change p.val ∈ D_S.P_lo at this; rwa [hD_lo] at this
  let toM₁ : CutLo D_S → M₁ := fun p ↦ Classical.choose (hlo_mem p)
  have htoM₁_spec : ∀ p : CutLo D_S, sliceM₁ (toM₁ p) = p.val := fun p ↦ Classical.choose_spec (hlo_mem p)
  let invM₁ : M₁ → CutLo D_S := fun x ↦ ⟨sliceM₁ x, by change sliceM₁ x ∈ D_S.P_lo; rw [hD_lo]; exact ⟨x, rfl⟩⟩
  let c₁δ := shrinkCollar c₁ δ_s hδ0 (by linarith)
  have htoM₁_col : ∀ q : collarOpen N₁, toM₁ ((CutHi.collar D_S.flip).val q) = c₁δ.val q := fun q ↦
    hsliceM₁_inj ((htoM₁_spec _).trans (hD_col q))
  have hinvM₁_col : ∀ q : collarOpen N₁, invM₁ (c₁δ.val q) = (CutHi.collar D_S.flip).val q := fun q ↦
    CutHi.ext D_S.flip (hD_col q).symm
  let Φ_M₁ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (CutLo D_S) M₁ ∞ :=
    { toEquiv :=
        { toFun := toM₁, invFun := invM₁
          left_inv := fun p ↦ CutHi.ext D_S.flip (htoM₁_spec p)
          right_inv := fun x ↦ hsliceM₁_inj (htoM₁_spec (invM₁ x)) }
      contMDiff_toFun := fun p ↦ by
        by_cases hp : p ∈ (CutHi.collar D_S.flip).target
        · have hloc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
              (fun u : (CutHi.collar D_S.flip).targetOpen ↦ c₁δ.val ((CutHi.collar D_S.flip).toDiffeomorph.symm u)) :=
            contMDiff_subtype_val.comp (c₁δ.toDiffeomorph.contMDiff.comp (CutHi.collar D_S.flip).toDiffeomorph.symm.contMDiff)
          rw [← contMDiffAt_subtype_iff (U := (CutHi.collar D_S.flip).targetOpen) (x := ⟨p, hp⟩)]
          exact (hloc ⟨p, hp⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
            have := htoM₁_col ((CutHi.collar D_S.flip).toDiffeomorph.symm u)
            rwa [show (CutHi.collar D_S.flip).val ((CutHi.collar D_S.flip).toDiffeomorph.symm u) = u.1 from
              (CutHi.collar D_S.flip).val_symmVal u] at this)
        · have hp_int : toM₁ p ∉ Set.range c₁.bdy := fun ⟨q, hq⟩ ↦ hp <| by
            have hEq : p = (CutHi.collar D_S.flip).bdy q := CutHi.ext D_S.flip <| by
              rw [← htoM₁_spec p, ← hq, ← shrinkCollar_bdy c₁ δ_s hδ0 (by linarith) q]; exact (hD_col ⟨(q, 0), mem_collarDomain_zero q⟩).symm
            rw [hEq]; exact (CutHi.collar D_S.flip).bdy_mem_target q
          have hpU : p.val ∈ U_int₁ := (hU_int₁_eq p.val).mpr ⟨toM₁ p, hp_int, htoM₁_spec p⟩
          let V_int : Opens (CutLo D_S) := ⟨CutHi.val ⁻¹' (U_int₁ : Set (ClosedAsHalf d S)), U_int₁.isOpen.preimage (CutHi.continuous_val _)⟩
          have hιS_half : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
              (fun q : ClosedAsHalf d S ↦ ιS q.val) :=
            contMDiff_from_closedAsHalf_iff.mpr hιS_sm
          have hW : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
              (fun u : V_int ↦ (⟨ιS u.1.val.val, ((hU_int₁_def u.1.val).mp u.2).1⟩ : cW.targetOpen)) :=
            BoundaryCollar.contMDiff_opens_iff.mpr
              (hιS_half.comp ((CutHi.contMDiff_val D_S.flip).comp contMDiff_subtype_val))
          have hU₁m : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
              (fun u : V_int ↦ (⟨(cW.symmVal ⟨ιS u.1.val.val, ((hU_int₁_def u.1.val).mp u.2).1⟩).1.val,
                ((hU_int₁_def u.1.val).mp u.2).2.2⟩ : D_Z.U₁Open)) :=
            BoundaryCollar.contMDiff_opens_iff.mpr (EmptyBdyClosed.contMDiff_to_iff.mp
              (contMDiff_fst.comp (contMDiff_subtype_val.comp (cW.toDiffeomorph.symm.contMDiff.comp hW))))
          have hloc := contMDiff_subtype_val.comp (D_Z.openEmbedLeftDiffeo.symm.contMDiff.comp hU₁m)
          rw [← contMDiffAt_subtype_iff (U := V_int) (x := ⟨p, hpU⟩)]
          exact (hloc ⟨p, hpU⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
            have hu := (hU_int₁_def u.1.val).mp u.2
            have hsy : cW.symmVal ⟨ιS u.1.val.val, hu.1⟩ = (⟨D_Z.ι₁ (toM₁ u.1)⟩, mkHalfClamped s₀) := by
              have hval := (congrArg (fun v : ClosedAsHalf d S ↦ ιS v.val) (htoM₁_spec u.1)).symm.trans (hsliceM₁_val (toM₁ u.1))
              have := cW.symmVal_val ⟨(⟨D_Z.ι₁ (toM₁ u.1)⟩, mkHalfClamped s₀), hs₀_lt⟩
              convert this using 2; exact Subtype.ext hval
            have hEq : (⟨(cW.symmVal ⟨ιS u.1.val.val, hu.1⟩).1.val, hu.2.2⟩ : D_Z.U₁Open) =
                D_Z.openEmbedLeftDiffeo ⟨toM₁ u.1, fun ⟨q, hq⟩ ↦ by
                  have h1 := hu.2.2; rw [hsy] at h1; rcases h1 with ⟨y, hy, hye⟩
                  exact hy (D_Z.ι₁_injective hye ▸ ⟨q, hq⟩)⟩ :=
              Subtype.ext (congrArg (fun q : Z × EuclideanHalfSpace 1 ↦ q.1.val) hsy)
            change toM₁ u.1 = (D_Z.openEmbedLeftDiffeo.symm _).1
            dsimp only; rw [hEq, D_Z.openEmbedLeftDiffeo.symm_apply_apply])
      contMDiff_invFun := fun x ↦ by
        by_cases hx : x ∈ c₁δ.target
        · have hloc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
              (fun u : c₁δ.targetOpen ↦ (CutHi.collar D_S.flip).val (c₁δ.toDiffeomorph.symm u)) :=
            contMDiff_subtype_val.comp ((CutHi.collar D_S.flip).toDiffeomorph.contMDiff.comp c₁δ.toDiffeomorph.symm.contMDiff)
          rw [← contMDiffAt_subtype_iff (U := c₁δ.targetOpen) (x := ⟨x, hx⟩)]
          exact (hloc ⟨x, hx⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
            have := hinvM₁_col (c₁δ.toDiffeomorph.symm u)
            rwa [show c₁δ.val (c₁δ.toDiffeomorph.symm u) = u.1 from c₁δ.val_symmVal u] at this)
        · have hx_nb : x ∉ Set.range c₁.bdy := fun ⟨q, hq⟩ ↦ hx (hq ▸ shrinkCollar_bdy c₁ δ_s hδ0 (by linarith) q ▸ c₁δ.bdy_mem_target q)
          have hnot_lo : sliceM₁ x ∉ D_S.flip.P_lo := by
            change sliceM₁ x ∉ D_S.P_hi; rw [hD_hi, mem_compl_iff, not_not]
            exact (hU_int₁_eq _).mpr ⟨x, hx_nb, rfl⟩
          have hsm_U : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
              (fun u : D_Z.complBdy₁Open ↦ sliceM₁ u.1) := by
            rw [contMDiff_into_closedAsHalf_iff, contMDiff_into_twoSidedSeam_iff D_W hDψ]
            have hZ : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞
                (fun u : D_Z.complBdy₁Open ↦ (⟨D_Z.ι₁ u.1⟩ : Z)) :=
              EmptyBdyClosed.contMDiff_to_iff.mpr (contMDiff_subtype_val.comp D_Z.openEmbedLeftDiffeo.contMDiff)
            have hpair : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞
                (fun u : D_Z.complBdy₁Open ↦ (⟨(⟨D_Z.ι₁ u.1⟩, mkHalfClamped s₀), hs₀_lt⟩ : collarOpen Z)) :=
              BoundaryCollar.contMDiff_opens_iff.mpr (hZ.prodMk contMDiff_const)
            have hc := contMDiff_subtype_val.comp (cW.toDiffeomorph.contMDiff.comp hpair)
            exact hc.congr fun u ↦ hsliceM₁_val u.1
          rw [← contMDiffAt_subtype_iff (U := D_Z.complBdy₁Open) (x := ⟨x, hx_nb⟩)]
          have hcomp := (CutHi.contMDiffAt_mk_of_notMem_lo D_S.flip hnot_lo).comp (⟨x, hx_nb⟩ : D_Z.complBdy₁Open) (hsm_U ⟨x, hx_nb⟩)
          exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun (u : D_Z.complBdy₁Open) ↦ CutHi.ext D_S.flip <| by
            have hu_not_lo : sliceM₁ u.1 ∈ D_S.flip.P_loᶜ := by
              change sliceM₁ u.1 ∉ D_S.P_hi; rw [hD_hi, mem_compl_iff, not_not]
              exact (hU_int₁_eq _).mpr ⟨u.1, u.2, rfl⟩
            dsimp only [Function.comp_apply, invM₁]; rw [dif_pos hu_not_lo]; rfl) }
  refine ⟨D_S, Φ_M₁,
    fun p ↦ (congrArg (fun v : ClosedAsHalf d S ↦ ιS v.val) (htoM₁_spec p)).symm.trans (hsliceM₁_val (toM₁ p)),
    fun q ↦ (htoM₁_col ⟨(q, 0), mem_collarDomain_zero q⟩).trans (shrinkCollar_bdy c₁ δ_s hδ0 (by linarith) q),
    fun p hw hsI hU₁ ↦ ?_⟩
  have hhi := p.mem; rw [hD_hi] at hhi; exact hhi ((hU_int₁_def p.val).mpr ⟨hw, hsI, hU₁⟩)

end ExcisionSlice

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
