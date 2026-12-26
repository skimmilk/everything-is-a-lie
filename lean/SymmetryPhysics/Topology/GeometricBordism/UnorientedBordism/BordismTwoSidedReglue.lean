/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismTwoSidedCut

/-!
# Boundary Collars and Re-Gluing Diffeomorphism for Two-Sided Collar Cuts

Completes the smooth two-sided collar cut API on `CutHi D` and `CutLo D := CutHi D.flip`:

1. `CutHi.collar : BoundaryCollar (𝓡 d) ∞ S (CutHi D)`, `CutHi.boundary_eq`, `CutHi.contMDiff_val`,
   and `CutHi.contMDiffAt_mk_of_notMem_lo`.
2. `twoSidedGluingData D` and `twoSidedCutDiffeo D : CutLo D ∪_S CutHi D ≃ₘ^∞ P`.
3. `shrinkCollar` and `liftBdyCollarToCutLo`: shrinking a boundary collar of `P` and lifting it
   into `CutLo D`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Boundary Collar, Boundary Characterization, and Smooth Inclusion on `CutHi D` -/

namespace CutHi

variable {d : ℕ} {S P : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  (D : TwoSidedCollarData d S P)

/-- Explicit smooth boundary collar `S × [0, 1) ↪ CutHi D` along the cut hypersurface. -/
def collar : BoundaryCollar (𝓡 d) ∞ S (CutHi D) where
  targetOpen := collarTargetOpen D
  toDiffeomorph :=
    { toEquiv := (collarHomeo D).toEquiv
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        intro p
        let J := (𝓡 d).prod (𝓡∂ 1)
        let eS := chartAt (EuclideanSpace ℝ (Fin d)) p.1.1
        let eP := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p
        have hsub : eP.source ⊆ collarFun D ⁻¹' (collarChart D eS).source := fun q hq ↦
          ⟨collarFun_mem_targetOpen D q, by
            rw [show (collarHomeo D).symm ⟨collarFun D q, collarFun_mem_targetOpen D q⟩ = q from collarInv_left D q]
            exact hq.2.1⟩
        have hch := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (M := CutHi D) (Or.inl ⟨eS, chart_mem_atlas _ p.1.1, rfl⟩)
        have hon : ContMDiffOn J J ∞ (collarFun D) eP.source := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := collarFun D) (e := eP) (e' := collarChart D eS)
            (IsManifold.subset_maximalAtlas (chart_mem_atlas _ p)) hch Subset.rfl hsub]
          refine contDiffOn_id.congr fun z hz ↦ ?_
          rcases hz with ⟨q, hq, rfl⟩
          change J (collarChart D eS (collarFun D (eP.symm (J.symm (J (eP q)))))) = J (eP q)
          rw [J.left_inv, eP.left_inv hq]
          change J (if hw : collarFun D q ∈ collarTargetOpen D then
            (eS ((collarHomeo D).symm ⟨collarFun D q, hw⟩).1.1, ((collarHomeo D).symm ⟨collarFun D q, hw⟩).1.2)
            else (0, 0)) = J (eP q)
          rw [dif_pos (collarFun_mem_targetOpen D q),
            show (collarHomeo D).symm ⟨collarFun D q, collarFun_mem_targetOpen D q⟩ = q from collarInv_left D q]; rfl
        exact hon.contMDiffAt (eP.open_source.mem_nhds (mem_chart_source _ p))
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        intro w
        let J := (𝓡 d).prod (𝓡∂ 1)
        let p := (collarHomeo D).symm w
        let eS := chartAt (EuclideanSpace ℝ (Fin d)) p.1.1
        let eP : OpenPartialHomeomorph (S × EuclideanHalfSpace 1) (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
          eS.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
        let g : CutHi D → S × EuclideanHalfSpace 1 := fun u ↦ if hu : u ∈ collarTargetOpen D then ((collarHomeo D).symm ⟨u, hu⟩).1 else p.1
        have hmemW : w.1 ∈ (collarChart D eS).source := ⟨w.2, mem_chart_source _ p.1.1⟩
        have hch := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (M := CutHi D) (Or.inl ⟨eS, chart_mem_atlas _ p.1.1, rfl⟩)
        have hchP := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (M := S × EuclideanHalfSpace 1)
          (mem_image2_of_mem (chart_mem_atlas _ p.1.1) (chart_mem_atlas _ (0 : EuclideanHalfSpace 1)))
        have hsub : (collarChart D eS).source ⊆ g ⁻¹' eP.source := fun u hu ↦ by
          change (if hu' : u ∈ collarTargetOpen D then _ else _) ∈ eP.source
          rw [dif_pos hu.1]; exact ⟨hu.2, mem_univ _⟩
        have hon : ContMDiffOn J J ∞ g (collarChart D eS).source := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := g) (e := collarChart D eS) (e' := eP) hch hchP Subset.rfl hsub]
          refine contDiffOn_id.congr fun z hz ↦ ?_
          rcases hz with ⟨u, hu, rfl⟩
          change J (eP (g ((collarChart D eS).symm (J.symm (J (collarChart D eS u)))))) = J (collarChart D eS u)
          rw [J.left_inv, (collarChart D eS).left_inv hu]; dsimp only [g]; rw [dif_pos hu.1]
          change J (eS ((collarHomeo D).symm ⟨u, hu.1⟩).1.1, ((collarHomeo D).symm ⟨u, hu.1⟩).1.2) =
            J (if hw : u ∈ collarTargetOpen D then _ else _)
          rw [dif_pos hu.1]
        exact ((hon.contMDiffAt ((collarChart D eS).open_source.mem_nhds hmemW)).comp w contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by change _ = (if hu : _ then _ else _); rw [dif_pos u.2]; rfl) }

lemma collar_bdy_val (x : S) :
    ((collar D).bdy x).val = (D.ψ ⟨(x, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1 := by
  change (D.ψ (shiftToSeam ⟨(x, 0), mem_collarDomain_zero x⟩)).1 = _
  congr 2; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  change (mkHalfClamped (1 + (0 : EuclideanHalfSpace 1).1 0)).1 0 = (mkHalfClamped 1).1 0
  simp [mkHalfClamped_val_zero]

/-- The boundary of `CutHi D` is the union of the cut hypersurface `S` and `∂P ∩ P_hi`. -/
lemma boundary_eq :
    ((𝓡 d).prod (𝓡∂ 1)).boundary (CutHi D) =
      Set.range (collar D).bdy ∪ {w : CutHi D | w.val ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary P} := by
  let H := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)
  ext w; constructor
  · intro hw
    change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w at hw
    by_cases hU : w.val ∈ D.U
    · refine Or.inl ?_
      rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := chartAt H w) (chart_mem_atlas H w) (mem_chart_source H w)] at hw
      have h0' : ((collarHomeo D).symm ⟨w, hU⟩).1.2 = 0 := by
        have hch : chartAt H w = collarChart D (chartAt (EuclideanSpace ℝ (Fin d)) ((collarHomeo D).symm ⟨w, hU⟩).1.1) := dif_pos hU
        rw [hch] at hw
        change (if hw : w ∈ collarTargetOpen D then
          (chartAt (EuclideanSpace ℝ (Fin d)) ((collarHomeo D).symm ⟨w, hU⟩).1.1 ((collarHomeo D).symm ⟨w, hw⟩).1.1,
            ((collarHomeo D).symm ⟨w, hw⟩).1.2) else (0, 0)).2 = 0 at hw
        rw [dif_pos (show w ∈ collarTargetOpen D from hU)] at hw; exact hw
      refine ⟨((collarHomeo D).symm ⟨w, hU⟩).1.1, ?_⟩
      apply ext; rw [collar_bdy_val]
      have hEq : (collarHomeo D).symm ⟨w, hU⟩ = ⟨(((collarHomeo D).symm ⟨w, hU⟩).1.1, 0), mem_collarDomain_zero _⟩ :=
        Subtype.ext (Prod.ext rfl h0')
      have hw' := collarInv_right D ⟨w, hU⟩
      rw [show collarInvFun D ⟨w, hU⟩ = (collarHomeo D).symm ⟨w, hU⟩ from rfl, hEq] at hw'
      exact (congrArg CutHi.val hw').symm ▸ (collar_bdy_val D _).symm
    · refine Or.inr ?_
      change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w.val
      rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := chartAt H w) (chart_mem_atlas H w) (mem_chart_source H w)] at hw
      rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := chartAt H w.val) (chart_mem_atlas H w.val) (mem_chart_source H w.val)]
      have hch : chartAt H w = intChart D w (chartAt H w.val) := dif_neg hU
      rw [hch] at hw; exact hw
  · rintro (⟨x, rfl⟩ | hwP)
    · exact (collar D).bdy_mem_boundary enatTop_ne_zero x
    · have hnotU : w.val ∉ D.U := Set.disjoint_right.mp D.U_disj_bdy hwP
      change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w.val at hwP
      change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint w
      rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := chartAt H w.val) (chart_mem_atlas H w.val) (mem_chart_source H w.val)] at hwP
      rw [isBoundaryPoint_iff_chart_snd_eq_zero (e := chartAt H w) (chart_mem_atlas H w) (mem_chart_source H w)]
      have hch : chartAt H w = intChart D w (chartAt H w.val) := dif_neg hnotU
      rw [hch]; exact hwP

/-- The inclusion `CutHi.val : CutHi D → P` is `C^∞`. -/
lemma contMDiff_val : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (CutHi.val (D := D)) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  intro w
  by_cases hU : w.val ∈ D.U
  · have hloc : ContMDiff J J ∞ (fun u : collarTargetOpen D ↦ u.1.val) :=
      ((contMDiff_subtype_val.comp (D.ψ.contMDiff.comp (contMDiff_shiftToSeam (d := d) (S := S)))).comp
        (collar D).toDiffeomorph.symm.contMDiff).congr fun u ↦ by
          change u.1.val = (D.ψ (shiftToSeam ((collarHomeo D).symm u))).1
          exact (congrArg CutHi.val (collarInv_right D u)).symm
    rw [← contMDiffAt_subtype_iff (U := collarTargetOpen D) (x := ⟨w, hU⟩)]
    exact hloc ⟨w, hU⟩
  · have hnotLo : w.val ∉ D.P_lo := fun hlo ↦ by
      have hint : w.val ∈ D.P_lo ∩ D.P_hi := ⟨hlo, w.mem⟩
      rw [D.inter_eq] at hint; rcases hint with ⟨x, hx⟩; exact hU (hx ▸ (D.ψ _).2)
    let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) w.val
    have hmemW : w ∈ (intChart D w e).source := ⟨mem_chart_source _ w.val, hnotLo⟩
    have hch := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (M := CutHi D) (Or.inr ⟨w, e, chart_mem_atlas _ w.val, rfl⟩)
    have hon : ContMDiffOn J J ∞ CutHi.val (intChart D w e).source := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := CutHi.val) (e := intChart D w e) (e' := e)
        hch (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w.val)) Subset.rfl (fun _ hu ↦ hu.1)]
      refine contDiffOn_id.congr fun z hz ↦ ?_
      rcases hz with ⟨u, hu, rfl⟩
      change J (e ((intChart D w e).symm (J.symm (J (intChart D w e u)))).val) = J (intChart D w e u)
      rw [J.left_inv, (intChart D w e).left_inv hu]; rfl
    exact hon.contMDiffAt ((intChart D w e).open_source.mem_nhds hmemW)

/-- Local smoothness of the inverse map `P_loᶜ → CutHi D`. -/
lemma contMDiffAt_mk_of_notMem_lo {x : P} (hx : x ∉ D.P_lo) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun y : P ↦ if hy : y ∈ D.P_loᶜ then (⟨y, mem_hi_of_notMem_lo D hy⟩ : CutHi D) else ⟨x, mem_hi_of_notMem_lo D hx⟩) x := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x
  let w : CutHi D := ⟨x, mem_hi_of_notMem_lo D hx⟩
  let f : P → CutHi D := fun y ↦ if hy : y ∈ D.P_loᶜ then ⟨y, mem_hi_of_notMem_lo D hy⟩ else w
  have hch := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (M := CutHi D) (Or.inr ⟨w, e, chart_mem_atlas _ x, rfl⟩)
  have hsub : e.source ∩ D.P_loᶜ ⊆ f ⁻¹' (intChart D w e).source := fun y hy ↦ by
    change (f y).val ∈ e.source ∩ D.P_loᶜ; dsimp only [f]; rw [dif_pos hy.2]; exact hy
  have hon : ContMDiffOn J J ∞ f (e.source ∩ D.P_loᶜ) := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := f) (e := e) (e' := intChart D w e)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hch inter_subset_left hsub]
    refine contDiffOn_id.congr fun z hz ↦ ?_
    rcases hz with ⟨y, hy, rfl⟩
    change J (e (f (e.symm (J.symm (J (e y))))).val) = J (e y)
    rw [J.left_inv, e.left_inv hy.1]; dsimp only [f]; rw [dif_pos hy.2]
  exact hon.contMDiffAt ((e.open_source.inter D.isClosed_lo.isOpen_compl).mem_nhds ⟨mem_chart_source _ x, hx⟩)

end CutHi

/-! ### 2. Gluing Diffeomorphism `CutLo D ∪_S CutHi D ≃ₘ^∞ P` -/

section TwoSidedCutDiffeo

variable {d : ℕ} {S P : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S] [CompactSpace S]
  [TopologicalSpace P] [T2Space P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]

/-- Gluing data joining `CutLo D` and `CutHi D` along their common cut hypersurface `S`. -/
def twoSidedGluingData (D : TwoSidedCollarData d S P) : GluingData (𝓡 d) ∞ S (CutLo D) (CutHi D) where
  c₁ := CutHi.collar D.flip
  c₂ := CutHi.collar D
  hclosed₁ := (isCompact_range (CutHi.collar D.flip).continuous_bdy).isClosed
  hclosed₂ := (isCompact_range (CutHi.collar D).continuous_bdy).isClosed

private lemma seamDiffeo_twoSided_ι₁ (D : TwoSidedCollarData d S P) (x₀ : S) {a : CutLo D}
    (ha : a ∈ (twoSidedGluingData D).c₁.target) :
    seamDiffeo (twoSidedGluingData D) x₀ ⟨(twoSidedGluingData D).ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ = D.ψ.symm ⟨a.val, ha⟩ := by
  let G := twoSidedGluingData D
  apply Subtype.ext; change G.seamToFun x₀ (G.ι₁ a) = (D.ψ.symm ⟨a.val, ha⟩).1
  simp only [GluingData.seamToFun, GluingData.liftMap_ι₁]; rw [dif_pos ha]
  set q := D.ψ.symm ⟨a.val, ha⟩
  have hle : q.1.2.1 0 ≤ 1 := (D.mem_lo_iff q).mp (by
    have h := D.ψ.apply_symm_apply ⟨a.val, ha⟩; exact (congrArg Subtype.val h).symm ▸ a.mem)
  have hq2 : 0 < q.1.2.1 0 ∧ q.1.2.1 0 < 2 := q.2
  have hsym : G.c₁.symmVal ⟨a, ha⟩ = (q.1.1, mkHalfClamped (1 - q.1.2.1 0)) := by
    change (CutHi.collarInvFun D.flip ⟨a, ha⟩).1 = _
    refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped ((mkHalfClamped (2 - q.1.2.1 0)).1 0 - 1)).1 0 = (mkHalfClamped (1 - q.1.2.1 0)).1 0
    simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 2 - q.1.2.1 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ 2 - q.1.2.1 0 - 1), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - q.1.2.1 0)]; ring
  rw [hsym]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - q.1.2.1 0),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (1 - q.1.2.1 0))]; ring

private lemma seamDiffeo_twoSided_ι₂ (D : TwoSidedCollarData d S P) (x₀ : S) {b : CutHi D}
    (hb : b ∈ (twoSidedGluingData D).c₂.target) :
    seamDiffeo (twoSidedGluingData D) x₀ ⟨(twoSidedGluingData D).ι₂ b, Or.inr ⟨b, hb, rfl⟩⟩ = D.ψ.symm ⟨b.val, hb⟩ := by
  let G := twoSidedGluingData D
  apply Subtype.ext; change G.seamToFun x₀ (G.ι₂ b) = (D.ψ.symm ⟨b.val, hb⟩).1
  simp only [GluingData.seamToFun, GluingData.liftMap_ι₂]; rw [dif_pos hb]
  set q := D.ψ.symm ⟨b.val, hb⟩
  have hge : 1 ≤ q.1.2.1 0 := (D.mem_hi_iff q).mp (by
    have h := D.ψ.apply_symm_apply ⟨b.val, hb⟩; exact (congrArg Subtype.val h).symm ▸ b.mem)
  have hq2 : 0 < q.1.2.1 0 ∧ q.1.2.1 0 < 2 := q.2
  have hsym : G.c₂.symmVal ⟨b, hb⟩ = (q.1.1, mkHalfClamped (q.1.2.1 0 - 1)) := rfl
  rw [hsym]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  simp only [mkHalfClamped_val_zero, max_eq_left (by linarith : (0 : ℝ) ≤ q.1.2.1 0 - 1),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 + (q.1.2.1 0 - 1))]; ring

/-- **Two-Sided Collar Re-Gluing Diffeomorphism:** `CutLo D ∪_S CutHi D ≃ₘ^∞ P`. -/
def twoSidedCutDiffeo (D : TwoSidedCollarData d S P) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (twoSidedGluingData D).GluedManifold P ∞ := by
  let G := twoSidedGluingData D
  have hbdyEq : ∀ x : S, (G.c₁.bdy x).val = (G.c₂.bdy x).val := fun x ↦ by
    change ((CutHi.collar D.flip).bdy x).val = ((CutHi.collar D).bdy x).val
    rw [CutHi.collar_bdy_val D.flip x, CutHi.collar_bdy_val D x]
    change (D.ψ (seamFlipDiffeo (d := d) S ⟨(x, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩)).1 = _
    congr 2; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (2 - (mkHalfClamped 1).1 0)).1 0 = (mkHalfClamped 1).1 0
    simp only [mkHalfClamped_val_zero]; norm_num
  let toF : G.GluedManifold → P := G.liftMap (fun a ↦ a.val) (fun b ↦ b.val) hbdyEq
  let invF : P → G.GluedManifold := fun x ↦
    if hx : x ∈ D.P_lo then G.ι₁ ⟨x, hx⟩ else G.ι₂ ⟨x, CutHi.mem_hi_of_notMem_lo D hx⟩
  have hleft : ∀ z : G.GluedManifold, invF (toF z) = z := fun z ↦ Quotient.inductionOn' z fun
    | .inl a => by
      change invF (toF (G.ι₁ a)) = G.ι₁ a
      have ha : a.val ∈ D.P_lo := a.mem
      dsimp only [toF]; rw [GluingData.liftMap_ι₁]; dsimp only [invF]; rw [dif_pos ha]
    | .inr b => by
      change invF (toF (G.ι₂ b)) = G.ι₂ b
      dsimp only [toF]; rw [GluingData.liftMap_ι₂]; dsimp only [invF]
      by_cases hlo : b.val ∈ D.P_lo
      · rw [dif_pos hlo]
        have hint : b.val ∈ D.P_lo ∩ D.P_hi := ⟨hlo, b.mem⟩
        rw [D.inter_eq] at hint; rcases hint with ⟨x, hx⟩
        have hb1 : (⟨b.val, hlo⟩ : CutLo D) = G.c₁.bdy x :=
          CutHi.ext D.flip (by rw [hbdyEq]; exact hx.symm.trans (CutHi.collar_bdy_val D x).symm)
        have hb2 : b = G.c₂.bdy x := CutHi.ext D (hx.symm.trans (CutHi.collar_bdy_val D x).symm)
        rw [hb1, hb2]; exact G.ι₁_bdy_eq_ι₂_bdy x
      · rw [dif_neg hlo]
  have hright : ∀ x : P, toF (invF x) = x := fun x ↦ by dsimp only [invF]; split_ifs <;> rfl
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, ?_⟩
  · intro z; rcases G.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨x₀⟩ := G.nonempty_N_of_mem_U_seam hz
      refine contMDiffAt_of_diffeo_eq (φ := D.ψ ∘ seamDiffeo G x₀)
        (D.ψ.contMDiff.comp (seamDiffeo G x₀).contMDiff) hz fun ⟨u, hu⟩ ↦ ?_
      change toF u = (D.ψ (seamDiffeo G x₀ ⟨u, hu⟩)).1
      rcases hu with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [seamDiffeo_twoSided_ι₁ D x₀ ha]; exact (congrArg Subtype.val (D.ψ.apply_symm_apply ⟨a.val, ha⟩)).symm
      · rw [seamDiffeo_twoSided_ι₂ D x₀ hb]; exact (congrArg Subtype.val (D.ψ.apply_symm_apply ⟨b.val, hb⟩)).symm
    · exact contMDiffAt_of_comp_ι₁ G ha (CutHi.contMDiff_val D.flip a)
    · exact contMDiffAt_of_comp_ι₂ G hb (CutHi.contMDiff_val D b)
  · intro x
    by_cases hxU : x ∈ D.U
    · obtain ⟨x₀⟩ : Nonempty S := ⟨(D.ψ.symm ⟨x, hxU⟩).1.1⟩
      have hloc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun u : D.U ↦ invF u.1) := by
        refine (contMDiff_subtype_val.comp ((seamDiffeo G x₀).symm.contMDiff.comp D.ψ.symm.contMDiff)).congr fun u ↦ ?_
        have hEq : toF ((seamDiffeo G x₀).symm (D.ψ.symm u)).1 = u.1 := by
          set q := D.ψ.symm u
          rcases ((seamDiffeo G x₀).symm q).2 with ⟨a, ha, hEq1⟩ | ⟨b, hb, hEq2⟩
          · have h1 := (seamDiffeo G x₀).apply_symm_apply q
            rw [show (seamDiffeo G x₀).symm q = ⟨G.ι₁ a, Or.inl ⟨a, ha, rfl⟩⟩ from Subtype.ext hEq1.symm,
              seamDiffeo_twoSided_ι₁ D x₀ ha] at h1
            have huEq : u = ⟨a.val, ha⟩ := D.ψ.symm.injective h1.symm
            rw [← hEq1]; exact congrArg Subtype.val huEq.symm
          · have h1 := (seamDiffeo G x₀).apply_symm_apply q
            rw [show (seamDiffeo G x₀).symm q = ⟨G.ι₂ b, Or.inr ⟨b, hb, rfl⟩⟩ from Subtype.ext hEq2.symm,
              seamDiffeo_twoSided_ι₂ D x₀ hb] at h1
            have huEq : u = ⟨b.val, hb⟩ := D.ψ.symm.injective h1.symm
            rw [← hEq2]; exact congrArg Subtype.val huEq.symm
        exact (congrArg invF hEq).symm.trans (hleft _)
      rw [← contMDiffAt_subtype_iff (U := D.U) (x := ⟨x, hxU⟩)]
      exact hloc ⟨x, hxU⟩
    · by_cases hlo : x ∈ D.P_lo
      · have hnotHi : x ∉ D.P_hi := fun hhi ↦ by
          have hint : x ∈ D.P_lo ∩ D.P_hi := ⟨hlo, hhi⟩
          rw [D.inter_eq] at hint; rcases hint with ⟨q, hq⟩; exact hxU (hq ▸ (D.ψ _).2)
        have hnotHi' : x ∈ D.flip.P_loᶜ := hnotHi
        have ha : (⟨x, hlo⟩ : CutLo D) ∉ Set.range G.c₁.bdy := fun ⟨q, hq⟩ ↦ by
          have hv : x = (D.flip.ψ _).1 := (congrArg CutHi.val hq).symm.trans (CutHi.collar_bdy_val D.flip q)
          exact hxU (hv ▸ (D.flip.ψ _).2)
        have hι : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ G.ι₁
            (if hy : x ∈ D.flip.P_loᶜ then (⟨x, CutHi.mem_hi_of_notMem_lo D.flip hy⟩ : CutLo D)
             else ⟨x, CutHi.mem_hi_of_notMem_lo D.flip hnotHi'⟩) := by
          rw [dif_pos hnotHi']; exact contMDiffAt_ι₁ G ha
        refine (hι.comp x (CutHi.contMDiffAt_mk_of_notMem_lo D.flip hnotHi')).congr_of_eventuallyEq
          (Filter.Eventually.mono (D.isClosed_hi.isOpen_compl.mem_nhds hnotHi) fun y hy ↦ ?_)
        change invF y = G.ι₁ (if h : y ∈ D.flip.P_loᶜ then _ else _)
        have hy' : y ∈ D.flip.P_loᶜ := hy
        have hloY : y ∈ D.P_lo := CutHi.mem_hi_of_notMem_lo D.flip hy'
        dsimp only [invF]; rw [dif_pos hloY, dif_pos hy']
      · have hb : (⟨x, CutHi.mem_hi_of_notMem_lo D hlo⟩ : CutHi D) ∉ Set.range G.c₂.bdy := fun ⟨q, hq⟩ ↦ by
          have hv : x = (D.ψ _).1 := (congrArg CutHi.val hq).symm.trans (CutHi.collar_bdy_val D q)
          exact hxU (hv ▸ (D.ψ _).2)
        have hlo' : x ∈ D.P_loᶜ := hlo
        have hι : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ G.ι₂
            (if hy : x ∈ D.P_loᶜ then (⟨x, CutHi.mem_hi_of_notMem_lo D hy⟩ : CutHi D)
             else ⟨x, CutHi.mem_hi_of_notMem_lo D hlo'⟩) := by
          rw [dif_pos hlo']; exact contMDiffAt_ι₂ G hb
        refine (hι.comp x (CutHi.contMDiffAt_mk_of_notMem_lo D hlo')).congr_of_eventuallyEq
          (Filter.Eventually.mono (D.isClosed_lo.isOpen_compl.mem_nhds hlo) fun y hy ↦ ?_)
        change invF y = G.ι₂ (if h : y ∈ D.P_loᶜ then _ else _)
        have hy' : y ∈ D.P_loᶜ := hy
        dsimp only [invF]; rw [dif_neg hy, dif_pos hy']

end TwoSidedCutDiffeo

/-! ### 3. Shrinking a Boundary Collar and Lifting to `CutLo D` -/

section ShrinkAndLift

variable {d : ℕ} {N S P : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]

private lemma contMDiff_scaleHalf {a : ℝ} (ha : 0 ≤ a) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : EuclideanHalfSpace 1 ↦ mkHalfClamped (a * t.1 0)) :=
  contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped (contMDiff_const.mul contMDiff_halfCoord).contMDiffOn
    fun t _ ↦ mul_nonneg ha t.2)

/-- Rescale a boundary collar `c` to radial depth `δ ∈ (0, 1]`. -/
def shrinkCollar (c : BoundaryCollar (𝓡 d) ∞ N P) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    BoundaryCollar (𝓡 d) ∞ N P :=
  let U : Opens P :=
    ⟨{w : P | ∃ hw : w ∈ c.target, (c.symmVal ⟨w, hw⟩).2.1 0 < δ}, by
      have hEq : {w : P | ∃ hw : w ∈ c.target, (c.symmVal ⟨w, hw⟩).2.1 0 < δ} =
          Subtype.val '' {u : c.targetOpen | (c.symmVal u).2.1 0 < δ} := by
        ext w; simp only [mem_ofPred_eq, mem_image, Subtype.exists]
        exact ⟨fun ⟨hw, hlt⟩ ↦ ⟨w, hw, hlt, rfl⟩, fun ⟨_, hw, hlt, hEq⟩ ↦ hEq ▸ ⟨hw, hlt⟩⟩
      rw [hEq]
      exact c.isOpen_target.isOpenMap_subtype_val _
        (isOpen_Iio.preimage (continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp c.toDiffeomorph.symm.continuous))))⟩
  let scaleTo : collarOpen N → collarOpen N := fun p ↦
    ⟨(p.1.1, mkHalfClamped (δ * p.1.2.1 0)), by
      have hlt : p.1.2.1 0 < 1 := p.2; have hnn := p.1.2.2
      change (mkHalfClamped (δ * p.1.2.1 0)).1 0 < 1
      rw [mkHalfClamped_val_zero, max_eq_left (mul_nonneg hδ0.le hnn)]; nlinarith⟩
  let toF : collarOpen N → U := fun p ↦
    ⟨c.val (scaleTo p), c.val_mem_target _, by
      have hlt : p.1.2.1 0 < 1 := p.2
      rw [c.symmVal_val]; change (mkHalfClamped (δ * p.1.2.1 0)).1 0 < δ
      rw [mkHalfClamped_val_zero, max_eq_left (mul_nonneg hδ0.le p.1.2.2)]; nlinarith⟩
  let invF : U → collarOpen N := fun w ↦
    ⟨((c.symmVal ⟨w.1, w.2.1⟩).1, mkHalfClamped (δ⁻¹ * (c.symmVal ⟨w.1, w.2.1⟩).2.1 0)), by
      have hnn := (c.symmVal ⟨w.1, w.2.1⟩).2.2
      change (mkHalfClamped (δ⁻¹ * (c.symmVal ⟨w.1, w.2.1⟩).2.1 0)).1 0 < 1
      rw [mkHalfClamped_val_zero, max_eq_left (mul_nonneg (inv_nonneg.mpr hδ0.le) hnn),
        inv_mul_lt_iff₀ hδ0]; linarith [w.2.2]⟩
  { targetOpen := U
    toDiffeomorph :=
      { toEquiv :=
          { toFun := toF, invFun := invF
            left_inv := fun p ↦ Subtype.ext (Prod.ext (by simp [invF, toF, c.symmVal_val, scaleTo]) (by
              ext i; rw [Subsingleton.elim i 0]; simp only [invF, toF, c.symmVal_val, scaleTo, mkHalfClamped_val_zero,
                max_eq_left (mul_nonneg hδ0.le p.1.2.2), max_eq_left (mul_nonneg (inv_nonneg.mpr hδ0.le) (mul_nonneg hδ0.le p.1.2.2))]
              field_simp))
            right_inv := fun w ↦ Subtype.ext (by
              change c.val (scaleTo (invF w)) = w.1
              have hEq : scaleTo (invF w) = ⟨c.symmVal ⟨w.1, w.2.1⟩, c.symmVal_mem_collar _⟩ := by
                apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
                have hnn := (c.symmVal ⟨w.1, w.2.1⟩).2.2
                simp only [scaleTo, invF, mkHalfClamped_val_zero,
                  max_eq_left (mul_nonneg (inv_nonneg.mpr hδ0.le) hnn),
                  max_eq_left (mul_nonneg hδ0.le (mul_nonneg (inv_nonneg.mpr hδ0.le) hnn))]
                field_simp
              rw [hEq, c.val_symmVal]) }
        contMDiff_toFun := by
          rw [BoundaryCollar.contMDiff_opens_iff]
          have hsc : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ scaleTo := by
            rw [BoundaryCollar.contMDiff_opens_iff]
            exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
              ((contMDiff_scaleHalf hδ0.le).comp (contMDiff_snd.comp contMDiff_subtype_val))
          change ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun p : collarOpen N ↦ c.val (scaleTo p))
          exact contMDiff_subtype_val.comp (c.toDiffeomorph.contMDiff.comp hsc)
        contMDiff_invFun := by
          rw [BoundaryCollar.contMDiff_opens_iff]
          have hlift : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun w : U ↦ (⟨w.1, w.2.1⟩ : c.targetOpen)) := by
            rw [BoundaryCollar.contMDiff_opens_iff]; exact contMDiff_subtype_val
          have hsym := contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp hlift)
          exact (contMDiff_fst.comp hsym).prodMk
            ((contMDiff_scaleHalf (inv_nonneg.mpr hδ0.le)).comp (contMDiff_snd.comp hsym)) } }

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P] in
lemma shrinkCollar_bdy (c : BoundaryCollar (𝓡 d) ∞ N P) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : N) :
    (shrinkCollar c δ hδ0 hδ1).bdy x = c.bdy x := by
  change c.val ⟨(x, mkHalfClamped (δ * 0)), _⟩ = c.val ⟨(x, 0), _⟩
  congr 1; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped_val_zero]

/-- Lift a boundary collar `c` of `P` whose target is disjoint from `D.P_hi` into `CutLo D`. -/
def liftBdyCollarToCutLo (D : TwoSidedCollarData d S P)
    (c : BoundaryCollar (𝓡 d) ∞ N P) (hdisj : Disjoint c.target D.P_hi) :
    BoundaryCollar (𝓡 d) ∞ N (CutLo D) where
  targetOpen := ⟨CutHi.val ⁻¹' c.target, c.isOpen_target.preimage (CutHi.continuous_val D.flip)⟩
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦ ⟨⟨c.val p, CutHi.mem_hi_of_notMem_lo D.flip (Set.disjoint_left.mp hdisj (c.val_mem_target p))⟩, c.val_mem_target p⟩
          invFun := fun w ↦ ⟨c.symmVal ⟨w.1.val, w.2⟩, c.symmVal_mem_collar _⟩
          left_inv := fun p ↦ Subtype.ext (c.symmVal_val p)
          right_inv := fun w ↦ Subtype.ext (CutHi.ext D.flip (c.val_symmVal ⟨w.1.val, w.2⟩)) }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        intro p
        have hnotHi : c.val p ∉ D.P_hi := Set.disjoint_left.mp hdisj (c.val_mem_target p)
        exact ((CutHi.contMDiffAt_mk_of_notMem_lo D.flip hnotHi).comp p
          (contMDiff_subtype_val.comp c.toDiffeomorph.contMDiff p)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ by
            have hq : c.val q ∈ D.flip.P_loᶜ := Set.disjoint_left.mp hdisj (c.val_mem_target q)
            change (⟨c.val q, CutHi.mem_hi_of_notMem_lo D.flip hq⟩ : CutLo D) =
              if hy : c.val q ∈ D.flip.P_loᶜ then ⟨c.val q, CutHi.mem_hi_of_notMem_lo D.flip hy⟩
              else ⟨c.val p, CutHi.mem_hi_of_notMem_lo D.flip hnotHi⟩
            rw [dif_pos hq])
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hlift : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
            (fun w : (⟨CutHi.val ⁻¹' c.target, c.isOpen_target.preimage (CutHi.continuous_val D.flip)⟩ : Opens (CutLo D)) ↦
              (⟨w.1.val, w.2⟩ : c.targetOpen)) := by
          rw [BoundaryCollar.contMDiff_opens_iff]; exact (CutHi.contMDiff_val D.flip).comp contMDiff_subtype_val
        exact contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp hlift) }

end ShrinkAndLift

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
