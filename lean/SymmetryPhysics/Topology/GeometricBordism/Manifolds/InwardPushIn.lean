/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.HalfSpaceIFT

/-!
# Smooth Inward Push-In Map on a Compact Manifold with Boundary

Constructs a `C^∞` map `H : ∂W × [0, 1) → W` on any compact Hausdorff `C^∞` manifold with boundary
`W` modelled on `(𝓡 d).prod (𝓡∂ 1)` satisfying:
1. `H (q, 0) = q.1` for every boundary point `q : ∂W`, and
2. in the canonical boundary chart at every `q : ∂W`, the inward normal derivative of `H` at
   `(q, 0)` is strictly positive (`exists_inward_collar_map`).

The construction covers `∂W` by finitely many smooth bump functions subordinate to product
boundary-chart boxes (`SmoothBumpCovering.exists_isSubordinate`), defines a compactly supported
smooth push-in map `chartPushIn` inside each chart using a fixed 1D smooth bump cutoff, and
composes these finitely many maps. No ODEs are required.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

section InwardPushIn

/-- Fixed smooth 1D cutoff `χ : ℝ → ℝ` with `χ 0 = 1`, `0 ≤ χ ≤ 1`, and `χ t = 0` for `|t| ≥ 3/4`. -/
private def collarCutoff : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private lemma collarCutoff_zero : collarCutoff 0 = 1 :=
  collarCutoff.one_of_mem_closedBall (by simp [collarCutoff])

private lemma collarCutoff_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : collarCutoff t = 0 :=
  collarCutoff.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact ht)

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) : HasDerivAt (fun s : ℝ ↦ a + s • v) v 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ s • v) (((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  have hlin : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h
  exact hlin.const_add a

section ChartPushIn

variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Local product chart box `ball x₀ r × [0, δ)` inside the target of `chartAt _ p.1`. -/
private structure BdyChartBox (p : ((𝓡 d).prod (𝓡∂ 1)).boundary W) where
  r : ℝ
  δ : ℝ
  hr : 0 < r
  hδ : 0 < δ
  box_subset :
    let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
    Metric.ball (e p.1).1 r ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < δ} ⊆ e.target

private lemma exists_bdyChartBox (p : ((𝓡 d).prod (𝓡∂ 1)).boundary W) :
    Nonempty (BdyChartBox p) := by
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  have h0 : (e p.1).2 = 0 :=
    (isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p.1) (mem_chart_source _ p.1)).mp p.2
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hprod⟩ :=
    isOpen_prod_iff.mp e.open_target (e p.1).1 (e p.1).2 (e.map_source (mem_chart_source _ p.1))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₁ (e p.1).1 hx₁
  have hx₂0 : mkHalfClamped 0 ∈ U₂ := by
    rw [mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact h0 ▸ hx₂
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hU₂.preimage continuous_mkHalfClamped) 0 hx₂0
  refine ⟨⟨r, δ, hr, hδ, fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hprod ⟨hball hx, ?_⟩⟩⟩
  have hcl : mkHalfClamped (t.1 0) ∈ U₂ := hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2]; exact ht)
  rwa [mkHalfClamped_of_nonneg t] at hcl

private def BdyChartBox.bdyOpen {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p) :
    Set (((𝓡 d).prod (𝓡∂ 1)).boundary W) :=
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (Metric.ball (e p.1).1 B.r ×ˢ univ))

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] in
private lemma BdyChartBox.isOpen_bdyOpen {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p) :
    IsOpen B.bdyOpen :=
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  (e.continuousOn.isOpen_inter_preimage e.open_source
    (Metric.isOpen_ball.prod isOpen_univ)).preimage continuous_subtype_val

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] in
private lemma BdyChartBox.mem_bdyOpen {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p) :
    p ∈ B.bdyOpen := ⟨mem_chart_source _ p.1, Metric.mem_ball_self B.hr, trivial⟩

private def BdyChartBox.boxOpen {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p) : Set W :=
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  e.source ∩ e ⁻¹' (Metric.ball (e p.1).1 B.r ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < B.δ})

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] in
private lemma BdyChartBox.isOpen_boxOpen {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p) :
    IsOpen B.boxOpen :=
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  e.continuousOn.isOpen_inter_preimage e.open_source
    (Metric.isOpen_ball.prod (isOpen_lt continuous_halfCoord continuous_const))

/-- Single-chart smooth push-in map `P(w, u)` supported inside `B.boxOpen`. -/
private def chartPushIn {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (w : W) (u : EuclideanHalfSpace 1) : W :=
  if w ∈ B.boxOpen then
    let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
    let c := boundaryChartOf p e (chart_mem_atlas _ p.1)
    e.symm ((e w).1, mkHalfClamped ((e w).2.1 0 + u.1 0 * (B.δ / 8) * β (c.symm (e w).1) *
      collarCutoff ((e w).2.1 0 / B.δ)))
  else w

private lemma chartPushIn_zero {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (w : W) : chartPushIn B β w 0 = w := by
  unfold chartPushIn; split_ifs with hw
  · simp only [halfZero_val_zero, zero_mul, add_zero, mkHalfClamped_of_nonneg]
    exact (chartAt _ p.1).left_inv hw.1
  · rfl

private lemma chartPushIn_coord_lt {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (x : EuclideanSpace ℝ (Fin d)) {t u : ℝ}
    (ht0 : 0 ≤ t) (htδ : t < B.δ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    let q := (boundaryChartOf p (chartAt _ p.1) (chart_mem_atlas _ p.1)).symm x
    0 ≤ t + u * (B.δ / 8) * β q * collarCutoff (t / B.δ) ∧
    t + u * (B.δ / 8) * β q * collarCutoff (t / B.δ) < B.δ := by
  let q := (boundaryChartOf p (chartAt _ p.1) (chart_mem_atlas _ p.1)).symm x
  have hshift : 0 ≤ u * (B.δ / 8) * β q * collarCutoff (t / B.δ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hu0 (by linarith [B.hδ])) β.nonneg) collarCutoff.nonneg
  refine ⟨by linarith, ?_⟩
  by_cases hdiv : 3 / 4 ≤ t / B.δ
  · rw [collarCutoff_eq_zero_of_ge hdiv, mul_zero, add_zero]; exact htδ
  · push Not at hdiv
    have ht34 : t < (3 / 4) * B.δ := (div_lt_iff₀ B.hδ).mp hdiv
    have h1 : u * (B.δ / 8) ≤ B.δ / 8 := by
      simpa using mul_le_mul_of_nonneg_right hu1.le (show 0 ≤ B.δ / 8 by linarith [B.hδ])
    have h2 : u * (B.δ / 8) * β q ≤ B.δ / 8 :=
      (mul_le_mul h1 β.le_one β.nonneg (by linarith [B.hδ])).trans_eq (mul_one _)
    have h3 : u * (B.δ / 8) * β q * collarCutoff (t / B.δ) ≤ B.δ / 8 :=
      (mul_le_mul h2 collarCutoff.le_one collarCutoff.nonneg (by linarith [B.hδ])).trans_eq (mul_one _)
    linarith [B.hδ]

/-- Compact support region of `chartPushIn B β` inside `B.boxOpen`. -/
private lemma chartPushIn_eq_id_outside_compact [T2Space W] [CompactSpace W]
    {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (hsub : tsupport β ⊆ B.bdyOpen) :
    ∃ K : Set W, IsClosed K ∧ K ⊆ B.boxOpen ∧
      (∀ w ∉ K, ∀ u : EuclideanHalfSpace 1, chartPushIn B β w u = w) := by
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  let c := boundaryChartOf p e (chart_mem_atlas _ p.1)
  let A : Set (EuclideanSpace ℝ (Fin d)) := c '' tsupport β
  let T : Set (EuclideanHalfSpace 1) := mkHalfClamped '' Icc 0 ((3 / 4) * B.δ)
  have hA_comp : IsCompact A :=
    (isClosed_tsupport β).isCompact.image_of_continuousOn
      (c.continuousOn.mono fun q hq ↦ (hsub hq).1)
  have hT_comp : IsCompact T := isCompact_Icc.image continuous_mkHalfClamped
  have hAT_sub : A ×ˢ T ⊆ Metric.ball (e p.1).1 B.r ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < B.δ} := by
    rintro ⟨x, t⟩ ⟨⟨q, hq, rfl⟩, ⟨s, ⟨hs0, hs34⟩, rfl⟩⟩
    refine ⟨(hsub hq).2.1, ?_⟩
    change max s 0 < B.δ; rw [max_eq_left hs0]; linarith [B.hδ]
  let K : Set W := e.symm '' (A ×ˢ T)
  have hK_comp : IsCompact K :=
    (hA_comp.prod hT_comp).image_of_continuousOn
      (e.continuousOn_invFun.mono (hAT_sub.trans B.box_subset))
  have hK_sub : K ⊆ B.boxOpen := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨e.map_target (B.box_subset (hAT_sub hy)), ?_⟩
    rw [mem_preimage, e.right_inv (B.box_subset (hAT_sub hy))]; exact hAT_sub hy
  refine ⟨K, hK_comp.isClosed, hK_sub, fun w hwK u ↦ ?_⟩
  unfold chartPushIn
  split_ifs with hwU
  · have hew_not : e w ∉ A ×ˢ T := fun hmem ↦ hwK ⟨e w, hmem, e.left_inv hwU.1⟩
    have hshift0 : u.1 0 * (B.δ / 8) * β (c.symm (e w).1) * collarCutoff ((e w).2.1 0 / B.δ) = 0 := by
      by_cases hxA : (e w).1 ∈ A
      · have htT : (e w).2 ∉ T := fun ht ↦ hew_not ⟨hxA, ht⟩
        have hgt : (3 / 4) * B.δ < (e w).2.1 0 := by
          by_contra hle; push Not at hle
          exact htT ⟨(e w).2.1 0, ⟨(e w).2.2, hle⟩, mkHalfClamped_of_nonneg (e w).2⟩
        rw [collarCutoff_eq_zero_of_ge ((le_div_iff₀ B.hδ).mpr hgt.le), mul_zero]
      · have hzero : β (c.symm (e w).1) = 0 := by
          by_contra hne
          have hx_tgt : (((e w).1, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target :=
            B.box_subset ⟨hwU.2.1, by simpa using B.hδ⟩
          exact hxA ⟨c.symm (e w).1, subset_closure hne, c.right_inv hx_tgt⟩
        rw [hzero, mul_zero, zero_mul]
    dsimp only
    rw [hshift0, add_zero, mkHalfClamped_of_nonneg (e w).2]
    exact e.left_inv hwU.1
  · rfl

/-- `chartPushIn B β` is `C^∞` on `W × [0, 1)`. -/
private lemma contMDiffOn_chartPushIn [T2Space W] [CompactSpace W]
    {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (hsub : tsupport β ⊆ B.bdyOpen) :
    ContMDiffOn (((𝓡 d).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun q : W × EuclideanHalfSpace 1 ↦ chartPushIn B β q.1 q.2)
      (univ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  obtain ⟨K, hK_closed, hK_sub, hK_id⟩ := chartPushIn_eq_id_outside_compact B β hsub
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  have he_mem : e ∈ atlas _ W := chart_mem_atlas _ p.1
  let c := boundaryChartOf p e he_mem
  have hc_mem : c ∈ atlas (EuclideanSpace ℝ (Fin d)) (J.boundary W) := ⟨p, e, he_mem, rfl⟩
  rintro ⟨w₀, u₀⟩ ⟨_, (hu₀ : u₀.1 0 < 1)⟩
  by_cases hw₀K : w₀ ∈ K
  · have hw₀U : w₀ ∈ B.boxOpen := hK_sub hw₀K
    have hopen_dom : IsOpen (B.boxOpen ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) :=
      B.isOpen_boxOpen.prod (isOpen_lt continuous_halfCoord continuous_const)
    let φ : HalfProd d × EuclideanSpace ℝ (Fin 1) → HalfProd d := fun z ↦
      (z.1.1, (z.1.2 0 + z.2 0 * (B.δ / 8) * β (c.symm z.1.1) * collarCutoff (z.1.2 0 / B.δ)) • unitVec1)
    have hβ_smooth : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ β (c.symm x))
        (Metric.ball (e p.1).1 B.r) := by
      have hcsymm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
        contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc_mem)
      exact contMDiffOn_iff_contDiffOn.mp (β.contMDiff.comp_contMDiffOn
        (hcsymm.mono fun x hx ↦ B.box_subset ⟨hx, by simpa using B.hδ⟩))
    let Dφ : Set (HalfProd d × EuclideanSpace ℝ (Fin 1)) :=
      (Metric.ball (e p.1).1 B.r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < B.δ}) ×ˢ
        {u : EuclideanSpace ℝ (Fin 1) | u 0 < 1}
    have hφ_smooth : ContDiffOn ℝ ∞ φ Dφ := by
      have h1 : ContDiffOn ℝ ∞ (fun z : HalfProd d × EuclideanSpace ℝ (Fin 1) ↦ z.1.1) Dφ :=
        (contDiff_fst.comp contDiff_fst).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun z : HalfProd d × EuclideanSpace ℝ (Fin 1) ↦ z.1.2 0) Dφ :=
        (coordZeroCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
      have h3 : ContDiffOn ℝ ∞ (fun z : HalfProd d × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) Dφ :=
        (coordZeroCLM.contDiff.comp contDiff_snd).contDiffOn
      exact h1.prodMk ((h2.add (((h3.mul contDiffOn_const).mul (hβ_smooth.comp h1 fun _ hz ↦ hz.1.1)).mul
        (collarCutoff.contDiff.contDiffOn.comp (h2.div_const B.δ) (mapsTo_univ _ _)))).smul contDiffOn_const)
    let eProd := chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) (p.1, (0 : EuclideanHalfSpace 1))
    have hchart_prod := IsManifold.subset_maximalAtlas (I := J.prod (𝓡∂ 1)) (n := ∞)
      (chart_mem_atlas (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
        (EuclideanHalfSpace 1)) (p.1, (0 : EuclideanHalfSpace 1)))
    have hmaps_tgt : MapsTo (fun q : W × EuclideanHalfSpace 1 ↦ chartPushIn B β q.1 q.2)
        (B.boxOpen ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) e.source := by
      rintro ⟨w, u⟩ ⟨hw, hu⟩; dsimp only; unfold chartPushIn; rw [if_pos hw]
      have hlt := chartPushIn_coord_lt B β (e w).1 (e w).2.2 hw.2.2 u.2 hu
      exact e.map_target (B.box_subset ⟨hw.2.1, by change max _ 0 < B.δ; rw [max_eq_left hlt.1]; exact hlt.2⟩)
    have hOn : ContMDiffOn (J.prod (𝓡∂ 1)) J ∞
        (fun q : W × EuclideanHalfSpace 1 ↦ chartPushIn B β q.1 q.2)
        (B.boxOpen ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' hchart_prod (IsManifold.subset_maximalAtlas he_mem)
        (fun ⟨w, _⟩ ⟨hw, _⟩ ↦ ⟨hw.1, mem_univ _⟩) hmaps_tgt]
      have hsub_dom : eProd.extend (J.prod (𝓡∂ 1)) ''
          (B.boxOpen ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) ⊆ Dφ := by
        rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩; exact ⟨⟨hw.2.1, hw.2.2⟩, hu⟩
      refine (hφ_smooth.mono hsub_dom).congr ?_
      rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
      have hlinv := eProd.extend_left_inv (I := J.prod (𝓡∂ 1)) (⟨hw.1, mem_univ _⟩ : (w, u) ∈ eProd.source)
      change e.extend J (chartPushIn B β (eProd.extend (J.prod (𝓡∂ 1)) |>.symm
        (eProd.extend (J.prod (𝓡∂ 1)) (w, u))).1 (eProd.extend (J.prod (𝓡∂ 1)) |>.symm
        (eProd.extend (J.prod (𝓡∂ 1)) (w, u))).2) = _
      rw [hlinv]; unfold chartPushIn; rw [if_pos hw]
      have hlt := chartPushIn_coord_lt B β (e w).1 (e w).2.2 hw.2.2 u.2 hu
      have hmem_tgt : ((e w).1, mkHalfClamped _) ∈ e.target :=
        B.box_subset ⟨hw.2.1, by change max _ 0 < B.δ; rw [max_eq_left hlt.1]; exact hlt.2⟩
      change J (e (e.symm _)) = _; rw [e.right_inv hmem_tgt]
      exact Prod.ext rfl (by
        ext i; rw [Subsingleton.elim i 0]
        change max _ 0 = ((e w).2.1 0 + u.1 0 * (B.δ / 8) * β (c.symm (e w).1) *
          collarCutoff ((e w).2.1 0 / B.δ)) * 1
        rw [max_eq_left hlt.1, mul_one])
    exact ((hOn (w₀, u₀) ⟨hw₀U, hu₀⟩).contMDiffAt (hopen_dom.mem_nhds ⟨hw₀U, hu₀⟩)).contMDiffWithinAt
  · have hopen_out : IsOpen (Kᶜ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) :=
      hK_closed.isOpen_compl.prod (isOpen_lt continuous_halfCoord continuous_const)
    have hAt : ContMDiffAt (J.prod (𝓡∂ 1)) J ∞
        (fun q : W × EuclideanHalfSpace 1 ↦ chartPushIn B β q.1 q.2) (w₀, u₀) :=
      (contMDiff_fst (I := J) (J := 𝓡∂ 1) (M := W) (N := EuclideanHalfSpace 1) (w₀, u₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen_out.mem_nhds (x := (w₀, u₀)) ⟨hw₀K, hu₀⟩)
          fun ⟨w, u⟩ ⟨hw, _⟩ ↦ hK_id w hw u)
    exact hAt.contMDiffWithinAt

/-- Directional derivative of `s ↦ e.extend J (chartPushIn B β q₀.1 (mkHalfClamped s))` at `0`
within `Ici 0` in the chart `e = chartAt _ q₀.1`. -/
private lemma hasDerivWithinAt_chartPushIn [T2Space W] [CompactSpace W]
    {p : ((𝓡 d).prod (𝓡∂ 1)).boundary W} (B : BdyChartBox p)
    (β : SmoothBumpFunction (𝓡 d) p) (hsub : tsupport β ⊆ B.bdyOpen)
    (q₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W) :
    ∃ v : HalfProd d,
      HasDerivWithinAt (fun s : ℝ ↦ (chartAt _ q₀.1).extend ((𝓡 d).prod (𝓡∂ 1))
        (chartPushIn B β q₀.1 (mkHalfClamped s))) v (Ici 0) 0 ∧
      0 ≤ v.2 0 ∧ (0 < β q₀ → 0 < v.2 0) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
  let e_p := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) p.1
  have he : e ∈ atlas _ W := chart_mem_atlas _ q₀.1
  have he_p : e_p ∈ atlas _ W := chart_mem_atlas _ p.1
  let c_p := boundaryChartOf p e_p he_p
  by_cases hq₀_box : q₀.1 ∈ B.boxOpen
  · have hq₀_bdy0 : (e_p q₀.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he_p hq₀_box.1).mp q₀.2
    have hcp_left : c_p.symm (e_p q₀.1).1 = q₀ := c_p.left_inv hq₀_box.1
    set α : ℝ := (B.δ / 8) * β q₀
    have hα_nonneg : 0 ≤ α := mul_nonneg (by linarith [B.hδ]) β.nonneg
    let τ := J.extendCoordChange e_p e
    let y₀ := e_p.extend J q₀.1
    have hpos := fderivWithin_coordChange_normal_pos he_p he hq₀_box.1 (mem_chart_source _ q₀.1) q₀.2
    refine ⟨α • fderivWithin ℝ τ (halfPosSet d) y₀ (0, unitVec1), ?_,
      mul_nonneg hα_nonneg hpos.le, fun hβpos ↦ mul_pos (mul_pos (by linarith [B.hδ]) hβpos) hpos⟩
    have hτ_diff : ContDiffOn ℝ ∞ τ τ.source :=
      J.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he_p) (IsManifold.subset_maximalAtlas he)
    have hy₀_left : (e_p.extend J).symm y₀ = q₀.1 := (e_p.extend J).left_inv (e_p.extend_source (I := J) ▸ hq₀_box.1)
    have hy₀_src : y₀ ∈ τ.source := ⟨(e_p.extend J).map_source (e_p.extend_source (I := J) ▸ hq₀_box.1), by
      change (e_p.extend J).symm y₀ ∈ (e.extend J).source; rw [e.extend_source, hy₀_left]; exact mem_chart_source _ q₀.1⟩
    have hsrc_nhds : τ.source ∈ 𝓝[halfPosSet d] y₀ := by
      have h1 := e_p.extend_target_mem_nhdsWithin (I := J) hq₀_box.1
      have h2 : (e_p.extend J).symm ⁻¹' e.source ∈ 𝓝[halfPosSet d] y₀ :=
        (((e_p.continuousOn_extend_symm (I := J)).continuousWithinAt
          ((e_p.extend J).map_source (e_p.extend_source (I := J) ▸ hq₀_box.1))).mono_of_mem_nhdsWithin h1).preimage_mem_nhdsWithin
          (e.open_source.mem_nhds (hy₀_left.symm ▸ mem_chart_source _ q₀.1))
      exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun z hz ↦ ⟨hz.1, by
        change (e_p.extend J).symm z ∈ (e.extend J).source; rw [e.extend_source]; exact hz.2⟩
    have hfd_at : HasFDerivWithinAt τ (fderivWithin ℝ τ (halfPosSet d) y₀) (halfPosSet d) y₀ :=
      ((hτ_diff.differentiableOn (by simp) y₀ hy₀_src).mono_of_mem_nhdsWithin hsrc_nhds).hasFDerivWithinAt
    let γ : ℝ → HalfProd d := fun s ↦ y₀ + s • (α • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1))
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hy₀_snd0 : y₀.2 0 = 0 := by change (e_p q₀.1).2.1 0 = 0; rw [hq₀_bdy0]; rfl
    have hγ_maps : MapsTo γ (Ici 0) (halfPosSet d) := fun s (hs : 0 ≤ s) ↦ by
      rw [mem_halfPosSet_iff]; change 0 ≤ y₀.2 0 + s * (α * 1); rw [hy₀_snd0]; linarith [mul_nonneg hs hα_nonneg]
    have hcomp : HasDerivWithinAt (τ ∘ γ) (α • fderivWithin ℝ τ (halfPosSet d) y₀ (0, unitVec1)) (Ici 0) 0 := by
      have h1 := (hγ0 ▸ hfd_at).comp_hasDerivWithinAt 0 (hasDerivAt_const_add_smul y₀ _).hasDerivWithinAt hγ_maps
      simpa only [hγ0, map_smul] using h1
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with s (_ : s < 1) (hs0 : 0 ≤ s)
      have hpush : chartPushIn B β q₀.1 (mkHalfClamped s) = e_p.symm ((e_p q₀.1).1, mkHalfClamped (s * α)) := by
        unfold chartPushIn; rw [if_pos hq₀_box]
        have ht0 : (e_p q₀.1).2.1 0 = 0 := by rw [hq₀_bdy0]; rfl
        have hmk : (mkHalfClamped s).1 0 = s := max_eq_left hs0
        dsimp only
        change e_p.symm ((e_p q₀.1).1, mkHalfClamped ((e_p q₀.1).2.1 0 +
          (mkHalfClamped s).1 0 * (B.δ / 8) * β (c_p.symm (e_p q₀.1).1) * collarCutoff ((e_p q₀.1).2.1 0 / B.δ))) = _
        rw [ht0, zero_div, collarCutoff_zero, mul_one, zero_add, hmk, hcp_left]
        congr 1; exact Prod.ext rfl (congrArg mkHalfClamped (mul_assoc s (B.δ / 8) (β q₀)))
      have harg : (e_p.extend J).symm (γ s) = e_p.symm ((e_p q₀.1).1, mkHalfClamped (s * α)) := by
        change e_p.symm (J.symm (γ s)) = _
        exact congrArg e_p.symm (Prod.ext (by simp [γ, y₀, J]) (by
          ext i; rw [Subsingleton.elim i 0]; change max (y₀.2 0 + s * (α * 1)) 0 = max (s * α) 0; rw [hy₀_snd0]; simp))
      change e.extend J (chartPushIn B β q₀.1 (mkHalfClamped s)) = e.extend J ((e_p.extend J).symm (γ s))
      rw [hpush, harg]
    · simp only [Function.comp_apply, hγ0, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, chartPushIn_zero]
      change e.extend J q₀.1 = e.extend J ((e_p.extend J).symm y₀); rw [hy₀_left]
  · refine ⟨0, ?_, le_rfl, fun hβpos ↦ False.elim ?_⟩
    · refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (e.extend J q₀.1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; unfold chartPushIn; rw [if_neg hq₀_box])
        (by unfold chartPushIn; rw [if_neg hq₀_box])
    · have hb := hsub (subset_closure hβpos.ne')
      have h0 : (e_p q₀.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he_p hb.1).mp q₀.2
      exact hq₀_box ⟨hb.1, hb.2.1, by change (e_p q₀.1).2.1 0 < B.δ; rw [h0]; exact B.hδ⟩

end ChartPushIn

private def pushCompose {W ι : Type*} (P : ι → W → EuclideanHalfSpace 1 → W) :
    List ι → W → EuclideanHalfSpace 1 → W
  | [], w, _ => w
  | i :: rest, w, u => P i (pushCompose P rest w u) u

private lemma pushCompose_zero {W ι : Type*} (P : ι → W → EuclideanHalfSpace 1 → W)
    (h0 : ∀ i w, P i w 0 = w) : ∀ l w, pushCompose P l w 0 = w
  | [], _ => rfl
  | i :: rest, w => by simp only [pushCompose, pushCompose_zero P h0 rest w, h0 i w]

section ComposeSmooth
variable {d : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] in
private lemma contMDiffOn_pushCompose {ι : Type*} (P : ι → W → EuclideanHalfSpace 1 → W)
    (hP : ∀ i, ContMDiffOn (((𝓡 d).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun q : W × EuclideanHalfSpace 1 ↦ P i q.1 q.2) (univ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1})) :
    ∀ l, ContMDiffOn (((𝓡 d).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun q : W × EuclideanHalfSpace 1 ↦ pushCompose P l q.1 q.2) (univ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1})
  | [] => contMDiff_fst.contMDiffOn
  | i :: rest => (hP i).comp ((contMDiffOn_pushCompose P hP rest).prodMk contMDiff_snd.contMDiffOn) (fun _ ⟨_, hu⟩ ↦ ⟨mem_univ _, hu⟩)

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] in
private lemma hasDerivWithinAt_pushCompose_step {G₁ G₂ : W → EuclideanHalfSpace 1 → W}
    (hG₂ : ContMDiffOn (((𝓡 d).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞
      (fun q : W × EuclideanHalfSpace 1 ↦ G₂ q.1 q.2) (univ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}))
    (hG₁0 : ∀ w, G₁ w 0 = w) (hG₂0 : ∀ w, G₂ w 0 = w)
    (q₀ : ((𝓡 d).prod (𝓡∂ 1)).boundary W)
    (hG₁_cont : ContinuousAt (fun u : EuclideanHalfSpace 1 ↦ G₁ q₀.1 u) 0) {v₁ v₂ : HalfProd d}
    (hv₁ : HasDerivWithinAt (fun s : ℝ ↦ (chartAt _ q₀.1).extend ((𝓡 d).prod (𝓡∂ 1))
      (G₁ q₀.1 (mkHalfClamped s))) v₁ (Ici 0) 0)
    (hv₂ : HasDerivWithinAt (fun s : ℝ ↦ (chartAt _ q₀.1).extend ((𝓡 d).prod (𝓡∂ 1))
      (G₂ q₀.1 (mkHalfClamped s))) v₂ (Ici 0) 0) :
    HasDerivWithinAt (fun s : ℝ ↦ (chartAt _ q₀.1).extend ((𝓡 d).prod (𝓡∂ 1))
      (G₂ (G₁ q₀.1 (mkHalfClamped s)) (mkHalfClamped s))) (v₁ + v₂) (Ici 0) 0 := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
  let p₀ := e.extend J q₀.1
  have hAt : ContMDiffAt (J.prod (𝓡∂ 1)) J ∞ (fun q : W × EuclideanHalfSpace 1 ↦ G₂ q.1 q.2) (q₀.1, 0) :=
    (hG₂ (q₀.1, 0) ⟨mem_univ _, by change (0 : ℝ) < 1; norm_num⟩).contMDiffAt
      ((isOpen_univ.prod (isOpen_lt continuous_halfCoord continuous_const)).mem_nhds
        ⟨mem_univ _, by change (0 : ℝ) < 1; norm_num⟩)
  have hcoord := (contMDiffAt_iff.mp hAt).2
  let ι₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ s • unitVec1
  let Ψ : HalfProd d × ℝ → HalfProd d := fun z ↦ e.extend J (G₂ ((e.extend J).symm z.1) (mkHalfClamped z.2))
  have hΨ_smooth : ContDiffWithinAt ℝ ∞ Ψ (halfPosSet d ×ˢ Ici 0) (p₀, 0) := by
    have hpt : extChartAt (J.prod (𝓡∂ 1)) (q₀.1, (0 : EuclideanHalfSpace 1)) (q₀.1, 0) = (p₀, ι₁ 0) :=
      Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; change (0 : ℝ) = (0 : ℝ) * 1; simp)
    rw [hpt] at hcoord
    have hmap : MapsTo (fun z : HalfProd d × ℝ ↦ (z.1, ι₁ z.2))
        (halfPosSet d ×ˢ Ici 0) (Set.range (J.prod (𝓡∂ 1))) := by
      rintro ⟨v, s⟩ ⟨hv, (hs : 0 ≤ s)⟩; rw [ModelWithCorners.range_prod]
      exact ⟨hv, ⟨mkHalf s hs, by ext i; rw [Subsingleton.elim i 0]; simp [ι₁, mkHalf]⟩⟩
    have hcomp := hcoord.comp (p₀, (0 : ℝ))
      (contDiff_fst.prodMk ((contDiff_id.smul contDiff_const).comp contDiff_snd)).contDiffWithinAt hmap
    have heq_fn : ∀ z : HalfProd d × ℝ,
        Ψ z = (extChartAt J (G₂ q₀.1 0) ∘ (fun q : W × EuclideanHalfSpace 1 ↦ G₂ q.1 q.2) ∘
          (extChartAt (J.prod (𝓡∂ 1)) (q₀.1, (0 : EuclideanHalfSpace 1))).symm) (z.1, ι₁ z.2) := by
      rintro ⟨v, s⟩; rw [hG₂0]
      change e.extend J (G₂ ((e.extend J).symm v) (mkHalfClamped s)) =
        e.extend J (G₂ ((e.extend J).symm v) ((𝓡∂ 1).symm (ι₁ s)))
      congr 2; ext i; rw [Subsingleton.elim i 0]; change max s 0 = max (s * 1) 0; simp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_fn) (heq_fn (p₀, 0))
  set L := fderivWithin ℝ Ψ (halfPosSet d ×ˢ Ici 0) (p₀, 0)
  have hL_at : HasFDerivWithinAt Ψ L (halfPosSet d ×ˢ Ici 0) (p₀, 0) :=
    (hΨ_smooth.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hL_fst : ∀ dv : HalfProd d, L (dv, 0) = dv := by
    have hinl : HasFDerivWithinAt (fun v : HalfProd d ↦ Ψ (v, 0))
        (L.comp (ContinuousLinearMap.inl ℝ (HalfProd d) ℝ)) (halfPosSet d) p₀ := by
      have h1 : HasFDerivWithinAt (fun v : HalfProd d ↦ (v, (0 : ℝ)))
          (ContinuousLinearMap.inl ℝ (HalfProd d) ℝ) (halfPosSet d) p₀ :=
        (ContinuousLinearMap.inl ℝ (HalfProd d) ℝ).hasFDerivAt.hasFDerivWithinAt
      exact hL_at.comp p₀ h1
        (show MapsTo (fun v : HalfProd d ↦ (v, (0 : ℝ))) (halfPosSet d) (halfPosSet d ×ˢ Ici 0)
          from fun v hv ↦ ⟨hv, (le_rfl : (0 : ℝ) ≤ 0)⟩)
    have hev_id : (fun v : HalfProd d ↦ Ψ (v, 0)) =ᶠ[𝓝[halfPosSet d] p₀] id := by
      filter_upwards [e.extend_target_mem_nhdsWithin (mem_chart_source _ q₀.1)] with v hv
      change e.extend J (G₂ ((e.extend J).symm v) (mkHalfClamped 0)) = v
      rw [mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, hG₂0, (e.extend J).right_inv hv]
    have hid : HasFDerivWithinAt (fun v : HalfProd d ↦ Ψ (v, 0))
        (ContinuousLinearMap.id ℝ (HalfProd d)) (halfPosSet d) p₀ :=
      (hasFDerivWithinAt_id p₀ (halfPosSet d)).congr_of_eventuallyEq hev_id (by
        change e.extend J (G₂ ((e.extend J).symm p₀) (mkHalfClamped 0)) = p₀
        rw [mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, hG₂0,
          (e.extend J).left_inv (e.extend_source (I := J) ▸ mem_chart_source _ q₀.1)])
    have huniq := J.uniqueDiffOn p₀ (mem_range_self _)
    exact fun dv ↦ DFunLike.congr_fun ((hinl.fderivWithin huniq).symm.trans (hid.fderivWithin huniq)) dv
  have hL_snd : L (0, 1) = v₂ := by
    have hinr : HasDerivWithinAt (fun s : ℝ ↦ Ψ (p₀, s)) (L (0, 1)) (Ici 0) 0 :=
      hL_at.comp_hasDerivWithinAt 0
        ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) p₀).prodMk (hasDerivWithinAt_id 0 (Ici 0)))
        (fun s hs ↦ ⟨mem_range_self _, hs⟩)
    have hmatch : (fun s : ℝ ↦ Ψ (p₀, s)) = fun s ↦ e.extend J (G₂ q₀.1 (mkHalfClamped s)) := by
      funext s; change e.extend J (G₂ ((e.extend J).symm p₀) (mkHalfClamped s)) = _
      rw [(e.extend J).left_inv (e.extend_source (I := J) ▸ mem_chart_source _ q₀.1)]
    rw [hmatch] at hinr
    exact (hinr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hv₂.derivWithin (uniqueDiffWithinAt_Ici 0))
  let γ₁ : ℝ → HalfProd d := fun s ↦ e.extend J (G₁ q₀.1 (mkHalfClamped s))
  have hγ₁0 : γ₁ 0 = p₀ := by simp [γ₁, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, hG₁0, p₀]
  have hL_at' : HasFDerivWithinAt Ψ L (halfPosSet d ×ˢ Ici 0) ((fun s : ℝ ↦ (γ₁ s, s)) 0) := by
    simpa only [hγ₁0] using hL_at
  have hpair_d : HasDerivWithinAt (fun s : ℝ ↦ (γ₁ s, s)) (v₁, (1 : ℝ)) (Ici 0) 0 :=
    hv₁.prodMk (hasDerivWithinAt_id (0 : ℝ) (Ici 0))
  have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ ↦ (γ₁ s, s)) 0 hL_at'
    hpair_d (fun s hs ↦ ⟨mem_range_self _, hs⟩)
  have hL_eval : L (v₁, 1) = v₁ + v₂ := by
    have hdecomp : (v₁, (1 : ℝ)) = (v₁, 0) + (0, 1) := Prod.ext (by simp) (by simp)
    rw [hdecomp, map_add, hL_fst v₁, hL_snd]
  rw [hL_eval] at hcomp
  have hcont_s : ContinuousAt (fun s : ℝ ↦ G₁ q₀.1 (mkHalfClamped s)) 0 :=
    (show ContinuousAt (fun u : EuclideanHalfSpace 1 ↦ G₁ q₀.1 u) (mkHalfClamped 0) from by
      rw [mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero]; exact hG₁_cont).comp continuous_mkHalfClamped.continuousAt
  have h0_src : G₁ q₀.1 (mkHalfClamped 0) ∈ e.source := by
    rw [mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, hG₁0]
    exact mem_chart_source (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hcont_s.preimage_mem_nhds (e.open_source.mem_nhds h0_src))] with s hs
    change e.extend J (G₂ (G₁ q₀.1 (mkHalfClamped s)) (mkHalfClamped s)) =
      e.extend J (G₂ ((e.extend J).symm (e.extend J (G₁ q₀.1 (mkHalfClamped s)))) (mkHalfClamped s))
    rw [(e.extend J).left_inv (e.extend_source (I := J) ▸ hs)]
  · change e.extend J (G₂ (G₁ q₀.1 (mkHalfClamped 0)) (mkHalfClamped 0)) =
      e.extend J (G₂ ((e.extend J).symm (γ₁ 0)) (mkHalfClamped 0))
    rw [hγ₁0, mkHalfClamped_eq_mkHalf le_rfl, mkHalf_zero, hG₁0,
      (e.extend J).left_inv (e.extend_source (I := J) ▸ mem_chart_source _ q₀.1)]

/-- Every compact Hausdorff `C^∞` manifold with boundary `W` modelled on `(𝓡 d).prod (𝓡∂ 1)`
admits a smooth map `H : ∂W × [0, 1) → W` that equals the boundary inclusion at `t = 0` and has
strictly positive inward normal derivative at every boundary point. -/
theorem exists_inward_collar_map [T2Space W] [CompactSpace W] :
    ∃ H : ((𝓡 d).prod (𝓡∂ 1)).boundary W × EuclideanHalfSpace 1 → W,
      ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ H
        (collarDomain (((𝓡 d).prod (𝓡∂ 1)).boundary W)) ∧
      (∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W, H (q, 0) = q.1) ∧
      (∀ q : ((𝓡 d).prod (𝓡∂ 1)).boundary W,
        let J := (𝓡 d).prod (𝓡∂ 1)
        let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q.1
        let c := boundaryChartOf q e (chart_mem_atlas _ q.1)
        let F : HalfProd d → HalfProd d :=
          fun p ↦ e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0)))
        0 < (fderivWithin ℝ F (halfPosSet d) (e.extend J q.1) (0, unitVec1)).2 0) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let B : ∀ p : J.boundary W, BdyChartBox p := fun p ↦ Classical.choice (exists_bdyChartBox p)
  obtain ⟨ι, cov, hsub⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 d)
    (s := (univ : Set (J.boundary W))) isClosed_univ (U := fun p ↦ (B p).bdyOpen)
    (fun p _ ↦ (B p).isOpen_bdyOpen.mem_nhds (B p).mem_bdyOpen)
  let _ : Fintype ι := cov.fintype
  let P : ι → W → EuclideanHalfSpace 1 → W := fun i ↦ chartPushIn (B (cov.c i)) (cov i)
  have hP0 : ∀ i w, P i w 0 = w := fun i w ↦ chartPushIn_zero (B (cov.c i)) (cov i) w
  have hP_smooth : ∀ i, ContMDiffOn (J.prod (𝓡∂ 1)) J ∞
      (fun q : W × EuclideanHalfSpace 1 ↦ P i q.1 q.2)
      (univ ×ˢ {u : EuclideanHalfSpace 1 | u.1 0 < 1}) :=
    fun i ↦ contMDiffOn_chartPushIn (B (cov.c i)) (cov i) (hsub i)
  let l : List ι := (Finset.univ : Finset ι).toList
  let H : J.boundary W × EuclideanHalfSpace 1 → W := fun p ↦ pushCompose P l p.1.1 p.2
  have hH_smooth : ContMDiffOn J J ∞ H (collarDomain (J.boundary W)) :=
    (contMDiffOn_pushCompose P hP_smooth l).comp
      ((contMDiff_boundary_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun ⟨_, u⟩ hu ↦ ⟨mem_univ _, hu⟩)
  refine ⟨H, hH_smooth, fun q ↦ pushCompose_zero P hP0 l q.1, fun q₀ ↦ ?_⟩
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) q₀.1
  let c := boundaryChartOf q₀ e (chart_mem_atlas _ q₀.1)
  let F : HalfProd d → HalfProd d := fun p ↦ e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0)))
  have hdir_list : ∀ m : List ι,
      ∃ v : HalfProd d,
        HasDerivWithinAt (fun s : ℝ ↦ e.extend J (pushCompose P m q₀.1 (mkHalfClamped s))) v (Ici 0) 0 ∧
        0 ≤ v.2 0 ∧ (∀ i ∈ m, 0 < cov i q₀ → 0 < v.2 0) := by
    intro m
    induction m with
    | nil =>
      refine ⟨0, hasDerivWithinAt_const (0 : ℝ) (Ici 0) (e.extend J q₀.1), le_rfl, fun _ h ↦ by simp at h⟩
    | cons i rest ih =>
      obtain ⟨v_r, hv_r, hv_r0, hv_rpos⟩ := ih
      obtain ⟨v_i, hv_i, hv_i0, hv_ipos⟩ :=
        hasDerivWithinAt_chartPushIn (B (cov.c i)) (cov i) (hsub i) q₀
      have hrest_cont : ContinuousAt (fun u : EuclideanHalfSpace 1 ↦ pushCompose P rest q₀.1 u) 0 := by
        have hAt := ((contMDiffOn_pushCompose P hP_smooth rest) (q₀.1, 0)
          ⟨mem_univ _, by change (0 : ℝ) < 1; norm_num⟩).contMDiffAt
          ((isOpen_univ.prod (isOpen_lt continuous_halfCoord continuous_const)).mem_nhds
            ⟨mem_univ _, by change (0 : ℝ) < 1; norm_num⟩)
        exact hAt.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      refine ⟨v_r + v_i,
        hasDerivWithinAt_pushCompose_step (hP_smooth i) (pushCompose_zero P hP0 rest) (hP0 i) q₀
          hrest_cont hv_r hv_i,
        add_nonneg hv_r0 hv_i0, fun j hj hcov_pos ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj_rest
      · exact add_pos_of_nonneg_of_pos hv_r0 (hv_ipos hcov_pos)
      · exact add_pos_of_pos_of_nonneg (hv_rpos j hj_rest hcov_pos) hv_i0
  obtain ⟨v, hv_deriv, _, hv_pos⟩ := hdir_list l
  have hv_strict : 0 < v.2 0 :=
    hv_pos (cov.ind q₀ (mem_univ q₀)) (Finset.mem_toList.mpr (Finset.mem_univ _))
      (by rw [cov.apply_ind q₀ (mem_univ q₀)]; norm_num)
  have hH_at : ContMDiffAt J J ∞ H (q₀, 0) :=
    (hH_smooth (q₀, 0) (mem_collarDomain_zero q₀)).contMDiffAt
      ((isOpen_collarDomain (J.boundary W)).mem_nhds (mem_collarDomain_zero q₀))
  have hq₀_snd : (e.extend J q₀.1).2 = 0 := by
    have h0 := (isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ q₀.1)
      (mem_chart_source _ q₀.1)).mp q₀.2
    change (e q₀.1).2.1 = 0; rw [h0]; rfl
  have hF_smooth : ContDiffWithinAt ℝ ∞ F (halfPosSet d) (e.extend J q₀.1) := by
    have hc_base := (contMDiffAt_iff.mp hH_at).2
    have hpt : extChartAt J (q₀, (0 : EuclideanHalfSpace 1)) (q₀, 0) = e.extend J q₀.1 :=
      Prod.ext rfl (by have : (extChartAt J (q₀, (0 : EuclideanHalfSpace 1)) (q₀, 0)).2 = 0 := rfl; rw [this, hq₀_snd])
    rw [hpt] at hc_base
    have heq_fn : ∀ p : HalfProd d, F p =
        (extChartAt J (H (q₀, 0)) ∘ H ∘ (extChartAt J (q₀, (0 : EuclideanHalfSpace 1))).symm) p := fun p ↦ by
      rw [show H (q₀, 0) = q₀.1 from pushCompose_zero P hP0 l q₀.1]
      change e.extend J (H (c.symm p.1, mkHalfClamped (p.2 0))) = e.extend J (H (c.symm p.1, (𝓡∂ 1).symm p.2))
      rw [show mkHalfClamped (p.2 0) = (𝓡∂ 1).symm p.2 by ext i; rw [Subsingleton.elim i 0]; rfl]
    exact hc_base.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_fn) (heq_fn _)
  have hF_fd : HasFDerivWithinAt F (fderivWithin ℝ F (halfPosSet d) (e.extend J q₀.1))
      (halfPosSet d) (e.extend J q₀.1) := (hF_smooth.differentiableWithinAt (by simp)).hasFDerivWithinAt
  let γ : ℝ → HalfProd d := fun s ↦ e.extend J q₀.1 + s • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)
  have hγ0 : γ 0 = e.extend J q₀.1 := by simp [γ]
  have hq₀_snd0 : (e.extend J q₀.1).2 0 = 0 := by rw [hq₀_snd]; rfl
  have hFγ_deriv : HasDerivWithinAt (F ∘ γ)
      (fderivWithin ℝ F (halfPosSet d) (e.extend J q₀.1) (0, unitVec1)) (Ici 0) 0 := by
    have hmaps : MapsTo γ (Ici 0) (halfPosSet d) := fun s (hs : 0 ≤ s) ↦ by
      rw [mem_halfPosSet_iff]; change (e.extend J q₀.1).2 0 + s * 1 ≥ 0; rw [hq₀_snd0]; linarith
    have h1 := (hγ0 ▸ hF_fd).comp_hasDerivWithinAt 0
      (hasDerivAt_const_add_smul (e.extend J q₀.1) ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)).hasDerivWithinAt
      hmaps
    simpa only [hγ0] using h1
  have hFγ_eq : F ∘ γ = fun s : ℝ ↦ e.extend J (pushCompose P l q₀.1 (mkHalfClamped s)) := by
    funext s
    have hc_q₀ : c.symm (γ s).1 = q₀ := by
      have h1 : (γ s).1 = (e q₀.1).1 := by simp [γ]; rfl
      rw [h1]; exact c.left_inv (mem_chart_source _ q₀.1)
    have hγ_snd : (γ s).2 0 = s := by change (e.extend J q₀.1).2 0 + s * 1 = s; rw [hq₀_snd0]; ring
    change e.extend J (H (c.symm (γ s).1, mkHalfClamped ((γ s).2 0))) = _; rw [hc_q₀, hγ_snd]
  rw [hFγ_eq] at hFγ_deriv
  have hv_eq := (hFγ_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hv_deriv.derivWithin (uniqueDiffWithinAt_Ici 0))
  change 0 < (fderivWithin ℝ F (halfPosSet d) (e.extend J q₀.1) (0, unitVec1)).2 0; rwa [hv_eq]

end ComposeSmooth

end InwardPushIn

end SymmetryPhysics.Topology.GeometricBordism
