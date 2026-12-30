/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalFaceRegions

/-!
# Positive 2D Lebesgue Face Areas, Exact Frontiers, and Automatic `PlanarPiecewiseC1Map`

For every finite connected planar straight-line graph `G : StraightLineGraph V E` with
`Nonempty E`, proves:

1. **Exact Positive 2D Lebesgue Face Areas (`volume_faceRegion_and_area_pos`):**
   for every bounded face `f ≠ outerFace`, `0 < G.faceShoelaceArea f` and
   `MeasureTheory.volume (G.faceRegion hconn hne f) = ENNReal.ofReal (G.faceShoelaceArea f)`.
2. **Exact Topological Frontier (`frontier_faceRegion_eq`):**
   `frontier (G.faceRegion hconn hne f) = (G.toEmbeddedGraph hconn hne).faceBoundaryImage (G.faceToEmbedded hconn hne f)`.
3. **Automatic `PlanarPiecewiseC1Map` and `FaceEnclosure` (`toPlanarMap`, `toFaceEnclosure`):**
   constructs `PlanarPiecewiseC1Map V E` and a `FaceEnclosure` for every bounded face with zero
   manual planarity or area hypotheses.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-! ### 1. Exact Positive 2D Lebesgue Area of Every Bounded Face -/

/-- For every bounded face `f ≠ outerFace`, `G.faceWind f p` coincides with the indicator of
`G.faceRegion hconn hne f` outside `G.graphImage`. -/
lemma faceWind_eq_indicator_faceRegion (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} (hf : f ≠ G.outerFace hconn hne) {p : ℝ × ℝ} (hp : p ∉ G.graphImage) :
    (G.faceWind f p : ℝ) = (G.faceRegion hconn hne f).indicator (fun _ => (1 : ℝ)) p := by
  obtain ⟨g, hgp⟩ := G.exists_mem_faceRegion hconn hne hp
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ g
  have hpath := G.polyPath_to_dartLeftPt_of_mem_faceRegion hconn hne hgp rfl
  have hw : G.faceWind f p = G.faceWind f (G.dartLeftPt d) :=
    G.faceWind_eq_of_polyPathDisjoint f hpath
  rw [hw, G.faceWind_dartLeftPt_eq hconn hne f d]
  by_cases hfg : permOrbitMk G.φ d = f
  · subst hfg
    rw [Set.indicator_of_mem hgp]; simp [hf]
  · have hnot : p ∉ G.faceRegion hconn hne f := fun hpf =>
      Set.disjoint_left.mp (G.pairwise_disjoint_faceRegion hconn hne hfg) hgp hpf
    rw [Set.indicator_of_notMem hnot]
    have hfne : f ≠ permOrbitMk G.φ d := fun h => hfg h.symm
    simp [hfne, hf]

/-- Every bounded face region is contained in a bounded square box, hence has finite 2D Lebesgue
measure. -/
lemma volume_faceRegion_lt_top (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} (hf : f ≠ G.outerFace hconn hne) :
    MeasureTheory.volume (G.faceRegion hconn hne f) < ⊤ := by
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
  let W := (permOrbitList G.φ d).map G.dartSeg
  have hW_closed : IsClosedSegWalk W := G.isClosedSegWalk_orbitList d
  let M : ℝ := 1 + ∑ v : V, (|(G.pos v).1| + |(G.pos v).2|)
  have hvert_lt : ∀ v : V, |(G.pos v).1| < M ∧ |(G.pos v).2| < M := by
    intro v
    have hle : |(G.pos v).1| + |(G.pos v).2| ≤ ∑ u : V, (|(G.pos u).1| + |(G.pos u).2|) :=
      Finset.single_le_sum (f := fun u : V => |(G.pos u).1| + |(G.pos u).2|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
    exact ⟨by dsimp only [M]; linarith [abs_nonneg (G.pos v).2],
      by dsimp only [M]; linarith [abs_nonneg (G.pos v).1]⟩
  have hW_box : ∀ s ∈ W, |s.1.1| < M ∧ |s.1.2| < M ∧ |s.2.1| < M ∧ |s.2.2| < M := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
    exact ⟨(hvert_lt (G.dartVertex x)).1, (hvert_lt (G.dartVertex x)).2,
      (hvert_lt (G.dartTarget x)).1, (hvert_lt (G.dartTarget x)).2⟩
  have hsub : G.faceRegion hconn hne (permOrbitMk G.φ d) ⊆
      Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
    intro p hp
    have hw1 : walkWind W p = 1 := by
      have hp' := hp; unfold faceRegion at hp'; rw [if_neg hf] at hp'
      rw [← G.faceWind_eq_walkWind_orbitList d p]; exact hp'.2
    by_contra hnot
    have h0 := walkWind_eq_zero_outside_box hW_closed hW_box hnot
    omega
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (by simp)

/-- **Exact 2D Lebesgue Measure of Every Bounded Face Region:**
for every bounded face `f ≠ outerFace`,
`volume (G.faceRegion hconn hne f) = ENNReal.ofReal (G.faceShoelaceArea f)` and
`0 < G.faceShoelaceArea f`. -/
theorem volume_faceRegion_and_area_pos (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} (hf : f ≠ G.outerFace hconn hne) :
    0 < G.faceShoelaceArea f ∧
      MeasureTheory.volume (G.faceRegion hconn hne f) = ENNReal.ofReal (G.faceShoelaceArea f) := by
  have hae : (fun p : ℝ × ℝ => (G.faceWind f p : ℝ)) =ᵐ[MeasureTheory.volume]
      (G.faceRegion hconn hne f).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr G.volume_graphImage_eq_zero] with p hp
    exact G.faceWind_eq_indicator_faceRegion hconn hne hf hp
  have hint : G.faceShoelaceArea f = (MeasureTheory.volume (G.faceRegion hconn hne f)).toReal := by
    rw [← (G.integral_faceWind_eq_faceShoelaceArea f).2, integral_congr_ae hae,
      integral_indicator_const _ (G.isOpen_faceRegion hconn hne f).measurableSet]
    simp [Measure.real]
  have hfin : MeasureTheory.volume (G.faceRegion hconn hne f) ≠ ⊤ :=
    (G.volume_faceRegion_lt_top hconn hne hf).ne
  have hne_reg : (G.faceRegion hconn hne f).Nonempty := by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
    exact ⟨G.dartLeftPt d, G.dartLeftPt_mem_faceRegion hconn hne d⟩
  have hpos_vol : 0 < MeasureTheory.volume (G.faceRegion hconn hne f) :=
    (G.isOpen_faceRegion hconn hne f).measure_pos MeasureTheory.volume hne_reg
  have hpos_area : 0 < G.faceShoelaceArea f := by
    rw [hint]; exact ENNReal.toReal_pos hpos_vol.ne' hfin
  refine ⟨hpos_area, ?_⟩
  rw [hint, ENNReal.ofReal_toReal hfin]

/-! ### 2. Exact Topological Frontier of Every Face Region -/

/-- **Exact Topological Frontier Theorem:** the topological frontier of `G.faceRegion hconn hne f`
equals the point-set boundary
`(G.toEmbeddedGraph hconn hne).faceBoundaryImage (G.faceToEmbedded hconn hne f)`. -/
theorem frontier_faceRegion_eq (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face) :
    frontier (G.faceRegion hconn hne f) =
      (G.toEmbeddedGraph hconn hne).faceBoundaryImage (G.faceToEmbedded hconn hne f) := by
  have hopen := G.isOpen_faceRegion hconn hne f
  rw [hopen.frontier_eq]
  have hdartArc_pos : ∀ (d : E × Bool) (t : ℝ),
      ((G.toEmbeddedGraph hconn hne).dartArc d).pos t =
        segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) t := by
    rintro ⟨e, dir⟩ t
    cases dir
    · change segPos (G.pos (G.src e)) (G.pos (G.tgt e)) (1 - t) = segPos (G.pos (G.tgt e)) (G.pos (G.src e)) t
      unfold segPos; ext <;> ring
    · rfl
  ext p; constructor
  · rintro ⟨hp_cl, hp_not_reg⟩
    have hpG : p ∈ G.graphImage := by
      by_contra hnot
      obtain ⟨g, hgp⟩ := G.exists_mem_faceRegion hconn hne hnot
      have hne_g : g ≠ f := fun heq => hp_not_reg (heq ▸ hgp)
      have hmem_nhds := (G.isOpen_faceRegion hconn hne g).mem_nhds hgp
      obtain ⟨q, hqg, hqf⟩ := mem_closure_iff_nhds.mp hp_cl _ hmem_nhds
      exact Set.disjoint_left.mp (G.pairwise_disjoint_faceRegion hconn hne hne_g) hqg hqf
    by_cases hv : ∃ v : V, G.pos v = p
    · rcases hv with ⟨v, rfl⟩
      have hinc : ∃ d : E × Bool, G.dartVertex d = v := by
        obtain ⟨e₀⟩ := hne
        by_cases hvs : v = G.src e₀
        · exact ⟨(e₀, true), hvs.symm⟩
        · rcases Relation.ReflTransGen.cases_tail (hconn (G.src e₀) v) with heq | ⟨u, _, hstep⟩
          · exact (hvs heq).elim
          · rcases hstep with ⟨e, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact ⟨(e, false), h2⟩
            · exact ⟨(e, true), h2⟩
      obtain ⟨r, hr_pos, hball⟩ := G.exists_ball_vertex v hinc
      have hnhds : Metric.ball (G.pos v) (r / 2) ∈ nhds (G.pos v) := Metric.ball_mem_nhds _ (by positivity)
      obtain ⟨q, hqball, hqf⟩ := mem_closure_iff_nhds.mp hp_cl _ hnhds
      have hqnot : q ∉ G.graphImage := G.faceRegion_subset_compl hconn hne f hqf
      obtain ⟨d, hdv, hpath⟩ := hball q hqnot (distSq_lt_of_dist_lt hr_pos hqball)
      have hd_reg := G.mem_faceRegion_of_polyPath hconn hne hqf hpath
      have hd_f : permOrbitMk G.φ d = f := (G.dartLeftPt_mem_faceRegion_iff hconn hne f d).mp hd_reg
      refine ⟨d, by rw [← G.faceToEmbedded_mk hconn hne d, hd_f], 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hdartArc_pos, segPos_zero, hdv]
    · rcases Set.mem_iUnion.mp hpG with ⟨e, t, ht, hteq⟩
      have ht0 : 0 < t := by
        rcases eq_or_lt_of_le ht.1 with rfl | h
        · exfalso; exact hv ⟨G.src e, (segPos_zero _ _).symm.trans hteq⟩
        · exact h
      have ht1 : t < 1 := by
        rcases eq_or_lt_of_le ht.2 with rfl | h
        · exfalso; exact hv ⟨G.tgt e, (segPos_one _ _).symm.trans hteq⟩
        · exact h
      obtain ⟨r, hr_pos, hball⟩ := G.exists_ball_edge_interior e ht0 ht1
      have hnhds : Metric.ball p (r / 2) ∈ nhds p := Metric.ball_mem_nhds _ (by positivity)
      obtain ⟨q, hqball, hqf⟩ := mem_closure_iff_nhds.mp hp_cl _ hnhds
      have hqnot : q ∉ G.graphImage := G.faceRegion_subset_compl hconn hne f hqf
      rcases hball q hqnot (hteq.symm ▸ distSq_lt_of_dist_lt hr_pos hqball) with hT | hF
      · have hd_f := (G.dartLeftPt_mem_faceRegion_iff hconn hne f (e, true)).mp
          (G.mem_faceRegion_of_polyPath hconn hne hqf hT)
        exact ⟨(e, true), by rw [← G.faceToEmbedded_mk hconn hne, hd_f], t, ht,
          by rw [hdartArc_pos]; exact hteq⟩
      · have hd_f := (G.dartLeftPt_mem_faceRegion_iff hconn hne f (e, false)).mp
          (G.mem_faceRegion_of_polyPath hconn hne hqf hF)
        refine ⟨(e, false), by rw [← G.faceToEmbedded_mk hconn hne, hd_f], 1 - t,
          ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        rw [hdartArc_pos, ← hteq]
        simp only [dartVertex, dartTarget, Bool.false_eq_true, ↓reduceIte]
        unfold segPos; ext <;> ring
  · rintro ⟨d, hd_f_emb, t, ht, hteq⟩
    have hd_f : permOrbitMk G.φ d = f :=
      (G.faceToEmbedded hconn hne).injective (by rwa [G.faceToEmbedded_mk hconn hne d])
    rw [hdartArc_pos] at hteq
    have hpG : p ∈ G.graphImage := by
      refine Set.mem_iUnion.mpr ⟨d.1, ?_⟩
      rw [← G.closedSeg_dartSeg d]; exact ⟨t, ht, hteq⟩
    refine ⟨?_, fun hmem => G.faceRegion_subset_compl hconn hne f hmem hpG⟩
    have hopen_sub : openSeg (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) ⊆
        closure (G.faceRegion hconn hne f) := by
      rintro q ⟨s, ⟨hs0, hs1⟩, rfl⟩
      let A := G.pos (G.dartVertex d)
      let B := G.pos (G.dartTarget d)
      let K := closedSeg (segPos A B (min s (1 / 2))) (segPos A B (max s (1 / 2)))
      let C_other : Set (ℝ × ℝ) := ⋃ e ∈ (Finset.univ.erase d.1 : Finset E),
        closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))
      have hC_closed : IsClosed C_other :=
        (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
      have hK_disj : Disjoint K C_other := by
        rw [Set.disjoint_left]; rintro z ⟨u, hu, rfl⟩ hzC
        have hzo : segPos (segPos A B (min s (1 / 2))) (segPos A B (max s (1 / 2))) u ∈
            openSeg (G.pos (G.src d.1)) (G.pos (G.tgt d.1)) := by
          rw [← G.openSeg_dartSeg d]
          have hlo : 0 < min s (1 / 2) := lt_min hs0 (by norm_num)
          have hhi : max s (1 / 2) < 1 := max_lt hs1 (by norm_num)
          have hle_mm : min s (1 / 2) ≤ max s (1 / 2) := min_le_max
          refine ⟨(1 - u) * min s (1 / 2) + u * max s (1 / 2),
            ⟨by nlinarith [hu.1, hu.2, hle_mm], by nlinarith [hu.1, hu.2, hle_mm]⟩,
            by unfold segPos; ext <;> ring⟩
        rcases Set.mem_iUnion₂.mp hzC with ⟨e, he, ⟨w, hw, hweq⟩⟩
        have hne_e : e ≠ d.1 := Finset.ne_of_mem_erase he
        rcases eq_or_lt_of_le hw.1 with rfl | hw0
        · rw [segPos_zero] at hweq; exact G.seg_disjoint_vert d.1 (G.src e) (hweq ▸ hzo)
        · rcases eq_or_lt_of_le hw.2 with rfl | hw1
          · rw [segPos_one] at hweq; exact G.seg_disjoint_vert d.1 (G.tgt e) (hweq ▸ hzo)
          · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne_e) ⟨w, ⟨hw0, hw1⟩, hweq⟩ hzo
      obtain ⟨δ, hδ, hK_sep⟩ := exists_pos_sep_compact_closed (isCompact_closedSeg _ _) hC_closed hK_disj
      rw [Metric.mem_closure_iff]
      intro r hr
      let ε := min (min (G.dartEps d) (δ / 2)) (r / 2)
      have hε_pos : 0 < ε := lt_min (lt_min (G.dartEps_pos d) (by positivity)) (by positivity)
      let qε := add2 (segPos A B s) (smul2 ε (G.leftNormal d))
      have hpath : G.PolyPathDisjoint qε (G.dartLeftPt d) := by
        refine G.polyPath_parallel_to_dartLeftPt d hε_pos
          ((min_le_left _ _).trans (min_le_left _ _)) ?_
        intro w hw e he z hz
        have hwK : segPos A B w ∈ K := by
          by_cases hsm : min s (1 / 2) = max s (1 / 2)
          · have hweq : w = min s (1 / 2) := by linarith [hw.1, hw.2]
            rw [hweq]; exact left_mem_closedSeg _ _
          · have hlt : min s (1 / 2) < max s (1 / 2) := lt_of_le_of_ne (min_le_max) hsm
            refine ⟨(w - min s (1 / 2)) / (max s (1 / 2) - min s (1 / 2)),
              ⟨div_nonneg (by linarith [hw.1]) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith [hw.2])⟩, ?_⟩
            unfold segPos; ext <;> (field_simp [(sub_pos.mpr hlt).ne']; ring)
        have hsep_z := hK_sep _ hwK z (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, hz⟩)
        have hε_lt_δ : ε < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ)
        nlinarith
      have hqε_reg : qε ∈ G.faceRegion hconn hne f :=
        G.mem_faceRegion_of_polyPath hconn hne
          (hd_f ▸ G.dartLeftPt_mem_faceRegion hconn hne d) (G.polyPathDisjoint_symm hpath)
      refine ⟨qε, hqε_reg, ?_⟩
      have hn_le1 : |(G.leftNormal d).1| ≤ 1 ∧ |(G.leftNormal d).2| ≤ 1 := by
        have hsq : (G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2 = 1 := by
          have := G.dartUnit_norm_sq d; unfold leftNormal; dsimp only; linarith
        exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (G.leftNormal d).2]),
          abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (G.leftNormal d).1])⟩
      have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq]; dsimp only [qε, add2, smul2]
        have : (segPos A B s).1 - ((segPos A B s).1 + ε * (G.leftNormal d).1) =
            -(ε * (G.leftNormal d).1) := by ring
        rw [this, abs_neg, abs_mul, abs_of_pos hε_pos]; nlinarith [hn_le1.1]
      · rw [Real.dist_eq]; dsimp only [qε, add2, smul2]
        have : (segPos A B s).2 - ((segPos A B s).2 + ε * (G.leftNormal d).2) =
            -(ε * (G.leftNormal d).2) := by ring
        rw [this, abs_neg, abs_mul, abs_of_pos hε_pos]; nlinarith [hn_le1.2]
    have hlim : Tendsto (fun n : ℕ => segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d))
        ((1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (1 / 2))) atTop (nhds p) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_def]; push_cast; ring_nf
      have hparam : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (1 / 2))
          atTop (nhds t) := by
        have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := t))).add
          (hinv.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
        simpa using h1
      rw [← hteq]
      have hcont : Continuous (fun s : ℝ => segPos (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) s) := by
        unfold segPos
        exact (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      exact (hcont.continuousAt.tendsto).comp hparam
    exact isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hopen_sub ⟨_, ⟨by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [ht.1, ht.2], by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [ht.1, ht.2]⟩, rfl⟩)

/-! ### 3. Automatic `PlanarPiecewiseC1Map` and `FaceEnclosure` -/

/-- Canonical `PlanarPiecewiseC1Map V E` constructed automatically from any finite connected
`StraightLineGraph V E` with `Nonempty E` — with zero manual planarity or area hypotheses. -/
def toPlanarMap (hconn : G.IsConnected) (hne : Nonempty E) : PlanarPiecewiseC1Map V E where
  toEmbeddedPiecewiseC1Graph := G.toEmbeddedGraph hconn hne
  euler_planar := by
    have hcard : Nat.card (G.toEmbeddedGraph hconn hne).Face = Nat.card G.Face :=
      Nat.card_congr (G.faceToEmbedded hconn hne).symm
    rw [hcard]; exact G.euler_formula hconn hne
  outerFace := G.faceToEmbedded hconn hne (G.outerFace hconn hne)
  boundedFace_area_pos f hf := by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective (G.toEmbeddedGraph hconn hne).φ f
    have hne_g : permOrbitMk G.φ d ≠ G.outerFace hconn hne := fun heq =>
      hf (by rw [← G.faceToEmbedded_mk hconn hne d, heq])
    rw [G.toEmbeddedGraph_faceSignedArea hconn hne d]
    exact (G.volume_faceRegion_and_area_pos hconn hne hne_g).1

/-- Automatic `FaceEnclosure` certificate for every bounded face `f ≠ outerFace` of `G`,
certifying `frontier Ω_f = faceBoundaryImage f` and `volume Ω_f = ENNReal.ofReal (faceSignedArea f)`. -/
def toFaceEnclosure (hconn : G.IsConnected) (hne : Nonempty E) (f : G.Face)
    (hf : f ≠ G.outerFace hconn hne) :
    (G.toEmbeddedGraph hconn hne).FaceEnclosure (G.faceToEmbedded hconn hne f) where
  region := G.faceRegion hconn hne f
  isOpen := G.isOpen_faceRegion hconn hne f
  frontier_eq := G.frontier_faceRegion_eq hconn hne f
  area_eq := by
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
    rw [G.faceToEmbedded_mk hconn hne d, G.toEmbeddedGraph_faceSignedArea hconn hne d]
    exact (G.volume_faceRegion_and_area_pos hconn hne hf).2

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
