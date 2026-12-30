/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalRayConnect

/-!
# Local Ball Connectivity Around Open Edges and Vertices

Proves the two local-neighborhood connectivity theorems used to identify the exact topological
frontier `frontier Ω_f = faceBoundaryImage f` of every face region of a planar straight-line graph:

1. `exists_ball_edge_interior`: every open-edge interior point has a small ball in which every
   off-graph point connects via `PolyPathDisjoint` to `G.dartLeftPt (e, true)` or
   `G.dartLeftPt (e, false)`.
2. `exists_ball_vertex`: every vertex with an incident dart has a small ball in which every
   off-graph point connects via `PolyPathDisjoint` to `G.dartLeftPt d` for some dart `d` starting
   at that vertex.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- **Edge-Interior Neighborhood Lemma:** around any interior point of edge `e`, every sufficiently
close point outside `G.graphImage` connects via a broken line to `dartLeftPt (e, true)` or
`dartLeftPt (e, false)`. -/
lemma exists_ball_edge_interior (e : E) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ r > 0, ∀ q : ℝ × ℝ, q ∉ G.graphImage →
      distSq (segPos (G.pos (G.src e)) (G.pos (G.tgt e)) t) q < r ^ 2 →
      G.PolyPathDisjoint q (G.dartLeftPt (e, true)) ∨
        G.PolyPathDisjoint q (G.dartLeftPt (e, false)) := by
  classical
  let dT : E × Bool := (e, true)
  let dF : E × Bool := (e, false)
  let A := G.pos (G.src e)
  let B := G.pos (G.tgt e)
  let a_min : ℝ := min t (1 / 2) / 2
  let a_max : ℝ := (1 + max t (1 / 2)) / 2
  have hamin_pos : 0 < a_min := by
    dsimp only [a_min]; have : 0 < min t (1 / 2) := lt_min ht0 (by norm_num); linarith
  have hamax_lt : a_max < 1 := by
    dsimp only [a_max]; have : max t (1 / 2) < 1 := max_lt ht1 (by norm_num); linarith
  have hamin_lt_t : a_min < t := by dsimp only [a_min]; linarith [min_le_left t (1 / 2)]
  have ht_lt_amax : t < a_max := by dsimp only [a_max]; linarith [le_max_left t (1 / 2)]
  have hamin_lt_half : a_min < 1 / 2 := by dsimp only [a_min]; linarith [min_le_right t (1 / 2)]
  have hhalf_lt_amax : 1 / 2 < a_max := by dsimp only [a_max]; linarith [le_max_right t (1 / 2)]
  let K := closedSeg (segPos A B a_min) (segPos A B a_max)
  let C_other : Set (ℝ × ℝ) := ⋃ e' ∈ (Finset.univ.erase e : Finset E),
    closedSeg (G.pos (G.src e')) (G.pos (G.tgt e'))
  have hC_closed : IsClosed C_other :=
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_closedSeg _ _
  have hK_disj : Disjoint K C_other := by
    rw [Set.disjoint_left]; rintro q ⟨u, hu, rfl⟩ hqC
    have hqo : segPos (segPos A B a_min) (segPos A B a_max) u ∈ openSeg A B :=
      ⟨(1 - u) * a_min + u * a_max, ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩,
        by unfold segPos; ext <;> ring⟩
    rcases Set.mem_iUnion₂.mp hqC with ⟨e', he', ⟨w, hw, hweq⟩⟩
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    rcases eq_or_lt_of_le hw.1 with rfl | hw0
    · rw [segPos_zero] at hweq; exact G.seg_disjoint_vert e (G.src e') (hweq ▸ hqo)
    · rcases eq_or_lt_of_le hw.2 with rfl | hw1
      · rw [segPos_one] at hweq; exact G.seg_disjoint_vert e (G.tgt e') (hweq ▸ hqo)
      · exact Set.disjoint_left.mp (G.seg_disjoint_seg hne) ⟨w, ⟨hw0, hw1⟩, hweq⟩ hqo
  obtain ⟨δ, hδ, hK_sep⟩ := exists_pos_sep_compact_closed (isCompact_closedSeg _ _) hC_closed hK_disj
  let margin := min (t - a_min) (a_max - t)
  have hmargin_pos : 0 < margin := lt_min (by linarith) (by linarith)
  let L := G.dartLen dT
  have hL_pos : 0 < L := G.dartLen_pos dT
  let r := min (min (G.dartEps dT) (δ / 2)) (margin * L)
  have hr_pos : 0 < r := lt_min (lt_min (G.dartEps_pos dT) (by positivity)) (mul_pos hmargin_pos hL_pos)
  refine ⟨r, hr_pos, fun q hqG hqdist => ?_⟩
  let u := G.dartUnit dT
  let n := G.leftNormal dT
  have hu_sq : u.1 ^ 2 + u.2 ^ 2 = 1 := G.dartUnit_norm_sq dT
  let dq := sub2 q (segPos A B t)
  have hdq_sq : dq.1 ^ 2 + dq.2 ^ 2 < r ^ 2 := by
    have : dq.1 ^ 2 + dq.2 ^ 2 = distSq (segPos A B t) q := by unfold dq sub2 distSq; ring
    linarith
  let ds := dot2 dq u
  let h := dot2 dq n
  have hnorm_id : ds ^ 2 + h ^ 2 = dq.1 ^ 2 + dq.2 ^ 2 := by
    unfold ds h dot2 n leftNormal; dsimp only; nlinarith [hu_sq]
  have hds_lt : |ds| < r := by
    have : ds ^ 2 < r ^ 2 := by nlinarith [sq_nonneg h]
    exact abs_lt_of_sq_lt_sq this hr_pos.le
  have hh_lt : |h| < r := by
    have : h ^ 2 < r ^ 2 := by nlinarith [sq_nonneg ds]
    exact abs_lt_of_sq_lt_sq this hr_pos.le
  let s := t + ds / L
  have hs_mem : a_min ≤ s ∧ s ≤ a_max := by
    have h1 : |ds / L| < margin := by
      rw [abs_div, abs_of_pos hL_pos, div_lt_iff₀ hL_pos]
      exact lt_of_lt_of_le hds_lt (min_le_right _ _)
    rcases abs_lt.mp h1 with ⟨ha, hb⟩
    exact ⟨by dsimp only [s]; linarith [min_le_left (t - a_min) (a_max - t)],
      by dsimp only [s]; linarith [min_le_right (t - a_min) (a_max - t)]⟩
  have hq_decomp : q = add2 (segPos A B s) (smul2 h n) := by
    have hBA : (B.1 - A.1, B.2 - A.2) = (L * u.1, L * u.2) := by
      have h1 : u.1 = (B.1 - A.1) / L := rfl
      have h2 : u.2 = (B.2 - A.2) / L := rfl
      rw [h1, h2]; ext <;> field_simp [hL_pos.ne']
    have hBA1 : B.1 - A.1 = L * u.1 := congrArg Prod.fst hBA
    have hBA2 : B.2 - A.2 = L * u.2 := congrArg Prod.snd hBA
    have hseg_s : segPos A B s = add2 (segPos A B t) (smul2 ds u) := by
      unfold segPos add2 smul2; dsimp only [s]
      ext <;> dsimp only
      · have : (1 - (t + ds / L)) * A.1 + (t + ds / L) * B.1 =
            ((1 - t) * A.1 + t * B.1) + (ds / L) * (B.1 - A.1) := by ring
        rw [this, hBA1]; field_simp [hL_pos.ne']
      · have : (1 - (t + ds / L)) * A.2 + (t + ds / L) * B.2 =
            ((1 - t) * A.2 + t * B.2) + (ds / L) * (B.2 - A.2) := by ring
        rw [this, hBA2]; field_simp [hL_pos.ne']
    rw [hseg_s]; unfold add2 smul2 ds h dot2 n leftNormal dq sub2
    ext <;> dsimp only
    · have hcalc : (segPos A B t).1 + ((q.1 - (segPos A B t).1) * u.1 + (q.2 - (segPos A B t).2) * u.2) * u.1 +
          ((q.1 - (segPos A B t).1) * -u.2 + (q.2 - (segPos A B t).2) * u.1) * -u.2 - q.1 =
          (q.1 - (segPos A B t).1) * (u.1 ^ 2 + u.2 ^ 2 - 1) := by ring
      change q.1 = (segPos A B t).1 + ((q.1 - (segPos A B t).1) * u.1 + (q.2 - (segPos A B t).2) * u.2) * u.1 +
        ((q.1 - (segPos A B t).1) * -u.2 + (q.2 - (segPos A B t).2) * u.1) * -u.2
      rw [hu_sq] at hcalc; linarith
    · have hcalc : (segPos A B t).2 + ((q.1 - (segPos A B t).1) * u.1 + (q.2 - (segPos A B t).2) * u.2) * u.2 +
          ((q.1 - (segPos A B t).1) * -u.2 + (q.2 - (segPos A B t).2) * u.1) * u.1 - q.2 =
          (q.2 - (segPos A B t).2) * (u.1 ^ 2 + u.2 ^ 2 - 1) := by ring
      change q.2 = (segPos A B t).2 + ((q.1 - (segPos A B t).1) * u.1 + (q.2 - (segPos A B t).2) * u.2) * u.2 +
        ((q.1 - (segPos A B t).1) * -u.2 + (q.2 - (segPos A B t).2) * u.1) * u.1
      rw [hu_sq] at hcalc; linarith
  have hh_lt_δ : |h| < δ := lt_of_lt_of_le hh_lt (le_trans ((min_le_left _ _).trans (min_le_right _ _)) (by linarith))
  have hh_sq_lt : h ^ 2 < δ ^ 2 := by
    rw [← sq_abs h]; nlinarith [abs_nonneg h, hh_lt_δ]
  have hh_le_eps : |h| ≤ G.dartEps dT := le_trans hh_lt.le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_ne : h ≠ 0 := by
    intro h0; apply hqG
    rw [hq_decomp, h0]; simp only [smul2, zero_mul, add2, add_zero]
    exact Set.mem_iUnion.mpr ⟨e, ⟨s, ⟨by linarith, by linarith⟩, rfl⟩⟩
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · right
    have hq_F : q = add2 (segPos B A (1 - s)) (smul2 (-h) (G.leftNormal dF)) := by
      rw [hq_decomp]
      have hnF : G.leftNormal dF = (-n.1, -n.2) := G.leftNormal_α dT
      rw [hnF]; unfold segPos add2 smul2; ext <;> ring
    rw [hq_F]
    refine G.polyPath_parallel_to_dartLeftPt dF (by linarith)
      (show -h ≤ G.dartEps dT by linarith [abs_of_neg hneg]) ?_
    intro w hw e' he' z hz
    have hwK : segPos B A w ∈ K := by
      have h1w : a_min ≤ 1 - w ∧ 1 - w ≤ a_max := by
        constructor
        · have := hw.2; linarith [max_le (show 1 - s ≤ 1 - a_min by linarith) (show (1 : ℝ) / 2 ≤ 1 - a_min by linarith)]
        · have := hw.1; linarith [le_min (show 1 - a_max ≤ 1 - s by linarith) (show 1 - a_max ≤ (1 : ℝ) / 2 by linarith)]
      refine ⟨((1 - w) - a_min) / (a_max - a_min),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      unfold segPos; ext <;> (field_simp [show a_max - a_min ≠ 0 by linarith]; ring)
    have hzC : z ∈ C_other := Set.mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hz⟩
    have hsep_z := hK_sep _ hwK _ hzC
    have hneg_sq : (-h) ^ 2 = h ^ 2 := by ring
    rw [hneg_sq]; exact lt_trans hh_sq_lt hsep_z
  · left
    rw [hq_decomp]
    refine G.polyPath_parallel_to_dartLeftPt dT hpos
      (by linarith [abs_of_pos hpos]) ?_
    intro w hw e' he' z hz
    have hwK : segPos A B w ∈ K := by
      have hw_lo : a_min ≤ w := le_trans (le_min hs_mem.1 hamin_lt_half.le) hw.1
      have hw_hi : w ≤ a_max := le_trans hw.2 (max_le hs_mem.2 hhalf_lt_amax.le)
      refine ⟨(w - a_min) / (a_max - a_min),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      unfold segPos; ext <;> (field_simp [show a_max - a_min ≠ 0 by linarith]; ring)
    have hzC : z ∈ C_other := Set.mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hz⟩
    exact lt_trans hh_sq_lt (hK_sep _ hwK _ hzC)

/-- **Vertex-Ball Neighborhood Lemma:** around any vertex `v` having at least one incident dart,
every sufficiently close point outside `G.graphImage` connects via a broken line to `G.dartLeftPt d`
for some dart `d` starting at `v`. -/
lemma exists_ball_vertex (v : V) (hinc : ∃ d : E × Bool, G.dartVertex d = v) :
    ∃ r > 0, ∀ q : ℝ × ℝ, q ∉ G.graphImage → distSq (G.pos v) q < r ^ 2 →
      ∃ d : E × Bool, G.dartVertex d = v ∧ G.PolyPathDisjoint q (G.dartLeftPt d) := by
  obtain ⟨r₀, hr₀, hsep, hlen⟩ := G.exists_vertex_ball v
  let r := r₀ / 2
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, fun q hqG hqdist => ?_⟩
  let w := sub2 q (G.pos v)
  have hw_ne : w ≠ (0, 0) := by
    intro h0; apply hqG
    have hqv : q = G.pos v := by
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      unfold w sub2 at h1 h2; exact Prod.ext (by linarith) (by linarith)
    rcases hinc with ⟨d, hd⟩
    refine Set.mem_iUnion.mpr ⟨d.1, ?_⟩
    rw [← G.closedSeg_dartSeg d, hqv, ← hd]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, segPos_zero _ _⟩
  let ρ := ‖vecToComplex w‖
  have hρ_pos : 0 < ρ := by
    unfold ρ; rw [norm_pos_iff]; intro hc; apply hw_ne
    exact Prod.ext (congrArg Complex.re hc) (congrArg Complex.im hc)
  have hρ_sq : ρ ^ 2 = distSq (G.pos v) q := by
    unfold ρ; rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp only [Complex.normSq_apply, vecToComplex, w, sub2, distSq]; ring
  have hρ_lt : ρ < r := by nlinarith
  let θ := tangentAngle w
  have hw_eq : w = smul2 ρ (unitVec θ) := by
    have hu := unitTangent_eq_unitVec_tangentAngle hw_ne
    have h1 : w.1 / ρ = (unitVec θ).1 := congrArg Prod.fst hu
    have h2 : w.2 / ρ = (unitVec θ).2 := congrArg Prod.snd hu
    unfold smul2; ext <;> [rw [← h1]; rw [← h2]] <;> field_simp [hρ_pos.ne']
  have hq_polar : q = add2 (G.pos v) (smul2 ρ (unitVec θ)) := by
    rw [← hw_eq]; unfold w add2 sub2; ext <;> ring
  have hθ_ne : ∀ d' : E × Bool, G.dartVertex d' = v → ∀ k : ℤ,
      G.dartAngle d' + 2 * Real.pi * k ≠ θ := by
    intro d' hd' k heq
    apply hqG
    refine Set.mem_iUnion.mpr ⟨d'.1, ?_⟩
    rw [← G.closedSeg_dartSeg d', hd']
    have hu_eq : G.dartUnit d' = unitVec θ := by
      unfold dartUnit
      rw [unitTangent_eq_unitVec_tangentAngle (G.dartVel_ne_zero d'), ← heq]
      unfold unitVec
      have hc : Real.cos (G.dartAngle d' + 2 * Real.pi * k) = Real.cos (G.dartAngle d') := by
        simpa [mul_comm] using Real.cos_add_int_mul_two_pi (G.dartAngle d') k
      have hs : Real.sin (G.dartAngle d' + 2 * Real.pi * k) = Real.sin (G.dartAngle d') := by
        simpa [mul_comm] using Real.sin_add_int_mul_two_pi (G.dartAngle d') k
      rw [hc, hs]; rfl
    have hρ_lt_len : ρ < G.dartLen d' := by
      have := hlen d' hd'; dsimp only [r] at hρ_lt; linarith [G.dartLen_pos d']
    refine ⟨ρ / G.dartLen d', ⟨div_nonneg hρ_pos.le (G.dartLen_pos d').le,
      (div_le_one (G.dartLen_pos d')).mpr hρ_lt_len.le⟩, ?_⟩
    have h1 : (G.dartUnit d').1 = ((G.pos (G.dartTarget d')).1 - (G.pos v).1) / G.dartLen d' := by
      rw [← hd']; rfl
    have h2 : (G.dartUnit d').2 = ((G.pos (G.dartTarget d')).2 - (G.pos v).2) / G.dartLen d' := by
      rw [← hd']; rfl
    rw [hq_polar, ← hu_eq]; unfold segPos add2 smul2
    rw [h1, h2]; ext <;> (field_simp [(G.dartLen_pos d').ne']; ring)
  let q_r := add2 (G.pos v) (smul2 r (unitVec θ))
  have hsep_r : ∀ e : E, G.src e ≠ v → G.tgt e ≠ v →
      ∀ z ∈ closedSeg (G.pos (G.src e)) (G.pos (G.tgt e)), r ^ 2 < distSq (G.pos v) z := by
    intro e hse hte z hz
    have := hsep e hse hte z hz
    dsimp only [r]; nlinarith [hr₀]
  have hrad : G.PolyPathDisjoint q q_r := by
    refine PolyPathDisjoint.seg (Set.disjoint_right.mpr fun z ⟨s, hs, hzs⟩ hzG => ?_)
    let ρs := (1 - s) * ρ + s * r
    have hρs_pos : 0 < ρs := by dsimp only [ρs]; nlinarith [hs.1, hs.2, hρ_pos, hr_pos]
    have hρs_le : ρs ≤ r := by dsimp only [ρs]; nlinarith [hs.1, hs.2, hρ_lt]
    have hsub_z : sub2 z (G.pos v) = smul2 ρs (unitVec θ) := by
      rw [← hzs, hq_polar]; unfold q_r segPos add2 smul2 sub2; dsimp only [ρs]; ext <;> ring
    have hds_z : distSq (sub2 z (G.pos v)) (0, 0) = ρs ^ 2 := by
      rw [hsub_z]; unfold distSq smul2 unitVec
      have : (ρs * Real.cos θ - 0) ^ 2 + (ρs * Real.sin θ - 0) ^ 2 =
          ρs ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [this, Real.cos_sq_add_sin_sq, mul_one]
    have hang_z : tangentAngle (sub2 z (G.pos v)) = θ := by
      have hscale : sub2 z (G.pos v) = smul2 (ρs / ρ) w := by
        rw [hsub_z, hw_eq]; unfold smul2; ext <;> field_simp [hρ_pos.ne']
      rw [hscale]; unfold smul2; exact tangentAngle_scale_pos (div_pos hρs_pos hρ_pos) w
    exact G.notMem_graphImage_of_vertex_ball hsep_r
      (by rw [hds_z]; positivity)
      (by rw [hds_z]; nlinarith)
      (fun d' hd' heq => hθ_ne d' hd' 0 (by simpa [hang_z] using heq.symm)) hzG
  have h2pi : 0 < 2 * Real.pi := by positivity
  let shiftAngle : E × Bool → ℝ := fun d' =>
    G.dartAngle d' + 2 * Real.pi * (⌊(θ - G.dartAngle d') / (2 * Real.pi)⌋ : ℤ)
  have hshift_lt : ∀ d' : E × Bool, G.dartVertex d' = v → shiftAngle d' < θ := by
    intro d' hd'
    have hle : shiftAngle d' ≤ θ := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - G.dartAngle d') / (2 * Real.pi)))
      dsimp only [shiftAngle]; linarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact (hθ_ne d' hd' _ heq).elim
    · exact hlt
  have hshift_gt : ∀ d' : E × Bool, θ - 2 * Real.pi < shiftAngle d' := by
    intro d'
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - G.dartAngle d') / (2 * Real.pi)))
    dsimp only [shiftAngle]; linarith
  let S_v : Finset (E × Bool) := Finset.univ.filter (fun d' => G.dartVertex d' = v)
  have hSv_ne : S_v.Nonempty := by
    rcases hinc with ⟨d0, hd0⟩; exact ⟨d0, Finset.mem_filter.mpr ⟨Finset.mem_univ d0, hd0⟩⟩
  obtain ⟨d, hd_mem, hd_max⟩ := S_v.exists_max_image shiftAngle hSv_ne
  have hd_v : G.dartVertex d = v := (Finset.mem_filter.mp hd_mem).2
  set θ_d := shiftAngle d
  have hθd_lt : θ_d < θ := hshift_lt d hd_v
  have hθd_gt : θ - 2 * Real.pi < θ_d := hshift_gt d
  have hsector_empty : ∀ d' : E × Bool, G.dartVertex d' = v → ∀ k : ℤ,
      G.dartAngle d' + 2 * Real.pi * k ∉ Set.Ioc θ_d θ := by
    intro d' hd' k ⟨hlo, hhi⟩
    let k0 : ℤ := ⌊(θ - G.dartAngle d') / (2 * Real.pi)⌋
    have hle_max : G.dartAngle d' + 2 * Real.pi * k0 ≤ θ_d :=
      hd_max d' (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hd'⟩)
    have hdiff : (k - k0 : ℤ) * (2 * Real.pi) = (G.dartAngle d' + 2 * Real.pi * k) -
        (G.dartAngle d' + 2 * Real.pi * k0) := by push_cast; ring
    have hgt0 : 0 < (k - k0 : ℤ) * (2 * Real.pi) := by linarith
    have hk_ge : (1 : ℤ) ≤ k - k0 := by
      have hpos : (0 : ℝ) < (k - k0 : ℤ) := by nlinarith
      have hposZ : (0 : ℤ) < k - k0 := by exact_mod_cast hpos
      omega
    have hge2pi : 2 * Real.pi ≤ (k - k0 : ℤ) * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ (k - k0 : ℤ) := by exact_mod_cast hk_ge
      nlinarith
    have hlo_k0 : θ - 2 * Real.pi < G.dartAngle d' + 2 * Real.pi * k0 := hshift_gt d'
    linarith
  let α₀ := min ((θ - θ_d) / 2) (Real.pi / 8)
  have hα0_pos : 0 < α₀ := lt_min (by linarith) (by positivity)
  have hα0_lt : α₀ < Real.pi / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hα0_lt_θ : θ_d + α₀ < θ := by linarith [min_le_left ((θ - θ_d) / 2) (Real.pi / 8)]
  have harc : G.PolyPathDisjoint (add2 (G.pos v) (smul2 r (unitVec (θ_d + α₀)))) q_r :=
    G.polyPath_sector_arc hr_pos hsep_r (by linarith) (by linarith)
      (fun d' hd' k hmem => hsector_empty d' hd' k ⟨by linarith [hmem.1], hmem.2⟩)
  have hvec_eq : unitVec (θ_d + α₀) = unitVec (G.dartAngle d + α₀) := by
    let kd : ℤ := ⌊(θ - G.dartAngle d) / (2 * Real.pi)⌋
    have harg : θ_d + α₀ = (G.dartAngle d + α₀) + kd * (2 * Real.pi) := by
      dsimp only [θ_d, shiftAngle, kd]; ring
    unfold unitVec; rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hstart : G.PolyPathDisjoint (G.dartLeftPt d)
      (add2 (G.pos v) (smul2 r (unitVec (G.dartAngle d + α₀)))) := by
    have h1 := G.polyPath_dartLeftPt_to_start_sector d hr_pos
      (by have := hlen d hd_v; dsimp only [r]; linarith)
      (fun e hse hte z hz => by rw [hd_v] at hse hte ⊢; exact hsep_r e hse hte z hz)
      hα0_pos hα0_lt
      (fun d' hd' k => by
        rw [hd_v] at hd'
        by_cases heq : G.dartAngle d' + 2 * Real.pi * k = G.dartAngle d
        · exact Or.inr heq
        · left; intro hmem
          let kd : ℤ := ⌊(θ - G.dartAngle d) / (2 * Real.pi)⌋
          have hshift : G.dartAngle d' + 2 * Real.pi * (k + kd : ℤ) ∈ Set.Ioc θ_d θ := by
            have heq' : G.dartAngle d' + 2 * Real.pi * (k + kd : ℤ) =
                (G.dartAngle d' + 2 * Real.pi * k) + 2 * Real.pi * kd := by push_cast; ring
            have hθd_def : θ_d = G.dartAngle d + 2 * Real.pi * kd := rfl
            constructor
            · rcases eq_or_lt_of_le hmem.1 with h0 | hgt
              · exact (heq h0.symm).elim
              · linarith
            · linarith [hmem.2]
          exact hsector_empty d' hd' (k + kd) hshift)
    simpa only [hd_v] using h1
  have harc' : G.PolyPathDisjoint q_r (add2 (G.pos v) (smul2 r (unitVec (G.dartAngle d + α₀)))) := by
    rw [← hvec_eq]; exact G.polyPathDisjoint_symm harc
  exact ⟨d, hd_v, (hrad.trans harc').trans (G.polyPathDisjoint_symm hstart)⟩

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
