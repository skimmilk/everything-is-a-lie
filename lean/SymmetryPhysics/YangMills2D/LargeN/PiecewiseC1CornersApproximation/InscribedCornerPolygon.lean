/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.InscribedCornerDichotomy

/-!
# General-Position Inscribed Polygons for Generic Piecewise-`C¹` Loops with Corners

Combines `FinePartitionSetup`, `chord_meet_dichotomy`, and `crossing_exists_seg` to prove
`GenericPiecewiseC1Loop.exists_inscribedPolygon_generic`: for EVERY `γ : GenericPiecewiseC1Loop`
and EVERY `c_gap > 0`, there exist `v_max > 0` and `δ₀ > 0` such that EVERY `c_gap`-admissible
corner-preserving partition `part` with `part.mesh < δ₀` yields a `GenericPolygonalLoop`
`P := γ.inscribedPolygon part hcert` with exact crossing bijection, no corner crossings, exact
transverse sign preservation, `O(part.mesh)` crossing-point convergence, and exact PSLG counts
`|V_P| = part.totalVertices + K`, `|E_P| = part.totalVertices + 2 K`, `|F_P| = K + 2`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-- Existence, non-adjacency, and sign preservation on every crossing `c ∈ γ.crossings`. -/
theorem FinePartitionSetup.crossing_exists_seg {γ : GenericPiecewiseC1Loop} {c_gap : ℝ}
    (S : FinePartitionSetup γ c_gap)
    {part : CornerPreservingPartition γ.numPieces}
    (hmesh : part.mesh γ.numPieces_pos < S.δ₀) (hadm : γ.IsAdmissiblePartition c_gap part)
    {c : (Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)} (hc : c ∈ γ.crossings) :
    let hm := part.totalVertices_pos γ.numPieces_pos
    let i₁ := γ.crossingSegIdx part c.1
    let i₂ := γ.crossingSegIdx part c.2
    i₁ ≠ i₂ ∧ i₂ ≠ finNext hm i₁ ∧ i₁ ≠ finNext hm i₂ ∧
    0 < cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) *
      cross2 (sub2 (γ.inscribedPolygonVertices part (finNext hm i₁)) (γ.inscribedPolygonVertices part i₁))
             (sub2 (γ.inscribedPolygonVertices part (finNext hm i₂)) (γ.inscribedPolygonVertices part i₂)) ∧
    ∃ s s' : ℝ, 0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
      segPos (γ.inscribedPolygonVertices part i₁) (γ.inscribedPolygonVertices part (finNext hm i₁)) s =
      segPos (γ.inscribedPolygonVertices part i₂) (γ.inscribedPolygonVertices part (finNext hm i₂)) s' := by
  intro hm i₁ i₂
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  have hH_loc : H < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  have hsp := γ.crossings_spec c hc
  obtain ⟨j₁, hj₁, hlo₁, hhi₁⟩ := γ.crossingSegIdx_spec part hsp.1.le hsp.2.1
  obtain ⟨j₂, hj₂, hlo₂, hhi₂⟩ := γ.crossingSegIdx_spec part hsp.2.2.1.le hsp.2.2.2.1
  have hgap1 : c_gap * H ≤ |part.node c.1.1 j₁.castSucc - c.1.2| ∧
      c_gap * H ≤ |part.node c.1.1 j₁.succ - c.1.2| :=
    ⟨hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₁.castSucc,
     hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₁.succ⟩
  have hgap2 : c_gap * H ≤ |part.node c.2.1 j₂.castSucc - c.2.2| ∧
      c_gap * H ≤ |part.node c.2.1 j₂.succ - c.2.2| :=
    ⟨hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₂.castSucc,
     hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₂.succ⟩
  have hstr1 : part.node c.1.1 j₁.castSucc < c.1.2 ∧ c.1.2 < part.node c.1.1 j₁.succ :=
    ⟨lt_of_le_of_ne hlo₁ (fun h => by have := hgap1.1; rw [h, sub_self, abs_zero] at this; nlinarith only [this, S.hc_pos, hH_pos]), hhi₁⟩
  have hstr2 : part.node c.2.1 j₂.castSucc < c.2.2 ∧ c.2.2 < part.node c.2.1 j₂.succ :=
    ⟨lt_of_le_of_ne hlo₂ (fun h => by have := hgap2.1; rw [h, sub_self, abs_zero] at this; nlinarith only [this, S.hc_pos, hH_pos]), hhi₂⟩
  have hlen1 : part.node c.1.1 j₁.succ - part.node c.1.1 j₁.castSucc ≤ H := part.segLen_le_mesh _ c.1.1 j₁
  have hlen2 : part.node c.2.1 j₂.succ - part.node c.2.1 j₂.castSucc ≤ H := part.segLen_le_mesh _ c.2.1 j₂
  have h1_in : |part.node c.1.1 j₁.castSucc - c.1.2| ≤ S.δ_loc ∧ |part.node c.1.1 j₁.succ - c.1.2| ≤ S.δ_loc :=
    ⟨by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hstr1.1)]; linarith only [hstr1.2, hlen1, hH_loc, S.hδ_loc],
     by rw [abs_of_pos (sub_pos.mpr hstr1.2)]; linarith only [hstr1.1, hlen1, hH_loc, S.hδ_loc]⟩
  have h2_in : |part.node c.2.1 j₂.castSucc - c.2.2| ≤ S.δ_loc ∧ |part.node c.2.1 j₂.succ - c.2.2| ≤ S.δ_loc :=
    ⟨by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hstr2.1)]; linarith only [hstr2.2, hlen2, hH_loc, S.hδ_loc],
     by rw [abs_of_pos (sub_pos.mpr hstr2.2)]; linarith only [hstr2.1, hlen2, hH_loc, S.hδ_loc]⟩
  have hex := γ.piece_crossing_window_exists S.hv_max (fun k t ht => (S.hbnd k t ht).2)
    ⟨hsp.1.le, hsp.2.1.le⟩ ⟨hsp.2.2.1.le, hsp.2.2.2.1.le⟩ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2
    S.hc_pos hH_pos (S.crossing_vel_var hc).1 (S.crossing_vel_var hc).2
    (part.node_mem_Icc c.1.1 j₁.castSucc) (part.node_mem_Icc c.1.1 j₁.succ) hstr1 hlen1
    (part.node_mem_Icc c.2.1 j₂.castSucc) (part.node_mem_Icc c.2.1 j₂.succ) hstr2 hlen2
    h1_in h2_in hgap1 hgap2
  have hnonadj : ∀ {p q : Fin γ.numPieces × ℝ}, p ∈ γ.crossingParams → q ∈ γ.crossingParams → p ≠ q →
      γ.crossingSegIdx part q ≠ finNext hm (γ.crossingSegIdx part p) := by
    intro p q hp hq hpq hnext
    have hnc_p := S.crossing_not_corner hmesh p hp
    obtain ⟨jp, hjp, hlop, hhip⟩ := γ.crossingSegIdx_spec part (γ.crossingParams_mem_Ioo hp).1.le (γ.crossingParams_mem_Ioo hp).2
    obtain ⟨jq, hjq, hloq, hhiq⟩ := γ.crossingSegIdx_spec part (γ.crossingParams_mem_Ioo hq).1.le (γ.crossingParams_mem_Ioo hq).2
    have hlt_p : jp.1 + 1 < part.subCount p.1 := by
      have hqp : part.vertexEquiv.symm (γ.crossingSegIdx part p) = ⟨p.1, jp⟩ := by rw [hjp]; exact part.vertexEquiv.left_inv _
      rw [hqp] at hnc_p; exact hnc_p.2.2
    rw [hjq, hjp, part.toLinearIdx_next γ.numPieces_pos p.1 jp, dif_pos hlt_p] at hnext
    have hpair := part.toLinearIdx_injective hnext
    have hk : q.1 = p.1 := congrArg Sigma.fst hpair
    have hg := S.hgap_pair p hp q hq hpq hk.symm
    cases p with | mk kp tp => cases q with | mk kq tq =>
      dsimp only at hk hpair hlop hhip hloq hhiq hg
      rcases hk with rfl
      have hjq_eq : jq = ⟨jp.1 + 1, hlt_p⟩ := eq_of_heq (Sigma.mk.inj hpair).2
      have hlenp : part.node kq jp.succ - part.node kq jp.castSucc ≤ H := part.segLen_le_mesh _ kq jp
      have hlenq : part.node kq jq.succ - part.node kq jq.castSucc ≤ H := part.segLen_le_mesh _ kq jq
      have hjoin : part.node kq jp.succ = part.node kq jq.castSucc :=
        congrArg (part.node kq) (Fin.ext (by simp [hjq_eq]))
      have habs : |tp - tq| ≤ 2 * H := abs_le.mpr ⟨by linarith only [hlop, hhiq, hlenp, hlenq, hjoin],
        by linarith only [hloq, hhip, hjoin, hH_pos]⟩
      linarith only [habs, hg, hH_loc, S.hδ_loc_gap, S.hgap_cr]
  have hne_c : c.1 ≠ c.2 := γ.crossings_fst_ne_snd hc hc
  refine ⟨fun heq => hne_c (S.crossingSegIdx_inj hmesh ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
      ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) heq),
    hnonadj ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) hne_c,
    hnonadj ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) hne_c.symm,
    ?_, ?_⟩
  · dsimp only [i₁, i₂]
    rw [hj₁, hj₂, γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next,
      γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next]; exact hex.1
  · dsimp only [i₁, i₂]
    rw [hj₁, hj₂, γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next,
      γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next]; exact hex.2

/-- **General-Position Theorem for Corner-Preserving Inscribed Polygons:**
for EVERY `γ : GenericPiecewiseC1Loop` and EVERY `c_gap > 0`, there exist `v_max > 0` and
`δ₀ > 0` such that EVERY `c_gap`-admissible corner-preserving partition `part` with
`part.mesh < δ₀` yields a `GenericPolygonalLoop` `P := γ.inscribedPolygon part hcert` with:
- exact bijection between crossings of `P` and crossings of `γ` (no crossings at or adjacent to
  corners, no spurious crossings anywhere),
- exact transverse sign preservation and `O(part.mesh)` crossing-point convergence,
- exact PSLG counts `|V| = part.totalVertices + K`, `|E| = part.totalVertices + 2 K`, `|F| = K + 2`. -/
theorem exists_inscribedPolygon_generic {c_gap : ℝ} (hc_pos : 0 < c_gap) :
    ∃ (v_max δ₀ : ℝ), 0 < v_max ∧ 0 < δ₀ ∧
      ∀ (part : CornerPreservingPartition γ.numPieces),
        part.mesh γ.numPieces_pos < δ₀ →
        γ.IsAdmissiblePartition c_gap part →
        ∃ hcert : γ.InscribedGenericCert part,
          let P := γ.inscribedPolygon part hcert
          (∀ p₁ ∈ γ.crossingParams, ∀ p₂ ∈ γ.crossingParams,
            γ.crossingSegIdx part p₁ = γ.crossingSegIdx part p₂ → p₁ = p₂) ∧
          (∀ p ∈ γ.crossingParams,
            let q := part.vertexEquiv.symm (γ.crossingSegIdx part p)
            q.1 = p.1 ∧ 0 < q.2.1 ∧ q.2.1 + 1 < part.subCount p.1) ∧
          (∀ i j : Fin part.totalVertices, P.Crosses i j ↔
            ∃ c ∈ γ.crossings,
              (i = γ.crossingSegIdx part c.1 ∧ j = γ.crossingSegIdx part c.2) ∨
              (i = γ.crossingSegIdx part c.2 ∧ j = γ.crossingSegIdx part c.1)) ∧
          (∀ c ∈ γ.crossings,
            0 < cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) *
              cross2 (P.segVec (γ.crossingSegIdx part c.1))
                     (P.segVec (γ.crossingSegIdx part c.2))) ∧
          (∀ c ∈ γ.crossings,
            dist (P.crossingPoint (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2))
                 (γ.piecePos c.1.1 c.1.2) ≤ 2 * v_max * part.mesh γ.numPieces_pos) ∧
          Fintype.card P.Vertex = part.totalVertices + γ.crossings.length ∧
          Fintype.card P.Edge = part.totalVertices + 2 * γ.crossings.length ∧
          Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2 := by
  obtain ⟨S⟩ := γ.exists_finePartitionSetup hc_pos
  refine ⟨S.v_max, S.δ₀, S.hv_max, S.hδ₀_pos, fun part hmesh hadm => ?_⟩
  set H := part.mesh γ.numPieces_pos
  have hH_loc : H < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  have hH_4 : H < 1 / 4 := lt_of_lt_of_le hmesh S.hδ₀_4
  have h3_le : 3 ≤ part.totalVertices :=
    part.totalVertices_ge_of_mesh_lt γ.numPieces_pos (by linarith only [hH_4])
  have hm_pos := part.totalVertices_pos γ.numPieces_pos
  have hseg_inj : ∀ p₁ ∈ γ.crossingParams, ∀ p₂ ∈ γ.crossingParams,
      γ.crossingSegIdx part p₁ = γ.crossingSegIdx part p₂ → p₁ = p₂ :=
    fun _ hp₁ _ hp₂ => S.crossingSegIdx_inj hmesh hp₁ hp₂
  have hnot_corner := fun p hp => S.crossing_not_corner hmesh p hp
  have hcert : γ.InscribedGenericCert part := {
    numVertices_ge := h3_le
    seg_nondegenerate := fun i => by
      obtain ⟨⟨k, j⟩, rfl⟩ := part.vertexEquiv.surjective i
      change γ.inscribedPolygonVertices part (finNext hm_pos (part.toLinearIdx ⟨k, j⟩)) ≠
        γ.inscribedPolygonVertices part (part.toLinearIdx ⟨k, j⟩)
      rw [γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next]
      exact S.seg_chord_ne_zero hmesh k j
    no_foldback := fun i => by
      obtain ⟨⟨k, j⟩, rfl⟩ := part.vertexEquiv.surjective i
      change let u := sub2 (γ.inscribedPolygonVertices part (finNext hm_pos (part.toLinearIdx ⟨k, j⟩)))
                           (γ.inscribedPolygonVertices part (part.toLinearIdx ⟨k, j⟩))
             let v := sub2 (γ.inscribedPolygonVertices part (finPrev hm_pos (part.toLinearIdx ⟨k, j⟩)))
                           (γ.inscribedPolygonVertices part (part.toLinearIdx ⟨k, j⟩))
             cross2 u v = 0 → dot2 u v < 0
      dsimp only
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, part.subCount_pos k⟩ := Fin.ext hj0
        rw [hj_eq, part.toLinearIdx_prev_zero γ.numPieces_pos k,
          γ.inscribedPolygonVertices_preserves_corner part k,
          γ.inscribedPolygonVertices_next part k ⟨0, part.subCount_pos k⟩,
          γ.inscribedPolygonVertices_apply part (finPrev γ.numPieces_pos k) _]
        set b₁ := part.node k (⟨0, part.subCount_pos k⟩ : Fin (part.subCount k)).succ
        set kp := finPrev γ.numPieces_pos k
        set jlast : Fin (part.subCount kp) :=
          ⟨part.subCount kp - 1, Nat.sub_lt (part.subCount_pos kp) Nat.zero_lt_one⟩
        set a₂ := part.node kp jlast.castSucc
        have hb1_pos : 0 < b₁ := by
          have h1 := part.segLen_pos k ⟨0, part.subCount_pos k⟩
          unfold CornerPreservingPartition.segLen at h1
          have h0 : part.node k (⟨0, part.subCount_pos k⟩ : Fin (part.subCount k)).castSucc = 0 := part.node_zero k
          linarith only [h1, h0]
        have hb1_le : b₁ ≤ S.δ_c := by
          have h1 := part.segLen_le_mesh γ.numPieces_pos k ⟨0, part.subCount_pos k⟩
          unfold CornerPreservingPartition.segLen at h1
          have h0 : part.node k (⟨0, part.subCount_pos k⟩ : Fin (part.subCount k)).castSucc = 0 := part.node_zero k
          linarith only [h1, h0, hH_loc, S.hδ_loc_c, S.hδ_loc]
        have ha2_lt1 : a₂ < 1 := by
          have hl : jlast.succ = Fin.last (part.subCount kp) :=
            Fin.ext (by simp [jlast]; have := part.subCount_pos kp; omega)
          have hlt : part.node kp jlast.castSucc < part.node kp jlast.succ :=
            part.node_strictMono kp Fin.castSucc_lt_succ
          rwa [hl, part.node_last kp] at hlt
        have ha2_ge : 1 - S.δ_c ≤ a₂ := by
          have h1 := part.segLen_le_mesh γ.numPieces_pos kp jlast
          unfold CornerPreservingPartition.segLen at h1
          have hl : jlast.succ = Fin.last (part.subCount kp) :=
            Fin.ext (by simp [jlast]; have := part.subCount_pos kp; omega)
          rw [hl, part.node_last kp] at h1
          linarith only [h1, hH_loc, S.hδ_loc_c, S.hδ_loc]
        have hu_pos : 0 < dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k b₁) (γ.corner k)) := by
          have := (S.hcor_sep k).1 b₁ hb1_pos.le hb1_le; nlinarith only [this, S.hc_sep, hb1_pos]
        have hv_neg : dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos kp a₂) (γ.corner k)) < 0 := by
          have := (S.hcor_sep k).2 a₂ ha2_ge ha2_lt1.le; nlinarith only [this, S.hc_sep, ha2_lt1]
        exact no_foldback_of_sepNormal hu_pos hv_neg
      · let jp : Fin (part.subCount k) := ⟨j.1 - 1, by have := j.2; omega⟩
        have hprev : finPrev hm_pos (part.toLinearIdx ⟨k, j⟩) = part.toLinearIdx ⟨k, jp⟩ := by
          have hnx := part.toLinearIdx_next γ.numPieces_pos k jp
          rw [dif_pos (by dsimp only [jp]; have := j.2; omega : jp.1 + 1 < part.subCount k)] at hnx
          have hjeq : (⟨jp.1 + 1, by dsimp only [jp]; have := j.2; omega⟩ : Fin (part.subCount k)) = j :=
            Fin.ext (by dsimp only [jp]; omega)
          rw [hjeq] at hnx; rw [← hnx, finPrev_finNext]
        rw [hprev, γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next,
          γ.inscribedPolygonVertices_apply]
        intro _
        have hlt1 : part.node k jp.castSucc < part.node k j.castSucc :=
          part.node_strictMono k (Fin.lt_def.mpr (by dsimp only [jp]; change j.1 - 1 < j.1; omega))
        have hlt2 : part.node k j.castSucc < part.node k j.succ := part.node_strictMono k Fin.castSucc_lt_succ
        have hjp_succ : jp.succ = j.castSucc := Fin.ext (by simp [jp]; omega)
        have hlen1 : part.node k j.castSucc - part.node k jp.castSucc ≤ H := by
          rw [← hjp_succ]; exact part.segLen_le_mesh _ k jp
        have hlen2 : part.node k j.succ - part.node k j.castSucc ≤ H := part.segLen_le_mesh _ k j
        exact γ.piece_adj_chords_dot_neg k S.hv_min S.hv_le (part.node_mem_Icc k jp.castSucc)
          (part.node_mem_Icc k j.castSucc) (part.node_mem_Icc k j.succ) hlt1 hlt2
          (S.hbnd k _ (part.node_mem_Icc k j.castSucc)).1 (S.hbnd k _ (part.node_mem_Icc k j.castSucc)).2 le_rfl
          fun τ hτ => by
            have hu := S.huc k τ (part.node k j.castSucc)
              (Set.Icc_subset_Icc (part.node_mem_Icc k jp.castSucc).1 (part.node_mem_Icc k j.succ).2 hτ)
              (part.node_mem_Icc k j.castSucc)
              (abs_le.mpr ⟨by linarith only [hτ.1, hlen1, hH_loc, S.hδ_loc_uc, S.hδ_loc],
                           by linarith only [hτ.2, hlen2, hH_loc, S.hδ_loc_uc, S.hδ_loc]⟩)
            exact ⟨hu.1.le.trans (min_le_left _ _), hu.2.le.trans (min_le_left _ _)⟩
    vertex_not_on_other_seg := fun v i hvi hvn ⟨s', hs', hsp⟩ => by
      have hmeet : segPos (γ.inscribedPolygonVertices part v) (γ.inscribedPolygonVertices part (finNext hm_pos v)) 0 =
          segPos (γ.inscribedPolygonVertices part i) (γ.inscribedPolygonVertices part (finNext hm_pos i)) s' := by
        rw [segPos_zero, hsp]
      rcases S.chord_meet_dichotomy hmesh hadm hvi ⟨le_rfl, zero_le_one⟩ hs' hmeet with
        ⟨_, h01, _⟩ | ⟨heq, _, _⟩ | ⟨_, _, _, hs0, _⟩
      · norm_num at h01
      · exact hvn heq
      · exact lt_irrefl 0 hs0
    transverse_intersections := fun i j hij hni hnj ⟨p, ⟨s, hs, hps⟩, ⟨s', hs', hps'⟩⟩ => by
      rcases S.chord_meet_dichotomy hmesh hadm hij hs hs' (hps.trans hps'.symm) with
        ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨c, hc, hside, _⟩
      · exact absurd heq hni
      · exact absurd heq hnj
      · have hex := (S.crossing_exists_seg hmesh hadm hc).2.2.2.1
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro h0; rw [h0, mul_zero] at hex; exact lt_irrefl 0 hex
        · intro h0; rw [cross2_anticomm, neg_eq_zero] at h0; rw [h0, mul_zero] at hex; exact lt_irrefl 0 hex
    simple_crossings := fun i j k hij hjk hik p ⟨s₁, hs₁, hp₁⟩ ⟨s₂, hs₂, hp₂⟩ ⟨s₃, hs₃, hp₃⟩ => by
      have hd12 := S.chord_meet_dichotomy hmesh hadm hij ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩ (hp₁.trans hp₂.symm)
      have hd13 := S.chord_meet_dichotomy hmesh hadm hik ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₃.1.le, hs₃.2.le⟩ (hp₁.trans hp₃.symm)
      rcases hd12 with ⟨_, h1, _⟩ | ⟨_, h0, _⟩ | ⟨c₁, hc₁, hs12, _⟩
      · linarith only [hs₁.2, h1]
      · linarith only [hs₁.1, h0]
      · rcases hd13 with ⟨_, h1, _⟩ | ⟨_, h0, _⟩ | ⟨c₂, hc₂, hs13, _⟩
        · linarith only [hs₁.2, h1]
        · linarith only [hs₁.1, h0]
        · rcases hs12 with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;> rcases hs13 with ⟨hi2, hk2⟩ | ⟨hi2, hk2⟩
          · have heq := γ.crossings_fst_inj hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩) (hi1.symm.trans hi2))
            subst heq; exact hjk (hj1.trans hk2.symm)
          · exact γ.crossings_fst_ne_snd hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inr rfl⟩) (hi1.symm.trans hi2))
          · exact γ.crossings_fst_ne_snd hc₂ hc₁ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩) (hi2.symm.trans hi1))
          · have heq := γ.crossings_snd_inj hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inr rfl⟩) (hi1.symm.trans hi2))
            subst heq; exact hjk (hj1.trans hk2.symm)
  }
  let P := γ.inscribedPolygon part hcert
  have hcr_iff : ∀ i j : Fin part.totalVertices, P.Crosses i j ↔
      ∃ c ∈ γ.crossings,
        (i = γ.crossingSegIdx part c.1 ∧ j = γ.crossingSegIdx part c.2) ∨
        (i = γ.crossingSegIdx part c.2 ∧ j = γ.crossingSegIdx part c.1) := by
    intro i j; constructor
    · rintro ⟨⟨hij, hni, hnj⟩, p, ⟨s, hs, hps⟩, ⟨s', hs', hps'⟩⟩
      rcases S.chord_meet_dichotomy hmesh hadm hij hs hs' (hps.trans hps'.symm) with
        ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨c, hc, hside, _⟩
      · exact absurd heq hni
      · exact absurd heq hnj
      · exact ⟨c, hc, hside⟩
    · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · obtain ⟨hne, hni, hnj, _, s, s', hs0, hs1, hs'0, hs'1, hmeet⟩ := S.crossing_exists_seg hmesh hadm hc
        exact ⟨⟨hne, hni, hnj⟩, _, ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩, ⟨s', ⟨hs'0.le, hs'1.le⟩, hmeet.symm⟩⟩
      · obtain ⟨hne, hni, hnj, _, s, s', hs0, hs1, hs'0, hs'1, hmeet⟩ := S.crossing_exists_seg hmesh hadm hc
        exact ⟨⟨hne.symm, hnj, hni⟩, _, ⟨s', ⟨hs'0.le, hs'1.le⟩, rfl⟩, ⟨s, ⟨hs0.le, hs1.le⟩, hmeet⟩⟩
  have hdist : ∀ c ∈ γ.crossings,
      dist (P.crossingPoint (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2))
           (γ.piecePos c.1.1 c.1.2) ≤ 2 * S.v_max * H := by
    intro c hc
    have hcr : P.Crosses (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2) :=
      (hcr_iff _ _).mpr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨hne, _, _, _, s, s', hs0, hs1, hs'0, hs'1, hmeet⟩ := S.crossing_exists_seg hmesh hadm hc
    have hpt_eq : segPos (γ.inscribedPolygonVertices part (γ.crossingSegIdx part c.1))
        (γ.inscribedPolygonVertices part (finNext hm_pos (γ.crossingSegIdx part c.1))) s =
        P.crossingPoint (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2) :=
      (P.crossing_spec hcr).2.2.2.2.2 _ ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩ ⟨s', ⟨hs'0.le, hs'1.le⟩, hmeet.symm⟩
    rcases S.chord_meet_dichotomy hmesh hadm hne ⟨hs0.le, hs1.le⟩ ⟨hs'0.le, hs'1.le⟩ hmeet with
      ⟨_, h1, _⟩ | ⟨_, h0, _⟩ | ⟨c', hc', hside, _, _, _, _, hd⟩
    · linarith only [hs1, h1]
    · linarith only [hs0, h0]
    · rw [← hpt_eq]
      rcases hside with ⟨heq1, _⟩ | ⟨heq1, _⟩
      · have heq := γ.crossings_fst_inj hc hc' (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) heq1)
        rwa [← heq] at hd
      · exact absurd (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) heq1) (γ.crossings_fst_ne_snd hc hc')
  -- Exact PSLG cardinalities:
  have hcr_pts_eq : P.crossingPointsFinset =
      (γ.crossings.map fun c => P.crossingPoint (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2)).toFinset := by
    ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs, Finset.mem_filter,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, j, hcr, rfl⟩
      rcases (hcr_iff i j).mp hcr with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨c, hc, rfl⟩
      · exact ⟨c, hc, (P.crossing_spec hcr).2.2.1.symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, _, (hcr_iff _ _).mpr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
  have hcr_inj : ∀ c₁ ∈ γ.crossings, ∀ c₂ ∈ γ.crossings,
      P.crossingPoint (γ.crossingSegIdx part c₁.1) (γ.crossingSegIdx part c₁.2) =
      P.crossingPoint (γ.crossingSegIdx part c₂.1) (γ.crossingSegIdx part c₂.2) → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    have hcr1 : P.Crosses (γ.crossingSegIdx part c₁.1) (γ.crossingSegIdx part c₁.2) :=
      (hcr_iff _ _).mpr ⟨c₁, hc₁, Or.inl ⟨rfl, rfl⟩⟩
    have hcr2 : P.Crosses (γ.crossingSegIdx part c₂.1) (γ.crossingSegIdx part c₂.2) :=
      (hcr_iff _ _).mpr ⟨c₂, hc₂, Or.inl ⟨rfl, rfl⟩⟩
    have hi1_ne_i2 : γ.crossingSegIdx part c₁.1 ≠ γ.crossingSegIdx part c₂.1 := fun h =>
      hne (γ.crossings_fst_inj hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩)
        _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩) h))
    have hj1_ne_i2 : γ.crossingSegIdx part c₁.2 ≠ γ.crossingSegIdx part c₂.1 := fun h =>
      γ.crossings_fst_ne_snd hc₂ hc₁ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩)
        _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩) h.symm)
    exact P.simple_crossings _ _ _ hcr1.1.1 hj1_ne_i2 hi1_ne_i2 _
      (P.crossing_spec hcr1).2.2.2.1 (P.crossing_spec hcr1).2.2.2.2.1
      (heq ▸ (P.crossing_spec hcr2).2.2.2.1)
  have hdisj_v : Disjoint (Finset.univ.image P.vertex) P.crossingPointsFinset := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨v, -, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨i, -, hi⟩
    rcases Finset.mem_image.mp hi with ⟨j, hj, heq⟩
    have hcr : P.Crosses i j := (Finset.mem_filter.mp hj).2
    have hopen := (P.crossing_spec hcr).2.2.2.1
    by_cases h1 : v = i
    · subst h1; rcases hopen with ⟨t, ht, htp⟩
      have h := heq.symm.trans htp.symm; unfold segPos at h
      exact P.seg_nondegenerate v (Prod.ext
        (by have hx := congrArg Prod.fst h; dsimp only at hx
            have h0 : t * ((P.vertex (P.nextIdx v)).1 - (P.vertex v).1) = 0 := by linarith only [hx]
            exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht.1.ne'))
        (by have hy := congrArg Prod.snd h; dsimp only at hy
            have h0 : t * ((P.vertex (P.nextIdx v)).2 - (P.vertex v).2) = 0 := by linarith only [hy]
            exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht.1.ne')))
    · by_cases h2 : v = P.nextIdx i
      · subst h2; rcases hopen with ⟨t, ht, htp⟩
        have h := heq.symm.trans htp.symm; unfold segPos at h
        have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
        exact P.seg_nondegenerate i (Prod.ext
          (by have hx := congrArg Prod.fst h; dsimp only at hx
              have h0 : (1 - t) * ((P.vertex i).1 - (P.vertex (P.nextIdx i)).1) = 0 := by linarith only [hx]
              exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1t)).symm)
          (by have hy := congrArg Prod.snd h; dsimp only at hy
              have h0 : (1 - t) * ((P.vertex i).2 - (P.vertex (P.nextIdx i)).2) = 0 := by linarith only [hy]
              exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1t)).symm))
      · exact P.vertex_not_on_other_seg v i h1 h2 (heq ▸ let ⟨t, ht, htp⟩ := hopen; ⟨t, ⟨ht.1.le, ht.2.le⟩, htp⟩)
  have hcard_V : Fintype.card P.Vertex = part.totalVertices + γ.crossings.length := by
    change Fintype.card ↥P.allVerticesFinset = _
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, Finset.card_union_of_disjoint hdisj_v,
      Finset.card_image_of_injective _ P.vertex_injective, Finset.card_univ, Fintype.card_fin, hcr_pts_eq,
      List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on γ.crossings_nodup).mpr hcr_inj), List.length_map]
    rfl
  have hcard_crSegs : ∀ i : Fin part.totalVertices,
      (P.crossingSegs i).card = if ∃ p ∈ γ.crossingParams, i = γ.crossingSegIdx part p then 1 else 0 := by
    intro i; split_ifs with hex
    · rcases hex with ⟨p, hp, rfl⟩
      rcases (γ.mem_crossingParams_iff p).mp hp with ⟨c, hc, rfl | rfl⟩
      · refine Finset.card_eq_one.mpr ⟨γ.crossingSegIdx part c.2, ?_⟩
        ext j
        simp only [GenericPolygonalLoop.crossingSegs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hcr
          apply Finset.mem_singleton.mpr
          rcases (hcr_iff _ j).mp hcr with ⟨c', hc', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [h2]; exact congrArg (fun x => γ.crossingSegIdx part x.2)
              (γ.crossings_fst_inj hc' hc (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩)
                _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) h1.symm))
          · exact absurd (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1) (γ.crossings_fst_ne_snd hc hc')
        · intro hj; exact (hcr_iff _ j).mpr ⟨c, hc, Or.inl ⟨rfl, Finset.mem_singleton.mp hj⟩⟩
      · refine Finset.card_eq_one.mpr ⟨γ.crossingSegIdx part c.1, ?_⟩
        ext j
        simp only [GenericPolygonalLoop.crossingSegs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hcr
          apply Finset.mem_singleton.mpr
          rcases (hcr_iff _ j).mp hcr with ⟨c', hc', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact absurd (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩)
              _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) h1.symm) (γ.crossings_fst_ne_snd hc' hc)
          · rw [h2]; exact congrArg (fun x => γ.crossingSegIdx part x.1)
              (γ.crossings_snd_inj hc' hc (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩)
                _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) h1.symm))
        · intro hj; exact (hcr_iff _ j).mpr ⟨c, hc, Or.inr ⟨rfl, Finset.mem_singleton.mp hj⟩⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hcr : P.Crosses i j := (Finset.mem_filter.mp hj).2
      rcases (hcr_iff i j).mp hcr with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hex ⟨c.1, (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩, rfl⟩
      · exact hex ⟨c.2, (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩, rfl⟩
  have hcard_E : Fintype.card P.Edge = part.totalVertices + 2 * γ.crossings.length := by
    have hcard_sigma : Fintype.card P.Edge = ∑ i : Fin part.totalVertices, P.numSub i := by
      have h1 : Fintype.card P.Edge = ∑ i : Fin P.numVertices, Fintype.card (Fin (P.numSub i)) :=
        Fintype.card_sigma
      rw [h1]; exact Finset.sum_congr rfl fun i _ => Fintype.card_fin (P.numSub i)
    rw [hcard_sigma]
    have hns : ∀ i : Fin part.totalVertices, P.numSub i = (P.crossingSegs i).card + 1 := fun i => by
      change (P.crossingParamsList i).length + 1 = (P.crossingSegs i).card + 1
      congr 1
      unfold GenericPolygonalLoop.crossingParamsList GenericPolygonalLoop.crossingParamsFinset
      rw [Finset.length_sort]
      exact Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq =>
        P.crossingParam_inj_on_seg i (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 heq
    simp_rw [hns, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hcard_crSegs]
    have hsum_ind : (∑ i : Fin part.totalVertices,
        if ∃ p ∈ γ.crossingParams, i = γ.crossingSegIdx part p then 1 else 0) = 2 * γ.crossings.length := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hset : Finset.univ.filter (fun i : Fin part.totalVertices =>
          ∃ p ∈ γ.crossingParams, i = γ.crossingSegIdx part p) =
          (γ.crossingParams.map (γ.crossingSegIdx part)).toFinset := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
        exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩
      rw [hset]
      have hnd : (γ.crossingParams.map (γ.crossingSegIdx part)).Nodup :=
        (List.nodup_map_iff_inj_on γ.crossingParams_nodup).mpr hseg_inj
      exact (List.toFinset_card_of_nodup hnd).trans (by rw [List.length_map, γ.crossingParams_length])
    omega
  have hcard_F : Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2 := by
    have heul := P.toStraightLineGraph.euler_formula P.toStraightLineGraph_isConnected P.toStraightLineGraph_nonempty
    rw [hcard_V, hcard_E] at heul; omega
  exact ⟨hcert, hseg_inj, hnot_corner, hcr_iff, fun c hc => (S.crossing_exists_seg hmesh hadm hc).2.2.2.1,
    hdist, hcard_V, hcard_E, hcard_F⟩

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
