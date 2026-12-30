/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerChainShoelace

/-!
# Quantitative `O(part.mesh)` Convergence of EVERY Individual Face Area

For EVERY `γ : GenericPiecewiseC1Loop` (both simple `K = 0` and self-crossing `K ≥ 1`) and EVERY
fine admissible corner-preserving inscribed polygon `P := γ.inscribedPolygon part hcert`
(`D : FinePartitionData γ part hcert`):
1. Proves the uniform `O(part.mesh)` per-arc bound `abs_corrected_fwdChain_sub_arc_le` simultaneously
   for all four arc-endpoint combinations (corner/crossing × corner/crossing) and arbitrary variable
   sub-interval lengths `≤ part.mesh`;
2. Telescopes vertex potentials around every face cycle via `list_sum_vertex_telescope` to prove
   **uniform `O(part.mesh)` convergence of EVERY individual face area**:
   `|P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) - γ.toPlaneGraph.faceSignedArea f| ≤
     (2 * γ.numArcs : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

namespace FinePartitionData

variable {γ : GenericPiecewiseC1Loop} {part : CornerPreservingPartition γ.numPieces}
  {hcert : γ.InscribedGenericCert part}

private lemma abs_cross2_sub_le (p q r s : ℝ × ℝ) :
    |cross2 (sub2 p q) (sub2 r s)| ≤ 2 * dist p q * dist r s := by
  have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have h3 : |r.1 - s.1| ≤ dist r s := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h4 : |r.2 - s.2| ≤ dist r s := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  unfold cross2 sub2
  calc |(p.1 - q.1) * (r.2 - s.2) - (p.2 - q.2) * (r.1 - s.1)|
      ≤ |(p.1 - q.1) * (r.2 - s.2)| + |(p.2 - q.2) * (r.1 - s.1)| := abs_sub _ _
    _ = |p.1 - q.1| * |r.2 - s.2| + |p.2 - q.2| * |r.1 - s.1| := by rw [abs_mul, abs_mul]
    _ ≤ dist p q * dist r s + dist p q * dist r s :=
        add_le_add (mul_le_mul h1 h4 (abs_nonneg _) dist_nonneg)
                   (mul_le_mul h2 h3 (abs_nonneg _) dist_nonneg)
    _ = 2 * dist p q * dist r s := by ring

/-- Uniform `O(part.mesh)` per-arc bound on the vertex-potential-corrected chain shoelace sum. -/
lemma abs_corrected_fwdChain_sub_arc_le (D : FinePartitionData γ part hcert)
    {v_hi : ℝ} (hv_hi : 0 ≤ v_hi)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → normSq2 (γ.pieceVel k t) ≤ v_hi ^ 2)
    (hmesh_le1 : part.mesh γ.numPieces_pos ≤ 1) (r : Fin γ.numArcs) :
    |(D.fwdChainShoelaceSum r + D.vertexPotential (γ.toPlaneGraph.src r) -
      D.vertexPotential (γ.toPlaneGraph.tgt r)) - γ.toPlaneGraph.dartGreenIntegral (r, true)| ≤
      (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos := by
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  have hv_max : 0 < D.v_max := D.hv_max
  set L := D.hiIdx r - D.loIdx r + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let s : ℕ → ℝ := fun t =>
    if t = 0 then (γ.knot r).2
    else if h : t < L then
      part.node (γ.knot r).1 ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩
    else γ.arcEnd r
  let p : ℕ → ℝ × ℝ := fun t => γ.piecePos (γ.knot r).1 (s t)
  let w : ℕ → ℝ × ℝ := fun t =>
    if t = 0 then D.vertexPt (γ.toPlaneGraph.src r)
    else if h : t < L then
      γ.piecePos (γ.knot r).1 (part.node (γ.knot r).1
        ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩)
    else D.vertexPt (γ.toPlaneGraph.tgt r)
  have hs_mem : ∀ t ≤ L, s t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _; dsimp only [s]; split_ifs with h0 ht
    · exact ⟨(γ.knot_mem_Ico r).1, (γ.knot_mem_Ico r).2.le⟩
    · exact part.node_mem_Icc (γ.knot r).1 _
    · exact ⟨(γ.knot_mem_Ico r).1.trans (γ.knot_lt_arcEnd r).le, γ.arcEnd_le_one r⟩
  have hs_step : ∀ t < L, s t ≤ s (t + 1) ∧ s (t + 1) - s t ≤ H := by
    intro t ht
    by_cases hL1 : L = 1
    · have ht0 : t = 0 := by omega
      subst ht0
      have hk0 : (γ.knot r).2 = 0 := by
        by_contra hne; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inl hne); omega
      have he1 : γ.arcEnd r = 1 := by
        rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with h1 | hlt
        · exact h1
        · exfalso; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inr hlt); omega
      have hsc1 : part.subCount (γ.knot r).1 = 1 := by
        have hlo0 := D.loIdx_of_eq_zero hk0; have hhi1 := D.hiIdx_of_eq_one he1
        have := part.subCount_pos (γ.knot r).1; omega
      have hseg1 : part.segLen (γ.knot r).1 ⟨0, part.subCount_pos (γ.knot r).1⟩ = 1 := by
        unfold CornerPreservingPartition.segLen
        have hlast : (⟨0, part.subCount_pos (γ.knot r).1⟩ : Fin (part.subCount (γ.knot r).1)).succ =
            Fin.last (part.subCount (γ.knot r).1) := Fin.ext (by simp [hsc1])
        rw [hlast, part.node_last, show (⟨0, part.subCount_pos (γ.knot r).1⟩ : Fin (part.subCount (γ.knot r).1)).castSucc = 0 by rfl,
          part.node_zero, sub_zero]
      simp only [s, ↓reduceIte, Nat.succ_ne_zero, hL1, lt_self_iff_false, dif_neg, not_false_eq_true, hk0, he1]
      exact ⟨zero_le_one, by linarith only [part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 ⟨0, part.subCount_pos _⟩, hseg1]⟩
    · have hL2 : 2 ≤ L := by omega
      by_cases ht0 : t = 0
      · subst ht0
        simp only [s, ↓reduceIte, Nat.succ_ne_zero, show (1 : ℕ) < L by omega, dif_pos]
        set j0 : Fin (part.subCount (γ.knot r).1) := ⟨D.loIdx r, D.loIdx_lt_subCount r⟩
        have hlen := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 j0
        unfold CornerPreservingPartition.segLen at hlen
        by_cases hk0 : (γ.knot r).2 = 0
        · have hlo0 := D.loIdx_of_eq_zero hk0
          have hj0_cs : part.node (γ.knot r).1 j0.castSucc = 0 := by
            have : j0.castSucc = 0 := Fin.ext (by simp [j0, hlo0])
            rw [this, part.node_zero]
          have hj0_s : part.node (γ.knot r).1 j0.succ =
              part.node (γ.knot r).1 ⟨D.loIdx r + 1, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩ := rfl
          have hpos0 := part.node_strictMono (γ.knot r).1 (Fin.castSucc_lt_succ (i := j0))
          rw [hk0, ← hj0_s]
          exact ⟨by linarith only [hpos0, hj0_cs], by linarith only [hlen, hj0_cs]⟩
        · have hl := D.loIdx_of_ne_zero hk0
          have hj0_cs : part.node (γ.knot r).1 j0.castSucc ≤ (γ.knot r).2 := hl.2.2.2.2.1
          have hj0_s : (γ.knot r).2 < part.node (γ.knot r).1 j0.succ := hl.2.2.2.2.2
          have heq_s : part.node (γ.knot r).1 ⟨D.loIdx r + 1, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩ =
              part.node (γ.knot r).1 j0.succ := rfl
          rw [heq_s]; exact ⟨hj0_s.le, by linarith only [hj0_cs, hlen]⟩
      · by_cases htlast : t + 1 < L
        · simp only [s, if_neg ht0, if_neg (Nat.succ_ne_zero t), dif_pos ht, dif_pos htlast]
          set jt : Fin (part.subCount (γ.knot r).1) :=
            ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩
          have hpos := part.segLen_pos (γ.knot r).1 jt
          have hle := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 jt
          unfold CornerPreservingPartition.segLen at hpos hle
          have heq1 : part.node (γ.knot r).1 ⟨D.loIdx r + (t + 1), by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩ =
              part.node (γ.knot r).1 jt.succ := congrArg _ (Fin.ext (by dsimp [jt]; omega))
          have heq0 : part.node (γ.knot r).1 ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩ =
              part.node (γ.knot r).1 jt.castSucc := rfl
          rw [heq0, heq1]; exact ⟨by linarith only [hpos], by linarith only [hle]⟩
        · simp only [s, if_neg ht0, if_neg (Nat.succ_ne_zero t), dif_pos ht, dif_neg htlast]
          have hlt_eq : D.loIdx r + t = D.hiIdx r := by have := D.loIdx_le_hiIdx r; omega
          set jh : Fin (part.subCount (γ.knot r).1) := ⟨D.hiIdx r, D.hiIdx_lt_subCount r⟩
          have hlen := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 jh
          unfold CornerPreservingPartition.segLen at hlen
          have hnode_eq : part.node (γ.knot r).1 ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩ =
              part.node (γ.knot r).1 jh.castSucc := by congr 1; exact Fin.ext hlt_eq
          rw [hnode_eq]
          rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
          · have hjh_s : part.node (γ.knot r).1 jh.succ = 1 := by
              have : jh.succ = Fin.last (part.subCount (γ.knot r).1) := Fin.ext (by
                change D.hiIdx r + 1 = part.subCount (γ.knot r).1
                rw [D.hiIdx_of_eq_one heq1]; have := part.subCount_pos (γ.knot r).1; omega)
              rw [this, part.node_last]
            have hposh := part.node_strictMono (γ.knot r).1 (Fin.castSucc_lt_succ (i := jh))
            rw [heq1, ← hjh_s]
            exact ⟨by linarith only [hposh], by linarith only [hlen]⟩
          · have hh := D.hiIdx_of_lt_one hlt1
            have hh_hi : γ.arcEnd r < part.node (γ.knot r).1 jh.succ := hh.2.2.2.2.2
            exact ⟨hh.2.2.2.2.1, by linarith only [hh_hi, hlen]⟩
  have hp0 : p 0 = γ.graphVertexPos (γ.toPlaneGraph.src r) := by
    change γ.piecePos (γ.knot r).1 (if 0 = 0 then (γ.knot r).2 else _) = γ.graphVertexPos (γ.vertexOfKnot r)
    rw [if_pos rfl, γ.graphVertexPos_vertexOfKnot]
  have hpL : p L = γ.graphVertexPos (γ.toPlaneGraph.tgt r) := by
    change γ.piecePos (γ.knot r).1 (if L = 0 then _ else if h : L < L then _ else γ.arcEnd r) =
      γ.graphVertexPos (γ.vertexOfKnot (finNext γ.numArcs_pos r))
    rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L), γ.arcEnd_pos_eq, γ.graphVertexPos_vertexOfKnot]
  have hwt_mid : ∀ t, 0 < t → t < L → w t = p t := fun t ht0 htL => by
    dsimp only [w, p, s]; rw [if_neg ht0.ne', dif_pos htL, if_neg ht0.ne', dif_pos htL]
  set f : ℝ → ℝ := fun τ => cross2 (γ.piecePos (γ.knot r).1 τ) (γ.pieceVel (γ.knot r).1 τ)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hp1 : ContinuousOn (fun τ => (γ.piecePos (γ.knot r).1 τ).1) (Set.Icc 0 1) := fun τ hτ =>
      (γ.piece_hasDeriv (γ.knot r).1 τ hτ).1.continuousAt.continuousWithinAt
    have hp2 : ContinuousOn (fun τ => (γ.piecePos (γ.knot r).1 τ).2) (Set.Icc 0 1) := fun τ hτ =>
      (γ.piece_hasDeriv (γ.knot r).1 τ hτ).2.continuousAt.continuousWithinAt
    unfold f cross2
    exact (hp1.mul (continuous_snd.comp_continuousOn (γ.piece_contVel (γ.knot r).1))).sub
      (hp2.mul (continuous_fst.comp_continuousOn (γ.piece_contVel (γ.knot r).1)))
  have hint_sum : ∑ t ∈ Finset.range L, ∫ τ in s t..s (t + 1), f τ =
      ∫ τ in (γ.knot r).2..γ.arcEnd r, f τ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := L) (a := s) (f := f) (μ := volume)
      fun t ht => (hf_cont.mono (Set.Icc_subset_Icc (hs_mem t (by omega)).1 (hs_mem (t + 1) (by omega)).2)).intervalIntegrable_of_Icc
        (hs_step t ht).1
    have hs0 : s 0 = (γ.knot r).2 := by dsimp only [s]; rw [if_pos rfl]
    have hsL : s L = γ.arcEnd r := by dsimp only [s]; rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L)]
    rwa [hs0, hsL] at h
  have hchord_sum : |∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ)| ≤
      2 * v_hi ^ 2 * H := by
    calc |∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ)|
        ≤ ∑ t ∈ Finset.range L, |cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range L, (2 * v_hi ^ 2 * (s (t + 1) - s t) ^ 2) :=
          Finset.sum_le_sum fun t ht => by
            rw [Finset.mem_range] at ht
            exact γ.piece_abs_cross2_chord_sub_integral_le (γ.knot r).1 hv_hi (hbnd (γ.knot r).1)
              (hs_mem t (by omega)) (hs_mem (t + 1) (by omega)) (hs_step t ht).1
      _ ≤ ∑ t ∈ Finset.range L, (2 * v_hi ^ 2 * H * (s (t + 1) - s t)) :=
          Finset.sum_le_sum fun t ht => by
            rw [Finset.mem_range] at ht
            have hstep := hs_step t ht
            have hd_nn : 0 ≤ s (t + 1) - s t := sub_nonneg.mpr hstep.1
            have hsq : (s (t + 1) - s t) ^ 2 ≤ H * (s (t + 1) - s t) := by nlinarith only [hd_nn, hstep.2]
            nlinarith only [sq_nonneg v_hi, hsq]
      _ = 2 * v_hi ^ 2 * H * ∑ t ∈ Finset.range L, (s (t + 1) - s t) := (Finset.mul_sum ..).symm
      _ = 2 * v_hi ^ 2 * H * (γ.arcEnd r - (γ.knot r).2) := by
          rw [Finset.sum_range_sub]
          have hs0 : s 0 = (γ.knot r).2 := by dsimp only [s]; rw [if_pos rfl]
          have hsL : s L = γ.arcEnd r := by dsimp only [s]; rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L)]
          rw [hs0, hsL]
      _ ≤ 2 * v_hi ^ 2 * H * 1 := by
          have hlen_le1 : γ.arcEnd r - (γ.knot r).2 ≤ 1 := by linarith only [(γ.knot_mem_Ico r).1, γ.arcEnd_le_one r]
          exact mul_le_mul_of_nonneg_left hlen_le1 (by positivity)
      _ = 2 * v_hi ^ 2 * H := mul_one _
  rw [D.fwdChainShoelaceSum_eq_grid r, γ.dartGreenIntegral_true_eq r, ← hint_sum]
  unfold vertexPotential
  rw [← hp0, ← hpL]
  by_cases hL1 : L = 1
  · have hk0 : (γ.knot r).2 = 0 := by
      by_contra hne; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inl hne); omega
    have he1 : γ.arcEnd r = 1 := by
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with h1 | hlt
      · exact h1
      · exfalso; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inr hlt); omega
    have hw0 : w 0 = p 0 := by
      have hsrc : γ.toPlaneGraph.src r = Sum.inl (γ.knot r).1 := by
        change γ.vertexOfKnot r = _; unfold vertexOfKnot; rw [dif_pos hk0]
      rw [hp0, hsrc]; dsimp only [w]; rw [if_pos rfl, hsrc]; rfl
    have hw1 : w 1 = p 1 := by
      have hcor := (γ.knot_finNext_of_arcEnd_eq_one r).2 he1
      have htgt : γ.toPlaneGraph.tgt r = Sum.inl (finNext γ.numPieces_pos (γ.knot r).1) := by
        change γ.vertexOfKnot (finNext γ.numArcs_pos r) = _; unfold vertexOfKnot
        rw [dif_pos (by rw [hcor]), hcor]
      rw [← hL1, hpL, htgt]; dsimp only [w]; rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L), htgt]; rfl
    have hvp0 : D.vertexPt (γ.toPlaneGraph.src r) = p 0 := hw0
    have hvp1 : D.vertexPt (γ.toPlaneGraph.tgt r) = p L := by
      have hwl : D.vertexPt (γ.toPlaneGraph.tgt r) = w L := by
        dsimp only [w]; rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L)]
      rw [hwl, hL1]; exact hw1
    have hrew : (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, cross2 (w t) (w (t + 1)) +
        (1 / 2 : ℝ) * cross2 (p 0) (D.vertexPt (γ.toPlaneGraph.src r)) -
        (1 / 2 : ℝ) * cross2 (p L) (D.vertexPt (γ.toPlaneGraph.tgt r)) -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, ∫ τ in s t..s (t + 1), f τ =
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ) := by
      rw [hvp0, hvp1, show cross2 (p 0) (p 0) = 0 by unfold cross2; ring,
        show cross2 (p L) (p L) = 0 by unfold cross2; ring, hL1]
      simp only [Finset.sum_range_one, zero_add, hw0, hw1]; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : (1 / 2 : ℝ) * (2 * v_hi ^ 2 * H) = v_hi ^ 2 * H := by ring
    have h2 : 0 ≤ 4 * D.v_max * v_hi * H := by positivity
    nlinarith only [hchord_sum, h1, h2]
  · have hL2 : 2 ≤ L := by omega
    have hw_sum : ∑ t ∈ Finset.range L, cross2 (w t) (w (t + 1)) +
        cross2 (p 0) (w 0) - cross2 (p L) (w L) =
        ∑ t ∈ Finset.range L, cross2 (p t) (p (t + 1)) +
          cross2 (sub2 (w 0) (p 0)) (sub2 (p 1) (p 0)) +
          cross2 (sub2 (p (L - 1)) (p L)) (sub2 (w L) (p L)) := by
      have hsplit_sum : ∀ g : ℕ → ℝ,
          ∑ t ∈ Finset.range L, g t = g 0 + (∑ t ∈ Finset.Ico 1 (L - 1), g t) + g (L - 1) := by
        intro g
        have h1 : Finset.range L = insert (L - 1) (Finset.range (L - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert Finset.notMem_range_self]
        have h2 : Finset.range (L - 1) = insert 0 (Finset.Ico 1 (L - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h2, Finset.sum_insert (by simp)]; ring
      rw [hsplit_sum (fun t => cross2 (w t) (w (t + 1))), hsplit_sum (fun t => cross2 (p t) (p (t + 1)))]
      have hmid : ∑ t ∈ Finset.Ico 1 (L - 1), cross2 (w t) (w (t + 1)) =
          ∑ t ∈ Finset.Ico 1 (L - 1), cross2 (p t) (p (t + 1)) :=
        Finset.sum_congr rfl fun t ht => by
          rw [Finset.mem_Ico] at ht
          rw [hwt_mid t (by omega) (by omega), hwt_mid (t + 1) (by omega) (by omega)]
      have hw1 : w 1 = p 1 := hwt_mid 1 Nat.zero_lt_one (by omega)
      have hwLm1 : w (L - 1) = p (L - 1) := hwt_mid (L - 1) (by omega) (by omega)
      have hLm1 : L - 1 + 1 = L := by omega
      rw [hmid, zero_add, hw1, hwLm1, hLm1]
      unfold cross2 sub2; ring
    have hw0_eq : D.vertexPt (γ.toPlaneGraph.src r) = w 0 := rfl
    have hwL_eq : D.vertexPt (γ.toPlaneGraph.tgt r) = w L := by
      dsimp only [w]; rw [if_neg hL_pos.ne', dif_neg (lt_irrefl L)]
    have hrew : (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, cross2 (w t) (w (t + 1)) +
        (1 / 2 : ℝ) * cross2 (p 0) (D.vertexPt (γ.toPlaneGraph.src r)) -
        (1 / 2 : ℝ) * cross2 (p L) (D.vertexPt (γ.toPlaneGraph.tgt r)) -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, ∫ τ in s t..s (t + 1), f τ =
        (1 / 2 : ℝ) * (cross2 (sub2 (w 0) (p 0)) (sub2 (p 1) (p 0)) +
          cross2 (sub2 (p (L - 1)) (p L)) (sub2 (w L) (p L)) +
          ∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ)) := by
      rw [hw0_eq, hwL_eq, Finset.sum_sub_distrib]; linear_combination (1 / 2 : ℝ) * hw_sum
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hd_w0 : dist (w 0) (p 0) ≤ 2 * D.v_max * H := by
      rw [← hw0_eq, hp0]; exact D.dist_vertexPt_graphVertexPos _
    have hd_wL : dist (w L) (p L) ≤ 2 * D.v_max * H := by
      rw [← hwL_eq, hpL]; exact D.dist_vertexPt_graphVertexPos _
    have hd_p1 : dist (p 1) (p 0) ≤ v_hi * H := by
      have hst := hs_step 0 hL_pos
      have hd := γ.piece_dist_le (γ.knot r).1 hv_hi (hbnd (γ.knot r).1) (hs_mem 1 (by omega)) (hs_mem 0 (Nat.zero_le _))
      have habs : |s 1 - s 0| ≤ H := by rw [abs_of_nonneg (sub_nonneg.mpr hst.1)]; exact hst.2
      exact hd.trans (mul_le_mul_of_nonneg_left habs hv_hi)
    have hd_pLm1 : dist (p (L - 1)) (p L) ≤ v_hi * H := by
      have hst := hs_step (L - 1) (by omega)
      have hLm1 : L - 1 + 1 = L := by omega
      rw [hLm1] at hst
      have hd := γ.piece_dist_le (γ.knot r).1 hv_hi (hbnd (γ.knot r).1) (hs_mem (L - 1) (by omega)) (hs_mem L le_rfl)
      have habs : |s (L - 1) - s L| ≤ H := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst.1)]; exact hst.2
      exact hd.trans (mul_le_mul_of_nonneg_left habs hv_hi)
    have hb1 : |cross2 (sub2 (w 0) (p 0)) (sub2 (p 1) (p 0))| ≤ 4 * D.v_max * v_hi * H ^ 2 := by
      have h1 := abs_cross2_sub_le (w 0) (p 0) (p 1) (p 0)
      have h2 := mul_le_mul hd_w0 hd_p1 dist_nonneg (by positivity : (0 : ℝ) ≤ 2 * D.v_max * H)
      nlinarith only [h1, h2]
    have hb2 : |cross2 (sub2 (p (L - 1)) (p L)) (sub2 (w L) (p L))| ≤ 4 * D.v_max * v_hi * H ^ 2 := by
      have h1 := abs_cross2_sub_le (p (L - 1)) (p L) (w L) (p L)
      have h2 := mul_le_mul hd_pLm1 hd_wL dist_nonneg (by positivity : (0 : ℝ) ≤ v_hi * H)
      nlinarith only [h1, h2]
    have hHsq : H ^ 2 ≤ H := by nlinarith only [hH_pos, hmesh_le1]
    have hcomb : 4 * D.v_max * v_hi * H ^ 2 ≤ 4 * D.v_max * v_hi * H := by
      have hc : 0 ≤ 4 * D.v_max * v_hi := by positivity
      nlinarith only [hHsq, hc]
    have htri : |cross2 (sub2 (w 0) (p 0)) (sub2 (p 1) (p 0)) +
        cross2 (sub2 (p (L - 1)) (p L)) (sub2 (w L) (p L)) +
        ∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ)| ≤
        |cross2 (sub2 (w 0) (p 0)) (sub2 (p 1) (p 0))| +
        |cross2 (sub2 (p (L - 1)) (p L)) (sub2 (w L) (p L))| +
        |∑ t ∈ Finset.range L, (cross2 (p t) (p (t + 1)) - ∫ τ in s t..s (t + 1), f τ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [htri, hb1, hb2, hchord_sum, hcomb]

/-- **Uniform `O(part.mesh)` Per-Face Area Convergence Theorem:**
for EVERY individual face `f : γ.toPlaneGraph.Face`,
`|D.poly.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) - γ.toPlaneGraph.faceSignedArea f| ≤
  (2 * γ.numArcs : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos`. -/
theorem abs_faceShoelaceArea_sub_faceSignedArea_le (D : FinePartitionData γ part hcert)
    {v_hi : ℝ} (hv_hi : 0 ≤ v_hi)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → normSq2 (γ.pieceVel k t) ≤ v_hi ^ 2)
    (hmesh_le1 : part.mesh γ.numPieces_pos ≤ 1) (f : γ.toPlaneGraph.Face) :
    |D.poly.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) -
      γ.toPlaneGraph.faceSignedArea f| ≤
      (2 * (γ.numArcs : ℝ)) * (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos := by
  obtain ⟨d₀, rfl⟩ := permOrbitMk_surjective γ.toPlaneGraph.φ f
  set Gγ := γ.toPlaneGraph
  rw [D.faceShoelaceArea_faceEquiv_eq d₀, Gγ.faceSignedArea_eq_signedArea_orbitList d₀]
  unfold EmbeddedPiecewiseC1Graph.signedArea
  set L := permOrbitList Gγ.φ d₀
  have hL_len : L.length = permPeriod Gγ.φ d₀ := by simp [L, permOrbitList]
  have hL_ne : L ≠ [] := by
    intro h; have := congrArg List.length h
    rw [hL_len] at this; exact (permPeriod_pos Gγ.φ d₀).ne' this
  have hclosed : ∀ (k : ℕ) (hk : k < L.length),
      Gγ.dartVertex (Gγ.α (L[k]'hk)) =
        Gγ.dartVertex (L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL_ne))) := by
    intro k hk
    have hpow : (Gγ.φ ^ ((k + 1) % L.length)) d₀ = Gγ.φ ((Gγ.φ ^ k) d₀) := by
      rw [hL_len, pow_mod_permPeriod, pow_succ', Equiv.Perm.mul_apply]
    have hlhs : L[k]'hk = (Gγ.φ ^ k) d₀ := by simp [L, permOrbitList]
    have hrhs : L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL_ne)) =
        (Gγ.φ ^ ((k + 1) % L.length)) d₀ := by simp [L, permOrbitList]
    rw [hlhs, hrhs, hpow]; exact (Gγ.dartVertex_σ _).symm
  have htel : (L.map fun d => D.vertexPotential (Gγ.dartVertex d) -
      D.vertexPotential (Gγ.dartVertex (Gγ.α d))).sum = 0 :=
    list_sum_vertex_telescope Gγ.dartVertex (fun d => Gγ.dartVertex (Gγ.α d))
      D.vertexPotential L hL_ne hclosed
  let err : γ.GraphEdge × Bool → ℝ := fun d =>
    (D.dartChainShoelaceSum d + D.vertexPotential (Gγ.dartVertex d) -
      D.vertexPotential (Gγ.dartVertex (Gγ.α d))) - Gγ.dartGreenIntegral d
  have hdiff_eq : (L.map D.dartChainShoelaceSum).sum - (L.map Gγ.dartGreenIntegral).sum =
      (L.map err).sum := by
    have hlin : ∀ (l : List (γ.GraphEdge × Bool)),
        (l.map err).sum = (l.map D.dartChainShoelaceSum).sum +
          (l.map fun d => D.vertexPotential (Gγ.dartVertex d) - D.vertexPotential (Gγ.dartVertex (Gγ.α d))).sum -
          (l.map Gγ.dartGreenIntegral).sum := fun l => by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, err]; ring
    rw [hlin L, htel, add_zero]
  rw [hdiff_eq]
  have herr_le : ∀ d : γ.GraphEdge × Bool,
      |err d| ≤ (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos := by
    rintro ⟨r, b⟩; cases b
    · have hgreen_neg : Gγ.dartGreenIntegral (r, false) = -Gγ.dartGreenIntegral (r, true) := by
        change arcGreenIntegral (γ.arcOfIdx r).reverse = _; exact arcGreenIntegral_reverse _
      have hrew : err (r, false) = -err (r, true) := by
        dsimp only [err]
        rw [D.dartChainShoelaceSum_false r, D.dartChainShoelaceSum_true r, hgreen_neg]
        change (-D.fwdChainShoelaceSum r + D.vertexPotential (Gγ.tgt r) - D.vertexPotential (Gγ.src r)) -
          (-Gγ.dartGreenIntegral (r, true)) = -((D.fwdChainShoelaceSum r + D.vertexPotential (Gγ.src r) -
          D.vertexPotential (Gγ.tgt r)) - Gγ.dartGreenIntegral (r, true))
        ring
      rw [hrew, abs_neg]
      exact D.abs_corrected_fwdChain_sub_arc_le hv_hi hbnd hmesh_le1 r
    · exact D.abs_corrected_fwdChain_sub_arc_le hv_hi hbnd hmesh_le1 r
  have hsum_abs : ∀ (l : List (γ.GraphEdge × Bool)),
      |(l.map err).sum| ≤ (l.length : ℝ) * ((4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos) := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have htri := abs_add_le (err a) (t.map err).sum
      linarith only [htri, herr_le a, ih]
  have hlen_le : L.length ≤ 2 * γ.numArcs := by
    have hnd := permOrbitList_nodup Gγ.φ d₀
    have hcard : L.toFinset.card ≤ Fintype.card (γ.GraphEdge × Bool) := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    change L.length ≤ _ at hcard; omega
  have hlen_r : (L.length : ℝ) ≤ 2 * (γ.numArcs : ℝ) := by exact_mod_cast hlen_le
  have hconst_nn : 0 ≤ (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos := by
    have := part.mesh_pos γ.numPieces_pos; have := D.hv_max; positivity
  have hmul := mul_le_mul_of_nonneg_right hlen_r hconst_nn
  linarith only [hsum_abs L, hmul]

end FinePartitionData

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
