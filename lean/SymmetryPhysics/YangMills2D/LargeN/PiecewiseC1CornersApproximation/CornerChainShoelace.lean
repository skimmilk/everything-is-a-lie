/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPlanarStabilization

/-!
# Piece-Local Chord-Integral Bound and Chain Shoelace Grid Expansion

Provides the two building blocks for per-face area convergence:
1. `piece_abs_cross2_chord_sub_integral_le`: exact `O((b - a)²)` bound between the shoelace chord
   `cross2 (piecePos k a) (piecePos k b)` and the Green's integral along `[a, b] ⊆ [0, 1]`;
2. `FinePartitionData.vertexPt`, `FinePartitionData.vertexPotential` (vanishing at corners),
   `FinePartitionData.faceShoelaceArea_faceEquiv_eq`, and the unified grid expansion
   `FinePartitionData.fwdChainShoelaceSum_eq_grid` handling all four corner/crossing endpoint cases.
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

/-! ### 1. Piece-Local Chord-to-Green's-Integral Bound -/

/-- Exact `O((b - a)²)` bound between the shoelace chord `cross2 (piecePos k a) (piecePos k b)`
and the Green's integral `∫ s in a..b, cross2 (piecePos k s) (pieceVel k s)` on `[a, b] ⊆ [0, 1]`. -/
lemma piece_abs_cross2_chord_sub_integral_le (γ : GenericPiecewiseC1Loop) (k : Fin γ.numPieces)
    {v_hi : ℝ} (hv_hi : 0 ≤ v_hi)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, normSq2 (γ.pieceVel k t) ≤ v_hi ^ 2)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    |cross2 (γ.piecePos k a) (γ.piecePos k b) -
      ∫ s in a..b, cross2 (γ.piecePos k s) (γ.pieceVel k s)| ≤ 2 * v_hi ^ 2 * (b - a) ^ 2 := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
  have hcont_v1 : ContinuousOn (fun s => (γ.pieceVel k s).1) (Set.Icc a b) :=
    (continuous_fst.comp_continuousOn (γ.piece_contVel k)).mono hsub
  have hcont_v2 : ContinuousOn (fun s => (γ.pieceVel k s).2) (Set.Icc a b) :=
    (continuous_snd.comp_continuousOn (γ.piece_contVel k)).mono hsub
  have hcont_p : ContinuousOn (γ.piecePos k) (Set.Icc a b) := by
    have hp1 : ContinuousOn (fun s => (γ.piecePos k s).1) (Set.Icc a b) := fun s hs =>
      (γ.piece_hasDeriv k s (hsub hs)).1.continuousAt.continuousWithinAt
    have hp2 : ContinuousOn (fun s => (γ.piecePos k s).2) (Set.Icc a b) := fun s hs =>
      (γ.piece_hasDeriv k s (hsub hs)).2.continuousAt.continuousWithinAt
    exact hp1.prodMk hp2
  have hint_v1 : ∫ s in a..b, (γ.pieceVel k s).1 = (γ.piecePos k b).1 - (γ.piecePos k a).1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (γ.piece_hasDeriv k s (hsub (by rwa [Set.uIcc_of_le hab] at hs))).1)
      (hcont_v1.intervalIntegrable_of_Icc hab)
  have hint_v2 : ∫ s in a..b, (γ.pieceVel k s).2 = (γ.piecePos k b).2 - (γ.piecePos k a).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (γ.piece_hasDeriv k s (hsub (by rwa [Set.uIcc_of_le hab] at hs))).2)
      (hcont_v2.intervalIntegrable_of_Icc hab)
  have hsplit : ∀ s : ℝ, cross2 (γ.piecePos k s) (γ.pieceVel k s) =
      ((γ.piecePos k a).1 * (γ.pieceVel k s).2 - (γ.piecePos k a).2 * (γ.pieceVel k s).1) +
      cross2 (sub2 (γ.piecePos k s) (γ.piecePos k a)) (γ.pieceVel k s) := by
    intro s; unfold cross2 sub2; ring
  have hint1 : IntervalIntegrable (fun s => (γ.piecePos k a).1 * (γ.pieceVel k s).2 -
      (γ.piecePos k a).2 * (γ.pieceVel k s).1) volume a b :=
    ((hcont_v2.intervalIntegrable_of_Icc hab).const_mul _).sub
      ((hcont_v1.intervalIntegrable_of_Icc hab).const_mul _)
  have hint2 : IntervalIntegrable
      (fun s => cross2 (sub2 (γ.piecePos k s) (γ.piecePos k a)) (γ.pieceVel k s)) volume a b := by
    have hc : ContinuousOn (fun s => cross2 (sub2 (γ.piecePos k s) (γ.piecePos k a)) (γ.pieceVel k s))
        (Set.Icc a b) := by
      unfold cross2 sub2
      exact (((continuous_fst.comp_continuousOn hcont_p).sub continuousOn_const).mul hcont_v2).sub
        (((continuous_snd.comp_continuousOn hcont_p).sub continuousOn_const).mul hcont_v1)
    exact hc.intervalIntegrable_of_Icc hab
  have hfirst_int : ∫ s in a..b, ((γ.piecePos k a).1 * (γ.pieceVel k s).2 -
      (γ.piecePos k a).2 * (γ.pieceVel k s).1) = cross2 (γ.piecePos k a) (γ.piecePos k b) := by
    rw [intervalIntegral.integral_sub ((hcont_v2.intervalIntegrable_of_Icc hab).const_mul _)
        ((hcont_v1.intervalIntegrable_of_Icc hab).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_v1, hint_v2]
    unfold cross2; ring
  have hdiff : cross2 (γ.piecePos k a) (γ.piecePos k b) -
      ∫ s in a..b, cross2 (γ.piecePos k s) (γ.pieceVel k s) =
      -(∫ s in a..b, cross2 (sub2 (γ.piecePos k s) (γ.piecePos k a)) (γ.pieceVel k s)) := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hint1 hint2, hfirst_int]; ring
  rw [hdiff, abs_neg]
  have hnorm_bound : ∀ s ∈ Set.uIoc a b,
      ‖cross2 (sub2 (γ.piecePos k s) (γ.piecePos k a)) (γ.pieceVel k s)‖ ≤ 2 * v_hi ^ 2 * (b - a) := by
    intro s hs
    rw [Set.uIoc_of_le hab] at hs
    have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub hs_icc
    have hdist := γ.piece_dist_le k hv_hi hbnd hs01 ha
    have hsa : |s - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hs_icc.1)]; linarith only [hs_icc.2]
    have hdx : |(γ.piecePos k s).1 - (γ.piecePos k a).1| ≤ v_hi * (b - a) := by
      have h1 : |(γ.piecePos k s).1 - (γ.piecePos k a).1| ≤ dist (γ.piecePos k s) (γ.piecePos k a) := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      exact h1.trans (hdist.trans (mul_le_mul_of_nonneg_left hsa hv_hi))
    have hdy : |(γ.piecePos k s).2 - (γ.piecePos k a).2| ≤ v_hi * (b - a) := by
      have h1 : |(γ.piecePos k s).2 - (γ.piecePos k a).2| ≤ dist (γ.piecePos k s) (γ.piecePos k a) := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
      exact h1.trans (hdist.trans (mul_le_mul_of_nonneg_left hsa hv_hi))
    have hv1 : |(γ.pieceVel k s).1| ≤ v_hi := abs_fst_le_of_normSq2_le hv_hi (hbnd s hs01)
    have hv2 : |(γ.pieceVel k s).2| ≤ v_hi := abs_snd_le_of_normSq2_le hv_hi (hbnd s hs01)
    rw [Real.norm_eq_abs]; unfold cross2 sub2
    calc |((γ.piecePos k s).1 - (γ.piecePos k a).1) * (γ.pieceVel k s).2 -
            ((γ.piecePos k s).2 - (γ.piecePos k a).2) * (γ.pieceVel k s).1|
        ≤ |((γ.piecePos k s).1 - (γ.piecePos k a).1) * (γ.pieceVel k s).2| +
          |((γ.piecePos k s).2 - (γ.piecePos k a).2) * (γ.pieceVel k s).1| := abs_sub _ _
      _ = |(γ.piecePos k s).1 - (γ.piecePos k a).1| * |(γ.pieceVel k s).2| +
          |(γ.piecePos k s).2 - (γ.piecePos k a).2| * |(γ.pieceVel k s).1| := by rw [abs_mul, abs_mul]
      _ ≤ (v_hi * (b - a)) * v_hi + (v_hi * (b - a)) * v_hi :=
          add_le_add (mul_le_mul hdx hv2 (abs_nonneg _) (mul_nonneg hv_hi (sub_nonneg.mpr hab)))
                     (mul_le_mul hdy hv1 (abs_nonneg _) (mul_nonneg hv_hi (sub_nonneg.mpr hab)))
      _ = 2 * v_hi ^ 2 * (b - a) := by ring
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hni
  linarith only [hni, show 2 * v_hi ^ 2 * (b - a) * (b - a) = 2 * v_hi ^ 2 * (b - a) ^ 2 by ring]

namespace FinePartitionData

variable {γ : GenericPiecewiseC1Loop} {part : CornerPreservingPartition γ.numPieces}
  {hcert : γ.InscribedGenericCert part}

/-! ### 2. Polygonal Vertex Positions, Chain Shoelace Sums, and Vertex Potential -/

/-- Polygonal crossing point corresponding to crossing vertex `v : Fin γ.crossings.length`. -/
def crPtV (_D : FinePartitionData γ part hcert) (v : Fin γ.crossings.length) : ℝ × ℝ :=
  let c := γ.crossings[v.1]'v.2
  (γ.inscribedPolygon part hcert).crossingPoint (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2)

/-- Polygonal position corresponding to each vertex of `γ.toPlaneGraph` (exact at corners `Sum.inl k`,
and the polygonal crossing point `D.crPtV v` at crossings `Sum.inr v`). -/
def vertexPt (D : FinePartitionData γ part hcert) : γ.GraphVertex → ℝ × ℝ
  | Sum.inl k => γ.corner k
  | Sum.inr v => D.crPtV v

lemma dist_vertexPt_graphVertexPos (D : FinePartitionData γ part hcert) (u : γ.GraphVertex) :
    dist (D.vertexPt u) (γ.graphVertexPos u) ≤ 2 * D.v_max * part.mesh γ.numPieces_pos := by
  rcases u with k | v
  · simp only [vertexPt, graphVertexPos, dist_self]
    have := part.mesh_pos γ.numPieces_pos; have := D.hv_max; positivity
  · exact D.hdist (γ.crossings[v.1]'v.2) (List.getElem_mem v.2)

/-- Unified vertex shoelace correction potential (identically `0` at corners `Sum.inl k`). -/
def vertexPotential (D : FinePartitionData γ part hcert) (u : γ.GraphVertex) : ℝ :=
  (1 / 2 : ℝ) * cross2 (γ.graphVertexPos u) (D.vertexPt u)

lemma vertexPotential_corner (D : FinePartitionData γ part hcert) (k : Fin γ.numPieces) :
    D.vertexPotential (Sum.inl k) = 0 := by
  unfold vertexPotential vertexPt graphVertexPos cross2; ring

/-- Shoelace contribution `(1 / 2) ∑ cross2 (src x) (tgt x)` of `D.fwdChain r`. -/
def fwdChainShoelaceSum (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) : ℝ :=
  (1 / 2 : ℝ) * ((D.fwdChain r).map fun x =>
    cross2 (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartVertex x))
           (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartTarget x))).sum

/-- Shoelace contribution of `D.dartChain d`. -/
def dartChainShoelaceSum (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) : ℝ :=
  (1 / 2 : ℝ) * ((D.dartChain d).map fun x =>
    cross2 (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartVertex x))
           (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartTarget x))).sum

lemma dartChainShoelaceSum_true (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.dartChainShoelaceSum (r, true) = D.fwdChainShoelaceSum r := rfl

lemma dartChainShoelaceSum_false (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.dartChainShoelaceSum (r, false) = -D.fwdChainShoelaceSum r := by
  unfold dartChainShoelaceSum fwdChainShoelaceSum dartChain
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, List.map_reverse, List.sum_reverse]
  have hfn : ((fun x => cross2 (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartVertex x))
      (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartTarget x))) ∘
      ⇑D.poly.toStraightLineGraph.α) =
      fun x => -cross2 (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartVertex x))
        (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartTarget x)) := by
    funext x
    change cross2 (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartVertex (D.poly.toStraightLineGraph.α x)))
      (D.poly.toStraightLineGraph.pos (D.poly.toStraightLineGraph.dartTarget (D.poly.toStraightLineGraph.α x))) = _
    rw [D.poly.toStraightLineGraph.dartVertex_α, D.poly.toStraightLineGraph.dartTarget_α, cross2_anticomm]
  rw [hfn]
  have hsum_neg : ∀ (l : List (D.poly.Edge × Bool)) (g : D.poly.Edge × Bool → ℝ),
      (l.map fun x => -g x).sum = -(l.map g).sum := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsum_neg]; ring

lemma faceShoelaceArea_faceEquiv_eq (D : FinePartitionData γ part hcert)
    (d : γ.GraphEdge × Bool) :
    D.poly.toStraightLineGraph.faceShoelaceArea (D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ d)) =
      ((permOrbitList γ.toPlaneGraph.φ d).map D.dartChainShoelaceSum).sum := by
  rw [(D.faceEquiv_spec).1 d, D.poly.toStraightLineGraph.faceShoelaceArea_eq_shoelaceArea_orbitList,
    (D.faceEquiv_spec).2.1 d]
  unfold shoelaceArea dartChainShoelaceSum
  have hsf : ∀ (l : List (γ.GraphEdge × Bool)) (g : D.poly.Edge × Bool → ℝ),
      (1 / 2 : ℝ) * ((l.flatMap D.dartChain).map g).sum =
        (l.map fun e => (1 / 2 : ℝ) * ((D.dartChain e).map g).sum).sum := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      linarith [ih]
  rw [List.map_map]; exact hsf _ _

/-! ### 3. Unified Grid Expansion of `fwdChainShoelaceSum` -/

private lemma knotList_uncrossed (D : FinePartitionData γ part hcert)
    {u : Fin D.poly.numVertices} (hu : ∀ p ∈ γ.crossingParams, u ≠ γ.crossingSegIdx part p) :
    D.poly.knotList u = [0, 1] := by
  have hno : ∀ j : Fin part.totalVertices, ¬ D.poly.Crosses u j := fun j hcr => by
    rcases (D.hcr_iff u j).mp hcr with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hu c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) rfl
    · exact hu c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) rfl
  unfold GenericPolygonalLoop.knotList
  rw [D.poly.crossingParamsList_eq_nil u hno]; rfl

private lemma knotList_crPt_eq (D : FinePartitionData γ part hcert)
    {r : Fin γ.numArcs} {v : Fin γ.crossings.length} (hv : γ.vertexOfKnot r = Sum.inr v) :
    let u : Fin D.poly.numVertices := γ.crossingSegIdx part (γ.knot r)
    ∃ p_par : ℝ, D.poly.knotList u = [0, p_par, 1] ∧
      segPos (D.poly.vertex u) (D.poly.vertex (D.poly.nextIdx u)) p_par = D.crPtV v := by
  intro u
  set c := γ.crossings[v.1]'v.2
  have hc : c ∈ γ.crossings := List.getElem_mem v.2
  rcases γ.vertexOfKnot_crossing_spec hv with h1 | h2
  · have hu : u = γ.crossingSegIdx part c.1 := by dsimp only [u]; rw [h1]
    have hcr : D.poly.Crosses (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2) :=
      ((D.crosses_crSeg_iff hc).1 _).mpr rfl
    refine ⟨D.poly.crossingParam (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2), ?_, ?_⟩
    · rw [hu]; unfold GenericPolygonalLoop.knotList
      rw [D.poly.crossingParamsList_eq_singleton _ _ hcr rfl (fun k hk => ((D.crosses_crSeg_iff hc).1 k).mp hk)]; rfl
    · rw [hu]; rfl
  · have hu : u = γ.crossingSegIdx part c.2 := by dsimp only [u]; rw [h2]
    have hcr : D.poly.Crosses (γ.crossingSegIdx part c.2) (γ.crossingSegIdx part c.1) :=
      ((D.crosses_crSeg_iff hc).2 _).mpr rfl
    refine ⟨D.poly.crossingParam (γ.crossingSegIdx part c.2) (γ.crossingSegIdx part c.1), ?_, ?_⟩
    · rw [hu]; unfold GenericPolygonalLoop.knotList
      rw [D.poly.crossingParamsList_eq_singleton _ _ hcr rfl (fun k hk => ((D.crosses_crSeg_iff hc).2 k).mp hk)]; rfl
    · rw [hu]; exact (D.poly.crossing_spec hcr).2.2.1

/-- Unified grid expansion of `D.fwdChainShoelaceSum r` across all four corner/crossing endpoint cases. -/
lemma fwdChainShoelaceSum_eq_grid (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    let L := D.hiIdx r - D.loIdx r + 1
    let w : ℕ → ℝ × ℝ := fun t =>
      if t = 0 then D.vertexPt (γ.toPlaneGraph.src r)
      else if h : t < L then
        γ.piecePos (γ.knot r).1 (part.node (γ.knot r).1
          ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩)
      else D.vertexPt (γ.toPlaneGraph.tgt r)
    D.fwdChainShoelaceSum r = (1 / 2 : ℝ) * ∑ t ∈ Finset.range L, cross2 (w t) (w (t + 1)) := by
  intro L w
  set G := D.poly.toStraightLineGraph
  unfold fwdChainShoelaceSum
  congr 1
  have hlen : (D.fwdChain r).length = L := D.fwdChain_length r
  have hsum_map : ∀ (l : List (D.poly.Edge × Bool)) (g : D.poly.Edge × Bool → ℝ) (h : ℕ → ℝ),
      (∀ t (ht : t < l.length), g (l[t]'ht) = h t) →
      (l.map g).sum = ∑ t ∈ Finset.range l.length, h t := by
    intro l; induction l with
    | nil => intro _ _ _; simp
    | cons a as ih =>
      intro g h hmatch
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Finset.sum_range_succ', add_comm _ (h 0)]
      congr 1
      · exact hmatch 0 (Nat.succ_pos _)
      · exact ih g (fun t => h (t + 1)) fun t ht => hmatch (t + 1) (Nat.succ_lt_succ ht)
  rw [← hlen]
  apply hsum_map (D.fwdChain r) _ (fun t => cross2 (w t) (w (t + 1)))
  intro t ht_ch
  have ht : t < L := by omega
  set x := (D.fwdChain r)[t]'ht_ch
  have hgx := D.fwdChain_getElem r t ht_ch
  set j_t : Fin (part.subCount (γ.knot r).1) :=
    ⟨D.loIdx r + t, by have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩
  set u_t : Fin D.poly.numVertices := part.toLinearIdx ⟨(γ.knot r).1, j_t⟩
  have hsrc : G.pos (G.dartVertex x) = w t := by
    have hgx' : x.1.1 = u_t ∧ x.1.2.1 = (if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0) ∧ x.2 = true := hgx
    rcases x with ⟨⟨u, s⟩, b⟩
    have hb : b = true := hgx'.2.2; subst hb
    have hu : u = u_t := hgx'.1; subst hu
    have hs : s.1 = if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0 := hgx'.2.1
    change segPos (D.poly.vertex u_t) (D.poly.vertex (D.poly.nextIdx u_t))
      ((D.poly.knotList u_t)[s.1]'(by have := s.2; have := D.poly.knotList_length u_t; omega)) = w t
    by_cases ht0 : t = 0
    · subst ht0; simp only [w, ↓reduceIte]
      by_cases hk0 : (γ.knot r).2 = 0
      · have hs0 : s.1 = 0 := by simp [hs, hk0]
        have hlo0 : D.loIdx r = 0 := D.loIdx_of_eq_zero hk0
        have hu0 : u_t = part.toLinearIdx ⟨(γ.knot r).1, ⟨0, part.subCount_pos (γ.knot r).1⟩⟩ := by
          dsimp only [u_t, j_t]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hlo0])))
        have hklist0 : (D.poly.knotList u_t)[0]'(by rw [D.poly.knotList_length]; exact Nat.succ_pos _) = 0 := by
          unfold GenericPolygonalLoop.knotList; rfl
        have hkv : γ.toPlaneGraph.src r = Sum.inl (γ.knot r).1 := by
          change γ.vertexOfKnot r = Sum.inl (γ.knot r).1; unfold vertexOfKnot; rw [dif_pos hk0]
        simp only [hs0, hklist0, segPos_zero, hkv, vertexPt]
        rw [hu0]; exact γ.inscribedPolygonVertices_preserves_corner part (γ.knot r).1
      · have hs1 : s.1 = 1 := by simp [hs, hk0]
        have hu_cr : u_t = γ.crossingSegIdx part (γ.knot r) := by
          have hl := (D.loIdx_of_ne_zero hk0).2.2.2.1
          dsimp only [u_t, j_t]; rw [← hl]; rfl
        cases hv : γ.vertexOfKnot r with
        | inl k' => exfalso; unfold vertexOfKnot at hv; rw [dif_neg hk0] at hv; cases hv
        | inr v =>
          obtain ⟨p_par, hkl, hpt⟩ := D.knotList_crPt_eq hv
          have hkv : γ.toPlaneGraph.src r = Sum.inr v := hv
          rw [hkv, vertexPt]
          simp only [hs1, hu_cr, hkl, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hpt
    · have hs0 : s.1 = 0 := by simp [hs, ht0]
      have hklist0 : (D.poly.knotList u_t)[0]'(by rw [D.poly.knotList_length]; exact Nat.succ_pos _) = 0 := by
        unfold GenericPolygonalLoop.knotList; rfl
      simp only [hs0, hklist0, segPos_zero, w, if_neg ht0, dif_pos ht]
      exact γ.inscribedPolygonVertices_apply part (γ.knot r).1 j_t
  have htgt : G.pos (G.dartTarget x) = w (t + 1) := by
    have hgx' : x.1.1 = u_t ∧ x.1.2.1 = (if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0) ∧ x.2 = true := hgx
    rcases x with ⟨⟨u, s⟩, b⟩
    have hb : b = true := hgx'.2.2; subst hb
    have hu : u = u_t := hgx'.1; subst hu
    have hs : s.1 = if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0 := hgx'.2.1
    change segPos (D.poly.vertex u_t) (D.poly.vertex (D.poly.nextIdx u_t))
      ((D.poly.knotList u_t)[s.1 + 1]'(by have := s.2; have := D.poly.knotList_length u_t; omega)) = w (t + 1)
    by_cases hlast : t + 1 < L
    · have hkl_last : (D.poly.knotList u_t)[s.1 + 1]'(by have := s.2; have := D.poly.knotList_length u_t; omega) = 1 := by
        by_cases hc : t = 0 ∧ (γ.knot r).2 ≠ 0
        · have hs1 : s.1 = 1 := by simp [hs, hc]
          have hu_cr : u_t = γ.crossingSegIdx part (γ.knot r) := by
            have hl := (D.loIdx_of_ne_zero hc.2).2.2.2.1
            dsimp only [u_t, j_t]; rw [← hl]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hc.1])))
          cases hv : γ.vertexOfKnot r with
          | inl k' => exfalso; unfold vertexOfKnot at hv; rw [dif_neg hc.2] at hv; cases hv
          | inr v =>
            obtain ⟨p_par, hkl, _⟩ := D.knotList_crPt_eq hv
            simp only [hs1, hu_cr, hkl, List.getElem_cons_succ, List.getElem_cons_zero]
        · have hs0 : s.1 = 0 := by simp [hs, hc]
          have hunc := D.seg_uncrossed_of_strict_between r j_t
            (fun h0 => by dsimp [j_t]; have ht_ne0 : t ≠ 0 := fun ht0 => hc ⟨ht0, h0⟩; omega)
            (fun _ => by dsimp [j_t]; omega)
          have hkl0 : D.poly.knotList u_t = [0, 1] := D.knotList_uncrossed (u := u_t) hunc
          simp only [hs0, hkl0, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [hkl_last, segPos_one, w, if_neg (Nat.succ_ne_zero t), dif_pos hlast]
      change γ.inscribedPolygonVertices part (finNext (part.totalVertices_pos γ.numPieces_pos) u_t) = _
      rw [γ.inscribedPolygonVertices_next part (γ.knot r).1 j_t]; dsimp only [j_t]; congr 1
    · have ht_eq : t + 1 = L := by omega
      have hjt_eq : j_t.1 = D.hiIdx r := by dsimp [j_t]; have := D.loIdx_le_hiIdx r; omega
      simp only [w, if_neg (Nat.succ_ne_zero t), dif_neg hlast]
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
      · have hs0 : s.1 = 0 := by
          rw [hs]; split_ifs with hc
          · exfalso; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inl hc.2); omega
          · rfl
        have hunc := D.seg_uncrossed_of_strict_between r j_t
          (fun h0 => by dsimp [j_t]; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inl h0); omega)
          (fun hlt => absurd heq1 hlt.ne)
        have hkl0 : D.poly.knotList u_t = [0, 1] := D.knotList_uncrossed (u := u_t) hunc
        simp only [hs0, hkl0, List.getElem_cons_succ, List.getElem_cons_zero, segPos_one]
        have hcor := (γ.knot_finNext_of_arcEnd_eq_one r).2 heq1
        have htgt_v : γ.toPlaneGraph.tgt r = Sum.inl (finNext γ.numPieces_pos (γ.knot r).1) := by
          change γ.vertexOfKnot (finNext γ.numArcs_pos r) = _; unfold vertexOfKnot
          rw [dif_pos (by rw [hcor]), hcor]
        rw [htgt_v, vertexPt]
        change γ.inscribedPolygonVertices part (finNext (part.totalVertices_pos γ.numPieces_pos) u_t) = _
        rw [γ.inscribedPolygonVertices_next part (γ.knot r).1 j_t]
        have hj_last : j_t.succ = Fin.last (part.subCount (γ.knot r).1) := by
          apply Fin.ext; change j_t.1 + 1 = part.subCount (γ.knot r).1
          rw [hjt_eq, D.hiIdx_of_eq_one heq1]; have := part.subCount_pos (γ.knot r).1; omega
        rw [hj_last, part.node_last (γ.knot r).1, γ.piece_join (γ.knot r).1]; rfl
      · have hs0 : s.1 = 0 := by
          rw [hs]; split_ifs with hc
          · exfalso; have := D.loIdx_lt_hiIdx_of_crossing r (Or.inl hc.2); omega
          · rfl
        obtain ⟨_, hfn, hk_fn, ht_fn⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 hlt1
        have hkn_eq : γ.knot (finNext γ.numArcs_pos r) = ((γ.knot r).1, γ.arcEnd r) := by
          rw [hfn]; exact Prod.ext hk_fn ht_fn
        have hkn_ne0 : (γ.knot (finNext γ.numArcs_pos r)).2 ≠ 0 := by
          rw [hkn_eq]; linarith only [(γ.knot_mem_Ico r).1, γ.knot_lt_arcEnd r]
        have hu_cr : u_t = γ.crossingSegIdx part (γ.knot (finNext γ.numArcs_pos r)) := by
          rw [hkn_eq, ← (D.hiIdx_of_lt_one hlt1).2.2.2.1]; dsimp only [u_t]
          congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hjt_eq))
        cases hv : γ.vertexOfKnot (finNext γ.numArcs_pos r) with
        | inl k' => exfalso; unfold vertexOfKnot at hv; rw [dif_neg hkn_ne0] at hv; cases hv
        | inr v =>
          obtain ⟨p_par, hkl, hpt⟩ := D.knotList_crPt_eq hv
          have htgt_v : γ.toPlaneGraph.tgt r = Sum.inr v := hv
          rw [htgt_v, vertexPt]
          simp only [hs0, zero_add, hu_cr, hkl, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hpt
  rw [hsrc, htgt]

end FinePartitionData

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
