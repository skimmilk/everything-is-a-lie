/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Polygonal Master-Field Witness: Non-Convex L-Shaped Simple Polygon

Instantiates the automatic `GenericPolygonalLoop` pipeline (zero hand-supplied planar map,
rotation system, planarity proof, or face areas) on a non-convex L-shaped simple polygon with
six `90°` corners and arbitrary area `a > 0` (`L = √(a / 3)`):

- `V = 6`, `E = 6`, `F = 2` (`6 - 6 + 2 = 2`),
- exact positive 2D Lebesgue `FaceEnclosure` of area `a` matching the bounded connected component
  of `ℝ² \ im(γ)`,
- exact master-field value `Real.exp (-a / 2)` (in particular `Real.exp (-3 / 2)` at `a = 3`),
- `U(N)` and `SU(N)` large-`N` convergence.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-- Vertices of the non-convex L-shaped simple polygon of scale `L > 0` (area `3 L²`). -/
def lShapeVert (L : ℝ) : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2 * L, 0)
  | ⟨2, _⟩ => (2 * L, L)
  | ⟨3, _⟩ => (L, L)
  | ⟨4, _⟩ => (L, 2 * L)
  | ⟨5, _⟩ => (0, 2 * L)

/-- Non-convex L-shaped simple polygon of arbitrary area `a > 0` as a `GenericPolygonalLoop`. -/
def lShapeLoop (a : ℝ) (ha : 0 < a) : GenericPolygonalLoop :=
  let L := Real.sqrt (a / 3)
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  { numVertices := 6
    numVertices_ge := by omega
    vertex := lShapeVert L
    seg_nondegenerate := fun k => by
      fin_cases k <;> intro h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
         simp [lShapeVert, finNext] at h1 h2; linarith)
    no_foldback := fun k => by
      fin_cases k <;>
        (intro u v h;
         dsimp only [u, v, finNext, finPrev] at h ⊢;
         simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, lShapeVert, sub2, cross2, dot2] at h ⊢;
         nlinarith)
    vertex_not_on_other_seg := fun v k h1 h2 => by
      rintro ⟨t, ht, hpt⟩
      have hx := congrArg Prod.fst hpt
      have hy := congrArg Prod.snd hpt
      fin_cases v <;> fin_cases k <;>
        first | exact absurd (by decide) h1 | exact absurd (by decide) h2 |
          (dsimp only [finNext] at hx hy;
           simp only [lShapeVert, segPos] at hx hy;
           nlinarith [ht.1, ht.2])
    transverse_intersections := fun i j h1 h2 h3 ⟨p, ⟨s, hs, hps⟩, ⟨t, ht, hpt⟩⟩ => by
      exfalso
      have hx := congrArg Prod.fst (hps.trans hpt.symm)
      have hy := congrArg Prod.snd (hps.trans hpt.symm)
      fin_cases i <;> fin_cases j <;>
        first | exact absurd (by decide) h1 | exact absurd (by decide) h2 |
          exact absurd (by decide) h3 |
          (dsimp only [finNext] at hx hy;
           simp only [lShapeVert, segPos] at hx hy;
           nlinarith [hs.1, hs.2, ht.1, ht.2])
    simple_crossings := fun i j k hij _ _ p ⟨s, hs, hps⟩ ⟨t, ht, hpt⟩ _ => by
      have hx := congrArg Prod.fst (hps.trans hpt.symm)
      have hy := congrArg Prod.snd (hps.trans hpt.symm)
      fin_cases i <;> fin_cases j <;>
        first | exact absurd (by decide) hij |
          (dsimp only [finNext] at hx hy;
           simp only [lShapeVert, segPos] at hx hy;
           nlinarith [hs.1, hs.2, ht.1, ht.2]) }

lemma lShapeLoop_not_crosses (a : ℝ) (ha : 0 < a) (i j : Fin 6) :
    ¬ (lShapeLoop a ha).Crosses i j := by
  rintro ⟨⟨h1, h2, h3⟩, p, ⟨s, hs, hps⟩, ⟨t, ht, hpt⟩⟩
  have hL : 0 < Real.sqrt (a / 3) := Real.sqrt_pos.mpr (by positivity)
  have hx := congrArg Prod.fst (hps.trans hpt.symm)
  have hy := congrArg Prod.snd (hps.trans hpt.symm)
  fin_cases i <;> fin_cases j <;>
    (dsimp only [lShapeLoop, GenericPolygonalLoop.nextIdx, finNext] at h1 h2 h3 hx hy;
     first
     | exact absurd (Fin.ext rfl) h1
     | exact absurd (Fin.ext rfl) h2
     | exact absurd (Fin.ext rfl) h3
     | (simp only [lShapeVert, segPos] at hx hy; nlinarith [hs.1, hs.2, ht.1, ht.2]))

lemma lShapeLoop_numSub (a : ℝ) (ha : 0 < a) (i : Fin 6) :
    (lShapeLoop a ha).numSub i = 1 := by
  unfold GenericPolygonalLoop.numSub
  rw [(lShapeLoop a ha).crossingParamsList_eq_nil i (lShapeLoop_not_crosses a ha i)]
  rfl

/-- Complete verification for the non-convex L-shaped polygon of arbitrary area `a > 0`:
`V = 6, E = 6, F = 2`, bounded face Lebesgue measure `a`, exact master field `exp(-a / 2)`,
and `U(N)`/`SU(N)` convergence. -/
theorem lShapeLoop_masterField (a : ℝ) (ha : 0 < a) :
    let γ := lShapeLoop a ha
    let G := γ.toStraightLineGraph
    let hconn := γ.toStraightLineGraph_isConnected
    let hne := γ.toStraightLineGraph_nonempty
    Fintype.card γ.Vertex = 6 ∧
    Fintype.card γ.Edge = 6 ∧
    Nat.card G.Face = 2 ∧
    (∃ f : G.Face, f ≠ G.outerFace hconn hne ∧
      G.faceShoelaceArea f = a ∧
      MeasureTheory.volume (G.faceRegion hconn hne f) = ENNReal.ofReal a) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-a / 2) ∧
    Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-a / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then γ.toPlanarMap.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-a / 2) : ℂ)) := by
  intro γ G hconn hne
  have hLsq : (Real.sqrt (a / 3)) ^ 2 = a / 3 := Real.sq_sqrt (by positivity)
  have hsub : ∀ i : Fin 6, γ.numSub i = 1 := lShapeLoop_numSub a ha
  -- Card of `V`, `E`, `F`.
  have hcardE : Fintype.card γ.Edge = 6 := by
    rw [show Fintype.card γ.Edge = ∑ i : Fin 6, Fintype.card (Fin (γ.numSub i)) from Fintype.card_sigma]
    simp only [Fintype.card_fin, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcardV : Fintype.card γ.Vertex = 6 := by
    have hcr_emp : γ.crossingPointsFinset = ∅ := by
      ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs,
        Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i j hcr; exact absurd hcr (lShapeLoop_not_crosses a ha i j)
    change Fintype.card ↥γ.allVerticesFinset = 6
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, hcr_emp, Finset.union_empty,
      Finset.card_image_of_injective _ γ.vertex_injective, Finset.card_univ]
    exact Fintype.card_fin 6
  have hcardF : Nat.card G.Face = 2 := by
    have heul := G.euler_formula hconn hne
    rw [hcardV, hcardE] at heul; omega
  -- Explicit 6-dart forward cycle `C` = `γ.canonicalWalk`.
  let e : Fin 6 → γ.Edge := fun i => ⟨i, ⟨0, Nat.succ_pos _⟩⟩
  let dF : Fin 6 → γ.Edge × Bool := fun i => (e i, true)
  let dB : Fin 6 → γ.Edge × Bool := fun i => (e i, false)
  have hφ_fwd : ∀ i : Fin 6, G.φ (dF i) = dF (finNext (by omega : 0 < 6) i) := fun i => by
    have hprev : γ.prevIdx (finNext (by omega : 0 < 6) i) = i := finPrev_finNext (by omega : 0 < 6) i
    have hd : dF i = (⟨γ.prevIdx (finNext (by omega : 0 < 6) i),
        ⟨γ.numSub (γ.prevIdx (finNext (by omega : 0 < 6) i)) - 1,
          Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) :=
      Prod.ext (Sigma.ext hprev.symm
        ((Fin.heq_ext_iff (by rw [hprev])).mpr (by rw [hprev]; change 0 = γ.numSub i - 1; rw [hsub i]))) rfl
    exact (congrArg G.φ hd).trans (γ.φ_original_vertex (finNext (by omega : 0 < 6) i)).1
  have hφ_bwd : ∀ i : Fin 6, G.φ (dB (finNext (by omega : 0 < 6) i)) = dB i := fun i => by
    have hprev : γ.prevIdx (finNext (by omega : 0 < 6) i) = i := finPrev_finNext (by omega : 0 < 6) i
    have hd : dB i = (⟨γ.prevIdx (finNext (by omega : 0 < 6) i),
        ⟨γ.numSub (γ.prevIdx (finNext (by omega : 0 < 6) i)) - 1,
          Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, false) :=
      Prod.ext (Sigma.ext hprev.symm
        ((Fin.heq_ext_iff (by rw [hprev])).mpr (by rw [hprev]; change 0 = γ.numSub i - 1; rw [hsub i]))) rfl
    exact ((γ.φ_original_vertex (finNext (by omega : 0 < 6) i)).2).trans hd.symm
  let C : List (γ.Edge × Bool) := [dF 0, dF 1, dF 2, dF 3, dF 4, dF 5]
  let Cout : List (γ.Edge × Bool) := [dB 5, dB 4, dB 3, dB 2, dB 1, dB 0]
  have hC_nd : C.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(0, 0, true), (1, 0, true), (2, 0, true), (3, 0, true), (4, 0, true),
        (5, 0, true)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have hCout_nd : Cout.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(5, 0, false), (4, 0, false), (3, 0, false), (2, 0, false), (1, 0, false),
        (0, 0, false)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have h50 : finNext (by omega : 0 < 6) 5 = 0 := Fin.ext rfl
  have horbC := permOrbitList_of_cycle G.φ (L := C) (by simp [C]) hC_nd (fun k hk => by
    simp only [C, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact hφ_fwd 0
    · exact hφ_fwd 1
    · exact hφ_fwd 2
    · exact hφ_fwd 3
    · exact hφ_fwd 4
    · change G.φ (dF 5) = dF 0; rw [← h50]; exact hφ_fwd 5)
  have horbOut := permOrbitList_of_cycle G.φ (L := Cout) (by simp [Cout]) hCout_nd (fun k hk => by
    simp only [Cout, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact hφ_bwd 4
    · exact hφ_bwd 3
    · exact hφ_bwd 2
    · exact hφ_bwd 1
    · exact hφ_bwd 0
    · change G.φ (dB 0) = dB 5; rw [← h50]; exact hφ_bwd 5)
  -- Exact vertex positions along each edge `e i`.
  have hpos_src : ∀ i : Fin 6, G.pos (G.src (e i)) = lShapeVert (Real.sqrt (a / 3)) i := fun i =>
    congrArg Subtype.val (γ.knotVertex_zero i)
  have hpos_tgt : ∀ i : Fin 6, G.pos (G.tgt (e i)) = lShapeVert (Real.sqrt (a / 3)) (finNext (by omega) i) := fun i => by
    have hlen : (γ.knotList i).length = γ.numSub i + 1 := γ.knotList_length i
    have h1 : γ.numSub i = 1 := hsub i
    have heq : γ.knotVertex i 1 (by omega) = γ.knotVertex i (γ.numSub i) (by omega) := by
      congr 1; exact h1.symm
    exact congrArg Subtype.val (heq.trans (γ.knotVertex_last i))
  -- Exact shoelace area of `f₀ = permOrbitMk G.φ (dF 0)` is `a > 0`, and of `fOut` is `-a ≤ 0`.
  let f₀ : G.Face := permOrbitMk G.φ (dF 0)
  let fOut : G.Face := permOrbitMk G.φ (dB 5)
  have hA₀ : G.faceShoelaceArea f₀ = a := by
    have horb : permOrbitList G.φ (dF 0) = C := horbC.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (dF 0), horb]
    simp only [shoelaceArea, C, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      dF, ↓reduceIte, hpos_src, hpos_tgt]
    dsimp only [finNext, lShapeVert, cross2]
    calc _ = 3 * (Real.sqrt (a / 3)) ^ 2 := by ring
      _ = a := by rw [hLsq]; ring
  have hAOut : G.faceShoelaceArea fOut = -a := by
    have horb : permOrbitList G.φ (dB 5) = Cout := horbOut.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (dB 5), horb]
    simp only [shoelaceArea, Cout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      dB, Bool.false_eq_true, ↓reduceIte, hpos_src, hpos_tgt]
    dsimp only [finNext, lShapeVert, cross2]
    calc _ = -(3 * (Real.sqrt (a / 3)) ^ 2) := by ring
      _ = -a := by rw [hLsq]; ring
  have hf₀_ne : f₀ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA₀.symm ▸ ha)
  have hfOut_eq : fOut = G.outerFace hconn hne :=
    G.face_eq_outerFace_of_area_le_zero hconn hne (hAOut.symm ▸ (neg_nonpos.mpr ha.le))
  -- `γ.canonicalWalk = C`.
  have hwalk_eq : γ.canonicalWalk = C := by
    have hseg : ∀ i : Fin 6, γ.segWalk i = [dF i] := fun i => by
      unfold GenericPolygonalLoop.segWalk
      have hfr : List.finRange (γ.numSub i) = [⟨0, Nat.succ_pos _⟩] := by
        apply List.ext_getElem
        · simp [hsub i]
        · intro k hk1 _; simp [hsub i] at hk1; subst hk1; apply Fin.ext; simp
      rw [hfr]; rfl
    change ((List.finRange 6).map (fun i : Fin 6 => γ.segWalk i)).flatten = C
    rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by decide]
    simp only [List.map_cons, List.map_nil, hseg, List.flatten_cons, List.flatten_nil,
      List.singleton_append, List.append_nil, C]
  -- Evaluate `γ.toPlanarMap.masterField γ.canonicalWalk` via Template 1 (`masterField_simpleLoop`).
  have hφ_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.φ = G.φ := G.toEmbeddedGraph_φ hconn hne
  have hMF : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-a / 2) := by
    rw [hwalk_eq]
    have h1 := PlanarPiecewiseC1Map.masterField_simpleLoop γ.toPlanarMap
      (C := C) (f₀ := G.faceToEmbedded hconn hne f₀)
      (fun heq => hf₀_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₀ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        exact (horbC.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        refine ⟨?_, ?_⟩
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₀
          rw [← G.faceToEmbedded_mk hconn hne d]
          exact congrArg (G.faceToEmbedded hconn hne) ((horbC.1 d).mpr hd)
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
            G.faceToEmbedded hconn hne (G.outerFace hconn hne)
          rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hfOut_eq]
          apply congrArg (G.faceToEmbedded hconn hne)
          refine (horbOut.1 (G.α d)).mpr ?_
          simp only [C, Cout, dF, dB, StraightLineGraph.α, List.mem_cons, List.not_mem_nil,
            or_false] at hd ⊢
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun U V d _ hUV => by rw [hφ_emb]; exact horbC.2.2 U V d hUV)
    rw [h1]
    have harea : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₀) = a := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (dF 0))) = a
      rw [G.faceToEmbedded_mk hconn hne (dF 0), G.toEmbeddedGraph_faceSignedArea hconn hne (dF 0), hA₀]
    rw [harea]
  have hgen := γ.genericPolygonalLoop_masterField_theorem
  refine ⟨hcardV, hcardE, hcardF,
    ⟨f₀, hf₀_ne, hA₀, (hgen.2.1 f₀ hf₀_ne).2.trans (by rw [hA₀])⟩,
    hMF, ?_, ?_⟩
  · simpa [hMF] using hgen.2.2.1.1
  · simpa [hMF] using hgen.2.2.1.2

/-- Concrete L-shaped simple polygon of area `3`: exact master-field limit `exp(-3 / 2)`. -/
theorem lShapeLoop_area_three :
    let γ := lShapeLoop 3 (by norm_num)
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-3 / 2) ∧
    Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-3 / 2) : ℂ)) := by
  have h := lShapeLoop_masterField 3 (by norm_num)
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
