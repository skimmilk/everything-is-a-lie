/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.C1ClosedCurve

/-!
# Universal Master-Field Formula for Zero-Crossing Simple Polygons

Proves `simplePolygon_masterField`: for EVERY zero-crossing `γ : GenericPolygonalLoop`
(regardless of vertex count or CCW/CW orientation):
- `|V| = γ.numVertices`, `|E| = γ.numVertices`, `|F| = 2`,
- `0 < |polyShoelaceArea γ.numVertices_pos γ.vertex|`,
- the unique bounded face has shoelace area and 2D Lebesgue measure equal to
  `|polyShoelaceArea γ.numVertices_pos γ.vertex|`,
- `γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|polyShoelaceArea γ.numVertices_pos γ.vertex| / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-- **Universal Simple-Polygon Master-Field Theorem (Both CCW and CW Orientations):**
for EVERY zero-crossing `γ : GenericPolygonalLoop` (`∀ i j, ¬ γ.Crosses i j`):
1. `|V| = γ.numVertices`, `|E| = γ.numVertices`, and `|F| = 2`,
2. `0 < |polyShoelaceArea γ.numVertices_pos γ.vertex|`,
3. the unique bounded face `f ≠ outerFace` has shoelace area and 2D Lebesgue measure equal to
   `|polyShoelaceArea γ.numVertices_pos γ.vertex|`,
4. `γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|polyShoelaceArea γ.numVertices_pos γ.vertex| / 2)`. -/
theorem simplePolygon_masterField (γ : GenericPolygonalLoop)
    (hsimple : ∀ i j : Fin γ.numVertices, ¬ γ.Crosses i j) :
    let G := γ.toStraightLineGraph
    let hconn := γ.toStraightLineGraph_isConnected
    let hne := γ.toStraightLineGraph_nonempty
    let A := RegularC1ClosedCurve.polyShoelaceArea γ.numVertices_pos γ.vertex
    Fintype.card γ.Vertex = γ.numVertices ∧
    Fintype.card γ.Edge = γ.numVertices ∧
    Nat.card G.Face = 2 ∧
    0 < |A| ∧
    (∃ f : G.Face, f ≠ G.outerFace hconn hne ∧
      G.faceShoelaceArea f = |A| ∧
      MeasureTheory.volume (G.faceRegion hconn hne f) = ENNReal.ofReal |A|) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|A| / 2) := by
  intro G hconn hne A
  have hm_pos : 0 < γ.numVertices := γ.numVertices_pos
  have hsub : ∀ i : Fin γ.numVertices, γ.numSub i = 1 := fun i => by
    unfold GenericPolygonalLoop.numSub
    rw [γ.crossingParamsList_eq_nil i (hsimple i)]; rfl
  have hcardE : Fintype.card γ.Edge = γ.numVertices := by
    rw [show Fintype.card γ.Edge = ∑ i : Fin γ.numVertices, Fintype.card (Fin (γ.numSub i)) from
      Fintype.card_sigma]
    simp only [Fintype.card_fin, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcardV : Fintype.card γ.Vertex = γ.numVertices := by
    have hcr_emp : γ.crossingPointsFinset = ∅ := by
      ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs,
        Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i j hcr; exact absurd hcr (hsimple i j)
    change Fintype.card ↥γ.allVerticesFinset = γ.numVertices
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, hcr_emp, Finset.union_empty,
      Finset.card_image_of_injective _ γ.vertex_injective, Finset.card_univ, Fintype.card_fin]
  have hcardF : Nat.card G.Face = 2 := by
    have heul := G.euler_formula hconn hne
    rw [hcardV, hcardE] at heul; omega
  let e : Fin γ.numVertices → γ.Edge := fun i => ⟨i, ⟨0, Nat.succ_pos _⟩⟩
  let dF : Fin γ.numVertices → γ.Edge × Bool := fun i => (e i, true)
  let dB : Fin γ.numVertices → γ.Edge × Bool := fun i => (e i, false)
  have hφ_fwd : ∀ i : Fin γ.numVertices, G.φ (dF i) = dF (γ.nextIdx i) := fun i => by
    have hprev : γ.prevIdx (γ.nextIdx i) = i := finPrev_finNext hm_pos i
    have hd : dF i = (⟨γ.prevIdx (γ.nextIdx i),
        ⟨γ.numSub (γ.prevIdx (γ.nextIdx i)) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) :=
      Prod.ext (Sigma.ext hprev.symm
        ((Fin.heq_ext_iff (by rw [hprev])).mpr (by rw [hprev]; change 0 = γ.numSub i - 1; rw [hsub i]))) rfl
    exact (congrArg G.φ hd).trans (γ.φ_original_vertex (γ.nextIdx i)).1
  have hφ_bwd : ∀ i : Fin γ.numVertices, G.φ (dB (γ.nextIdx i)) = dB i := fun i => by
    have hprev : γ.prevIdx (γ.nextIdx i) = i := finPrev_finNext hm_pos i
    have hd : dB i = (⟨γ.prevIdx (γ.nextIdx i),
        ⟨γ.numSub (γ.prevIdx (γ.nextIdx i)) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, false) :=
      Prod.ext (Sigma.ext hprev.symm
        ((Fin.heq_ext_iff (by rw [hprev])).mpr (by rw [hprev]; change 0 = γ.numSub i - 1; rw [hsub i]))) rfl
    exact ((γ.φ_original_vertex (γ.nextIdx i)).2).trans hd.symm
  let C : List (γ.Edge × Bool) := (List.finRange γ.numVertices).map dF
  let Cout : List (γ.Edge × Bool) := ((List.finRange γ.numVertices).map dB).reverse
  have hC_len : C.length = γ.numVertices := by simp [C]
  have hCout_len : Cout.length = γ.numVertices := by simp [Cout]
  have hC_ne : C ≠ [] := by intro h; have := congrArg List.length h; rw [hC_len] at this; simp at this; omega
  have hCout_ne : Cout ≠ [] := by intro h; have := congrArg List.length h; rw [hCout_len] at this; simp at this; omega
  have hC_nd : C.Nodup :=
    (List.nodup_finRange _).map fun i j hij => congrArg (fun d : γ.Edge × Bool => d.1.1) hij
  have hCout_nd : Cout.Nodup :=
    List.nodup_reverse.mpr ((List.nodup_finRange _).map fun i j hij =>
      congrArg (fun d : γ.Edge × Bool => d.1.1) hij)
  have hC_get : ∀ (k : ℕ) (hk : k < C.length), C[k]'hk = dF ⟨k, by omega⟩ := fun k hk => by
    simp [C]
  have hCout_get : ∀ (k : ℕ) (hk : k < Cout.length),
      Cout[k]'hk = dB ⟨γ.numVertices - 1 - k, by omega⟩ := fun k hk => by
    simp only [Cout, List.getElem_reverse, List.length_map, List.length_finRange,
      List.getElem_map, List.getElem_finRange]
    rfl
  have horbC := permOrbitList_of_cycle G.φ hC_ne hC_nd (fun k hk => by
    rw [hC_get k hk, hC_get ((k + 1) % C.length) (Nat.mod_lt _ (by omega)), hφ_fwd]
    congr 1; apply Fin.ext; dsimp only [GenericPolygonalLoop.nextIdx, finNext]; rw [hC_len])
  have horbOut := permOrbitList_of_cycle G.φ hCout_ne hCout_nd (fun k hk => by
    rw [hCout_get k hk, hCout_get ((k + 1) % Cout.length) (Nat.mod_lt _ (by omega))]
    have hk' : k < γ.numVertices := by omega
    by_cases hlast : k + 1 = γ.numVertices
    · have hmod : (k + 1) % Cout.length = 0 := by rw [hCout_len, hlast, Nat.mod_self]
      have hidx1 : (⟨γ.numVertices - 1 - k, by omega⟩ : Fin γ.numVertices) =
          γ.nextIdx ⟨γ.numVertices - 1 - (k + 1) % Cout.length, by omega⟩ := by
        apply Fin.ext; dsimp only [GenericPolygonalLoop.nextIdx, finNext]
        rw [hmod, Nat.sub_zero, show γ.numVertices - 1 + 1 = γ.numVertices by omega, Nat.mod_self]
        omega
      rw [hidx1, hφ_bwd]
    · have hmod : (k + 1) % Cout.length = k + 1 := by
        rw [hCout_len]; exact Nat.mod_eq_of_lt (by omega)
      have hidx1 : (⟨γ.numVertices - 1 - k, by omega⟩ : Fin γ.numVertices) =
          γ.nextIdx ⟨γ.numVertices - 1 - (k + 1) % Cout.length, by omega⟩ := by
        apply Fin.ext; dsimp only [GenericPolygonalLoop.nextIdx, finNext]
        rw [hmod, show γ.numVertices - 1 - (k + 1) + 1 = γ.numVertices - 1 - k by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hidx1, hφ_bwd])
  have hpos_src : ∀ i : Fin γ.numVertices, G.pos (G.src (e i)) = γ.vertex i := fun i =>
    congrArg Subtype.val (γ.knotVertex_zero i)
  have hpos_tgt : ∀ i : Fin γ.numVertices, G.pos (G.tgt (e i)) = γ.vertex (γ.nextIdx i) := fun i => by
    have h1 : γ.numSub i = 1 := hsub i
    have heq : γ.knotVertex i 1 (by rw [γ.knotList_length]; omega) =
        γ.knotVertex i (γ.numSub i) (by rw [γ.knotList_length]; omega) := by congr 1; exact h1.symm
    exact congrArg Subtype.val (heq.trans (γ.knotVertex_last i))
  let d0F : γ.Edge × Bool := C[0]'(by omega)
  let d0B : γ.Edge × Bool := Cout[0]'(by omega)
  let fF : G.Face := permOrbitMk G.φ d0F
  let fB : G.Face := permOrbitMk G.φ d0B
  have hsum_finRange : ∀ {m : ℕ} (f : Fin m → ℝ), ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
    intro m f; rw [Fin.sum_univ_def]
  have hAF : G.faceShoelaceArea fF = A := by
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList d0F, horbC.2.1]
    unfold shoelaceArea A RegularC1ClosedCurve.polyShoelaceArea
    congr 1
    simp only [C, List.map_map, hsum_finRange]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_def, StraightLineGraph.dartSeg, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, dF, ↓reduceIte, hpos_src, hpos_tgt,
      GenericPolygonalLoop.nextIdx]
  have hAB : G.faceShoelaceArea fB = -A := by
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList d0B, horbOut.2.1]
    unfold shoelaceArea A RegularC1ClosedCurve.polyShoelaceArea
    rw [show Cout = ((List.finRange γ.numVertices).map dB).reverse from rfl,
      List.map_reverse, List.map_reverse, List.sum_reverse, List.map_map, List.map_map,
      hsum_finRange]
    have hneg : ∑ i : Fin γ.numVertices, cross2 (G.dartSeg (dB i)).1 (G.dartSeg (dB i)).2 =
        -∑ i : Fin γ.numVertices, cross2 (γ.vertex i) (γ.vertex (finNext hm_pos i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [StraightLineGraph.dartSeg, StraightLineGraph.dartVertex,
        StraightLineGraph.dartTarget, dB, Bool.false_eq_true, ↓reduceIte, hpos_src, hpos_tgt,
        GenericPolygonalLoop.nextIdx]
      exact cross2_anticomm _ _
    dsimp only [Function.comp_def]; rw [hneg]; ring
  have hwalk_eq : γ.canonicalWalk = C := by
    have hseg : ∀ i : Fin γ.numVertices, γ.segWalk i = [dF i] := fun i => by
      unfold GenericPolygonalLoop.segWalk
      have hfr : List.finRange (γ.numSub i) = [⟨0, Nat.succ_pos _⟩] := by
        apply List.ext_getElem
        · simp [hsub i]
        · intro k hk1 _; simp [hsub i] at hk1; subst hk1; apply Fin.ext; simp
      rw [hfr]; rfl
    change ((List.finRange γ.numVertices).map γ.segWalk).flatten = (List.finRange γ.numVertices).map dF
    rw [List.map_congr_left (fun i _ => hseg i)]
    have hflat : ∀ (L : List (Fin γ.numVertices)), (L.map fun i => [dF i]).flatten = L.map dF := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
    exact hflat _
  have hrev_eq : Cout.reverse.map G.α = C := by
    simp only [Cout, C, List.reverse_reverse, List.map_map]
    exact List.map_congr_left fun i _ => rfl
  have hα_C : ∀ d ∈ C, G.α d ∈ Cout := fun d hd => by
    rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have hα_Cout : ∀ d ∈ Cout, G.α d ∈ C := fun d hd => by
    rcases List.mem_map.mp (List.mem_reverse.mp hd) with ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hf_ne : fF ≠ fB := by
    intro heq
    have hmem : d0B ∈ C := (horbC.1 d0B).mp heq.symm
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    have hbool := congrArg Prod.snd hi
    have hd0B_snd : d0B.2 = false := by
      change (Cout[0]'(by omega)).2 = false; rw [hCout_get 0 (by omega)]
    simp [dF, hd0B_snd] at hbool
  have hA_ne : A ≠ 0 := by
    intro h0
    have h1 : fF = G.outerFace hconn hne :=
      G.face_eq_outerFace_of_area_le_zero hconn hne (by linarith [hAF])
    have h2 : fB = G.outerFace hconn hne :=
      G.face_eq_outerFace_of_area_le_zero hconn hne (by linarith [hAB])
    exact hf_ne (h1.trans h2.symm)
  have hφ_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.φ = G.φ := G.toEmbeddedGraph_φ hconn hne
  have hα_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.α = G.α := rfl
  have hgen := γ.genericPolygonalLoop_masterField_theorem
  rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
  · have hfB_ne : fB ≠ G.outerFace hconn hne :=
      G.face_ne_outerFace_of_area_pos hconn hne (by linarith [hAB])
    have hfF_eq : fF = G.outerFace hconn hne :=
      G.face_eq_outerFace_of_area_le_zero hconn hne (by linarith [hAF])
    have hMF_C : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|A| / 2) := by
      obtain ⟨i₀, hi₀, hAi₀⟩ := PlanarPiecewiseC1Map.exists_peeledIndex γ.toPlanarMap
        (f := G.faceToEmbedded hconn hne fB)
        (fun heq => hfB_ne ((G.faceToEmbedded hconn hne).injective heq))
      have hm_Cout : γ.toPlanarMap.toCombinatorialPlanarMap.peeledAnchorDart i₀ ∈ Cout :=
        PlanarPiecewiseC1Map.peeledAnchorDart_mem_of_face_eq γ.toPlanarMap (fun d hd => by
          rw [hi₀] at hd
          change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne fB at hd
          rw [← G.faceToEmbedded_mk hconn hne d] at hd
          exact (horbOut.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      have hw_Cout : PlanarPiecewiseC1Map.dartListWord γ.toPlanarMap Cout = [(i₀, true)] := by
        have h := PlanarPiecewiseC1Map.dartListWord_outerChain_hit γ.toPlanarMap (R := []) hm_Cout
          (fun d hd hne' => PlanarPiecewiseC1Map.dartListWord_eq_nil_of_outerChain_other γ.toPlanarMap
            (by rw [hi₀]; change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne fB
                rw [← G.faceToEmbedded_mk hconn hne d]; exact congrArg _ ((horbOut.1 d).mpr hd))
            (by change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
                  G.faceToEmbedded hconn hne (G.outerFace hconn hne)
                rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hfF_eq]
                exact congrArg _ ((horbC.1 (G.α d)).mpr (hα_Cout d hd))) hne')
          (fun U V hUV => by simpa [hφ_emb] using horbOut.2.2 U V _ hUV)
        simpa [PlanarPiecewiseC1Map.dartListWord_nil, wordInv] using h
      rw [hwalk_eq, ← hrev_eq, ← hα_emb, PlanarPiecewiseC1Map.masterField_eq_levy,
        PlanarPiecewiseC1Map.dartListWord_revWalk, hw_Cout]
      have hinv : wordInv ([(i₀, true)] : FaceWord _) = [(i₀, false)] := rfl
      rw [hinv]
      have hstep := levyMasterField_insert_fresh i₀ false [] [] γ.toPlanarMap.toPlanarGraph.area (by simp)
      simp only [List.nil_append, List.append_nil, levyMasterField_nil, mul_one] at hstep
      rw [hstep, hAi₀]
      have harea : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea
          (G.faceToEmbedded hconn hne fB) = |A| := by
        change (G.toEmbeddedGraph hconn hne).faceSignedArea
          (G.faceToEmbedded hconn hne (permOrbitMk G.φ d0B)) = |A|
        rw [G.faceToEmbedded_mk hconn hne d0B, G.toEmbeddedGraph_faceSignedArea hconn hne d0B,
          hAB, abs_of_neg hA_neg]
      rw [harea]
    refine ⟨hcardV, hcardE, hcardF, abs_pos.mpr hA_ne,
      ⟨fB, hfB_ne, by rw [hAB, abs_of_neg hA_neg],
        (hgen.2.1 fB hfB_ne).2.trans (by rw [hAB, abs_of_neg hA_neg])⟩,
      hMF_C⟩
  · have hfF_ne : fF ≠ G.outerFace hconn hne :=
      G.face_ne_outerFace_of_area_pos hconn hne (hAF.symm ▸ hA_pos)
    have hfB_eq : fB = G.outerFace hconn hne :=
      G.face_eq_outerFace_of_area_le_zero hconn hne (by linarith [hAB])
    have hMF_C : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|A| / 2) := by
      rw [hwalk_eq]
      have h1 := PlanarPiecewiseC1Map.masterField_simpleLoop γ.toPlanarMap
        (C := C) (f₀ := G.faceToEmbedded hconn hne fF)
        (fun heq => hfF_ne ((G.faceToEmbedded hconn hne).injective heq))
        (fun d hd => by
          change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne fF at hd
          rw [← G.faceToEmbedded_mk hconn hne d] at hd
          exact (horbC.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
        (fun d hd => by
          refine ⟨?_, ?_⟩
          · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne fF
            rw [← G.faceToEmbedded_mk hconn hne d]
            exact congrArg (G.faceToEmbedded hconn hne) ((horbC.1 d).mpr hd)
          · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
              G.faceToEmbedded hconn hne (G.outerFace hconn hne)
            rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hfB_eq]
            exact congrArg (G.faceToEmbedded hconn hne) ((horbOut.1 (G.α d)).mpr (hα_C d hd)))
        (fun U V d _ hUV => by rw [hφ_emb]; exact horbC.2.2 U V d hUV)
      have harea : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea
          (G.faceToEmbedded hconn hne fF) = |A| := by
        change (G.toEmbeddedGraph hconn hne).faceSignedArea
          (G.faceToEmbedded hconn hne (permOrbitMk G.φ d0F)) = |A|
        rw [G.faceToEmbedded_mk hconn hne d0F, G.toEmbeddedGraph_faceSignedArea hconn hne d0F,
          hAF, abs_of_pos hA_pos]
      rw [h1, harea]
    refine ⟨hcardV, hcardE, hcardF, abs_pos.mpr hA_ne,
      ⟨fF, hfF_ne, by rw [hAF, abs_of_pos hA_pos],
        (hgen.2.1 fF hfF_ne).2.trans (by rw [hAF, abs_of_pos hA_pos])⟩,
      hMF_C⟩

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
