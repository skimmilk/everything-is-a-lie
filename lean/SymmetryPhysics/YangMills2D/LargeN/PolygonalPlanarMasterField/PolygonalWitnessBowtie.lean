/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Polygonal Master-Field Witness: Self-Crossing Bowtie / Figure-Eight Polygon

Instantiates the automatic `GenericPolygonalLoop` pipeline (zero hand-supplied planar map,
rotation system, planarity proof, or face areas) on a self-crossing polygonal figure-eight /
bowtie with four sharp corners, a single transverse crossing at `(0, 0)`, and arbitrary bounded
lobe areas `a, b > 0` (`r = √a, s = √b`):

- `V = 5`, `E = 6`, `F = 3` (`5 - 6 + 3 = 2`),
- exact positive 2D Lebesgue `FaceEnclosure`s of areas `a` and `b` matching the two bounded
  connected components of `ℝ² \ im(γ)`,
- exact master-field value `Real.exp (-(a + b) / 2)`,
- `U(N)` and `SU(N)` large-`N` convergence.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-- Vertices of the self-crossing bowtie polygon with lobe half-heights `r = √a`, `s = √b`. -/
def bowtieVert (r s : ℝ) : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (r, -r)
  | ⟨1, _⟩ => (r, r)
  | ⟨2, _⟩ => (-s, -s)
  | ⟨3, _⟩ => (-s, s)

/-- Self-crossing polygonal bowtie / figure-eight with arbitrary bounded lobe areas `a, b > 0`. -/
def bowtieLoop (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : GenericPolygonalLoop :=
  let r := Real.sqrt a
  let s := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  { numVertices := 4
    numVertices_ge := by omega
    vertex := bowtieVert r s
    seg_nondegenerate := fun k => by
      fin_cases k <;> intro h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
         simp [bowtieVert, finNext] at h1 h2; linarith)
    no_foldback := fun k => by
      fin_cases k <;>
        (intro u v h; dsimp only [u, v, finNext, finPrev] at h ⊢;
         simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, bowtieVert, sub2, cross2, dot2] at h ⊢;
         nlinarith)
    vertex_not_on_other_seg := fun v k h1 h2 => by
      rintro ⟨t, ht, hpt⟩
      have hx := congrArg Prod.fst hpt
      have hy := congrArg Prod.snd hpt
      fin_cases v <;> fin_cases k <;>
        first | exact absurd (by decide) h1 | exact absurd (by decide) h2 |
          (dsimp only [finNext] at hx hy;
           simp only [bowtieVert, segPos] at hx hy;
           nlinarith [ht.1, ht.2])
    transverse_intersections := fun i j h1 h2 h3 ⟨p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩ => by
      have hx := congrArg Prod.fst (hpu.trans hpv.symm)
      have hy := congrArg Prod.snd (hpu.trans hpv.symm)
      fin_cases i <;> fin_cases j <;>
        first | exact absurd (by decide) h1 | exact absurd (by decide) h2 |
          exact absurd (by decide) h3 |
          (dsimp only [finNext] at hx hy ⊢;
           simp only [bowtieVert, segPos, sub2, cross2] at hx hy ⊢;
           nlinarith [hu.1, hu.2, hv.1, hv.2])
    simple_crossings := fun i j k hij hjk hik p ⟨u, hu, hpu⟩ ⟨v, hv, hpv⟩ ⟨w, hw, hpw⟩ => by
      have hdisj0 : ∀ m : Fin 4, m ≠ 0 →
          ¬ (p ∈ openSeg (bowtieVert r s 0) (bowtieVert r s 1) ∧
             p ∈ openSeg (bowtieVert r s m) (bowtieVert r s (finNext (by omega) m))) := by
        intro m hm ⟨⟨t1, ht1, hp1⟩, ⟨t2, ht2, hp2⟩⟩
        have hx := congrArg Prod.fst (hp1.trans hp2.symm)
        fin_cases m <;>
          first | exact absurd (by decide) hm |
            (dsimp only [finNext] at hx;
             simp only [bowtieVert, segPos] at hx;
             nlinarith [ht1.1, ht1.2, ht2.1, ht2.2])
      have hdisj2 : ∀ m : Fin 4, m ≠ 2 →
          ¬ (p ∈ openSeg (bowtieVert r s 2) (bowtieVert r s 3) ∧
             p ∈ openSeg (bowtieVert r s m) (bowtieVert r s (finNext (by omega) m))) := by
        intro m hm ⟨⟨t1, ht1, hp1⟩, ⟨t2, ht2, hp2⟩⟩
        have hx := congrArg Prod.fst (hp1.trans hp2.symm)
        fin_cases m <;>
          first | exact absurd (by decide) hm |
            (dsimp only [finNext] at hx;
             simp only [bowtieVert, segPos] at hx;
             nlinarith [ht1.1, ht1.2, ht2.1, ht2.2])
      have hpi : p ∈ openSeg (bowtieVert r s i) (bowtieVert r s (finNext (by omega) i)) := ⟨u, hu, hpu⟩
      have hpj : p ∈ openSeg (bowtieVert r s j) (bowtieVert r s (finNext (by omega) j)) := ⟨v, hv, hpv⟩
      have hpk : p ∈ openSeg (bowtieVert r s k) (bowtieVert r s (finNext (by omega) k)) := ⟨w, hw, hpw⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik
      all_goals first
        | exact hdisj0 _ (by decide) ⟨hpi, hpj⟩
        | exact hdisj0 _ (by decide) ⟨hpj, hpi⟩
        | exact hdisj0 _ (by decide) ⟨hpk, hpi⟩
        | exact hdisj2 _ (by decide) ⟨hpi, hpj⟩
        | exact hdisj2 _ (by decide) ⟨hpj, hpi⟩
        | exact hdisj2 _ (by decide) ⟨hpk, hpi⟩ }

lemma bowtieLoop_crosses_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i j : Fin 4) :
    (bowtieLoop a b ha hb).Crosses i j ↔ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  let r := Real.sqrt a
  let s := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hrs : 0 < r + s := by linarith
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩
    have hx := congrArg Prod.fst (hpu.trans hpv.symm)
    have hy := congrArg Prod.snd (hpu.trans hpv.symm)
    fin_cases i <;> fin_cases j <;>
      (dsimp only [bowtieLoop, GenericPolygonalLoop.nextIdx, finNext] at h1 h2 h3 hx hy;
       first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
         exact absurd (Fin.ext rfl) h3 |
         exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
         (simp only [bowtieVert, segPos] at hx hy; nlinarith [hu.1, hu.2, hv.1, hv.2]))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨by intro h; exact absurd (congrArg Fin.val h) (by decide),
        by intro h; exact absurd (congrArg Fin.val h) (by dsimp [bowtieLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
        by intro h; exact absurd (congrArg Fin.val h) (by dsimp [bowtieLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩,
        (0, 0),
        ⟨r / (r + s), ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩, ?_⟩,
        ⟨s / (r + s), ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩, ?_⟩⟩
      · ext
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
      · ext
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
    · refine ⟨⟨by intro h; exact absurd (congrArg Fin.val h) (by decide),
        by intro h; exact absurd (congrArg Fin.val h) (by dsimp [bowtieLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
        by intro h; exact absurd (congrArg Fin.val h) (by dsimp [bowtieLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩,
        (0, 0),
        ⟨s / (r + s), ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩, ?_⟩,
        ⟨r / (r + s), ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩, ?_⟩⟩
      · ext
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
      · ext
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring

/-- Complete verification for the self-crossing polygonal bowtie / figure-eight of arbitrary
lobe areas `a, b > 0`: `V = 5, E = 6, F = 3`, bounded face Lebesgue measures `a` and `b`,
exact master field `exp(-(a + b) / 2)`, and `U(N)`/`SU(N)` convergence. -/
theorem bowtieLoop_masterField (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let γ := bowtieLoop a b ha hb
    let G := γ.toStraightLineGraph
    let hconn := γ.toStraightLineGraph_isConnected
    let hne := γ.toStraightLineGraph_nonempty
    Fintype.card γ.Vertex = 5 ∧
    Fintype.card γ.Edge = 6 ∧
    Nat.card G.Face = 3 ∧
    (∃ f₁ f₂ : G.Face, f₁ ≠ G.outerFace hconn hne ∧ f₂ ≠ G.outerFace hconn hne ∧ f₁ ≠ f₂ ∧
      G.faceShoelaceArea f₁ = a ∧ G.faceShoelaceArea f₂ = b ∧
      MeasureTheory.volume (G.faceRegion hconn hne f₁) = ENNReal.ofReal a ∧
      MeasureTheory.volume (G.faceRegion hconn hne f₂) = ENNReal.ofReal b) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(a + b) / 2) ∧
    Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-(a + b) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then γ.toPlanarMap.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-(a + b) / 2) : ℂ)) := by
  intro γ G hconn hne
  let r := Real.sqrt a
  let s := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hrs : 0 < r + s := by linarith
  have hrsq : r ^ 2 = a := Real.sq_sqrt ha.le
  have hssq : s ^ 2 = b := Real.sq_sqrt hb.le
  have hcr13 : γ.Crosses (1 : Fin 4) (3 : Fin 4) :=
    (bowtieLoop_crosses_iff a b ha hb 1 3).mpr (Or.inl ⟨rfl, rfl⟩)
  have hcr31 : γ.Crosses (3 : Fin 4) (1 : Fin 4) :=
    (bowtieLoop_crosses_iff a b ha hb 3 1).mpr (Or.inr ⟨rfl, rfl⟩)
  have ht13 : γ.crossingParam (1 : Fin 4) (3 : Fin 4) = r / (r + s) :=
    γ.crossingParam_eq_of_segPos (1 : Fin 4) (3 : Fin 4) hcr13
      (s := r / (r + s)) (t := s / (r + s))
      ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩ (by
        ext
        · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring)
  have ht31 : γ.crossingParam (3 : Fin 4) (1 : Fin 4) = s / (r + s) :=
    γ.crossingParam_eq_of_segPos (3 : Fin 4) (1 : Fin 4) hcr31
      (s := s / (r + s)) (t := r / (r + s))
      ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hrs).mpr (by linarith)⟩ (by
        ext
        · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring
        · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
          dsimp only [r, s]; field_simp [hrs.ne']; ring)
  have hcpt13 : γ.crossingPoint (1 : Fin 4) (3 : Fin 4) = (0, 0) := by
    unfold GenericPolygonalLoop.crossingPoint; rw [ht13]
    ext
    · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
      dsimp only [r, s]; field_simp [hrs.ne']; ring
    · simp only [γ, bowtieLoop, bowtieVert, GenericPolygonalLoop.nextIdx, finNext, segPos]
      dsimp only [r, s]; field_simp [hrs.ne']; ring
  have hcpt31 : γ.crossingPoint (3 : Fin 4) (1 : Fin 4) = (0, 0) :=
    (γ.crossing_spec hcr13).2.2.1.symm.trans hcpt13
  -- Crossing lists and `numSub` on each of the 4 segments.
  have hlist0 : γ.crossingParamsList (0 : Fin 4) = [] :=
    γ.crossingParamsList_eq_nil (0 : Fin 4) (fun j h => by
      have := (bowtieLoop_crosses_iff a b ha hb 0 j).mp h; simp at this)
  have hlist1 : γ.crossingParamsList (1 : Fin 4) = [r / (r + s)] :=
    γ.crossingParamsList_eq_singleton (1 : Fin 4) (3 : Fin 4) hcr13 ht13 (fun k hk => by
      have := (bowtieLoop_crosses_iff a b ha hb 1 k).mp hk; rcases this with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide))
  have hlist2 : γ.crossingParamsList (2 : Fin 4) = [] :=
    γ.crossingParamsList_eq_nil (2 : Fin 4) (fun j h => by
      have := (bowtieLoop_crosses_iff a b ha hb 2 j).mp h; simp at this)
  have hlist3 : γ.crossingParamsList (3 : Fin 4) = [s / (r + s)] :=
    γ.crossingParamsList_eq_singleton (3 : Fin 4) (1 : Fin 4) hcr31 ht31 (fun k hk => by
      have := (bowtieLoop_crosses_iff a b ha hb 3 k).mp hk; rcases this with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · rfl)
  have hsub0 : γ.numSub (0 : Fin 4) = 1 := by unfold GenericPolygonalLoop.numSub; rw [hlist0]; rfl
  have hsub1 : γ.numSub (1 : Fin 4) = 2 := by unfold GenericPolygonalLoop.numSub; rw [hlist1]; rfl
  have hsub2 : γ.numSub (2 : Fin 4) = 1 := by unfold GenericPolygonalLoop.numSub; rw [hlist2]; rfl
  have hsub3 : γ.numSub (3 : Fin 4) = 2 := by unfold GenericPolygonalLoop.numSub; rw [hlist3]; rfl
  -- Counts `V = 5, E = 6, F = 3`.
  have hcardE : Fintype.card γ.Edge = 6 := by
    rw [show Fintype.card γ.Edge = ∑ i : Fin 4, Fintype.card (Fin (γ.numSub i)) from Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [show (∑ i : Fin 4, γ.numSub i) = γ.numSub (0 : Fin 4) + γ.numSub (1 : Fin 4) +
        γ.numSub (2 : Fin 4) + γ.numSub (3 : Fin 4) from Fin.sum_univ_four _,
      hsub0, hsub1, hsub2, hsub3]
  have hcr_fin : γ.crossingPointsFinset = {(0, 0)} := by
    ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨i, j, hcr, rfl⟩
      rcases (bowtieLoop_crosses_iff a b ha hb i j).mp hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcpt13
      · exact hcpt31
    · rintro rfl; exact ⟨(1 : Fin 4), (3 : Fin 4), hcr13, hcpt13⟩
  have h0_not_orig : ((0 : ℝ), (0 : ℝ)) ∉ Finset.univ.image γ.vertex := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk; have hx := congrArg Prod.fst hk
    fin_cases k <;> (dsimp only [γ, bowtieLoop, bowtieVert] at hx; linarith)
  have hcardV : Fintype.card γ.Vertex = 5 := by
    change Fintype.card ↥γ.allVerticesFinset = 5
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, hcr_fin,
      Finset.union_singleton, Finset.card_insert_of_notMem h0_not_orig,
      Finset.card_image_of_injective _ γ.vertex_injective, Finset.card_univ, Fintype.card_fin]
    rfl
  have hcardF : Nat.card G.Face = 3 := by
    have heul := G.euler_formula hconn hne
    rw [hcardV, hcardE] at heul; omega
  -- Explicit 6 edges and vertex positions.
  let e00 : γ.Edge := ⟨(0 : Fin 4), ⟨0, by rw [hsub0]; omega⟩⟩
  let e10 : γ.Edge := ⟨(1 : Fin 4), ⟨0, by rw [hsub1]; omega⟩⟩
  let e11 : γ.Edge := ⟨(1 : Fin 4), ⟨1, by rw [hsub1]; omega⟩⟩
  let e20 : γ.Edge := ⟨(2 : Fin 4), ⟨0, by rw [hsub2]; omega⟩⟩
  let e30 : γ.Edge := ⟨(3 : Fin 4), ⟨0, by rw [hsub3]; omega⟩⟩
  let e31 : γ.Edge := ⟨(3 : Fin 4), ⟨1, by rw [hsub3]; omega⟩⟩
  have hpos_e00 : G.pos (G.src e00) = (r, -r) ∧ G.pos (G.tgt e00) = (r, r) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (0 : Fin 4)), ?_⟩
    have hlen : (γ.knotList (0 : Fin 4)).length = γ.numSub (0 : Fin 4) + 1 := γ.knotList_length (0 : Fin 4)
    have heq : γ.knotVertex (0 : Fin 4) 1 (by omega) = γ.knotVertex (0 : Fin 4) (γ.numSub (0 : Fin 4)) (by omega) := by
      congr 1; exact hsub0.symm
    exact congrArg Subtype.val (heq.trans (γ.knotVertex_last (0 : Fin 4)))
  have hpos_e10 : G.pos (G.src e10) = (r, r) ∧ G.pos (G.tgt e10) = (0, 0) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (1 : Fin 4)), ?_⟩
    change segPos _ _ ((γ.knotList (1 : Fin 4))[1]'_) = (0, 0)
    have hk1 : (γ.knotList (1 : Fin 4))[1]'(by have := γ.knotList_length (1 : Fin 4); omega) = r / (r + s) := by
      simp [GenericPolygonalLoop.knotList, hlist1]
    rw [hk1, ← ht13]; exact hcpt13
  have hpos_e11 : G.pos (G.src e11) = (0, 0) ∧ G.pos (G.tgt e11) = (-s, -s) := by
    refine ⟨hpos_e10.2, ?_⟩
    have hlen : (γ.knotList (1 : Fin 4)).length = γ.numSub (1 : Fin 4) + 1 := γ.knotList_length (1 : Fin 4)
    have heq : γ.knotVertex (1 : Fin 4) 2 (by omega) = γ.knotVertex (1 : Fin 4) (γ.numSub (1 : Fin 4)) (by omega) := by
      congr 1; exact hsub1.symm
    exact congrArg Subtype.val (heq.trans (γ.knotVertex_last (1 : Fin 4)))
  have hpos_e20 : G.pos (G.src e20) = (-s, -s) ∧ G.pos (G.tgt e20) = (-s, s) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (2 : Fin 4)), ?_⟩
    have hlen : (γ.knotList (2 : Fin 4)).length = γ.numSub (2 : Fin 4) + 1 := γ.knotList_length (2 : Fin 4)
    have heq : γ.knotVertex (2 : Fin 4) 1 (by omega) = γ.knotVertex (2 : Fin 4) (γ.numSub (2 : Fin 4)) (by omega) := by
      congr 1; exact hsub2.symm
    exact congrArg Subtype.val (heq.trans (γ.knotVertex_last (2 : Fin 4)))
  have hpos_e30 : G.pos (G.src e30) = (-s, s) ∧ G.pos (G.tgt e30) = (0, 0) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (3 : Fin 4)), ?_⟩
    change segPos _ _ ((γ.knotList (3 : Fin 4))[1]'_) = (0, 0)
    have hk1 : (γ.knotList (3 : Fin 4))[1]'(by have := γ.knotList_length (3 : Fin 4); omega) = s / (r + s) := by
      simp [GenericPolygonalLoop.knotList, hlist3]
    rw [hk1, ← ht31]; exact hcpt31
  have hpos_e31 : G.pos (G.src e31) = (0, 0) ∧ G.pos (G.tgt e31) = (r, -r) := by
    refine ⟨hpos_e30.2, ?_⟩
    have hlen : (γ.knotList (3 : Fin 4)).length = γ.numSub (3 : Fin 4) + 1 := γ.knotList_length (3 : Fin 4)
    have heq : γ.knotVertex (3 : Fin 4) 2 (by omega) = γ.knotVertex (3 : Fin 4) (γ.numSub (3 : Fin 4)) (by omega) := by
      congr 1; exact hsub3.symm
    exact (congrArg Subtype.val (heq.trans (γ.knotVertex_last (3 : Fin 4)))).trans
      (by dsimp [γ, bowtieLoop, GenericPolygonalLoop.origVertex, GenericPolygonalLoop.nextIdx,
        finNext, bowtieVert])
  -- Every edge is one of the 6 explicit edges.
  have hedge_cases : ∀ e : γ.Edge, e = e00 ∨ e = e10 ∨ e = e11 ∨ e = e20 ∨ e = e30 ∨ e = e31 := by
    rintro ⟨i, k⟩
    fin_cases i
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (0 : Fin 4) := k.2; rw [hsub0] at hlt; omega
      exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
    · have hk : k.1 = 0 ∨ k.1 = 1 := by have hlt : k.1 < γ.numSub (1 : Fin 4) := k.2; rw [hsub1] at hlt; omega
      rcases hk with h0 | h1
      · exact Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0))))
      · exact Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1)))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (2 : Fin 4) := k.2; rw [hsub2] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk))))))
    · have hk : k.1 = 0 ∨ k.1 = 1 := by have hlt : k.1 < γ.numSub (3 : Fin 4) := k.2; rw [hsub3] at hlt; omega
      rcases hk with h0 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h1)))))))
  -- Compute `G.φ` at the 4 original vertices and the crossing `(0, 0)`.
  have hφ_orig : ∀ (u i : Fin 4) (k : ℕ) (hk : k < γ.numSub i),
      γ.prevIdx u = i → γ.numSub i - 1 = k →
      G.φ (⟨i, ⟨k, hk⟩⟩, true) = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) ∧
      G.φ (⟨u, ⟨0, Nat.succ_pos _⟩⟩, false) = (⟨i, ⟨k, hk⟩⟩, false) := fun u i k hk hprev hlast => by
    have hd : (⟨i, ⟨k, hk⟩⟩ : γ.Edge) =
        ⟨γ.prevIdx u, ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩ :=
      Sigma.ext hprev.symm ((Fin.heq_ext_iff (by rw [hprev])).mpr (by
        rw [hprev]; change k = γ.numSub i - 1; exact hlast.symm))
    exact ⟨(congrArg (fun x => G.φ (x, true)) hd).trans (γ.φ_original_vertex u).1,
           ((γ.φ_original_vertex u).2).trans (congrArg (fun x => (x, false)) hd.symm)⟩
  obtain ⟨hφ_31_00, hφ_00_31b⟩ := hφ_orig 0 3 1 (by rw [hsub3]; omega)
    (Fin.ext (by dsimp [γ, bowtieLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub3])
  obtain ⟨hφ_00_10, hφ_10_00b⟩ := hφ_orig 1 0 0 (by rw [hsub0]; omega)
    (Fin.ext (by dsimp [γ, bowtieLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub0])
  obtain ⟨hφ_11_20, hφ_20_11b⟩ := hφ_orig 2 1 1 (by rw [hsub1]; omega)
    (Fin.ext (by dsimp [γ, bowtieLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub1])
  obtain ⟨hφ_20_30, hφ_30_20b⟩ := hφ_orig 3 2 0 (by rw [hsub2]; omega)
    (Fin.ext (by dsimp [γ, bowtieLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub2])
  let vc : γ.Vertex := G.tgt e10
  have hvc_pos : G.pos vc = (0, 0) := hpos_e10.2
  have hσ_cross := G.σ_of_four_cross_pos (v := vc)
    (d₁ := (e10, false)) (d₂ := (e30, false)) (d₃ := (e11, true)) (d₄ := (e31, true))
    (u := (1, 1)) (w := (-1, 1)) (by unfold cross2; norm_num)
    (fun d => by
      constructor
      · intro hv
        rcases d with ⟨e, dir⟩
        have hp : G.pos (G.dartVertex (e, dir)) = (0, 0) := by rw [hv, hvc_pos]
        rcases hedge_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> cases dir <;>
          simp [StraightLineGraph.dartVertex, hpos_e00, hpos_e10, hpos_e11, hpos_e20,
            hpos_e30, hpos_e31] at hp ⊢
        all_goals (try linarith)
      · rintro (rfl | rfl | rfl | rfl) <;> apply G.pos_inj <;>
          simp [StraightLineGraph.dartVertex, hvc_pos, hpos_e10, hpos_e11, hpos_e30, hpos_e31])
    ⟨r, hr, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e10, sub2, smul2]⟩
    ⟨s, hs, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e30, sub2, smul2]⟩
    ⟨s, hs, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e11, sub2, smul2]⟩
    ⟨r, hr, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e31, sub2, smul2]⟩
  -- Explicit 3 face cycles (`B₁`, `B₂`, `Bout`).
  let B₁ : List (γ.Edge × Bool) := [(e31, true), (e00, true), (e10, true)]
  let B₂ : List (γ.Edge × Bool) := [(e30, false), (e20, false), (e11, false)]
  let Bout : List (γ.Edge × Bool) :=
    [(e00, false), (e31, false), (e11, true), (e20, true), (e30, true), (e10, false)]
  have hB₁_nd : B₁.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(3, 1, true), (0, 0, true), (1, 0, true)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have hB₂_nd : B₂.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(3, 0, false), (2, 0, false), (1, 1, false)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have hBout_nd : Bout.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(0, 0, false), (3, 1, false), (1, 1, true), (2, 0, true), (3, 0, true),
        (1, 0, false)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have horb₁ := permOrbitList_of_cycle G.φ (L := B₁) (by simp [B₁]) hB₁_nd (fun k hk => by
    simp only [B₁, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact hφ_31_00
    · exact hφ_00_10
    · exact hσ_cross.2.2.2)
  have horb₂ := permOrbitList_of_cycle G.φ (L := B₂) (by simp [B₂]) hB₂_nd (fun k hk => by
    simp only [B₂, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact hφ_30_20b
    · exact hφ_20_11b
    · exact hσ_cross.2.1)
  have horbOut := permOrbitList_of_cycle G.φ (L := Bout) (by simp [Bout]) hBout_nd (fun k hk => by
    simp only [Bout, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact hφ_00_31b
    · exact hσ_cross.2.2.1
    · exact hφ_11_20
    · exact hφ_20_30
    · exact hσ_cross.1
    · exact hφ_10_00b)
  -- Exact shoelace areas: `f₁ ↦ a`, `f₂ ↦ b`, `fOut ↦ -(a + b)`.
  let f₁ : G.Face := permOrbitMk G.φ (e31, true)
  let f₂ : G.Face := permOrbitMk G.φ (e30, false)
  let fOut : G.Face := permOrbitMk G.φ (e00, false)
  have hA₁ : G.faceShoelaceArea f₁ = a := by
    have horb : permOrbitList G.φ (e31, true) = B₁ := horb₁.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e31, true), horb]
    simp only [shoelaceArea, B₁, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      ↓reduceIte, hpos_e31, hpos_e00, hpos_e10, cross2]
    calc _ = r ^ 2 := by ring
      _ = a := hrsq
  have hA₂ : G.faceShoelaceArea f₂ = b := by
    have horb : permOrbitList G.φ (e30, false) = B₂ := horb₂.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e30, false), horb]
    simp only [shoelaceArea, B₂, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.false_eq_true, ↓reduceIte, hpos_e30, hpos_e20, hpos_e11, cross2]
    calc _ = s ^ 2 := by ring
      _ = b := hssq
  have hAOut : G.faceShoelaceArea fOut = -(a + b) := by
    have horb : permOrbitList G.φ (e00, false) = Bout := horbOut.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e00, false), horb]
    simp only [shoelaceArea, Bout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.false_eq_true, ↓reduceIte, hpos_e00, hpos_e31, hpos_e11, hpos_e20, hpos_e30,
      hpos_e10, cross2]
    calc _ = -(r ^ 2 + s ^ 2) := by ring
      _ = -(a + b) := by rw [hrsq, hssq]
  have hf₁_ne : f₁ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA₁.symm ▸ ha)
  have hf₂_ne : f₂ ≠ G.outerFace hconn hne := G.face_ne_outerFace_of_area_pos hconn hne (hA₂.symm ▸ hb)
  have hf₁₂_ne : f₁ ≠ f₂ := fun heq => by
    have hmem := (horb₂.1 (e31, true)).mp heq
    simp [B₂, e31, e30, e20, e11] at hmem
  have hfOut_eq : fOut = G.outerFace hconn hne :=
    G.face_eq_outerFace_of_area_le_zero hconn hne (hAOut.symm ▸ (by linarith))
  -- Identify `γ.canonicalWalk` up to cyclic shift with `B₁ ++ revWalk B₂`.
  have hwalk_eq : γ.canonicalWalk =
      [(e00, true), (e10, true), (e11, true), (e20, true), (e30, true), (e31, true)] := by
    have hfr1 : ∀ (i : Fin 4) (hi : γ.numSub i = 1),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; subst hk1; apply Fin.ext; simp
    have hfr2 : ∀ (i : Fin 4) (hi : γ.numSub i = 2),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩, ⟨1, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; interval_cases k <;> (apply Fin.ext; simp)
    change ((List.finRange 4).map (fun i : Fin 4 => γ.segWalk i)).flatten = _
    rw [show List.finRange 4 = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, List.map_nil, GenericPolygonalLoop.segWalk,
      hfr1 0 hsub0, hfr2 1 hsub1, hfr1 2 hsub2, hfr2 3 hsub3,
      List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      e00, e10, e11, e20, e30, e31]
  have hφ_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.φ = G.φ := G.toEmbeddedGraph_φ hconn hne
  have hMF : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(a + b) / 2) := by
    have hshift : γ.toPlanarMap.masterField γ.canonicalWalk =
        γ.toPlanarMap.masterField (B₁ ++ B₂.reverse.map γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.α) := by
      rw [hwalk_eq]
      have h1 := PlanarPiecewiseC1Map.masterField_append_comm γ.toPlanarMap
        [(e00, true), (e10, true), (e11, true), (e20, true), (e30, true)] [(e31, true)]
      simpa [B₁, B₂, G.toEmbeddedGraph_α hconn hne, StraightLineGraph.α] using h1
    rw [hshift]
    have h2 := PlanarPiecewiseC1Map.masterField_figureEight γ.toPlanarMap
      (B₁ := B₁) (B₂ := B₂)
      (f₁ := G.faceToEmbedded hconn hne f₁) (f₂ := G.faceToEmbedded hconn hne f₂)
      (fun heq => hf₁_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun heq => hf₂_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun heq => hf₁₂_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₁ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        exact (horb₁.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₂ at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        exact (horb₂.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        refine ⟨?_, ?_⟩
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₁
          rw [← G.faceToEmbedded_mk hconn hne d]
          exact congrArg (G.faceToEmbedded hconn hne) ((horb₁.1 d).mpr hd)
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
            G.faceToEmbedded hconn hne (G.outerFace hconn hne)
          rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hfOut_eq]
          apply congrArg (G.faceToEmbedded hconn hne)
          refine (horbOut.1 (G.α d)).mpr ?_
          simp only [B₁, Bout, StraightLineGraph.α, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
          rcases hd with rfl | rfl | rfl <;> simp)
      (fun d hd => by
        refine ⟨?_, ?_⟩
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f₂
          rw [← G.faceToEmbedded_mk hconn hne d]
          exact congrArg (G.faceToEmbedded hconn hne) ((horb₂.1 d).mpr hd)
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
            G.faceToEmbedded hconn hne (G.outerFace hconn hne)
          rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hfOut_eq]
          apply congrArg (G.faceToEmbedded hconn hne)
          refine (horbOut.1 (G.α d)).mpr ?_
          simp only [B₂, Bout, StraightLineGraph.α, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
          rcases hd with rfl | rfl | rfl <;> simp)
      (fun U V d _ hUV => by rw [hφ_emb]; exact horb₁.2.2 U V d hUV)
      (fun U V d _ hUV => by rw [hφ_emb]; exact horb₂.2.2 U V d hUV)
    rw [h2]
    have harea₁ : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₁) = a := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e31, true))) = a
      rw [G.faceToEmbedded_mk hconn hne (e31, true), G.toEmbeddedGraph_faceSignedArea hconn hne _, hA₁]
    have harea₂ : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f₂) = b := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e30, false))) = b
      rw [G.faceToEmbedded_mk hconn hne (e30, false), G.toEmbeddedGraph_faceSignedArea hconn hne _, hA₂]
    rw [harea₁, harea₂]
  have hgen := γ.genericPolygonalLoop_masterField_theorem
  refine ⟨hcardV, hcardE, hcardF,
    ⟨f₁, f₂, hf₁_ne, hf₂_ne, hf₁₂_ne, hA₁, hA₂,
      (hgen.2.1 f₁ hf₁_ne).2.trans (by rw [hA₁]),
      (hgen.2.1 f₂ hf₂_ne).2.trans (by rw [hA₂])⟩,
    hMF, ?_, ?_⟩
  · simpa [hMF] using hgen.2.2.1.1
  · simpa [hMF] using hgen.2.2.1.2

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
