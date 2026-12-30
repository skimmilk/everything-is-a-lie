/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Polygonal Master-Field Witness: Double-Wound Nested Square

Instantiates the automatic `GenericPolygonalLoop` pipeline (zero hand-supplied planar map,
rotation system, planarity proof, or face areas) on the double-wound nested orthogonal square
`doubleSquareLoop s t hs ht` with arbitrary inner square area `t > 0` (winding number `+2`) and
arbitrary outer strip area `s > 0` (winding number `+1`):

- `V = 9`, `E = 10`, `F = 3` (`9 - 10 + 3 = 2`),
- single orthogonal crossing at `(0, 0)` (degree `4`, alternating strands),
- exact positive 2D Lebesgue `FaceEnclosure`s of areas `t` and `s`,
- exact master-field value `Real.exp (-s / 2 - t) * (1 - t)`,
- strict non-positivity witness at `t = 2` (`-Real.exp (-s / 2 - 2) < 0`),
- `U(N)` and `SU(N)` large-`N` convergence.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-- Vertices of the double-wound nested orthogonal square with inner side `a > 0` (area `a²`)
and outer margin `c > 0` (outer strip area `4 a c + 3 c²`). -/
def doubleSquareVert (a c : ℝ) : Fin 8 → ℝ × ℝ
  | ⟨0, _⟩ => (-c, 0)
  | ⟨1, _⟩ => (a, 0)
  | ⟨2, _⟩ => (a, a)
  | ⟨3, _⟩ => (0, a)
  | ⟨4, _⟩ => (0, -c)
  | ⟨5, _⟩ => (a + c, -c)
  | ⟨6, _⟩ => (a + c, a + c)
  | ⟨7, _⟩ => (-c, a + c)

/-- Outer margin parameter `c = (-2 a + √(4 a² + 3 s)) / 3 > 0` solving `4 a c + 3 c² = s`. -/
def doubleSquareMargin (s t : ℝ) : ℝ :=
  (-2 * Real.sqrt t + Real.sqrt (4 * t + 3 * s)) / 3

lemma doubleSquareMargin_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < doubleSquareMargin s t := by
  unfold doubleSquareMargin
  have h1 : 2 * Real.sqrt t < Real.sqrt (4 * t + 3 * s) := by
    have hsq : (2 * Real.sqrt t) ^ 2 < 4 * t + 3 * s := by
      have : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      nlinarith
    have hpos : 0 ≤ 2 * Real.sqrt t := by positivity
    calc 2 * Real.sqrt t = Real.sqrt ((2 * Real.sqrt t) ^ 2) := (Real.sqrt_sq hpos).symm
      _ < Real.sqrt (4 * t + 3 * s) := Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

lemma doubleSquareMargin_area {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    4 * Real.sqrt t * doubleSquareMargin s t + 3 * (doubleSquareMargin s t) ^ 2 = s := by
  unfold doubleSquareMargin
  have hsq1 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hsq2 : (Real.sqrt (4 * t + 3 * s)) ^ 2 = 4 * t + 3 * s := Real.sq_sqrt (by positivity)
  nlinarith

/-- Any two distinct open segments of `doubleSquareVert a c` (`a, c > 0`) that intersect must be
segments `0` and `3`. -/
private lemma doubleSquare_openSeg_inter {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {i j : Fin 8} (hij : i ≠ j) {p : ℝ × ℝ}
    (hpi : p ∈ openSeg (doubleSquareVert a c i) (doubleSquareVert a c (finNext (by omega) i)))
    (hpj : p ∈ openSeg (doubleSquareVert a c j) (doubleSquareVert a c (finNext (by omega) j))) :
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  rcases hpi with ⟨u, hu, hpu⟩
  rcases hpj with ⟨v, hv, hpv⟩
  have hx := congrArg Prod.fst (hpu.trans hpv.symm)
  have hy := congrArg Prod.snd (hpu.trans hpv.symm)
  fin_cases i <;> fin_cases j <;>
    (dsimp only [finNext] at hij hx hy;
     first | exact absurd (Fin.ext rfl) hij | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
       (simp only [doubleSquareVert, segPos] at hx hy; nlinarith [hu.1, hu.2, hv.1, hv.2]))

/-- Double-wound nested orthogonal square with arbitrary outer strip area `s > 0` and inner square
area `t > 0` as a `GenericPolygonalLoop`. -/
def doubleSquareLoop (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : GenericPolygonalLoop :=
  let a := Real.sqrt t
  let c := doubleSquareMargin s t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hc : 0 < c := doubleSquareMargin_pos hs ht
  { numVertices := 8
    numVertices_ge := by omega
    vertex := doubleSquareVert a c
    seg_nondegenerate := fun k => by
      fin_cases k <;> intro h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
         simp [doubleSquareVert, finNext] at h1 h2; linarith)
    no_foldback := fun k => by
      fin_cases k <;>
        (intro u v h; dsimp only [u, v, finNext, finPrev] at h ⊢;
         simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, doubleSquareVert, sub2, cross2,
           dot2] at h ⊢; nlinarith)
    vertex_not_on_other_seg := fun v k h1 h2 => by
      rintro ⟨u, hu, hpu⟩
      have hx := congrArg Prod.fst hpu
      have hy := congrArg Prod.snd hpu
      fin_cases v <;> fin_cases k <;>
        (dsimp only [finNext] at h1 h2 hx hy;
         first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
           (simp only [doubleSquareVert, segPos] at hx hy; nlinarith [hu.1, hu.2]))
    transverse_intersections := fun i j h1 h2 h3 ⟨p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩ => by
      have hx := congrArg Prod.fst (hpu.trans hpv.symm)
      have hy := congrArg Prod.snd (hpu.trans hpv.symm)
      fin_cases i <;> fin_cases j <;>
        (dsimp only [finNext] at h1 h2 h3 hx hy ⊢;
         first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
           exact absurd (Fin.ext rfl) h3 |
           (simp only [doubleSquareVert, segPos, sub2, cross2] at hx hy ⊢;
            nlinarith [hu.1, hu.2, hv.1, hv.2]))
    simple_crossings := fun i j k hij hjk hik p hpi hpj hpk => by
      have h1 := doubleSquare_openSeg_inter ha hc hij hpi hpj
      have h2 := doubleSquare_openSeg_inter ha hc hik hpi hpk
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · exact hjk rfl
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact hjk rfl }

lemma doubleSquareLoop_crosses_iff (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (i j : Fin 8) :
    (doubleSquareLoop s t hs ht).Crosses i j ↔ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  let a := Real.sqrt t
  let c := doubleSquareMargin s t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hc : 0 < c := doubleSquareMargin_pos hs ht
  have hac : 0 < a + c := by linarith
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, p, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩
    have hx := congrArg Prod.fst (hpu.trans hpv.symm)
    have hy := congrArg Prod.snd (hpu.trans hpv.symm)
    fin_cases i <;> fin_cases j <;>
      (dsimp only [doubleSquareLoop, GenericPolygonalLoop.nextIdx, finNext] at h1 h2 h3 hx hy;
       first | exact absurd (Fin.ext rfl) h1 | exact absurd (Fin.ext rfl) h2 |
         exact absurd (Fin.ext rfl) h3 |
         exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
         (simp only [doubleSquareVert, segPos] at hx hy; nlinarith [hu.1, hu.2, hv.1, hv.2]))
  · have h03 : (doubleSquareLoop s t hs ht).Crosses (0 : Fin 8) (3 : Fin 8) := by
      have hp0 : segPos (doubleSquareVert a c 0) (doubleSquareVert a c 1) (c / (a + c)) = (0, 0) := by
        ext <;> (simp only [doubleSquareVert, segPos]; field_simp [hac.ne']; ring)
      have hp3 : segPos (doubleSquareVert a c 3) (doubleSquareVert a c 4) (a / (a + c)) = (0, 0) := by
        ext <;> (simp only [doubleSquareVert, segPos]; field_simp [hac.ne']; ring)
      exact ⟨⟨fun h => absurd (congrArg Fin.val h) (by decide),
        fun h => absurd (congrArg Fin.val h) (by dsimp [doubleSquareLoop, GenericPolygonalLoop.nextIdx, finNext]; decide),
        fun h => absurd (congrArg Fin.val h) (by dsimp [doubleSquareLoop, GenericPolygonalLoop.nextIdx, finNext]; decide)⟩,
        (0, 0),
        ⟨c / (a + c), ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩, hp0⟩,
        ⟨a / (a + c), ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩, hp3⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h03
    · exact (doubleSquareLoop s t hs ht).crosses_symm h03

/-- Complete verification for the double-wound nested orthogonal square of arbitrary outer strip
area `s > 0` and inner square area `t > 0`:
`V = 9, E = 10, F = 3`, bounded face Lebesgue measures `t` and `s`, exact master field
`Real.exp (-s / 2 - t) * (1 - t)`, and `U(N)`/`SU(N)` convergence. -/
theorem doubleSquareLoop_masterField (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let γ := doubleSquareLoop s t hs ht
    let G := γ.toStraightLineGraph
    let hconn := γ.toStraightLineGraph_isConnected
    let hne := γ.toStraightLineGraph_nonempty
    Fintype.card γ.Vertex = 9 ∧
    Fintype.card γ.Edge = 10 ∧
    Nat.card G.Face = 3 ∧
    (∃ f_in f_out : G.Face, f_in ≠ G.outerFace hconn hne ∧ f_out ≠ G.outerFace hconn hne ∧
      f_in ≠ f_out ∧
      G.faceShoelaceArea f_in = t ∧ G.faceShoelaceArea f_out = s ∧
      MeasureTheory.volume (G.faceRegion hconn hne f_in) = ENNReal.ofReal t ∧
      MeasureTheory.volume (G.faceRegion hconn hne f_out) = ENNReal.ofReal s) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) ∧
    Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then γ.toPlanarMap.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) := by
  intro γ G hconn hne
  let a := Real.sqrt t
  let c := doubleSquareMargin s t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hc : 0 < c := doubleSquareMargin_pos hs ht
  have hac : 0 < a + c := by linarith
  have hasq : a ^ 2 = t := Real.sq_sqrt ht.le
  have hs_eq : 4 * a * c + 3 * c ^ 2 = s := doubleSquareMargin_area hs ht
  have hcr03 : γ.Crosses (0 : Fin 8) (3 : Fin 8) :=
    (doubleSquareLoop_crosses_iff s t hs ht 0 3).mpr (Or.inl ⟨rfl, rfl⟩)
  have hcr30 : γ.Crosses (3 : Fin 8) (0 : Fin 8) :=
    (doubleSquareLoop_crosses_iff s t hs ht 3 0).mpr (Or.inr ⟨rfl, rfl⟩)
  have hpt0 : segPos (doubleSquareVert a c 0) (doubleSquareVert a c 1) (c / (a + c)) = (0, 0) := by
    ext <;> (simp only [doubleSquareVert, segPos]; field_simp [hac.ne']; ring)
  have hpt3 : segPos (doubleSquareVert a c 3) (doubleSquareVert a c 4) (a / (a + c)) = (0, 0) := by
    ext <;> (simp only [doubleSquareVert, segPos]; field_simp [hac.ne']; ring)
  have ht03 : γ.crossingParam (0 : Fin 8) (3 : Fin 8) = c / (a + c) :=
    γ.crossingParam_eq_of_segPos (0 : Fin 8) (3 : Fin 8) hcr03
      (s := c / (a + c)) (t := a / (a + c))
      ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩ (hpt0.trans hpt3.symm)
  have ht30 : γ.crossingParam (3 : Fin 8) (0 : Fin 8) = a / (a + c) :=
    γ.crossingParam_eq_of_segPos (3 : Fin 8) (0 : Fin 8) hcr30
      (s := a / (a + c)) (t := c / (a + c))
      ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hac).mpr (by linarith)⟩ (hpt3.trans hpt0.symm)
  have hcpt03 : γ.crossingPoint (0 : Fin 8) (3 : Fin 8) = (0, 0) := by
    unfold GenericPolygonalLoop.crossingPoint; rw [ht03]; exact hpt0
  have hcpt30 : γ.crossingPoint (3 : Fin 8) (0 : Fin 8) = (0, 0) := (γ.crossing_spec hcr03).2.2.1.symm.trans hcpt03
  -- Crossing lists and `numSub` on each of the 8 segments.
  have hlist0 : γ.crossingParamsList (0 : Fin 8) = [c / (a + c)] :=
    γ.crossingParamsList_eq_singleton (0 : Fin 8) (3 : Fin 8) hcr03 ht03 (fun k hk => by
      rcases (doubleSquareLoop_crosses_iff s t hs ht 0 k).mp hk with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide))
  have hlist3 : γ.crossingParamsList (3 : Fin 8) = [a / (a + c)] :=
    γ.crossingParamsList_eq_singleton (3 : Fin 8) (0 : Fin 8) hcr30 ht30 (fun k hk => by
      rcases (doubleSquareLoop_crosses_iff s t hs ht 3 k).mp hk with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · rfl)
  have hlist_nil : ∀ i : Fin 8, i ≠ 0 → i ≠ 3 → γ.crossingParamsList i = [] := fun i h0 h3 =>
    γ.crossingParamsList_eq_nil i (fun j h => by
      rcases (doubleSquareLoop_crosses_iff s t hs ht i j).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h0 rfl
      · exact h3 rfl)
  have hsub0 : γ.numSub (0 : Fin 8) = 2 := by unfold GenericPolygonalLoop.numSub; rw [hlist0]; rfl
  have hsub3 : γ.numSub (3 : Fin 8) = 2 := by unfold GenericPolygonalLoop.numSub; rw [hlist3]; rfl
  have hsub_one : ∀ i : Fin 8, i ≠ 0 → i ≠ 3 → γ.numSub i = 1 := fun i h0 h3 => by
    unfold GenericPolygonalLoop.numSub; rw [hlist_nil i h0 h3]; rfl
  have hsub1 : γ.numSub (1 : Fin 8) = 1 := hsub_one 1 (by decide) (by decide)
  have hsub2 : γ.numSub (2 : Fin 8) = 1 := hsub_one 2 (by decide) (by decide)
  have hsub4 : γ.numSub (4 : Fin 8) = 1 := hsub_one 4 (by decide) (by decide)
  have hsub5 : γ.numSub (5 : Fin 8) = 1 := hsub_one 5 (by decide) (by decide)
  have hsub6 : γ.numSub (6 : Fin 8) = 1 := hsub_one 6 (by decide) (by decide)
  have hsub7 : γ.numSub (7 : Fin 8) = 1 := hsub_one 7 (by decide) (by decide)
  -- Counts `V = 9, E = 10, F = 3`.
  have hcardE : Fintype.card γ.Edge = 10 := by
    rw [show Fintype.card γ.Edge = ∑ i : Fin 8, Fintype.card (Fin (γ.numSub i)) from Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [show (∑ i : Fin 8, γ.numSub i) = γ.numSub (0 : Fin 8) + γ.numSub (1 : Fin 8) +
        γ.numSub (2 : Fin 8) + γ.numSub (3 : Fin 8) + γ.numSub (4 : Fin 8) +
        γ.numSub (5 : Fin 8) + γ.numSub (6 : Fin 8) + γ.numSub (7 : Fin 8) from Fin.sum_univ_eight _,
      hsub0, hsub1, hsub2, hsub3, hsub4, hsub5, hsub6, hsub7]
  have hcr_fin : γ.crossingPointsFinset = {(0, 0)} := by
    ext p; simp only [GenericPolygonalLoop.crossingPointsFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, GenericPolygonalLoop.crossingSegs,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨i, j, hcr, rfl⟩
      rcases (doubleSquareLoop_crosses_iff s t hs ht i j).mp hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcpt03
      · exact hcpt30
    · rintro rfl; exact ⟨(0 : Fin 8), (3 : Fin 8), hcr03, hcpt03⟩
  have h0_not_orig : ((0 : ℝ), (0 : ℝ)) ∉ Finset.univ.image γ.vertex := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk; have hx := congrArg Prod.fst hk; have hy := congrArg Prod.snd hk
    fin_cases k <;> (dsimp only [γ, doubleSquareLoop, doubleSquareVert] at hx hy; linarith)
  have hcardV : Fintype.card γ.Vertex = 9 := by
    change Fintype.card ↥γ.allVerticesFinset = 9
    rw [Fintype.card_coe, GenericPolygonalLoop.allVerticesFinset, hcr_fin,
      Finset.union_singleton, Finset.card_insert_of_notMem h0_not_orig,
      Finset.card_image_of_injective _ γ.vertex_injective, Finset.card_univ, Fintype.card_fin]
    rfl
  have hcardF : Nat.card G.Face = 3 := by
    have heul := G.euler_formula hconn hne
    rw [hcardV, hcardE] at heul; omega
  -- Explicit 10 edges and endpoint positions.
  let e00 : γ.Edge := ⟨(0 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e01 : γ.Edge := ⟨(0 : Fin 8), ⟨1, by rw [hsub0]; omega⟩⟩
  let e10 : γ.Edge := ⟨(1 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e20 : γ.Edge := ⟨(2 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e30 : γ.Edge := ⟨(3 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e31 : γ.Edge := ⟨(3 : Fin 8), ⟨1, by rw [hsub3]; omega⟩⟩
  let e40 : γ.Edge := ⟨(4 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e50 : γ.Edge := ⟨(5 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e60 : γ.Edge := ⟨(6 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  let e70 : γ.Edge := ⟨(7 : Fin 8), ⟨0, Nat.succ_pos _⟩⟩
  have hkv : ∀ {j : Fin γ.numVertices} {k₁ k₂ : ℕ}
      (h₁ : k₁ < (γ.knotList j).length) (h₂ : k₂ < (γ.knotList j).length),
      k₁ = k₂ → γ.knotVertex j k₁ h₁ = γ.knotVertex j k₂ h₂ := fun _ _ h => by subst h; rfl
  have hpos_unit : ∀ (i : Fin 8), γ.numSub i = 1 →
      G.pos (G.src ⟨i, ⟨0, Nat.succ_pos _⟩⟩) = doubleSquareVert a c i ∧
      G.pos (G.tgt ⟨i, ⟨0, Nat.succ_pos _⟩⟩) = doubleSquareVert a c (finNext (by omega : 0 < 8) i) := fun i hi => by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero i), ?_⟩
    have hlen : (γ.knotList i).length = γ.numSub i + 1 := γ.knotList_length i
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hi.symm).trans (γ.knotVertex_last i))
  have hpos_e00 : G.pos (G.src e00) = (-c, 0) ∧ G.pos (G.tgt e00) = (0, 0) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (0 : Fin 8)), ?_⟩
    change segPos _ _ ((γ.knotList (0 : Fin 8))[1]'_) = (0, 0)
    have hk1 : (γ.knotList (0 : Fin 8))[1]'(by have := γ.knotList_length (0 : Fin 8); omega) = c / (a + c) := by
      simp [GenericPolygonalLoop.knotList, hlist0]
    rw [hk1, ← ht03]; exact hcpt03
  have hpos_e01 : G.pos (G.src e01) = (0, 0) ∧ G.pos (G.tgt e01) = (a, 0) := by
    refine ⟨hpos_e00.2, ?_⟩
    have hlen : (γ.knotList (0 : Fin 8)).length = γ.numSub (0 : Fin 8) + 1 := γ.knotList_length (0 : Fin 8)
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hsub0.symm).trans (γ.knotVertex_last (0 : Fin 8)))
  have hpos_e30 : G.pos (G.src e30) = (0, a) ∧ G.pos (G.tgt e30) = (0, 0) := by
    refine ⟨congrArg Subtype.val (γ.knotVertex_zero (3 : Fin 8)), ?_⟩
    change segPos _ _ ((γ.knotList (3 : Fin 8))[1]'_) = (0, 0)
    have hk1 : (γ.knotList (3 : Fin 8))[1]'(by have := γ.knotList_length (3 : Fin 8); omega) = a / (a + c) := by
      simp [GenericPolygonalLoop.knotList, hlist3]
    rw [hk1, ← ht30]; exact hcpt30
  have hpos_e31 : G.pos (G.src e31) = (0, 0) ∧ G.pos (G.tgt e31) = (0, -c) := by
    refine ⟨hpos_e30.2, ?_⟩
    have hlen : (γ.knotList (3 : Fin 8)).length = γ.numSub (3 : Fin 8) + 1 := γ.knotList_length (3 : Fin 8)
    exact congrArg Subtype.val ((hkv (by omega) (by omega) hsub3.symm).trans (γ.knotVertex_last (3 : Fin 8)))
  have hpos_e10 : G.pos (G.src e10) = (a, 0) ∧ G.pos (G.tgt e10) = (a, a) := hpos_unit 1 hsub1
  have hpos_e20 : G.pos (G.src e20) = (a, a) ∧ G.pos (G.tgt e20) = (0, a) := hpos_unit 2 hsub2
  have hpos_e40 : G.pos (G.src e40) = (0, -c) ∧ G.pos (G.tgt e40) = (a + c, -c) := hpos_unit 4 hsub4
  have hpos_e50 : G.pos (G.src e50) = (a + c, -c) ∧ G.pos (G.tgt e50) = (a + c, a + c) := hpos_unit 5 hsub5
  have hpos_e60 : G.pos (G.src e60) = (a + c, a + c) ∧ G.pos (G.tgt e60) = (-c, a + c) := hpos_unit 6 hsub6
  have hpos_e70 : G.pos (G.src e70) = (-c, a + c) ∧ G.pos (G.tgt e70) = (-c, 0) := hpos_unit 7 hsub7
  -- Exhaustive edge cases for crossing-fiber identification.
  have hedge_cases : ∀ e : γ.Edge, e = e00 ∨ e = e01 ∨ e = e10 ∨ e = e20 ∨ e = e30 ∨
      e = e31 ∨ e = e40 ∨ e = e50 ∨ e = e60 ∨ e = e70 := by
    rintro ⟨i, k⟩
    fin_cases i
    · have hk : k.1 = 0 ∨ k.1 = 1 := by have hlt : k.1 < γ.numSub (0 : Fin 8) := k.2; rw [hsub0] at hlt; omega
      rcases hk with h0 | h1
      · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0)))
      · exact Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (1 : Fin 8) := k.2; rw [hsub1] at hlt; omega
      exact Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (2 : Fin 8) := k.2; rw [hsub2] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk))))))
    · have hk : k.1 = 0 ∨ k.1 = 1 := by have hlt : k.1 < γ.numSub (3 : Fin 8) := k.2; rw [hsub3] at hlt; omega
      rcases hk with h0 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h0)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h1))))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (4 : Fin 8) := k.2; rw [hsub4] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (5 : Fin 8) := k.2; rw [hsub5] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk))))))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (6 : Fin 8) := k.2; rw [hsub6] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))))))))
    · have hk : k.1 = 0 := by have hlt : k.1 < γ.numSub (7 : Fin 8) := k.2; rw [hsub7] at hlt; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))))))))))
  -- Compute `G.φ` at the 8 original vertices and the crossing `(0, 0)`.
  have hφ_orig : ∀ (u i : Fin 8) (k : ℕ) (hk : k < γ.numSub i),
      γ.prevIdx u = i → γ.numSub i - 1 = k →
      G.φ (⟨i, ⟨k, hk⟩⟩, true) = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) ∧
      G.φ (⟨u, ⟨0, Nat.succ_pos _⟩⟩, false) = (⟨i, ⟨k, hk⟩⟩, false) := fun u i k hk hprev hlast => by
    have hd : (⟨i, ⟨k, hk⟩⟩ : γ.Edge) =
        ⟨γ.prevIdx u, ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩ :=
      Sigma.ext hprev.symm ((Fin.heq_ext_iff (by rw [hprev])).mpr (by
        rw [hprev]; change k = γ.numSub i - 1; exact hlast.symm))
    exact ⟨(congrArg (fun x => G.φ (x, true)) hd).trans (γ.φ_original_vertex u).1,
           ((γ.φ_original_vertex u).2).trans (congrArg (fun x => (x, false)) hd.symm)⟩
  obtain ⟨hφ_01_10, hφ_10_01b⟩ := hφ_orig 1 0 1 (by rw [hsub0]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub0])
  obtain ⟨hφ_10_20, hφ_20_10b⟩ := hφ_orig 2 1 0 (by rw [hsub1]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub1])
  obtain ⟨hφ_20_30, hφ_30_20b⟩ := hφ_orig 3 2 0 (by rw [hsub2]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub2])
  obtain ⟨hφ_31_40, hφ_40_31b⟩ := hφ_orig 4 3 1 (by rw [hsub3]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub3])
  obtain ⟨hφ_40_50, hφ_50_40b⟩ := hφ_orig 5 4 0 (by rw [hsub4]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub4])
  obtain ⟨hφ_50_60, hφ_60_50b⟩ := hφ_orig 6 5 0 (by rw [hsub5]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub5])
  obtain ⟨hφ_60_70, hφ_70_60b⟩ := hφ_orig 7 6 0 (by rw [hsub6]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub6])
  obtain ⟨hφ_70_00, hφ_00_70b⟩ := hφ_orig 0 7 0 (by rw [hsub7]; omega) (Fin.ext (by dsimp [γ, doubleSquareLoop, GenericPolygonalLoop.prevIdx, finPrev])) (by rw [hsub7])
  let vc : γ.Vertex := G.tgt e00
  have hvc_pos : G.pos vc = (0, 0) := hpos_e00.2
  have hσ_cross := G.σ_of_four_cross_pos (v := vc)
    (d₁ := (e01, true)) (d₂ := (e30, false)) (d₃ := (e00, false)) (d₄ := (e31, true))
    (u := (1, 0)) (w := (0, 1)) (by unfold cross2; norm_num)
    (fun d => by
      constructor
      · intro hv; rcases d with ⟨e, dir⟩
        have hp : G.pos (G.dartVertex (e, dir)) = (0, 0) := by rw [hv, hvc_pos]
        rcases hedge_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases dir <;>
          simp only [StraightLineGraph.dartVertex, Bool.false_eq_true, ↓reduceIte, hpos_e00,
            hpos_e01, hpos_e10, hpos_e20, hpos_e30, hpos_e31, hpos_e40, hpos_e50, hpos_e60,
            hpos_e70] at hp
        all_goals first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; have hx := congrArg Prod.fst hp; have hy := congrArg Prod.snd hp; linarith)
      · rintro (rfl | rfl | rfl | rfl) <;> apply G.pos_inj <;>
          simp [StraightLineGraph.dartVertex, hvc_pos, hpos_e00, hpos_e01, hpos_e30, hpos_e31])
    ⟨a, ha, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e01, sub2, smul2]⟩
    ⟨a, ha, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e30, sub2, smul2]⟩
    ⟨c, hc, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e00, sub2, smul2]⟩
    ⟨c, hc, by ext <;> simp [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
      StraightLineGraph.dartTarget, hpos_e31, sub2, smul2]⟩
  -- Explicit 3 face cycles: `B_in`, `B_out = O_out ++ revWalk B_in`, and `B_inf`.
  let B_in : List (γ.Edge × Bool) := [(e01, true), (e10, true), (e20, true), (e30, true)]
  let O_out : List (γ.Edge × Bool) :=
    [(e31, true), (e40, true), (e50, true), (e60, true), (e70, true), (e00, true)]
  let B_out : List (γ.Edge × Bool) := O_out ++ B_in.reverse.map G.α
  let B_inf : List (γ.Edge × Bool) :=
    [(e00, false), (e70, false), (e60, false), (e50, false), (e40, false), (e31, false)]
  have hB_in_nd : B_in.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(0, 1, true), (1, 0, true), (2, 0, true), (3, 0, true)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have hB_out_nd : B_out.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(3, 1, true), (4, 0, true), (5, 0, true), (6, 0, true), (7, 0, true), (0, 0, true), (3, 0, false), (2, 0, false), (1, 0, false), (0, 1, false)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have hB_inf_nd : B_inf.Nodup :=
    List.Nodup.of_map (fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      (by change ([(0, 0, false), (7, 0, false), (6, 0, false), (5, 0, false), (4, 0, false), (3, 1, false)] : List (ℕ × ℕ × Bool)).Nodup; decide)
  have horb_in := permOrbitList_of_cycle G.φ (L := B_in) (by simp [B_in]) hB_in_nd (fun k hk => by
    simp only [B_in, List.length_cons, List.length_nil] at hk ⊢
    interval_cases k; exact hφ_01_10; exact hφ_10_20; exact hφ_20_30; exact hσ_cross.1)
  have horb_out := permOrbitList_of_cycle G.φ (L := B_out) (by simp [B_out, O_out]) hB_out_nd
    (fun k hk => by
      simp only [B_out, O_out, B_in, StraightLineGraph.α, List.reverse_cons, List.reverse_nil,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.length_cons,
        List.length_nil] at hk ⊢
      interval_cases k; exact hφ_31_40; exact hφ_40_50; exact hφ_50_60; exact hφ_60_70;
      exact hφ_70_00; exact hσ_cross.2.1; exact hφ_30_20b; exact hφ_20_10b; exact hφ_10_01b;
      exact hσ_cross.2.2.2)
  have horb_inf := permOrbitList_of_cycle G.φ (L := B_inf) (by simp [B_inf]) hB_inf_nd
    (fun k hk => by
      simp only [B_inf, List.length_cons, List.length_nil] at hk ⊢
      interval_cases k; exact hφ_00_70b; exact hφ_70_60b; exact hφ_60_50b; exact hφ_50_40b;
      exact hφ_40_31b; exact hσ_cross.2.2.1)
  -- Exact shoelace areas: `f_in ↦ t`, `f_out ↦ s`, `f_inf ↦ -(s + t)`.
  let f_in : G.Face := permOrbitMk G.φ (e01, true)
  let f_out : G.Face := permOrbitMk G.φ (e31, true)
  let f_inf : G.Face := permOrbitMk G.φ (e00, false)
  have hA_in : G.faceShoelaceArea f_in = t := by
    have horb : permOrbitList G.φ (e01, true) = B_in := horb_in.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e01, true), horb]
    simp only [shoelaceArea, B_in, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      ↓reduceIte, hpos_e01, hpos_e10, hpos_e20, hpos_e30]
    dsimp only [finNext, doubleSquareVert, cross2]
    calc _ = a ^ 2 := by ring
      _ = t := hasq
  have hA_out : G.faceShoelaceArea f_out = s := by
    have horb : permOrbitList G.φ (e31, true) = B_out := horb_out.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e31, true), horb]
    simp only [shoelaceArea, B_out, O_out, B_in, StraightLineGraph.α, Equiv.coe_fn_mk,
      List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.sum_cons, List.sum_nil, StraightLineGraph.dartSeg,
      StraightLineGraph.dartVertex, StraightLineGraph.dartTarget, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hpos_e31, hpos_e40, hpos_e50, hpos_e60, hpos_e70, hpos_e00, hpos_e30, hpos_e20,
      hpos_e10, hpos_e01]
    dsimp only [finNext, doubleSquareVert, cross2]
    calc _ = 4 * a * c + 3 * c ^ 2 := by ring
      _ = s := hs_eq
  have hA_inf : G.faceShoelaceArea f_inf = -(s + t) := by
    have horb : permOrbitList G.φ (e00, false) = B_inf := horb_inf.2.1
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList (e00, false), horb]
    simp only [shoelaceArea, B_inf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      StraightLineGraph.dartSeg, StraightLineGraph.dartVertex, StraightLineGraph.dartTarget,
      Bool.false_eq_true, ↓reduceIte, hpos_e00, hpos_e70, hpos_e60, hpos_e50, hpos_e40, hpos_e31]
    dsimp only [finNext, doubleSquareVert, cross2]
    calc _ = -((4 * a * c + 3 * c ^ 2) + a ^ 2) := by ring
      _ = -(s + t) := by rw [hs_eq, hasq]
  have hf_in_ne : f_in ≠ G.outerFace hconn hne :=
    G.face_ne_outerFace_of_area_pos hconn hne (hA_in.symm ▸ ht)
  have hf_out_ne : f_out ≠ G.outerFace hconn hne :=
    G.face_ne_outerFace_of_area_pos hconn hne (hA_out.symm ▸ hs)
  have hf_ne : f_in ≠ f_out := fun heq => by
    have hmem := List.mem_map_of_mem (f := fun d : γ.Edge × Bool => (d.1.1.1, d.1.2.1, d.2))
      ((horb_out.1 (e01, true)).mp heq)
    simp [B_out, O_out, B_in, StraightLineGraph.α, e01, e31, e40, e50, e60, e70, e00, e30, e20, e10] at hmem
  have hf_inf_eq : f_inf = G.outerFace hconn hne :=
    G.face_eq_outerFace_of_area_le_zero hconn hne (hA_inf.symm ▸ (by linarith))
  -- Identify `γ.canonicalWalk` up to cyclic shift with `B_in ++ O_out`.
  have hwalk_eq : γ.canonicalWalk =
      [(e00, true), (e01, true), (e10, true), (e20, true), (e30, true),
       (e31, true), (e40, true), (e50, true), (e60, true), (e70, true)] := by
    have hfr1 : ∀ (i : Fin 8) (hi : γ.numSub i = 1),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; subst hk1; apply Fin.ext; simp
    have hfr2 : ∀ (i : Fin 8) (hi : γ.numSub i = 2),
        List.finRange (γ.numSub i) = [⟨0, by rw [hi]; omega⟩, ⟨1, by rw [hi]; omega⟩] := fun i hi => by
      apply List.ext_getElem
      · simp [hi]
      · intro k hk1 _; simp [hi] at hk1; interval_cases k <;> (apply Fin.ext; simp)
    change ((List.finRange 8).map (fun i : Fin 8 => γ.segWalk i)).flatten = _
    rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.map_cons, List.map_nil, GenericPolygonalLoop.segWalk,
      hfr2 0 hsub0, hfr1 1 hsub1, hfr1 2 hsub2, hfr2 3 hsub3,
      hfr1 4 hsub4, hfr1 5 hsub5, hfr1 6 hsub6, hfr1 7 hsub7,
      List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      e00, e01, e10, e20, e30, e31, e40, e50, e60, e70]
  have hφ_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.φ = G.φ := G.toEmbeddedGraph_φ hconn hne
  have hα_emb : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.α = G.α := G.toEmbeddedGraph_α hconn hne
  have hMF : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) := by
    have hshift : γ.toPlanarMap.masterField γ.canonicalWalk =
        γ.toPlanarMap.masterField (B_in ++ O_out) := by
      rw [hwalk_eq]
      have h1 := PlanarPiecewiseC1Map.masterField_append_comm γ.toPlanarMap
        [(e00, true)]
        [(e01, true), (e10, true), (e20, true), (e30, true),
         (e31, true), (e40, true), (e50, true), (e60, true), (e70, true)]
      simpa [B_in, O_out] using h1
    rw [hshift]
    have h2 := PlanarPiecewiseC1Map.masterField_doubleWound γ.toPlanarMap
      (B_in := B_in) (O_out := O_out)
      (f_in := G.faceToEmbedded hconn hne f_in) (f_out := G.faceToEmbedded hconn hne f_out)
      (fun heq => hf_in_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun heq => hf_out_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun heq => hf_ne ((G.faceToEmbedded hconn hne).injective heq))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f_in at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        exact (horb_in.1 d).mp ((G.faceToEmbedded hconn hne).injective hd))
      (fun d hd => by
        change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f_out at hd
        rw [← G.faceToEmbedded_mk hconn hne d] at hd
        have hmem := (horb_out.1 d).mp ((G.faceToEmbedded hconn hne).injective hd)
        rcases List.mem_append.mp hmem with hO | hR
        · exact Or.inl hO
        · right
          rcases List.mem_map.mp hR with ⟨x, hx, rfl⟩
          rw [hα_emb]; rcases x with ⟨e, b⟩; cases b <;>
            simpa [StraightLineGraph.α] using List.mem_reverse.mp hx)
      (fun d hd => by
        refine ⟨?_, ?_⟩
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f_in
          rw [← G.faceToEmbedded_mk hconn hne d]
          exact congrArg (G.faceToEmbedded hconn hne) ((horb_in.1 d).mpr hd)
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
            G.faceToEmbedded hconn hne f_out
          rw [← G.faceToEmbedded_mk hconn hne (G.α d)]
          apply congrArg (G.faceToEmbedded hconn hne)
          exact (horb_out.1 (G.α d)).mpr
            (List.mem_append_right O_out (List.mem_map.mpr ⟨d, List.mem_reverse.mpr hd, rfl⟩)))
      (fun d hd => by
        refine ⟨?_, ?_⟩
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ d = G.faceToEmbedded hconn hne f_out
          rw [← G.faceToEmbedded_mk hconn hne d]
          exact congrArg (G.faceToEmbedded hconn hne)
            ((horb_out.1 d).mpr (List.mem_append_left _ hd))
        · change permOrbitMk (G.toEmbeddedGraph hconn hne).φ (G.α d) =
            G.faceToEmbedded hconn hne (G.outerFace hconn hne)
          rw [← G.faceToEmbedded_mk hconn hne (G.α d), ← hf_inf_eq]
          apply congrArg (G.faceToEmbedded hconn hne)
          refine (horb_inf.1 (G.α d)).mpr ?_
          simp only [O_out, B_inf, StraightLineGraph.α, List.mem_cons, List.not_mem_nil,
            or_false] at hd ⊢
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (fun U V d _ hUV => by rw [hφ_emb]; exact horb_in.2.2 U V d hUV)
      (fun U V d _ hUV => by
        rw [hφ_emb, hα_emb]
        have hsplit : B_out = U ++ [d] ++ (V ++ B_in.reverse.map G.α) := by
          simp [B_out, hUV, List.append_assoc]
        simpa [List.append_assoc] using horb_out.2.2 U (V ++ B_in.reverse.map G.α) d hsplit)
    rw [h2]
    have harea_in : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f_in) = t := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e01, true))) = t
      rw [G.faceToEmbedded_mk hconn hne (e01, true), G.toEmbeddedGraph_faceSignedArea hconn hne _, hA_in]
    have harea_out : γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.faceSignedArea (G.faceToEmbedded hconn hne f_out) = s := by
      change (G.toEmbeddedGraph hconn hne).faceSignedArea (G.faceToEmbedded hconn hne (permOrbitMk G.φ (e31, true))) = s
      rw [G.faceToEmbedded_mk hconn hne (e31, true), G.toEmbeddedGraph_faceSignedArea hconn hne _, hA_out]
    rw [harea_in, harea_out]
  have hgen := γ.genericPolygonalLoop_masterField_theorem
  refine ⟨hcardV, hcardE, hcardF,
    ⟨f_in, f_out, hf_in_ne, hf_out_ne, hf_ne, hA_in, hA_out,
      (hgen.2.1 f_in hf_in_ne).2.trans (by rw [hA_in]),
      (hgen.2.1 f_out hf_out_ne).2.trans (by rw [hA_out])⟩,
    hMF, ?_, ?_⟩
  · simpa [hMF] using hgen.2.2.1.1
  · simpa [hMF] using hgen.2.2.1.2

/-- Strict non-positivity witness: for any `s > 0` and inner square area `t = 2`, the master
field of the double-wound nested square is strictly negative (`-Real.exp (-s / 2 - 2) < 0`). -/
theorem doubleSquareLoop_strictly_negative (s : ℝ) (hs : 0 < s) :
    let γ := doubleSquareLoop s 2 hs (by norm_num)
    γ.toPlanarMap.masterField γ.canonicalWalk < 0 := by
  intro γ
  have h := (doubleSquareLoop_masterField s 2 hs (by norm_num)).2.2.2.2.1
  rw [h]
  have hexp : 0 < Real.exp (-s / 2 - 2) := Real.exp_pos _
  linarith

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
