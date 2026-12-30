/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1FaceEquiv

/-!
# Quantitative `O(1/n)` Convergence of EVERY Individual Face Area

For ANY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` crossings and ANY fine
admissible inscribed polygon `P` (`D : FineInscribedData γ hne n α P`):
1. Expresses `P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f)` as a sum of chain shoelace
   sums `D.dartChainShoelaceSum d` over the curved face cycle `permOrbitList (γ.toPlaneGraph hne).φ d₀`.
2. Introduces the crossing-vertex potential `ψ v := (1 / 2) * cross2 (G_γ.vertexPos v) (D.crPtV v)`
   and proves that the corrected chain shoelace sum matches `G_γ.dartGreenIntegral d` up to
   `(4 * D.v_max * v_hi + v_hi ^ 2) / n` on every single curved dart `d`.
3. Cancels the vertex potentials around every closed face cycle via `list_sum_vertex_telescope` to
   prove **uniform `O(1/n)` convergence of EVERY individual face area**:
   `|P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) - (γ.toPlaneGraph hne).faceSignedArea f| ≤
     (4 * K : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2) / n`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

namespace FineInscribedData

variable {γ : GenericImmersedC1Loop} {hne : γ.crossings ≠ []}
  {n : ℕ} {α : ℝ} {P : GenericPolygonalLoop}

/-! ### 1. Polygonal Crossing Coordinates and Chain Shoelace Sums -/

/-- Polygonal crossing point corresponding to crossing vertex `v : Fin γ.crossings.length`. -/
def crPtV (_D : FineInscribedData γ hne n α P) (v : Fin γ.crossings.length) : ℝ × ℝ :=
  let c := γ.crossings[v.1]'v.2
  P.crossingPoint (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2)

lemma dist_crPtV_vertexPos (D : FineInscribedData γ hne n α P) (v : Fin γ.crossings.length) :
    dist (D.crPtV v) ((γ.toPlaneGraph hne).vertexPos v) ≤ 2 * D.v_max / (n : ℝ) :=
  D.hdist (γ.crossings[v.1]'v.2) (List.getElem_mem v.2)

lemma crPtV_eq_crossingPoint (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    P.crossingPoint (D.crSeg r) (D.partnerSeg r) = D.crPtV (γ.crossingIdx r) := by
  set v := γ.crossingIdx r
  set c := γ.crossings[v.1]'v.2
  have hc : c ∈ γ.crossings := List.getElem_mem v.2
  dsimp only [crPtV, crSeg, partnerSeg]
  rcases γ.crossingIdx_spec r with h1 | h2
  · rw [if_pos h1, h1]
  · have hne12 : γ.tau r ≠ c.1 := by rw [h2]; exact (γ.crossings_spec c hc).2.1.ne'
    rw [if_neg hne12, h2]
    have hcr : P.Crosses (segIdx α P.numVertices_pos c.2) (segIdx α P.numVertices_pos c.1) :=
      (D.hcr_iff _ _).mpr ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩
    exact (P.crossing_spec hcr).2.2.1

/-- Shoelace contribution `(1 / 2) ∑ cross2 (src x) (tgt x)` of the forward polygonal chain `D.fwdChain r`. -/
def fwdChainShoelaceSum (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) : ℝ :=
  (1 / 2 : ℝ) * ((D.fwdChain r).map fun x =>
    cross2 (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartVertex x))
           (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartTarget x))).sum

/-- Shoelace contribution of `D.dartChain d`. -/
def dartChainShoelaceSum (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) : ℝ :=
  (1 / 2 : ℝ) * ((D.dartChain d).map fun x =>
    cross2 (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartVertex x))
           (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartTarget x))).sum

lemma dartChainShoelaceSum_true (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    D.dartChainShoelaceSum (r, true) = D.fwdChainShoelaceSum r := rfl

lemma dartChainShoelaceSum_false (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    D.dartChainShoelaceSum (r, false) = -D.fwdChainShoelaceSum r := by
  unfold dartChainShoelaceSum fwdChainShoelaceSum dartChain
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, List.map_reverse, List.sum_reverse]
  have hfn : ((fun x => cross2 (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartVertex x))
      (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartTarget x))) ∘
      ⇑P.toStraightLineGraph.α) =
      fun x => -cross2 (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartVertex x))
        (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartTarget x)) := by
    funext x
    change cross2 (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartVertex (P.toStraightLineGraph.α x)))
      (P.toStraightLineGraph.pos (P.toStraightLineGraph.dartTarget (P.toStraightLineGraph.α x))) = _
    rw [P.toStraightLineGraph.dartVertex_α, P.toStraightLineGraph.dartTarget_α, cross2_anticomm]
  rw [hfn]
  have hsum_neg : ∀ (l : List (P.Edge × Bool)) (g : P.Edge × Bool → ℝ),
      (l.map fun x => -g x).sum = -(l.map g).sum := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsum_neg]; ring

/-- `faceShoelaceArea (D.faceEquiv (permOrbitMk G_γ.φ d))` equals the sum of `dartChainShoelaceSum`
over the curved face boundary orbit `permOrbitList G_γ.φ d`. -/
lemma faceShoelaceArea_faceEquiv_eq (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) :
    P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ d)) =
      ((permOrbitList (γ.toPlaneGraph hne).φ d).map D.dartChainShoelaceSum).sum := by
  rw [(D.faceEquiv_spec).1 d, P.toStraightLineGraph.faceShoelaceArea_eq_shoelaceArea_orbitList,
    (D.faceEquiv_spec).2.1 d]
  unfold shoelaceArea dartChainShoelaceSum
  have hsf : ∀ (l : List (Fin (2 * γ.crossings.length) × Bool)) (g : P.Edge × Bool → ℝ),
      (1 / 2 : ℝ) * ((l.flatMap D.dartChain).map g).sum =
        (l.map fun e => (1 / 2 : ℝ) * ((D.dartChain e).map g).sum).sum := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      linarith [ih]
  rw [List.map_map]; exact hsf _ _

/-! ### 2. Explicit Endpoint Coordinates of `fwdChain r` -/

private lemma knotList_crSeg (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    P.knotList (D.crSeg r) = [0, P.crossingParam (D.crSeg r) (D.partnerSeg r), 1] := by
  have hcr : P.Crosses (D.crSeg r) (D.partnerSeg r) := (D.crosses_crSeg_iff r _).mpr rfl
  have hcl : P.crossingParamsList (D.crSeg r) = [P.crossingParam (D.crSeg r) (D.partnerSeg r)] :=
    P.crossingParamsList_eq_singleton (D.crSeg r) (D.partnerSeg r) hcr rfl
      (fun j hj => (D.crosses_crSeg_iff r j).mp hj)
  unfold GenericPolygonalLoop.knotList; rw [hcl]; rfl

private lemma knotList_uncrossed (D : FineInscribedData γ hne n α P)
    {u : Fin P.numVertices} (hu : ∀ q, u ≠ D.crSeg q) :
    P.knotList u = [0, 1] := by
  have hno : ∀ j, ¬ P.Crosses u j := fun j hcr => by
    rcases (D.hcr_iff u j).mp hcr with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hu (γ.paramIdx ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩))
        (by unfold crSeg; rw [γ.tau_paramIdx])
    · exact hu (γ.paramIdx ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩))
        (by unfold crSeg; rw [γ.tau_paramIdx])
  unfold GenericPolygonalLoop.knotList
  rw [P.crossingParamsList_eq_nil u hno]; rfl

private lemma vertex_mod_eq_pos (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) (j : ℕ) :
    P.vertex ⟨((D.crSeg r).1 + j) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩ =
      γ.pos (α + ((D.crSeg r).1 : ℝ) / (P.numVertices : ℝ) + (D.startLift r : ℝ) +
        (j : ℝ) / (P.numVertices : ℝ)) := by
  set m := P.numVertices
  have hm_pos : 0 < m := P.numVertices_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [D.hvert]; dsimp only [RegularC1ClosedCurve.inscribedPolygonShift]
  set q_div : ℕ := ((D.crSeg r).1 + j) / m
  have hdiv_mod : ((D.crSeg r).1 : ℝ) + (j : ℝ) =
      (m : ℝ) * (q_div : ℝ) + ((((D.crSeg r).1 + j) % m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod ((D.crSeg r).1 + j) m).symm
  have harg : α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ) + (j : ℝ) / (m : ℝ) =
      (α + ((((D.crSeg r).1 + j) % m : ℕ) : ℝ) / (m : ℝ)) + ((D.startLift r + (q_div : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp [hm_rpos.ne']; linarith only [hdiv_mod]
  rw [harg, γ.pos_add_int]

/-- Explicit expansion of `fwdChainShoelaceSum D r` into start sub-edge, interior chords, and end sub-edge. -/
lemma fwdChainShoelaceSum_eq (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    let m := P.numVertices
    let a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
    let L := D.arcSteps r
    let t : ℕ → ℝ := fun j => a + (j : ℝ) / (m : ℝ)
    D.fwdChainShoelaceSum r = (1 / 2 : ℝ) *
      (cross2 (D.crPtV (γ.crossingIdx r)) (γ.pos (t 1)) +
        (∑ j ∈ Finset.range (L - 1), cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2)))) +
        cross2 (γ.pos (t L)) (D.crPtV (γ.crossingIdx (finNext D.h2K_pos r)))) := by
  intro m a L t
  set G := P.toStraightLineGraph
  unfold fwdChainShoelaceSum fwdChain
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
    List.map_nil, List.sum_cons, List.sum_append, List.sum_nil]
  have hfirst : cross2 (G.pos (G.dartVertex (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)))
      (G.pos (G.dartTarget (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true))) =
      cross2 (D.crPtV (γ.crossingIdx r)) (γ.pos (t 1)) := by
    have hsrc : G.pos (G.dartVertex (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)) =
        D.crPtV (γ.crossingIdx r) := by
      change segPos (P.vertex (D.crSeg r)) (P.vertex (P.nextIdx (D.crSeg r)))
        ((P.knotList (D.crSeg r))[1]'(by rw [P.knotList_length, D.numSub_crSeg]; omega)) = _
      simp only [D.knotList_crSeg r, List.getElem_cons_succ, List.getElem_cons_zero]
      exact D.crPtV_eq_crossingPoint r
    have htgt : G.pos (G.dartTarget (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)) =
        γ.pos (t 1) := by
      change segPos (P.vertex (D.crSeg r)) (P.vertex (P.nextIdx (D.crSeg r)))
        ((P.knotList (D.crSeg r))[2]'(by rw [P.knotList_length, D.numSub_crSeg]; omega)) = _
      simp only [D.knotList_crSeg r, List.getElem_cons_succ, List.getElem_cons_zero, segPos_one]
      exact D.vertex_mod_eq_pos r 1
    rw [hsrc, htgt]
  have hlast : cross2 (G.pos (G.dartVertex (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true)))
      (G.pos (G.dartTarget (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true))) =
      cross2 (γ.pos (t L)) (D.crPtV (γ.crossingIdx (finNext D.h2K_pos r))) := by
    have hsrc : G.pos (G.dartVertex (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true)) =
        γ.pos (t L) := by
      change segPos (P.vertex (D.crSeg (finNext D.h2K_pos r)))
        (P.vertex (P.nextIdx (D.crSeg (finNext D.h2K_pos r))))
        ((P.knotList (D.crSeg (finNext D.h2K_pos r)))[0]'(by rw [P.knotList_length]; omega)) = _
      simp only [D.knotList_crSeg (finNext D.h2K_pos r), List.getElem_cons_zero, segPos_zero]
      rw [← (D.arcSteps_spec r).2.2.2.2]
      exact D.vertex_mod_eq_pos r L
    have htgt : G.pos (G.dartTarget (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true)) =
        D.crPtV (γ.crossingIdx (finNext D.h2K_pos r)) := by
      change segPos (P.vertex (D.crSeg (finNext D.h2K_pos r)))
        (P.vertex (P.nextIdx (D.crSeg (finNext D.h2K_pos r))))
        ((P.knotList (D.crSeg (finNext D.h2K_pos r)))[1]'(by rw [P.knotList_length, D.numSub_crSeg]; omega)) = _
      simp only [D.knotList_crSeg (finNext D.h2K_pos r), List.getElem_cons_succ, List.getElem_cons_zero]
      exact D.crPtV_eq_crossingPoint (finNext D.h2K_pos r)
    rw [hsrc, htgt]
  have hmids : ((List.range (L - 1)).map (fun j =>
      cross2 (G.pos (G.dartVertex (⟨⟨((D.crSeg r).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩,
          ⟨0, Nat.succ_pos _⟩⟩, true)))
        (G.pos (G.dartTarget (⟨⟨((D.crSeg r).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩,
          ⟨0, Nat.succ_pos _⟩⟩, true))))).sum =
      ∑ j ∈ Finset.range (L - 1), cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2))) := by
    rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_lt : j + 1 < L := by have := (D.arcSteps_spec r).1; omega
    set u : Fin m := ⟨((D.crSeg r).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩
    have huncr : ∀ q, u ≠ D.crSeg q := D.intermediate_uncrossed r (by omega) hj_lt
    have hsrc : G.pos (G.dartVertex (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true)) = γ.pos (t (j + 1)) := by
      change segPos (P.vertex u) (P.vertex (P.nextIdx u))
        ((P.knotList u)[0]'(by rw [P.knotList_length]; omega)) = _
      simp only [D.knotList_uncrossed huncr, List.getElem_cons_zero, segPos_zero]
      exact D.vertex_mod_eq_pos r (j + 1)
    have htgt : G.pos (G.dartTarget (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true)) = γ.pos (t (j + 2)) := by
      change segPos (P.vertex u) (P.vertex (P.nextIdx u))
        ((P.knotList u)[1]'(by rw [P.knotList_length, D.numSub_uncrossed huncr]; omega)) = _
      simp only [D.knotList_uncrossed huncr, List.getElem_cons_succ, List.getElem_cons_zero, segPos_one]
      have hnxt : P.nextIdx u = ⟨((D.crSeg r).1 + (j + 2)) % m, Nat.mod_lt _ P.numVertices_pos⟩ := by
        apply Fin.ext; dsimp only [GenericPolygonalLoop.nextIdx, finNext, u]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [hnxt]; exact D.vertex_mod_eq_pos r (j + 2)
    rw [hsrc, htgt]
  have hmids' : ((List.range (L - 1)).map ((fun x => cross2 (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x))) ∘
      fun j => (⟨⟨((D.crSeg r).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩, ⟨0, Nat.succ_pos _⟩⟩, true))).sum =
      ∑ j ∈ Finset.range (L - 1), cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2))) := hmids
  rw [hfirst, hlast, hmids']; ring

/-! ### 3. Vertex-Potential Correction and Uniform `O(1/n)` Per-Arc & Per-Face Bounds -/

/-- Crossing-vertex shoelace correction potential `ψ v := (1 / 2) * cross2 (G_γ.vertexPos v) (D.crPtV v)`. -/
def vertexPotential (D : FineInscribedData γ hne n α P) (v : Fin γ.crossings.length) : ℝ :=
  (1 / 2 : ℝ) * cross2 ((γ.toPlaneGraph hne).vertexPos v) (D.crPtV v)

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

/-- Per-arc `O(1/n)` bound on the vertex-potential-corrected chain shoelace sum. -/
lemma abs_corrected_fwdChain_sub_arc_le (D : FineInscribedData γ hne n α P)
    {v_hi : ℝ} (hv_hi : 0 ≤ v_hi) (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_hi ^ 2)
    (r : Fin (2 * γ.crossings.length)) :
    |(D.fwdChainShoelaceSum r + D.vertexPotential (γ.crossingIdx r) -
      D.vertexPotential (γ.crossingIdx (finNext D.h2K_pos r))) -
      γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r)| ≤
      (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) := by
  set m := P.numVertices
  have hm_eq : m = n := D.hn_eq
  have hn_pos : 0 < n := hm_eq ▸ P.numVertices_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
  set L := D.arcSteps r
  let t : ℕ → ℝ := fun j => a + (j : ℝ) / (m : ℝ)
  have ha := D.startLift_spec r
  have hsp := D.arcSteps_spec r
  set f : ℝ → ℝ := fun s => cross2 (γ.pos s) (γ.vel s)
  have hf_cont : Continuous f := by
    unfold f cross2
    exact ((continuous_fst.comp γ.cont_pos).mul (continuous_snd.comp γ.cont_vel)).sub
      ((continuous_snd.comp γ.cont_pos).mul (continuous_fst.comp γ.cont_vel))
  -- Split `∫_{τ r}^{τ_next r} f` into `[τ r, t 1]`, `[t 1, t L]` (`L - 1` uniform steps), `[t L, τ_next r]`:
  have hint_mid : ∑ j ∈ Finset.range (L - 1), ∫ s in t (j + 1)..t (j + 2), f s =
      ∫ s in t 1..t L, f s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := L - 1)
      (a := fun j => t (j + 1)) (f := f) (μ := volume) (fun k _ => hf_cont.intervalIntegrable _ _)
    have h1 : L - 1 + 1 = L := Nat.sub_add_cancel hsp.1
    simpa only [zero_add, h1] using h
  have hint_full : ∫ s in γ.tau r..γ.tauNext hne r, f s =
      (∫ s in γ.tau r..t 1, f s) + (∫ s in t 1..t L, f s) + (∫ s in t L..γ.tauNext hne r, f s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)]
  -- Endpoint triangle identities:
  set p₀ := γ.pos (γ.tau r)
  set q₀ := D.crPtV (γ.crossingIdx r)
  set p₁ := γ.pos (t 1)
  set pL := γ.pos (t L)
  set p_end := γ.pos (γ.tauNext hne r)
  set q_end := D.crPtV (γ.crossingIdx (finNext D.h2K_pos r))
  have hpos_v : ∀ q : Fin (2 * γ.crossings.length),
      (γ.toPlaneGraph hne).vertexPos (γ.crossingIdx q) = γ.pos (γ.tau q) := fun q => by
    change γ.pos (γ.crossings[(γ.crossingIdx q).1].1) = γ.pos (γ.tau q)
    rcases γ.crossingIdx_spec q with h1 | h2
    · rw [h1]
    · rw [h2]; exact (γ.crossings_spec _ (List.getElem_mem (γ.crossingIdx q).2)).2.2.2.1
  have hp0_eq : (γ.toPlaneGraph hne).vertexPos (γ.crossingIdx r) = p₀ := hpos_v r
  have hpend_eq : (γ.toPlaneGraph hne).vertexPos (γ.crossingIdx (finNext D.h2K_pos r)) = p_end := by
    have h1 := hpos_v (finNext D.h2K_pos r)
    have h2 : γ.pos (γ.tauNext hne r) = γ.pos (γ.tau (finNext D.h2K_pos r)) := by
      unfold tauNext finNext; split_ifs with h
      · simp [Nat.mod_eq_of_lt h]
      · have hlast : r.1 + 1 = 2 * γ.crossings.length := by omega
        simp [hlast, γ.periodic]
    exact h1.trans h2.symm
  have htri_start : cross2 p₀ q₀ + cross2 q₀ p₁ = cross2 p₀ p₁ + cross2 (sub2 q₀ p₀) (sub2 p₁ p₀) := by
    unfold cross2 sub2; ring
  have htri_end : cross2 pL q_end - cross2 p_end q_end =
      cross2 pL p_end + cross2 (sub2 pL p_end) (sub2 q_end p_end) := by
    unfold cross2 sub2; ring
  have hdiff_eq : (D.fwdChainShoelaceSum r + D.vertexPotential (γ.crossingIdx r) -
      D.vertexPotential (γ.crossingIdx (finNext D.h2K_pos r))) -
      γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r) =
      (1 / 2 : ℝ) * (cross2 (sub2 q₀ p₀) (sub2 p₁ p₀) + cross2 (sub2 pL p_end) (sub2 q_end p_end) +
        (cross2 p₀ p₁ - ∫ s in γ.tau r..t 1, f s) +
        (∑ j ∈ Finset.range (L - 1), (cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2))) -
          ∫ s in t (j + 1)..t (j + 2), f s)) +
        (cross2 pL p_end - ∫ s in t L..γ.tauNext hne r, f s)) := by
    rw [D.fwdChainShoelaceSum_eq r]
    unfold vertexPotential RegularC1ClosedCurve.curvedArcSignedArea
    rw [hp0_eq, hpend_eq, hint_full, ← hint_mid, Finset.sum_sub_distrib]
    dsimp only [p₀, q₀, p₁, pL, p_end, q_end, f] at htri_start htri_end ⊢
    linear_combination (1 / 2 : ℝ) * (htri_start + htri_end)
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  -- Bound each of the 5 error terms:
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_rpos
  have hdist_q0 : dist q₀ p₀ ≤ 2 * D.v_max / (n : ℝ) := by
    rw [← hp0_eq]; exact D.dist_crPtV_vertexPos (γ.crossingIdx r)
  have hdist_qend : dist q_end p_end ≤ 2 * D.v_max / (n : ℝ) := by
    rw [← hpend_eq]; exact D.dist_crPtV_vertexPos (γ.crossingIdx (finNext D.h2K_pos r))
  have hmn : (m : ℝ) = (n : ℝ) := congrArg Nat.cast D.hn_eq
  have ha_lo : a ≤ γ.tau r := ha.1
  have ha_hi : γ.tau r < a + 1 / (n : ℝ) := by rw [← hmn]; exact ha.2
  have hL_lo : a + (L : ℝ) / (n : ℝ) ≤ γ.tauNext hne r := by rw [← hmn]; exact hsp.2.2.1
  have hL_hi : γ.tauNext hne r < a + ((L : ℝ) + 1) / (n : ℝ) := by rw [← hmn]; exact hsp.2.2.2.1
  have hdist_p1 : dist p₁ p₀ ≤ v_hi / (n : ℝ) := by
    have hlip := γ.pos_lip hv_hi hbnd (γ.tau r) (t 1)
    have ht1 : t 1 = a + 1 / (n : ℝ) := by dsimp only [t]; rw [hm_eq]; simp
    have hdt : |t 1 - γ.tau r| ≤ 1 / (n : ℝ) := by
      rw [ht1, abs_of_nonneg (by linarith only [ha_hi])]
      linarith only [ha_lo]
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨(by rw [Real.dist_eq]; exact hlip.1.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdt hv_hi)),
            (by rw [Real.dist_eq]; exact hlip.2.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdt hv_hi))⟩
  have hdist_pL : dist pL p_end ≤ v_hi / (n : ℝ) := by
    have hlip := γ.pos_lip hv_hi hbnd (γ.tauNext hne r) (t L)
    have htL : t L = a + (L : ℝ) / (n : ℝ) := by dsimp only [t]; rw [hm_eq]
    have hdt : |t L - γ.tauNext hne r| ≤ 1 / (n : ℝ) := by
      rw [htL, abs_sub_comm, abs_of_nonneg (by linarith only [hL_lo])]
      have : ((L : ℝ) + 1) / (n : ℝ) = (L : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
      linarith only [hL_hi, this]
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨(by rw [Real.dist_eq]; exact hlip.1.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdt hv_hi)),
            (by rw [Real.dist_eq]; exact hlip.2.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdt hv_hi))⟩
  set e1 := cross2 (sub2 q₀ p₀) (sub2 p₁ p₀)
  set e2 := cross2 (sub2 pL p_end) (sub2 q_end p_end)
  set e3 := cross2 p₀ p₁ - ∫ s in γ.tau r..t 1, f s
  set e4 := ∑ j ∈ Finset.range (L - 1), (cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2))) -
    ∫ s in t (j + 1)..t (j + 2), f s)
  set e5 := cross2 pL p_end - ∫ s in t L..γ.tauNext hne r, f s
  have hb1 : |e1| ≤ 4 * D.v_max * v_hi / (n : ℝ) ^ 2 := by
    have h1 := abs_cross2_sub_le q₀ p₀ p₁ p₀
    have h2 : 2 * dist q₀ p₀ * dist p₁ p₀ ≤ 2 * (2 * D.v_max / (n : ℝ)) * (v_hi / (n : ℝ)) := by
      have hmul := mul_le_mul hdist_q0 hdist_p1 dist_nonneg
        (div_nonneg (mul_nonneg (by norm_num) D.hv_max.le) (Nat.cast_nonneg n))
      linarith only [hmul]
    have h3 : 2 * (2 * D.v_max / (n : ℝ)) * (v_hi / (n : ℝ)) = 4 * D.v_max * v_hi / (n : ℝ) ^ 2 := by ring
    exact h1.trans (h2.trans h3.le)
  have hb2 : |e2| ≤ 4 * D.v_max * v_hi / (n : ℝ) ^ 2 := by
    have h1 := abs_cross2_sub_le pL p_end q_end p_end
    have h2 : 2 * dist pL p_end * dist q_end p_end ≤ 2 * (v_hi / (n : ℝ)) * (2 * D.v_max / (n : ℝ)) := by
      have hmul := mul_le_mul hdist_pL hdist_qend dist_nonneg (by positivity : (0 : ℝ) ≤ v_hi / (n : ℝ))
      linarith only [hmul]
    have h3 : 2 * (v_hi / (n : ℝ)) * (2 * D.v_max / (n : ℝ)) = 4 * D.v_max * v_hi / (n : ℝ) ^ 2 := by ring
    exact h1.trans (h2.trans h3.le)
  have hb3 : |e3| ≤ 2 * v_hi ^ 2 / (n : ℝ) ^ 2 := by
    have ht1 : t 1 = a + 1 / (n : ℝ) := by dsimp only [t]; rw [hm_eq]; simp
    have hle : γ.tau r ≤ t 1 := by rw [ht1]; linarith only [ha_hi]
    have hlen : t 1 - γ.tau r ≤ 1 / (n : ℝ) := by rw [ht1]; linarith only [ha_lo]
    have hsq : (t 1 - γ.tau r) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by nlinarith only [sub_nonneg.mpr hle, hlen]
    have hch := γ.abs_cross2_chord_sub_integral_le hv_hi hbnd hle
    have hrew : 2 * v_hi ^ 2 * (1 / (n : ℝ)) ^ 2 = 2 * v_hi ^ 2 / (n : ℝ) ^ 2 := by ring
    exact hch.trans (by nlinarith only [sq_nonneg v_hi, hsq, hrew])
  have hb4 : |e4| ≤ ((L - 1 : ℕ) : ℝ) * (2 * v_hi ^ 2 / (n : ℝ) ^ 2) := by
    calc |e4|
        ≤ ∑ j ∈ Finset.range (L - 1), |cross2 (γ.pos (t (j + 1))) (γ.pos (t (j + 2))) -
            ∫ s in t (j + 1)..t (j + 2), f s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (L - 1), (2 * v_hi ^ 2 / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdiff : t (j + 2) - t (j + 1) = 1 / (n : ℝ) := by dsimp only [t]; rw [hm_eq]; push_cast; ring
          have hle : t (j + 1) ≤ t (j + 2) := by linarith only [hdiff, hinv_pos]
          have hch := γ.abs_cross2_chord_sub_integral_le hv_hi hbnd hle
          rw [hdiff] at hch
          simpa [div_pow, one_pow, div_eq_mul_inv] using hch
      _ = ((L - 1 : ℕ) : ℝ) * (2 * v_hi ^ 2 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hb5 : |e5| ≤ 2 * v_hi ^ 2 / (n : ℝ) ^ 2 := by
    have htL : t L = a + (L : ℝ) / (n : ℝ) := by dsimp only [t]; rw [hm_eq]
    have hle : t L ≤ γ.tauNext hne r := by rw [htL]; exact hL_lo
    have hlen : γ.tauNext hne r - t L ≤ 1 / (n : ℝ) := by
      rw [htL]
      have : ((L : ℝ) + 1) / (n : ℝ) = (L : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
      linarith only [hL_hi, this]
    have hsq : (γ.tauNext hne r - t L) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by nlinarith only [sub_nonneg.mpr hle, hlen]
    have hch := γ.abs_cross2_chord_sub_integral_le hv_hi hbnd hle
    have hrew : 2 * v_hi ^ 2 * (1 / (n : ℝ)) ^ 2 = 2 * v_hi ^ 2 / (n : ℝ) ^ 2 := by ring
    exact hch.trans (by nlinarith only [sq_nonneg v_hi, hsq, hrew])
  -- Combine all 5 bounds and simplify `(L + 1) ≤ n`, `1 ≤ n`:
  have hsum_abs : |e1 + e2 + e3 + e4 + e5| ≤
      (8 * D.v_max * v_hi + (2 * (L : ℝ) + 2) * v_hi ^ 2) / (n : ℝ) ^ 2 := by
    have htri : |e1 + e2 + e3 + e4 + e5| ≤ |e1| + |e2| + |e3| + |e4| + |e5| := by
      have h1 := abs_add_le (e1 + e2 + e3 + e4) e5
      have h2 := abs_add_le (e1 + e2 + e3) e4
      have h3 := abs_add_le (e1 + e2) e3
      have h4 := abs_add_le e1 e2
      linarith only [h1, h2, h3, h4]
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      have : 1 ≤ L := hsp.1; rw [Nat.cast_sub this, Nat.cast_one]
    rw [hL1] at hb4
    have hcomb : 4 * D.v_max * v_hi / (n : ℝ) ^ 2 + 4 * D.v_max * v_hi / (n : ℝ) ^ 2 +
        2 * v_hi ^ 2 / (n : ℝ) ^ 2 + ((L : ℝ) - 1) * (2 * v_hi ^ 2 / (n : ℝ) ^ 2) +
        2 * v_hi ^ 2 / (n : ℝ) ^ 2 =
        (8 * D.v_max * v_hi + (2 * (L : ℝ) + 2) * v_hi ^ 2) / (n : ℝ) ^ 2 := by ring
    linarith only [htri, hb1, hb2, hb3, hb4, hb5, hcomb]
  have hL_le : (L : ℝ) + 1 ≤ (n : ℝ) := by
    have : L + 1 ≤ n := by have := hsp.2.1; omega
    exact_mod_cast this
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hfinal : (1 / 2 : ℝ) * ((8 * D.v_max * v_hi + (2 * (L : ℝ) + 2) * v_hi ^ 2) / (n : ℝ) ^ 2) ≤
      (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) := by
    have hnum : (4 * D.v_max * v_hi + ((L : ℝ) + 1) * v_hi ^ 2) ≤
        (n : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2) := by
      have h1 : 4 * D.v_max * v_hi ≤ (n : ℝ) * (4 * D.v_max * v_hi) :=
        le_mul_of_one_le_left (by positivity [D.hv_max.le]) h1_le_n
      have h2 : ((L : ℝ) + 1) * v_hi ^ 2 ≤ (n : ℝ) * v_hi ^ 2 :=
        mul_le_mul_of_nonneg_right hL_le (sq_nonneg v_hi)
      linarith only [h1, h2]
    have hrew1 : (1 / 2 : ℝ) * ((8 * D.v_max * v_hi + (2 * (L : ℝ) + 2) * v_hi ^ 2) / (n : ℝ) ^ 2) =
        (4 * D.v_max * v_hi + ((L : ℝ) + 1) * v_hi ^ 2) / (n : ℝ) ^ 2 := by ring
    have hrew2 : (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) =
        ((n : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2)) / (n : ℝ) ^ 2 := by
      field_simp [hn_rpos.ne']
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum_abs (by norm_num)).trans hfinal

/-- **Uniform `O(1/n)` Convergence of EVERY Individual Face Area:**
for EVERY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` crossings, EVERY fine
admissible inscribed polygon `P` (`D : FineInscribedData γ hne n α P`), and EVERY face
`f : (γ.toPlaneGraph hne).Face`,
`|P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) - (γ.toPlaneGraph hne).faceSignedArea f| ≤
  (4 * K : ℝ) * (4 * D.v_max * v_hi + v_hi ^ 2) / n`. -/
theorem abs_faceShoelaceArea_sub_faceSignedArea_le (D : FineInscribedData γ hne n α P)
    {v_hi : ℝ} (hv_hi : 0 ≤ v_hi) (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_hi ^ 2)
    (f : (γ.toPlaneGraph hne).Face) :
    |P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) -
      (γ.toPlaneGraph hne).faceSignedArea f| ≤
      (4 * (γ.crossings.length : ℝ)) * (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) := by
  obtain ⟨d₀, rfl⟩ := permOrbitMk_surjective (γ.toPlaneGraph hne).φ f
  set Gγ := γ.toPlaneGraph hne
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
  -- Subtract `0 = htel` and rewrite as a single list sum of per-dart errors!
  have hsub_eq : (L.map D.dartChainShoelaceSum).sum - (L.map Gγ.dartGreenIntegral).sum =
      (L.map fun d => (D.dartChainShoelaceSum d + D.vertexPotential (Gγ.dartVertex d) -
        D.vertexPotential (Gγ.dartVertex (Gγ.α d))) - Gγ.dartGreenIntegral d).sum := by
    have hlin : ∀ (l : List (Fin (2 * γ.crossings.length) × Bool)) (g₁ g₂ g₃ : _ → ℝ),
        (l.map fun x => g₁ x + g₂ x - g₃ x).sum =
          (l.map g₁).sum + (l.map g₂).sum - (l.map g₃).sum := by
      intro l g₁ g₂ g₃; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 := hlin L D.dartChainShoelaceSum
      (fun d => D.vertexPotential (Gγ.dartVertex d) - D.vertexPotential (Gγ.dartVertex (Gγ.α d)))
      Gγ.dartGreenIntegral
    rw [htel, add_zero] at h1
    rw [← h1]; congr 1; refine List.map_congr_left fun d _ => ?_; ring
  rw [hsub_eq]
  set E_arc : ℝ := (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ)
  have hdart_err : ∀ d ∈ L,
      |(D.dartChainShoelaceSum d + D.vertexPotential (Gγ.dartVertex d) -
        D.vertexPotential (Gγ.dartVertex (Gγ.α d))) - Gγ.dartGreenIntegral d| ≤ E_arc := by
    rintro ⟨r, b⟩ _
    cases b
    · have h1 : D.dartChainShoelaceSum (r, false) = -D.fwdChainShoelaceSum r :=
        D.dartChainShoelaceSum_false r
      have h2 : Gγ.dartGreenIntegral (r, false) = -γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r) := by
        change arcGreenIntegral (γ.arcOfIdx hne r).reverse = _
        rw [arcGreenIntegral_reverse, γ.arcGreenIntegral_arcOfIdx hne r]
      have h3 : Gγ.dartVertex (r, false) = γ.crossingIdx (finNext D.h2K_pos r) := rfl
      have h4 : Gγ.dartVertex (Gγ.α (r, false)) = γ.crossingIdx r := rfl
      rw [h1, h2, h3, h4]
      have hneg : (-D.fwdChainShoelaceSum r + D.vertexPotential (γ.crossingIdx (finNext D.h2K_pos r)) -
          D.vertexPotential (γ.crossingIdx r)) - (-γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r)) =
          -((D.fwdChainShoelaceSum r + D.vertexPotential (γ.crossingIdx r) -
            D.vertexPotential (γ.crossingIdx (finNext D.h2K_pos r))) -
            γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r)) := by ring
      rw [hneg, abs_neg]
      exact D.abs_corrected_fwdChain_sub_arc_le hv_hi hbnd r
    · have h1 : D.dartChainShoelaceSum (r, true) = D.fwdChainShoelaceSum r := rfl
      have h2 : Gγ.dartGreenIntegral (r, true) = γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r) :=
        γ.arcGreenIntegral_arcOfIdx hne r
      have h3 : Gγ.dartVertex (r, true) = γ.crossingIdx r := rfl
      have h4 : Gγ.dartVertex (Gγ.α (r, true)) = γ.crossingIdx (finNext D.h2K_pos r) := rfl
      rw [h1, h2, h3, h4]
      exact D.abs_corrected_fwdChain_sub_arc_le hv_hi hbnd r
  have hsum_le : |(L.map fun d => (D.dartChainShoelaceSum d + D.vertexPotential (Gγ.dartVertex d) -
      D.vertexPotential (Gγ.dartVertex (Gγ.α d))) - Gγ.dartGreenIntegral d).sum| ≤
      (L.length : ℝ) * E_arc := by
    have haux : ∀ (l : List (Fin (2 * γ.crossings.length) × Bool)) (g : _ → ℝ),
        (∀ x ∈ l, |g x| ≤ E_arc) → |(l.map g).sum| ≤ (l.length : ℝ) * E_arc := by
      intro l g hg; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hg a List.mem_cons_self
        have h2 := ih (fun x hx => hg x (List.mem_cons_of_mem a hx))
        linarith [abs_add_le (g a) (t.map g).sum]
    exact haux L _ hdart_err
  have hlen_le : L.length ≤ 4 * γ.crossings.length := by
    have hnd : L.Nodup := permOrbitList_nodup Gγ.φ d₀
    have hcard : L.length ≤ Fintype.card (Fin (2 * γ.crossings.length) × Bool) := by
      rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm, mul_assoc, mul_left_comm] using hcard
  have hlen_r : (L.length : ℝ) ≤ 4 * (γ.crossings.length : ℝ) := by exact_mod_cast hlen_le
  have hE_nn : 0 ≤ E_arc := by
    have hn_pos : 0 < n := D.hn_eq ▸ P.numVertices_pos
    exact div_nonneg (by positivity [D.hv_max.le]) (Nat.cast_nonneg n)
  calc |(L.map _).sum| ≤ (L.length : ℝ) * E_arc := hsum_le
    _ ≤ (4 * (γ.crossings.length : ℝ)) * E_arc := mul_le_mul_of_nonneg_right hlen_r hE_nn
    _ = (4 * (γ.crossings.length : ℝ)) * (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) := by
        dsimp only [E_arc]; ring

end FineInscribedData

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
