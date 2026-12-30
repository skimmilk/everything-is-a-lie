/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerNormalBox
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SubdivisionMasterField

/-!
# Automatic Planar Map Construction, Outer-Face Stabilization, and Master-Field Subdivision Identity

For EVERY `γ : GenericPiecewiseC1Loop` (unifying simple `K = 0` and self-crossing `K ≥ 1` loops
with corners):
1. Proves `exists_unique_outerFace_toPlaneGraph`: there is a UNIQUE outer face
   `f_out : γ.toPlaneGraph.Face` with `faceSignedArea f_out < 0`, and `0 < faceSignedArea f`
   for EVERY bounded face `f ≠ f_out`;
2. Constructs **`γ.toPlanarMap : PlanarPiecewiseC1Map γ.GraphVertex γ.GraphEdge`** automatically;
3. Proves `outerFace_stabilizes`: `D.faceEquiv γ.toPlanarMap.outerFace = P.toStraightLineGraph.outerFace`
   for all sufficiently fine corner-preserving partitions;
4. Proves `FinePartitionData.masterField_eq_levy`: whenever the outer face stabilizes,
   `P.toPlanarMap.masterField P.canonicalWalk` equals `levyMasterField` of the intrinsic planar
   map `γ.toPlanarMap`'s face word evaluated at the polygonal bounded-face areas.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory Filter
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

private lemma masterField_subdivision_eq_of_eq {V₁ E₁ V₂ E₂ F₁ F₂ : ℕ} (hF : F₁ = F₂)
    (Γ₁ : PlanarGraph V₁ E₁ F₁) (Γ₂ : PlanarGraph V₂ E₂ F₂)
    (faceEquiv : Fin F₁ ≃ Fin F₂)
    (harea : ∀ f : Fin F₁, Γ₂.area (faceEquiv f) = Γ₁.area f)
    (chain : Fin E₁ → List (Fin E₂ × Bool))
    (hne : ∀ e, chain e ≠ [])
    (part : (Σ e : Fin E₁, Fin (chain e).length) ≃ Fin E₂)
    (hpart : ∀ e (k : Fin (chain e).length), ((chain e)[k.1]'k.2).1 = part ⟨e, k⟩)
    (hface_conj : ∀ (N : ℕ) (f : Fin F₁) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γ₂.faceBoundary (faceEquiv f)) =
        g * edgePathHol (fun e => edgePathHol U (chain e)) (Γ₁.faceBoundary f) * g⁻¹)
    {C₁ : List (Fin E₁ × Bool)} {C₂ : List (Fin E₂ × Bool)}
    (hC₁ : ∃ v₁ : Fin V₁, IsClosedWalk Γ₁.src Γ₁.tgt v₁ C₁)
    (hC₂ : ∃ v₂ : Fin V₂, IsClosedWalk Γ₂.src Γ₂.tgt v₂ C₂)
    (hloop_conj : ∀ (N : ℕ) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U C₂ =
        g * edgePathHol (fun e => edgePathHol U (chain e)) C₁ * g⁻¹) :
    levyMasterField (Γ₂.loopToFaceWord C₂) Γ₂.area =
      levyMasterField (Γ₁.loopToFaceWord C₁) Γ₁.area := by
  subst hF
  exact masterField_subdivision_eq Γ₁ Γ₂ faceEquiv harea chain hne part hpart hface_conj hC₁ hC₂ hloop_conj

private lemma dartToFinStep_α {D_type : Type} [Fintype D_type] [DecidableEq D_type]
    (M : CombinatorialPlanarMap D_type) (x : D_type) :
    M.dartToFinStep (M.α x) = ((M.dartToFinStep x).1, !(M.dartToFinStep x).2) := by
  unfold CombinatorialPlanarMap.dartToFinStep
  refine Prod.ext (congrArg M.edgeEquiv (M.edgeOf_α x)) ?_
  unfold CombinatorialPlanarMap.dartDir
  rw [M.edgeOf_α]
  by_cases h : x = M.repDart (M.edgeOf x)
  · rw [decide_eq_true h, Bool.not_true, decide_eq_false]
    intro hα; exact M.α_no_fixed x (hα.trans h.symm)
  · have hαx : M.α x = M.repDart (M.edgeOf x) := by
      rcases (M.edgeOf_eq_iff (M.repDart (M.edgeOf x)) x).mp (M.edgeOf_repDart _) with h1 | h2
      · exact absurd h1.symm h
      · exact h2.symm
    rw [decide_eq_false h, Bool.not_false, decide_eq_true hαx]

namespace GenericPiecewiseC1Loop

/-! ### 1. Automatic Unique Outer Face, Bounded-Face Positivity, and `toPlanarMap` -/

/-- **Automatic Unique Outer Face and Strict Positivity of EVERY Bounded Face of `γ.toPlaneGraph`:**
for EVERY `γ : GenericPiecewiseC1Loop` (both simple `K = 0` and self-crossing `K ≥ 1`), there
exists a UNIQUE outer face `f_out : γ.toPlaneGraph.Face` with `faceSignedArea f_out < 0` and
`0 < faceSignedArea f` for EVERY bounded face `f ≠ f_out`. -/
theorem exists_unique_outerFace_toPlaneGraph (γ : GenericPiecewiseC1Loop) :
    ∃! f_out : γ.toPlaneGraph.Face,
      γ.toPlaneGraph.faceSignedArea f_out < 0 ∧
      ∀ f : γ.toPlaneGraph.Face, f ≠ f_out → 0 < γ.toPlaneGraph.faceSignedArea f := by
  obtain ⟨c₀, δ_box, hc₀_pos, hδ_box_pos, hbox⟩ := γ.exists_uniform_bounded_face_lower_bound
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  obtain ⟨c_gap, N₀, partSeq, hc_pos, _, hseq⟩ := γ.exists_admissible_partition_seq
  obtain ⟨v_max, δ₀, hv_max, hδ₀_pos, hgen⟩ := γ.exists_inscribedPolygon_generic hc_pos
  let E_const : ℝ := (2 * (γ.numArcs : ℝ)) * (4 * v_max * v_hi + v_hi ^ 2)
  have hE_pos : 0 < E_const + 1 := by positivity
  let δ_pick : ℝ := min (min δ₀ δ_box) (min 1 (c₀ / (2 * (E_const + 1))))
  have hδ_pick_pos : 0 < δ_pick := lt_min (lt_min hδ₀_pos hδ_box_pos) (lt_min zero_lt_one (by positivity))
  obtain ⟨N_δ, hN_δ⟩ := exists_nat_gt (1 / δ_pick)
  let N₁ := max N₀ (max N_δ 1)
  have hN₁_ge : N₀ ≤ N₁ := le_max_left _ _
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hN₁_rpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  set part := partSeq N₁
  have hmesh_pick : part.mesh γ.numPieces_pos < δ_pick := by
    have hle := (hseq N₁ hN₁_ge).1
    have hgt : 1 / δ_pick < (N₁ : ℝ) := lt_of_lt_of_le hN_δ (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have h1 : 1 / (N₁ : ℝ) < δ_pick := by rw [div_lt_iff₀ hN₁_rpos]; linarith only [(div_lt_iff₀ hδ_pick_pos).mp hgt]
    exact hle.trans_lt h1
  have hmesh_0 : part.mesh γ.numPieces_pos < δ₀ :=
    lt_of_lt_of_le hmesh_pick ((min_le_left _ _).trans (min_le_left _ _))
  have hmesh_box : part.mesh γ.numPieces_pos < δ_box :=
    lt_of_lt_of_le hmesh_pick ((min_le_left _ _).trans (min_le_right _ _))
  have hmesh_le1 : part.mesh γ.numPieces_pos ≤ 1 :=
    (lt_of_lt_of_le hmesh_pick ((min_le_right _ _).trans (min_le_left _ _))).le
  have hmesh_err : part.mesh γ.numPieces_pos < c₀ / (2 * (E_const + 1)) :=
    lt_of_lt_of_le hmesh_pick ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcert, hseg_inj, hnot_corner, hcr_iff, hsign, hdist, hV, hE, hF⟩ :=
    hgen part hmesh_0 (hseq N₁ hN₁_ge).2
  let D : FinePartitionData γ part hcert :=
    ⟨hseg_inj, hnot_corner, hcr_iff, hsign, v_max, hv_max, hdist, hV, hE, hF⟩
  let f_out : γ.toPlaneGraph.Face :=
    D.faceEquiv.symm (D.poly.toStraightLineGraph.outerFace D.poly.toStraightLineGraph_isConnected
      D.poly.toStraightLineGraph_nonempty)
  have herr_lt : E_const * part.mesh γ.numPieces_pos < c₀ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (E_const + 1))).mp hmesh_err
    have hH_pos := part.mesh_pos γ.numPieces_pos
    nlinarith only [h1, hH_pos]
  have hpos_bnd : ∀ f : γ.toPlaneGraph.Face, f ≠ f_out → 0 < γ.toPlaneGraph.faceSignedArea f := by
    intro f hf_ne
    have hne_out : D.faceEquiv f ≠ D.poly.toStraightLineGraph.outerFace
        D.poly.toStraightLineGraph_isConnected D.poly.toStraightLineGraph_nonempty := fun h =>
      hf_ne (D.faceEquiv.injective (h.trans (D.faceEquiv.apply_symm_apply _).symm))
    have hlb := hbox part hcert D f hmesh_box hne_out
    have herr := D.abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi (fun k t ht => (hbnd k t ht).2) hmesh_le1 f
    have hlt := herr.trans_lt herr_lt
    linarith only [hlb, (abs_lt.mp hlt).2, hc₀_pos]
  have hneg_out : γ.toPlaneGraph.faceSignedArea f_out < 0 := by
    let : Fintype γ.toPlaneGraph.Face := Fintype.ofFinite _
    have hsum0 : ∑ f : γ.toPlaneGraph.Face, γ.toPlaneGraph.faceSignedArea f = 0 :=
      γ.toPlaneGraph.sum_faceSignedArea_eq_zero
    have hsplit : γ.toPlaneGraph.faceSignedArea f_out +
        ∑ f ∈ Finset.univ.erase f_out, γ.toPlaneGraph.faceSignedArea f = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ f_out)]; exact hsum0
    have hcard_ge : 2 ≤ Fintype.card γ.toPlaneGraph.Face := by
      have hcf := γ.card_face_toPlaneGraph
      rw [Nat.card_eq_fintype_card] at hcf; omega
    have herase_ne : (Finset.univ.erase f_out).Nonempty := by
      have hcard_e : 1 ≤ (Finset.univ.erase f_out).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      exact Finset.card_pos.mp hcard_e
    have hsum_pos : 0 < ∑ f ∈ Finset.univ.erase f_out, γ.toPlaneGraph.faceSignedArea f :=
      Finset.sum_pos (fun f hf => hpos_bnd f (Finset.mem_erase.mp hf).1) herase_ne
    linarith only [hsplit, hsum_pos]
  refine ⟨f_out, ⟨hneg_out, hpos_bnd⟩, fun f' ⟨hneg', _⟩ => ?_⟩
  by_contra hne_f
  linarith only [hneg', hpos_bnd f' hne_f]

/-- **Automatic Planar Piecewise-`C¹` Map of ANY Generic Piecewise-`C¹` Closed Loop with Corners**
(both simple `K = 0` and self-crossing `K ≥ 1`, with zero hand-supplied Euler, outer-face, or
bounded-face positivity proofs). -/
def toPlanarMap (γ : GenericPiecewiseC1Loop) :
    PlanarPiecewiseC1Map γ.GraphVertex γ.GraphEdge where
  toEmbeddedPiecewiseC1Graph := γ.toPlaneGraph
  euler_planar := γ.euler_planar_toPlaneGraph
  outerFace := Classical.choose γ.exists_unique_outerFace_toPlaneGraph
  boundedFace_area_pos := (Classical.choose_spec γ.exists_unique_outerFace_toPlaneGraph).1.2

lemma toPlanarMap_outerFace_neg (γ : GenericPiecewiseC1Loop) :
    γ.toPlaneGraph.faceSignedArea γ.toPlanarMap.outerFace < 0 :=
  (Classical.choose_spec γ.exists_unique_outerFace_toPlaneGraph).1.1

/-- **Outer-Face Stabilization:**
for any speed bound `v_bound > 0`, there exists `δ_out > 0` such that for EVERY fine admissible
corner-preserving partition `part` with `part.mesh < δ_out` and `D.v_max ≤ v_bound`,
`D.faceEquiv` maps `γ.toPlanarMap.outerFace` to `D.poly.toStraightLineGraph.outerFace`. -/
theorem outerFace_stabilizes (γ : GenericPiecewiseC1Loop) (v_bound : ℝ) (hv_b : 0 < v_bound) :
    ∃ δ_out : ℝ, 0 < δ_out ∧
      ∀ (part : CornerPreservingPartition γ.numPieces) (hcert : γ.InscribedGenericCert part)
        (D : γ.FinePartitionData part hcert),
        part.mesh γ.numPieces_pos < δ_out → D.v_max ≤ v_bound →
          D.faceEquiv γ.toPlanarMap.outerFace =
            D.poly.toStraightLineGraph.outerFace D.poly.toStraightLineGraph_isConnected
              D.poly.toStraightLineGraph_nonempty := by
  obtain ⟨c₀, δ_box, hc₀_pos, hδ_box_pos, hbox⟩ := γ.exists_uniform_bounded_face_lower_bound
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  let E_const : ℝ := (2 * (γ.numArcs : ℝ)) * (4 * v_bound * v_hi + v_hi ^ 2)
  have hE_pos : 0 < E_const + 1 := by positivity
  let δ_out : ℝ := min δ_box (min 1 (c₀ / (E_const + 1)))
  refine ⟨δ_out, lt_min hδ_box_pos (lt_min zero_lt_one (by positivity)), fun part hcert D hmesh hv_le_b => ?_⟩
  by_contra hne_out
  have hmesh_box : part.mesh γ.numPieces_pos < δ_box := lt_of_lt_of_le hmesh (min_le_left _ _)
  have hmesh_le1 : part.mesh γ.numPieces_pos ≤ 1 :=
    (lt_of_lt_of_le hmesh ((min_le_right _ _).trans (min_le_left _ _))).le
  have hmesh_err : part.mesh γ.numPieces_pos < c₀ / (E_const + 1) :=
    lt_of_lt_of_le hmesh ((min_le_right _ _).trans (min_le_right _ _))
  have hlb := hbox part hcert D γ.toPlanarMap.outerFace hmesh_box hne_out
  have herr := D.abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi (fun k t ht => (hbnd k t ht).2)
    hmesh_le1 γ.toPlanarMap.outerFace
  have hH_pos := part.mesh_pos γ.numPieces_pos
  have hmono : (2 * (γ.numArcs : ℝ)) * (4 * D.v_max * v_hi + v_hi ^ 2) * part.mesh γ.numPieces_pos ≤
      E_const * part.mesh γ.numPieces_pos := by
    apply mul_le_mul_of_nonneg_right _ hH_pos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hv_le_b, hv_hi]) (by positivity)
  have hlt_c0 : E_const * part.mesh γ.numPieces_pos < c₀ := by
    have h1 := (lt_div_iff₀ hE_pos).mp hmesh_err
    nlinarith only [h1, hH_pos]
  have hneg := γ.toPlanarMap_outerFace_neg
  have hdiff := (abs_lt.mp (herr.trans_lt (hmono.trans_lt hlt_c0))).2
  linarith only [hlb, hneg, hdiff]

/-! ### 2. Exact Polygonal-to-Curved Master-Field Subdivision Identity -/

namespace FinePartitionData

variable {γ : GenericPiecewiseC1Loop} {part : CornerPreservingPartition γ.numPieces}
  {hcert : γ.InscribedGenericCert part}

/-- `Fin`-indexed edge subdivision chain mapping each undirected edge of `γ.toPlanarMap` to its
oriented chain of `Fin`-indexed edges in `D.poly.toPlanarMap`. -/
def finChain (D : FinePartitionData γ part hcert)
    (e₁ : Fin γ.toPlanarMap.toCombinatorialPlanarMap.numEdges) :
    List (Fin D.poly.toPlanarMap.toCombinatorialPlanarMap.numEdges × Bool) :=
  let Mγ := γ.toPlanarMap.toCombinatorialPlanarMap
  let Mn := D.poly.toPlanarMap.toCombinatorialPlanarMap
  (D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Mn.dartToFinStep

lemma finChain_ne_nil (D : FinePartitionData γ part hcert)
    (e₁ : Fin γ.toPlanarMap.toCombinatorialPlanarMap.numEdges) : D.finChain e₁ ≠ [] := by
  simp only [finChain, ne_eq, List.map_eq_nil_iff]
  exact D.dartChain_ne_nil _

private lemma dartChain_α (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) :
    D.dartChain (γ.toPlanarMap.toCombinatorialPlanarMap.α d) =
      (D.dartChain d).reverse.map D.poly.toPlanarMap.toCombinatorialPlanarMap.α := by
  rcases d with ⟨r, b⟩; cases b
  · change D.dartChain (r, true) =
      (D.dartChain (r, false)).reverse.map D.poly.toPlanarMap.toCombinatorialPlanarMap.α
    simp only [dartChain, Bool.false_eq_true, ↓reduceIte, ← List.map_reverse, List.map_map,
      List.reverse_reverse]
    have hαα : ((⇑D.poly.toPlanarMap.toCombinatorialPlanarMap.α) ∘ (⇑D.poly.toStraightLineGraph.α)) = id :=
      funext fun ⟨e, dir⟩ => by cases dir <;> rfl
    rw [hαα, List.map_id]
  · rfl

lemma finChain_flatMap (D : FinePartitionData γ part hcert) (W : List (γ.GraphEdge × Bool)) :
    (W.flatMap D.dartChain).map D.poly.toPlanarMap.toCombinatorialPlanarMap.dartToFinStep =
      (W.map γ.toPlanarMap.toCombinatorialPlanarMap.dartToFinStep).flatMap (fun s =>
        if s.2 then D.finChain s.1 else (D.finChain s.1).reverse.map fun t => (t.1, !t.2)) := by
  let Mγ := γ.toPlanarMap.toCombinatorialPlanarMap
  let Mn := D.poly.toPlanarMap.toCombinatorialPlanarMap
  induction W with
  | nil => simp
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]
    congr 1
    have hdt := Mγ.dartEquivEdgeBool.left_inv d
    dsimp only [CombinatorialPlanarMap.dartEquivEdgeBool, Equiv.coe_fn_mk] at hdt
    change (D.dartChain d).map Mn.dartToFinStep =
      if Mγ.dartDir d = true then D.finChain (Mγ.edgeEquiv (Mγ.edgeOf d))
      else (D.finChain (Mγ.edgeEquiv (Mγ.edgeOf d))).reverse.map fun t => (t.1, !t.2)
    by_cases hdir : Mγ.dartDir d = true
    · rw [if_pos hdir] at hdt; rw [if_pos hdir]
      dsimp only [finChain]; rw [Mγ.edgeEquiv.symm_apply_apply, hdt]
    · rw [if_neg hdir] at hdt; rw [if_neg hdir]
      rw [← hdt, D.dartChain_α, List.map_map, List.map_reverse]
      dsimp only [finChain]
      rw [Mγ.edgeEquiv.symm_apply_apply, Mγ.edgeOf_α, Mγ.edgeOf_repDart, List.map_reverse, List.map_map]
      exact congrArg List.reverse (List.map_congr_left fun x _ => dartToFinStep_α Mn x)

lemma finChain_bijective (D : FinePartitionData γ part hcert) :
    Function.Bijective
      (fun p : Σ e₁ : Fin γ.toPlanarMap.toCombinatorialPlanarMap.numEdges,
          Fin (D.finChain e₁).length =>
        ((D.finChain p.1)[p.2.1]'p.2.2).1) := by
  set Mγ := γ.toPlanarMap.toCombinatorialPlanarMap
  set Mn := D.poly.toPlanarMap.toCombinatorialPlanarMap
  have hedge_bij : ∀ e : D.poly.Edge,
      ∃! p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length,
        ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1 = e := by
    intro e
    obtain ⟨r, hr_mem, hr_uniq⟩ := D.edge_mem_fwdChain_unique e
    let e₁ : Fin Mγ.numEdges := Mγ.edgeEquiv (Mγ.edgeOf (r, true))
    have hrep_fst : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).1 = r := by
      rw [Mγ.edgeEquiv.symm_apply_apply]
      rcases (Mγ.edgeOf_eq_iff (Mγ.repDart (Mγ.edgeOf (r, true))) (r, true)).mp
        (Mγ.edgeOf_repDart _) with h1 | h2
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h2
    have hmem_e : ∃ x ∈ D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁)), x.1 = e := by
      cases hb : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).2
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, false) := Prod.ext hrep_fst hb
        rw [heq]; refine ⟨(e, false), ?_, rfl⟩
        dsimp only [dartChain]; exact List.mem_map.mpr ⟨(e, true), List.mem_reverse.mpr hr_mem, rfl⟩
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, true) := Prod.ext hrep_fst hb
        rw [heq]; exact ⟨(e, true), hr_mem, rfl⟩
    rcases hmem_e with ⟨x, hx_mem, hx_fst⟩
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx_mem
    refine ⟨⟨e₁, ⟨k, by simpa [finChain] using hk⟩⟩, by simpa [hxk] using hx_fst, ?_⟩
    rintro ⟨e₂, k₂⟩ hk₂
    set d₂ := Mγ.repDart (Mγ.edgeEquiv.symm e₂)
    set z := (D.dartChain d₂)[k₂.1]'(by simpa [finChain] using k₂.2)
    have hz_mem : z ∈ D.dartChain d₂ := List.getElem_mem _
    have hz_fst : z.1 = e := hk₂
    have he_in_fwd : (e, true) ∈ D.fwdChain d₂.1 := by
      cases hdb : d₂.2
      · have hd2 : d₂ = (d₂.1, false) := Prod.ext rfl hdb
        rw [hd2] at hz_mem; simp only [dartChain, Bool.false_eq_true, ↓reduceIte] at hz_mem
        rcases List.mem_map.mp hz_mem with ⟨y, hy, hy_eq⟩
        rw [List.mem_reverse] at hy
        have hye : y = (e, true) := Prod.ext ((congrArg Prod.fst hy_eq).trans hz_fst) (D.fwdChain_snd_true _ hy)
        rwa [← hye]
      · have hd2 : d₂ = (d₂.1, true) := Prod.ext rfl hdb
        rw [hd2] at hz_mem
        have hye : z = (e, true) := Prod.ext hz_fst (D.fwdChain_snd_true _ hz_mem)
        rwa [← hye]
    have hd2_r : d₂.1 = r := hr_uniq d₂.1 he_in_fwd
    have he₂_eq : e₂ = e₁ := by
      dsimp only [e₁]; apply Mγ.edgeEquiv.symm.injective
      rw [Mγ.edgeEquiv.symm_apply_apply, ← Mγ.edgeOf_repDart (Mγ.edgeEquiv.symm e₂)]
      exact (Mγ.edgeOf_eq_iff d₂ (r, true)).mpr (by
        cases hb : d₂.2
        · exact Or.inr (Prod.ext hd2_r hb)
        · exact Or.inl (Prod.ext hd2_r hb))
    subst he₂_eq
    have hnd_e : ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst).Nodup := by
      cases hb : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).2
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, false) := Prod.ext hrep_fst hb
        rw [heq]; simp only [dartChain, Bool.false_eq_true, ↓reduceIte, List.map_map, List.map_reverse]
        have hcomp : (Prod.fst ∘ ⇑D.poly.toStraightLineGraph.α) = (Prod.fst : D.poly.Edge × Bool → D.poly.Edge) := rfl
        rw [hcomp, List.nodup_reverse]
        exact List.Nodup.map_on (fun x hx y hy hxy => Prod.ext hxy
          ((D.fwdChain_snd_true r hx).trans (D.fwdChain_snd_true r hy).symm)) (D.fwdChain_nodup r)
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, true) := Prod.ext hrep_fst hb
        rw [heq]
        exact List.Nodup.map_on (fun x hx y hy hxy => Prod.ext hxy
          ((D.fwdChain_snd_true r hx).trans (D.fwdChain_snd_true r hy).symm)) (D.fwdChain_nodup r)
    have hk_eq : k₂.1 = k := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd_e
      have h1 : ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst)[k₂.1]'(by simpa [finChain] using k₂.2) =
          ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst)[k]'(by simpa using hk) := by
        simp only [List.getElem_map]; exact hk₂.trans (hxk ▸ hx_fst).symm
      exact congrArg Fin.val (@hinj ⟨k₂.1, by simpa [finChain] using k₂.2⟩ ⟨k, by simpa using hk⟩ h1)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
  have hedge_edgeOf_bij : Function.Bijective (fun e : D.poly.Edge => Mn.edgeEquiv (Mn.edgeOf (e, true))) := by
    refine ⟨fun e₁ e₂ h => ?_, fun j => ?_⟩
    · have h1 := Mn.edgeEquiv.injective h
      rcases (Mn.edgeOf_eq_iff (e₁, true) (e₂, true)).mp h1 with h2 | h2
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.fst h2
    · set x := Mn.repDart (Mn.edgeEquiv.symm j)
      refine ⟨x.1, ?_⟩
      have hx : Mn.edgeOf (x.1, true) = Mn.edgeOf x := by
        rcases x with ⟨e, b⟩; cases b
        · exact (Mn.edgeOf_α (e, true)).symm
        · rfl
      dsimp only; rw [hx, Mn.edgeOf_repDart, Mn.edgeEquiv.apply_symm_apply]
  have hmap_eq : ∀ p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length,
      ((D.finChain p.1)[p.2.1]'p.2.2).1 =
        Mn.edgeEquiv (Mn.edgeOf
          (((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1, true)) := by
    intro ⟨e₁, k⟩
    simp only [finChain, List.getElem_map, CombinatorialPlanarMap.dartToFinStep]
    congr 1
    set x := (D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁)))[k.1]'(by simpa [finChain] using k.2)
    rcases x with ⟨e, b⟩; cases b
    · exact Mn.edgeOf_α (e, true)
    · rfl
  have hbij1 : Function.Bijective (fun p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length =>
      ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1) :=
    ⟨fun p₁ p₂ h => by obtain ⟨_, _, hu⟩ := hedge_bij _; exact (hu p₁ h).trans (hu p₂ rfl).symm,
     fun e => let ⟨p, hp, _⟩ := hedge_bij e; ⟨p, hp⟩⟩
  have hcomp : (fun p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length => ((D.finChain p.1)[p.2.1]'p.2.2).1) =
      (fun e : D.poly.Edge => Mn.edgeEquiv (Mn.edgeOf (e, true))) ∘
      (fun p => ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1) :=
    funext hmap_eq
  rw [hcomp]; exact hedge_edgeOf_bij.comp hbij1

/-- **Exact Polygonal-to-Curved Master-Field Subdivision Identity:**
whenever `D.faceEquiv` maps `γ.toPlanarMap.outerFace` to `D.poly.toStraightLineGraph.outerFace`,
`D.poly.toPlanarMap.masterField D.poly.canonicalWalk` equals `levyMasterField` of the intrinsic
piecewise-`C¹` planar map's face word evaluated at the polygonal bounded-face areas. -/
theorem masterField_eq_levy (D : FinePartitionData γ part hcert)
    (hout : D.faceEquiv γ.toPlanarMap.outerFace =
      D.poly.toStraightLineGraph.outerFace D.poly.toStraightLineGraph_isConnected
        D.poly.toStraightLineGraph_nonempty) :
    let Mγ := γ.toPlanarMap.toCombinatorialPlanarMap
    let Γγ := γ.toPlanarMap.toPlanarGraph
    D.poly.toPlanarMap.masterField D.poly.canonicalWalk =
      levyMasterField (Γγ.loopToFaceWord (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk))
        (fun i => D.poly.toStraightLineGraph.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)) := by
  intro Mγ Γγ
  set Mn := D.poly.toPlanarMap.toCombinatorialPlanarMap
  set Γn := D.poly.toPlanarMap.toPlanarGraph
  set Gn := D.poly.toStraightLineGraph
  set hconn := D.poly.toStraightLineGraph_isConnected
  set hneP := D.poly.toStraightLineGraph_nonempty
  let fEmb : γ.toPlaneGraph.Face ≃ Mn.Face := D.faceEquiv.trans (Gn.faceToEmbedded hconn hneP)
  have hfEmb_out : fEmb Mγ.outerFace = Mn.outerFace := by
    change Gn.faceToEmbedded hconn hneP (D.faceEquiv γ.toPlanarMap.outerFace) =
      Gn.faceToEmbedded hconn hneP (Gn.outerFace hconn hneP)
    rw [hout]
  have hfEmb_mk : ∀ d, fEmb (permOrbitMk γ.toPlaneGraph.φ d) =
      permOrbitMk Mn.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) := fun d => by
    change Gn.faceToEmbedded hconn hneP (D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ d)) = _
    rw [(D.faceEquiv_spec).1 d, Gn.faceToEmbedded_mk hconn hneP]; rfl
  have hF_eq : Mγ.numFaces - 1 = Mn.numFaces - 1 := by
    have : Mγ.numFaces = Mn.numFaces := Nat.card_congr fEmb
    omega
  let bFaceEquiv : Mγ.BoundedFace ≃ Mn.BoundedFace :=
    { toFun := fun ⟨f, hf⟩ => ⟨fEmb f, fun h => hf (fEmb.injective (h.trans hfEmb_out.symm))⟩
      invFun := fun ⟨g, hg⟩ => ⟨fEmb.symm g, fun h => hg (by rw [← hfEmb_out, ← h, fEmb.apply_symm_apply])⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (fEmb.symm_apply_apply f)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (fEmb.apply_symm_apply g) }
  let finFaceEquiv : Fin (Mγ.numFaces - 1) ≃ Fin (Mn.numFaces - 1) :=
    (Mγ.boundedFaceEquiv.trans bFaceEquiv).trans Mn.boundedFaceEquiv.symm
  let A_poly : Fin (Mγ.numFaces - 1) → ℝ :=
    fun i => Gn.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)
  have hA_poly_pos : ∀ i : Fin (Mγ.numFaces - 1), 0 < A_poly i := fun i =>
    (D.poly.genericPolygonalLoop_masterField_theorem.2.1 (D.faceEquiv (Mγ.peeledFace i).1)
      (fun h => (Mγ.peeledFace i).2 (D.faceEquiv.injective (h.trans hout.symm)))).1
  let Γ₁ := Γγ.withAreas A_poly hA_poly_pos
  have harea_match : ∀ i : Fin (Mγ.numFaces - 1), Γn.area (finFaceEquiv i) = Γ₁.area i := by
    intro i
    change D.poly.toPlanarMap.boundedFaceArea (Mn.peeledFace (finFaceEquiv i)) = A_poly i
    have hpeel : Mn.peeledFace (finFaceEquiv i) = bFaceEquiv (Mγ.peeledFace i) :=
      Mn.boundedFaceEquiv.apply_symm_apply _
    rw [hpeel]
    obtain ⟨d, hd⟩ := permOrbitMk_surjective γ.toPlaneGraph.φ (Mγ.peeledFace i).1
    change (Gn.toEmbeddedGraph hconn hneP).faceSignedArea (fEmb (Mγ.peeledFace i).1) =
      Gn.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)
    rw [← hd, hfEmb_mk d, (D.faceEquiv_spec).1 d]
    exact Gn.toEmbeddedGraph_faceSignedArea hconn hneP _
  let edgePart : (Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length) ≃ Fin Mn.numEdges :=
    Equiv.ofBijective _ D.finChain_bijective
  have hface_conj : ∀ (N : ℕ) (i : Fin (Mγ.numFaces - 1)) (U : Fin Mn.numEdges → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γn.faceBoundary (finFaceEquiv i)) =
        g * edgePathHol (fun e => edgePathHol U (D.finChain e)) (Γ₁.faceBoundary i) * g⁻¹ := by
    intro N i U
    set d₁ := Mγ.peeledAnchorDart i
    set d₂ := Mn.peeledAnchorDart (finFaceEquiv i)
    have hpeel : Mn.peeledFace (finFaceEquiv i) = bFaceEquiv (Mγ.peeledFace i) :=
      Mn.boundedFaceEquiv.apply_symm_apply _
    have hmk_eq : permOrbitMk Gn.φ d₂ = permOrbitMk Gn.φ ((D.dartChain d₁).head (D.dartChain_ne_nil d₁)) := by
      apply (Gn.faceToEmbedded hconn hneP).injective
      rw [Gn.faceToEmbedded_mk hconn hneP, Gn.faceToEmbedded_mk hconn hneP]
      change Mn.faceOf d₂ = permOrbitMk Mn.φ ((D.dartChain d₁).head (D.dartChain_ne_nil d₁))
      rw [Mn.faceOf_peeledAnchorDart, hpeel]
      change fEmb (Mγ.peeledFace i).1 = _
      rw [← Mγ.faceOf_peeledAnchorDart i]; exact hfEmb_mk d₁
    obtain ⟨A, B, hAB1, hAB2⟩ := (D.faceEquiv_spec).2.2 d₁ d₂ hmk_eq
    have hMn_φ : Mn.φ = Gn.φ := Gn.toEmbeddedGraph_φ hconn hneP
    have hbd₂ : Γn.faceBoundary (finFaceEquiv i) = (B ++ A).map Mn.dartToFinStep := by
      change (permOrbitList Mn.φ d₂).map Mn.dartToFinStep = _
      rw [hMn_φ, hAB2]
    have hbd₁ : (A ++ B).map Mn.dartToFinStep =
        (Γ₁.faceBoundary i).flatMap (fun s =>
          if s.2 then D.finChain s.1 else (D.finChain s.1).reverse.map fun t => (t.1, !t.2)) := by
      rw [← hAB1]; exact D.finChain_flatMap (permOrbitList γ.toPlaneGraph.φ d₁)
    rw [hbd₂, List.map_append]
    obtain ⟨g, hg⟩ := edgePathHol_append_conj U (A.map Mn.dartToFinStep) (B.map Mn.dartToFinStep)
    refine ⟨g, ?_⟩
    rw [hg, ← List.map_append, hbd₁, ← edgePathHol_flatMap_chain]
  have hloop_conj : ∀ (N : ℕ) (U : Fin Mn.numEdges → CompactU N),
      ∃ g : CompactU N, edgePathHol U (D.poly.toPlanarMap.cycleToFinWalk D.poly.canonicalWalk) =
        g * edgePathHol (fun e => edgePathHol U (D.finChain e))
          (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk) * g⁻¹ := by
    intro N U
    refine ⟨1, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    unfold PlanarPiecewiseC1Map.cycleToFinWalk
    rw [← D.canonicalWalk_flatMap_eq, D.finChain_flatMap, ← edgePathHol_flatMap_chain]
  have hC₁ : ∃ v₁ : Fin Mγ.numVertices, IsClosedWalk Γ₁.src Γ₁.tgt v₁
      (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk) :=
    ⟨_, γ.toPlanarMap.isClosedCycle_to_isClosedWalk γ.isClosedCycle_canonicalWalk⟩
  have hC₂ : ∃ v₂ : Fin Mn.numVertices, IsClosedWalk Γn.src Γn.tgt v₂
      (D.poly.toPlanarMap.cycleToFinWalk D.poly.canonicalWalk) :=
    ⟨_, D.poly.toPlanarMap.isClosedCycle_to_isClosedWalk D.poly.isClosedCycle_canonicalWalk⟩
  have hsub := masterField_subdivision_eq_of_eq hF_eq Γ₁ Γn finFaceEquiv harea_match D.finChain
    D.finChain_ne_nil edgePart (fun _ _ => rfl) hface_conj hC₁ hC₂ hloop_conj
  have hword_eq : Γ₁.loopToFaceWord (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk) =
      Γγ.loopToFaceWord (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk) :=
    Γγ.loopToFaceWord_withAreas A_poly hA_poly_pos _
  change levyMasterField (Γn.loopToFaceWord (D.poly.toPlanarMap.cycleToFinWalk D.poly.canonicalWalk)) Γn.area = _
  rw [hsub, hword_eq]; rfl

end FinePartitionData

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
