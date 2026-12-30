/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessLShape
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessBowtie
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessDoubleSquare
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessTrefoil

/-!
# 2D Yang–Mills Master Field for All Generic Closed Polygonal Curves

Unified entry point for the automatic planarity, positive 2D Lebesgue face-enclosure, and
large-`N` `U(N)`/`SU(N)` Lévy master-field theory of **all generic transversely self-intersecting
closed polygonal curves in `ℝ²`**.

## What is proved

1. **Explicit generic hypotheses (`GenericPolygonalLoop`):**
   A finite cyclic sequence of `m ≥ 3` vertices in `ℝ²` with nonzero edge lengths, no collinear
   fold-back at corners, no vertex lying on a non-incident segment, transverse pairwise
   intersections of non-adjacent segments, and no triple intersections.
   Polygonal curves naturally have sharp corners at non-crossing original vertices; a curve with
   a corner at a crossing is excluded by the no-vertex-on-segment condition and is not of type
   `ImmersedPiecewiseC1Loop`.

2. **Automatic PSLG subdivision, planarity, and connected-component Lebesgue areas:**
   For every `γ : GenericPolygonalLoop`, without any manual planarity or area hypotheses:
   - finiteness of crossings and connectedness of the subdivided straight-line graph
     `γ.toStraightLineGraph`,
   - degree `2` at every original vertex (`GenericPolygonalLoop.degree_original_vertex`) and
     degree `4` with strictly alternating strands at every crossing vertex
     (`GenericPolygonalLoop.degree_crossing_vertex`),
   - Euler's formula `|V| - |E| + |F| = 2` (`StraightLineGraph.euler_formula`),
   - explicit bijection `γ.faceComponentEquiv : γ.toStraightLineGraph.Face ≃ ConnectedComponents ↥(γ.loopImageᶜ)`
     matching combinatorial face cycles of the planar map to the connected components of
     `ℝ² \ im(γ)`,
   - exact positive 2D Lebesgue measure `volume Ω_f = ofReal (faceShoelaceArea f) > 0` and
     `FaceEnclosure` for every bounded face (`GenericPolygonalLoop.toFaceEnclosure`),
   - large-`N` `U(N)` and `SU(N)` convergence to `γ.toPlanarMap.masterField γ.canonicalWalk`
     together with exact `ISO⁺(2)` translation and rotation invariance
     (`GenericPolygonalLoop.genericPolygonalLoop_masterField_theorem`).

3. **Four concrete polygonal witnesses with exact closed-form master-field values:**
   - **Non-convex L-shaped simple polygon with corners** (`lShapeLoop a ha`):
     `V = 6, E = 6, F = 2`, limit `exp(-a / 2)` for all `a > 0` (and `exp(-3 / 2)` at `a = 3`).
   - **Self-crossing polygonal bowtie / figure-eight with corners** (`bowtieLoop a b ha hb`):
     `V = 5, E = 6, F = 3`, limit `exp(-(a + b) / 2)` for all `a, b > 0`.
   - **3-crossing trefoil-shadow polygon** (`trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃`):
     `V = 9, E = 12, F = 5`, central triangle area `t > 0` (winding `+2`) and three petal areas
     `p₁, p₂, p₃ > 0` (winding `+1`), exact limit `exp(-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`,
     strictly negative at `t = 2`.
   - **Double-wound nested orthogonal square polygon** (`doubleSquareLoop s t hs ht`):
     `V = 9, E = 10, F = 3`, inner square area `t > 0` (winding `+2`) and outer strip area
     `s > 0` (winding `+1`), exact limit `exp(-s / 2 - t) * (1 - t)`, strictly negative at `t = 2`.

## Scope

This module proves automatic planarity, positive 2D Lebesgue face enclosures, and `U(N)`/`SU(N)`
large-`N` master-field limits for **all generic closed polygonal curves in `ℝ²`** (with arbitrary
non-convexity, arbitrary finite crossing count, and arbitrary winding numbers). General curved
non-polygonal `C¹` loops and arbitrary finite-length rectifiable curves require a further
polygonal-approximation limit and remain open.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped Real Classical
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-- **Master Theorem for 2D Yang–Mills Master Field on All Generic Closed Polygonal Curves:**
packages the general automatic PSLG / Euler / connected-component Lebesgue `FaceEnclosure` /
`U(N)` & `SU(N)` large-`N` convergence / `ISO⁺(2)` invariance theorem for every
`γ : GenericPolygonalLoop`, together with the four concrete exact-value polygonal witnesses
(non-convex L-shape, self-crossing bowtie, 3-crossing trefoil shadow, and double-wound nested
square, including strict non-positivity witnesses). -/
theorem yang_mills_2d_polygonal_planar_master_field_master :
    -- (1) General theorem for ALL generic transversely self-intersecting closed polygonal curves:
    (∀ γ : GenericPolygonalLoop,
      let G := γ.toStraightLineGraph
      let hconn := γ.toStraightLineGraph_isConnected
      let hne := γ.toStraightLineGraph_nonempty
      -- Euler formula `V - E + F = 2`
      ((Fintype.card γ.Vertex : ℤ) - (Fintype.card γ.Edge : ℤ) + (Nat.card G.Face : ℤ) = 2) ∧
      -- Degree 2 at every original vertex
      (∀ u : Fin γ.numVertices, (G.fiberList (γ.origVertex u)).length = 2) ∧
      -- Degree 4 with alternating strands at every pairwise crossing
      (∀ {i j : Fin γ.numVertices} (h : γ.Crosses i j),
        let vc : γ.Vertex := ⟨γ.crossingPoint i j, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, rfl⟩⟩)⟩
        (G.fiberList vc).length = 4 ∧
        (∀ d : γ.Edge × Bool, G.dartVertex d = vc →
          (d.1.1 = i ∨ d.1.1 = j) ∧
          (d.1.1 = i → (G.σ d).1.1 = j) ∧
          (d.1.1 = j → (G.σ d).1.1 = i))) ∧
      -- Explicit bijection between combinatorial faces and connected components of `ℝ² \ im(γ)`
      Nonempty (G.Face ≃ ConnectedComponents ↥(γ.loopImageᶜ)) ∧
      -- Strictly positive 2D Lebesgue measure and `FaceEnclosure` for every bounded face
      (∀ f : G.Face, f ≠ G.outerFace hconn hne →
        0 < G.faceShoelaceArea f ∧
        MeasureTheory.volume (G.faceRegion hconn hne f) =
          ENNReal.ofReal (G.faceShoelaceArea f) ∧
        Nonempty (γ.toPlanarMap.toEmbeddedPiecewiseC1Graph.FaceEnclosure
          (G.faceToEmbedded hconn hne f))) ∧
      -- Large-`N` `U(N)` and `SU(N)` convergence to the Lévy master field
      (Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
          (nhds (γ.toPlanarMap.masterField γ.canonicalWalk : ℂ)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then γ.toPlanarMap.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
          atTop (nhds (γ.toPlanarMap.masterField γ.canonicalWalk : ℂ))) ∧
      -- Exact `ISO⁺(2)` translation and rotation invariance
      (∀ a : ℝ × ℝ, (γ.toPlanarMap.translate a).masterField γ.canonicalWalk =
          γ.toPlanarMap.masterField γ.canonicalWalk) ∧
      (∀ θ : ℝ, (γ.toPlanarMap.rotate θ).masterField γ.canonicalWalk =
          γ.toPlanarMap.masterField γ.canonicalWalk)) ∧
    -- (2) Non-convex L-shaped simple polygon (`a > 0` → `exp(-a / 2)`, concrete `a = 3` → `exp(-3 / 2)`):
    (∀ (a : ℝ) (ha : 0 < a),
      let γ := lShapeLoop a ha
      Fintype.card γ.Vertex = 6 ∧ Fintype.card γ.Edge = 6 ∧
      Nat.card γ.toStraightLineGraph.Face = 2 ∧
      γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-a / 2) ∧
      Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds ((Real.exp (-a / 2) : ℝ) : ℂ))) ∧
    ((lShapeLoop 3 (by norm_num)).toPlanarMap.masterField (lShapeLoop 3 (by norm_num)).canonicalWalk =
      Real.exp (-3 / 2)) ∧
    -- (3) Self-crossing polygonal bowtie / figure-eight (`a, b > 0` → `exp(-(a + b) / 2)`):
    (∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      let γ := bowtieLoop a b ha hb
      Fintype.card γ.Vertex = 5 ∧ Fintype.card γ.Edge = 6 ∧
      Nat.card γ.toStraightLineGraph.Face = 3 ∧
      γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(a + b) / 2) ∧
      Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds ((Real.exp (-(a + b) / 2) : ℝ) : ℂ))) ∧
    -- (4) 3-crossing trefoil-shadow polygon (`exp(-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)` & negativity at `t = 2`):
    (∀ (t p₁ p₂ p₃ : ℝ) (ht : 0 < t) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃),
      let γ := trefoilShadowLoop t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
      Fintype.card γ.Vertex = 9 ∧ Fintype.card γ.Edge = 12 ∧
      Nat.card γ.toStraightLineGraph.Face = 5 ∧
      γ.toPlanarMap.masterField γ.canonicalWalk =
        Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) ∧
      Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds ((Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t) : ℝ) : ℂ))) ∧
    (∀ (p₁ p₂ p₃ : ℝ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃),
      let γ := trefoilShadowLoop 2 p₁ p₂ p₃ (by norm_num) hp₁ hp₂ hp₃
      γ.toPlanarMap.masterField γ.canonicalWalk < 0) ∧
    -- (5) Double-wound nested orthogonal square (`exp(-s / 2 - t) * (1 - t)` & negativity at `t = 2`):
    (∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t),
      let γ := doubleSquareLoop s t hs ht
      Fintype.card γ.Vertex = 9 ∧ Fintype.card γ.Edge = 10 ∧
      Nat.card γ.toStraightLineGraph.Face = 3 ∧
      γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) ∧
      Tendsto (fun N : ℕ => γ.toPlanarMap.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ))) ∧
    (∀ (s : ℝ) (hs : 0 < s),
      let γ := doubleSquareLoop s 2 hs (by norm_num)
      γ.toPlanarMap.masterField γ.canonicalWalk < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    have hgen := γ.genericPolygonalLoop_masterField_theorem
    refine ⟨hgen.1,
      fun u => (γ.degree_original_vertex u).2.2,
      fun h => γ.degree_crossing_vertex h,
      ⟨γ.faceComponentEquiv⟩,
      fun f hf => ⟨(hgen.2.1 f hf).1, (hgen.2.1 f hf).2, ⟨γ.toFaceEnclosure f hf⟩⟩,
      hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2⟩
  · intro a ha
    have h := lShapeLoop_masterField a ha
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact lShapeLoop_area_three.1
  · intro a b ha hb
    have h := bowtieLoop_masterField a b ha hb
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
    have h := trefoilShadowLoop_masterField t p₁ p₂ p₃ ht hp₁ hp₂ hp₃
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro p₁ p₂ p₃ hp₁ hp₂ hp₃
    exact trefoilShadowLoop_strictly_negative p₁ p₂ p₃ hp₁ hp₂ hp₃
  · intro s t hs ht
    have h := doubleSquareLoop_masterField s t hs ht
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro s hs
    exact doubleSquareLoop_strictly_negative s hs

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
