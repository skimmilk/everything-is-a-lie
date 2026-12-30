/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.PlanarMapEdgeCases

/-!
# Master Entry Point: Combinatorial Planar Map Triangulation & Lévy's Master Field

Transitively imports all modules in `SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation`
(`CombinatorialPlanarMap`, `MultigraphSpanningTree`, `PlanarTreeDuality`, `PlanarGraphBridge`,
`PlanarMapWitnesses`, and `PlanarMapEdgeCases`) and packages the unified theorem
`yang_mills_2d_combinatorial_planar_map_master`:

1. **First-Principles Combinatorial Planar Map (`CombinatorialPlanarMap D`):**
   defined purely from a finite nonempty dart type `D`, a fixed-point-free edge involution `α`, a
   vertex rotation `σ` (with face-boundary permutation `φ := σ * α`), dart-graph connectivity,
   Euler's sphere planarity formula `|V| - |E| + |F| = 2` (with `2 |E| = |D|`), and a
   distinguished outer face `outerFace` — with zero spanning-tree, triangular-order, or
   face-lasso data supplied as input.
2. **von Staudt's Planar Spanning-Tree Duality (All Edge Cases Covered):**
   for every `M : CombinatorialPlanarMap D` — including maps with self-loops, parallel edges,
   bridges (edges with the same face on both sides), and trees with no bounded faces (`|F| = 1`,
   `0` bounded faces) — constructs a rooted primal spanning tree `T` (`|T| = |V| - 1`) and proves
   that `E \ T` (`|E \ T| = |F| - 1`) forms a spanning tree `T*` of the dual graph rooted at
   `outerFace`, every non-tree edge separates two distinct faces, and every bridge belongs to `T`.
3. **Automatic Triangulation & Reduction to Lévy's Master Field:**
   peeling `T*` in reverse discovery order constructs `M.toPlanarGraph` and composes with
   `yang_mills_2d_planar_graph_driver_reduction_master` to prove exact `U(N)`/`SU(N)`/`SU(2)`
   Haar pushforwards, automatic `Z = 1`, exact `SU(2)` Borel measure pushforward and probability
   normalization, Driver's reduction to independent faces, uniform compact-box `O(1 / N²)`
   convergence, all-tuple factorization to `levyMasterField`, and `O(1 / N²)` two-loop covariance
   decay.
4. **Concrete Witnesses and Torus Non-Example:**
   triangle (`3, 3, 2`), square (`4, 4, 2`), two-face domino (`6, 7, 3`), tetrahedron `K₄`
   (`4, 6, 4`), bridged two-triangles (`6, 7, 3`, certifying bridge-in-tree), self-loop
   (`1, 1, 2`), parallel-edge bigon (`2, 2, 2`), single-edge tree (`2, 1, 1`, `0` bounded faces),
   and the 1-vertex 2-edge 1-face torus non-example (`1 - 2 + 1 = 0 ≠ 2`) excluded by
   `CombinatorialPlanarMap`.

**Scope:** covers arbitrary finite connected combinatorial planar maps (closed edge walks on
finite planar graphs, including self-loops, parallel edges, bridges, and trees with `F = 1`),
and does **not** cover arbitrary continuous or piecewise-`C¹` loops in `ℝ²`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

noncomputable section

open Classical

/-- **Unified Master Theorem for Combinatorial Planar Map Triangulation and Lévy's Master Field:**
derives primal/dual spanning-tree duality, automatic triangular peeling (`M.toPlanarGraph`), exact
edge-variable Haar and `SU(2)` Borel pushforwards, `Z = 1`, Driver's exact reduction, uniform
`O(1 / N²)` convergence, all-tuple factorization to `levyMasterField`, and `O(1 / N²)` two-loop
covariance decay for every finite connected combinatorial planar map `M` (covering self-loops,
parallel edges, bridges, and `F = 1` trees), together with concrete witnesses and the genus-1
torus non-example. -/
theorem yang_mills_2d_combinatorial_planar_map_master :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D),
      2 * M.numEdges = Fintype.card D ∧
      M.primalTree.edgeFinset.card = M.numVertices - 1 ∧
      Fintype.card M.NonTreeEdge = M.numFaces - 1 ∧
      M.dualTree.edgeFinset = Finset.univ ∧
      (∀ e : M.NonTreeEdge, M.faceLeft e.1 ≠ M.faceRight e.1) ∧
      (∀ e : M.Edge, M.faceLeft e = M.faceRight e → e ∈ M.primalTree.edgeFinset)) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D)
        (area : M.BoundedFace → ℝ) (hArea : ∀ f, 0 < area f),
      let Γ := M.toPlanarGraph area hArea
      ((∀ {N : ℕ}, 1 ≤ N →
          MeasurePreserving (Γ.lassoMap (G := CompactU N))
            (Measure.pi fun _ : Fin M.numEdges => uNHaarMeasure N)
            (Measure.pi fun _ : Fin (M.numFaces - 1) => uNHaarMeasure N)) ∧
        (∀ N : ℕ,
          MeasurePreserving (Γ.lassoMap (G := CompactSU N))
            (Measure.pi fun _ : Fin M.numEdges => suNHaarMeasure N)
            (Measure.pi fun _ : Fin (M.numFaces - 1) => suNHaarMeasure N)) ∧
        MeasurePreserving (Γ.lassoMap (G := CompactSU 2))
          (Measure.pi fun _ : Fin M.numEdges => su2HaarMeasure)
          (Measure.pi fun _ : Fin (M.numFaces - 1) => su2HaarMeasure)) ∧
      (Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
          Measure.pi (fun f : Fin (M.numFaces - 1) => su2HeatKernelMeasure (Γ.area f)) ∧
        IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM)) ∧
      ((∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N Γ (fun _ => 1) = 1) ∧
        (∀ {N : ℕ} (h2 : 2 ≤ N), suNPlanarExpect N h2 Γ (fun _ => 1) = 1))) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D)
        (area : M.BoundedFace → ℝ) (hArea : ∀ f, 0 < area f)
        (γs : List (List (Fin M.numEdges × Bool))),
      (∀ γ ∈ γs, ∃ v₀ : Fin M.numVertices, IsClosedWalk M.finSrc M.finTgt v₀ γ) →
      let Γ := M.toPlanarGraph area hArea
      ((∀ {N : ℕ}, 1 ≤ N →
          uNPlanarLoopExpect N Γ γs =
            uNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area) ∧
        (∀ {N : ℕ} (h2 : 2 ≤ N),
          suNPlanarLoopExpect N h2 Γ γs =
            suNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area)) ∧
      (∀ {B : ℝ}, 0 < B →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (M.numFaces - 1) → ℝ}
            (hA : ∀ f : Fin (M.numFaces - 1), 0 < A f ∧ A f ≤ B),
          ∀ {N : ℕ}, 1 ≤ N →
            ‖uNPlanarLoopExpect N (Γ.withAreas A (fun f => (hA f).1)) γs -
              (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
              C / (N : ℝ) ^ 2) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (M.numFaces - 1) → ℝ}
            (hA : ∀ f : Fin (M.numFaces - 1), 0 < A f ∧ A f ≤ B),
          ∀ {N : ℕ} (h2 : 2 ≤ N),
            ‖suNPlanarLoopExpect N h2 (Γ.withAreas A (fun f => (hA f).1)) γs -
              (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
              C / (N : ℝ) ^ 2)) ∧
      (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ γs) atTop
          (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then suNPlanarLoopExpect N h2 Γ γs else 0) atTop
          (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)))) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D)
        (area : M.BoundedFace → ℝ) (hArea : ∀ f, 0 < area f)
        {v₁ v₂ : Fin M.numVertices} {γ₁ γ₂ : List (Fin M.numEdges × Bool)},
      IsClosedWalk M.finSrc M.finTgt v₁ γ₁ → IsClosedWalk M.finSrc M.finTgt v₂ γ₂ →
      let Γ := M.toPlanarGraph area hArea
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
        ‖uNPlanarLoopExpect N Γ [γ₁, γ₂] -
          uNPlanarLoopExpect N Γ [γ₁] * uNPlanarLoopExpect N Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
        ‖suNPlanarLoopExpect N h2 Γ [γ₁, γ₂] -
          suNPlanarLoopExpect N h2 Γ [γ₁] * suNPlanarLoopExpect N h2 Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2)) ∧
    ((triangleMap.numVertices = 3 ∧ triangleMap.numEdges = 3 ∧ triangleMap.numFaces = 2) ∧
      (squareMap.numVertices = 4 ∧ squareMap.numEdges = 4 ∧ squareMap.numFaces = 2) ∧
      (dominoMap.numVertices = 6 ∧ dominoMap.numEdges = 7 ∧ dominoMap.numFaces = 3) ∧
      (tetrahedronMap.numVertices = 4 ∧ tetrahedronMap.numEdges = 6 ∧ tetrahedronMap.numFaces = 4) ∧
      (bridgedTrianglesMap.numVertices = 6 ∧ bridgedTrianglesMap.numEdges = 7 ∧
        bridgedTrianglesMap.numFaces = 3 ∧
        bridgedTrianglesMap.isTreeEdgeFin
          (bridgedTrianglesMap.edgeEquiv (bridgedTrianglesMap.edgeOf (6 : Fin 14))) = true) ∧
      (selfLoopMap.numVertices = 1 ∧ selfLoopMap.numEdges = 1 ∧ selfLoopMap.numFaces = 2) ∧
      (bigonMap.numVertices = 2 ∧ bigonMap.numEdges = 2 ∧ bigonMap.numFaces = 2) ∧
      (singleEdgeTreeMap.numVertices = 2 ∧ singleEdgeTreeMap.numEdges = 1 ∧
        singleEdgeTreeMap.numFaces = 1) ∧
      ¬∃ M : CombinatorialPlanarMap (Fin 4), M.α = torusAlpha ∧ M.σ = torusSigma) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D _ _ M
    exact ⟨M.two_mul_numEdges_eq_card_darts, M.card_primalTree_edges, M.card_nonTreeEdge,
      M.dualTree_edgeFinset_eq_univ, M.nonTreeEdge_distinct_faces, fun _ h => M.bridge_mem_primalTree h⟩
  · intro D _ _ M area hArea
    exact ⟨M.combinatorialPlanarMap_haar_pushforward area hArea,
      M.combinatorialPlanarMap_su2_measure_pushforward area hArea,
      M.combinatorialPlanarMap_partition_eq_one area hArea⟩
  · intro D _ _ M area hArea γs hclosed
    exact ⟨M.combinatorialPlanarMap_driver_reduction area hArea γs hclosed,
      fun hB => M.combinatorialPlanarMap_levy_rate_box area hArea γs hclosed hB,
      M.combinatorialPlanarMap_levy_factorization area hArea γs hclosed⟩
  · intro D _ _ M area hArea _ _ _ _ hγ₁ hγ₂
    exact M.combinatorialPlanarMap_twoLoop_cov_rate area hArea hγ₁ hγ₂
  · exact ⟨triangleMap_counts, squareMap_counts, dominoMap_counts, tetrahedronMap_counts,
      ⟨bridgedTrianglesMap_counts.1, bridgedTrianglesMap_counts.2.1, bridgedTrianglesMap_counts.2.2,
        bridgedTrianglesMap_bridge_in_tree.2⟩,
      ⟨selfLoopMap_counts.1, selfLoopMap_counts.2.1, selfLoopMap_counts.2.2.1⟩,
      ⟨bigonMap_counts.1, bigonMap_counts.2.1, bigonMap_counts.2.2.1⟩,
      ⟨singleEdgeTreeMap_counts.1, singleEdgeTreeMap_counts.2.1, singleEdgeTreeMap_counts.2.2.1⟩,
      torus_not_combinatorialPlanarMap.2.2.2.2⟩

end

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
