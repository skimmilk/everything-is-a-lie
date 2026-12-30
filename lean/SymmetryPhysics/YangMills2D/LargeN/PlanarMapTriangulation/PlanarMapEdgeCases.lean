/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.PlanarMapWitnesses

/-!
# Edge-Case Planar Maps and Torus Non-Example

Explicitly verifies that `CombinatorialPlanarMap` and `toPlanarGraph` handle all topological
edge cases cleanly without exclusion, and confirms that non-planar (higher-genus) rotation systems
are excluded by Euler's sphere formula:

1. **Self-Loop at a Single Vertex (`selfLoopMap`):** `D = Fin 2`, `|V| = 1, |E| = 1, |F| = 2`
   (`1 - 1 + 2 = 2`), `0` primal tree edges, `1` non-tree edge (the self-loop).
2. **Parallel-Edge Bigon (`bigonMap`):** `D = Fin 4`, `|V| = 2, |E| = 2, |F| = 2` (`2 - 2 + 2 = 2`),
   two distinct parallel edges joining the same pair of vertices.
3. **Tree with Zero Bounded Faces (`singleEdgeTreeMap`):** `D = Fin 2`, `|V| = 2, |E| = 1, |F| = 1`
   (`2 - 1 + 1 = 2`), `|F| - 1 = 0` bounded faces, `1` primal tree edge, `0` non-tree edges.
4. **Torus Non-Example (`torus_not_combinatorialPlanarMap`):** `D = Fin 4`, `α = (0 1)(2 3)`,
   `σ = (0 2 1 3)` gives a connected dart rotation system with `|V| = 1, |E| = 2, |F| = 1`,
   Euler characteristic `1 - 2 + 1 = 0 ≠ 2`, proving no `CombinatorialPlanarMap` realizes it.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

open SymmetryPhysics.YangMills2D.PlanarGraphReduction

/-! ### 1. Self-Loop at a Single Vertex (`|V| = 1, |E| = 1, |F| = 2`) -/

private def swap2 : Fin 2 → Fin 2
  | 0 => 1 | 1 => 0

/-- Single-vertex self-loop planar map (`|V| = 1, |E| = 1, |F| = 2`, `1 - 1 + 2 = 2`). -/
def selfLoopMap : CombinatorialPlanarMap (Fin 2) :=
  let α := permOfInvol swap2 (by decide)
  let σ := permOfInvol swap2 (by decide)
  let vL : Fin 2 → Fin 1 := ![0, 0]
  let eL : Fin 2 → Fin 1 := ![0, 0]
  let fL : Fin 2 → Fin 2 := ![0, 1]
  mkFinPlanarMap (0 : Fin 2) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 2)

open Classical in
lemma selfLoopMap_counts :
    selfLoopMap.numVertices = 1 ∧ selfLoopMap.numEdges = 1 ∧ selfLoopMap.numFaces = 2 ∧
    selfLoopMap.srcEdge (selfLoopMap.edgeOf (0 : Fin 2)) =
      selfLoopMap.tgtEdge (selfLoopMap.edgeOf (0 : Fin 2)) ∧
    selfLoopMap.primalTree.edgeFinset.card = 0 := by
  have hV : selfLoopMap.numVertices = 1 :=
    natCard_permOrbit_fin selfLoopMap.σ (![0, 0] : Fin 2 → Fin 1) (by decide) (by decide) (by decide)
  have hE : selfLoopMap.numEdges = 1 :=
    natCard_permOrbit_fin selfLoopMap.α (![0, 0] : Fin 2 → Fin 1) (by decide) (by decide) (by decide)
  have hF : selfLoopMap.numFaces = 2 :=
    natCard_permOrbit_fin selfLoopMap.φ (![0, 1] : Fin 2 → Fin 2) (by decide) (by decide) (by decide)
  have hloop : selfLoopMap.srcEdge (selfLoopMap.edgeOf (0 : Fin 2)) =
      selfLoopMap.tgtEdge (selfLoopMap.edgeOf (0 : Fin 2)) := by
    unfold CombinatorialPlanarMap.srcEdge CombinatorialPlanarMap.tgtEdge
    have h01 : selfLoopMap.vertexOf (0 : Fin 2) = selfLoopMap.vertexOf (1 : Fin 2) := by
      rw [CombinatorialPlanarMap.vertexOf, CombinatorialPlanarMap.vertexOf, permOrbitMk_eq_iff]
      exact ⟨1, rfl⟩
    generalize hrep : selfLoopMap.repDart (selfLoopMap.edgeOf (0 : Fin 2)) = d
    fin_cases d
    · exact h01
    · exact h01.symm
  have hT : selfLoopMap.primalTree.edgeFinset.card = 0 := by
    rw [selfLoopMap.card_primalTree_edges, hV]
  exact ⟨hV, hE, hF, hloop, hT⟩

/-! ### 2. Parallel-Edge Bigon (`|V| = 2, |E| = 2, |F| = 2`) -/

private def bigonAlphaFun : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private def bigonSigmaFun : Fin 4 → Fin 4
  | 0 => 2 | 2 => 0 | 1 => 3 | 3 => 1

/-- Parallel-edge bigon planar map (`|V| = 2, |E| = 2, |F| = 2`, two parallel edges joining the
same pair of vertices). -/
def bigonMap : CombinatorialPlanarMap (Fin 4) :=
  let α := permOfInvol bigonAlphaFun (by decide)
  let σ := permOfInvol bigonSigmaFun (by decide)
  let vL : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  let eL : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let fL : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  mkFinPlanarMap (0 : Fin 4) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 4)

lemma bigonMap_counts :
    bigonMap.numVertices = 2 ∧ bigonMap.numEdges = 2 ∧ bigonMap.numFaces = 2 ∧
    bigonMap.edgeOf (0 : Fin 4) ≠ bigonMap.edgeOf (2 : Fin 4) ∧
    bigonMap.vertexOf (0 : Fin 4) = bigonMap.vertexOf (2 : Fin 4) ∧
    bigonMap.vertexOf (1 : Fin 4) = bigonMap.vertexOf (3 : Fin 4) := by
  have hV : bigonMap.numVertices = 2 :=
    natCard_permOrbit_fin bigonMap.σ (![0, 1, 0, 1] : Fin 4 → Fin 2)
      (by decide) (by decide) (by decide)
  have hE : bigonMap.numEdges = 2 :=
    natCard_permOrbit_fin bigonMap.α (![0, 0, 1, 1] : Fin 4 → Fin 2)
      (by decide) (by decide) (by decide)
  have hF : bigonMap.numFaces = 2 :=
    natCard_permOrbit_fin bigonMap.φ (![0, 1, 1, 0] : Fin 4 → Fin 2)
      (by decide) (by decide) (by decide)
  have hne : bigonMap.edgeOf (0 : Fin 4) ≠ bigonMap.edgeOf (2 : Fin 4) := by
    intro h
    rcases (bigonMap.edgeOf_eq_iff (0 : Fin 4) (2 : Fin 4)).mp h with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  have hv02 : bigonMap.vertexOf (0 : Fin 4) = bigonMap.vertexOf (2 : Fin 4) := by
    rw [CombinatorialPlanarMap.vertexOf, CombinatorialPlanarMap.vertexOf, permOrbitMk_eq_iff]
    exact ⟨1, rfl⟩
  have hv13 : bigonMap.vertexOf (1 : Fin 4) = bigonMap.vertexOf (3 : Fin 4) := by
    rw [CombinatorialPlanarMap.vertexOf, CombinatorialPlanarMap.vertexOf, permOrbitMk_eq_iff]
    exact ⟨1, rfl⟩
  exact ⟨hV, hE, hF, hne, hv02, hv13⟩

/-! ### 3. Tree with Zero Bounded Faces (`|V| = 2, |E| = 1, |F| = 1`) -/

/-- Single-edge tree planar map (`K₂`: `|V| = 2, |E| = 1, |F| = 1`, `0` bounded faces). -/
def singleEdgeTreeMap : CombinatorialPlanarMap (Fin 2) :=
  let α := permOfInvol swap2 (by decide)
  let σ := Equiv.refl (Fin 2)
  let vL : Fin 2 → Fin 2 := ![0, 1]
  let eL : Fin 2 → Fin 1 := ![0, 0]
  let fL : Fin 2 → Fin 1 := ![0, 0]
  mkFinPlanarMap (0 : Fin 2) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (0 : Fin 2)

lemma singleEdgeTreeMap_counts :
    singleEdgeTreeMap.numVertices = 2 ∧
    singleEdgeTreeMap.numEdges = 1 ∧
    singleEdgeTreeMap.numFaces = 1 ∧
    singleEdgeTreeMap.numFaces - 1 = 0 ∧
    (∀ {N : ℕ}, 1 ≤ N →
      uNPlanarExpect N (singleEdgeTreeMap.toPlanarGraph (fun _ => 1) (fun _ => zero_lt_one))
        (fun _ => 1) = 1) := by
  have hV : singleEdgeTreeMap.numVertices = 2 :=
    natCard_permOrbit_fin singleEdgeTreeMap.σ (![0, 1] : Fin 2 → Fin 2)
      (by decide) (by decide) (by decide)
  have hE : singleEdgeTreeMap.numEdges = 1 :=
    natCard_permOrbit_fin singleEdgeTreeMap.α (![0, 0] : Fin 2 → Fin 1)
      (by decide) (by decide) (by decide)
  have hF : singleEdgeTreeMap.numFaces = 1 :=
    natCard_permOrbit_fin singleEdgeTreeMap.φ (![0, 0] : Fin 2 → Fin 1)
      (by decide) (by decide) (by decide)
  exact ⟨hV, hE, hF, by omega,
    (singleEdgeTreeMap.combinatorialPlanarMap_partition_eq_one
      (fun _ => 1) (fun _ => zero_lt_one)).1⟩

/-! ### 4. Torus Non-Example (`|V| = 1, |E| = 2, |F| = 1`, `|V| - |E| + |F| = 0 ≠ 2`) -/

private def torusAlphaFun : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private def torusSigmaFun : Fin 4 → Fin 4
  | 0 => 2 | 2 => 1 | 1 => 3 | 3 => 0

private def torusSigmaInvFun : Fin 4 → Fin 4
  | 2 => 0 | 1 => 2 | 3 => 1 | 0 => 3

/-- Edge involution `α = (0 1)(2 3)` of the 1-vertex, 2-edge torus map. -/
def torusAlpha : Equiv.Perm (Fin 4) := permOfInvol torusAlphaFun (by decide)

/-- Vertex rotation `σ = (0 2 1 3)` of the 1-vertex, 2-edge torus map. -/
def torusSigma : Equiv.Perm (Fin 4) := permOfFuns torusSigmaFun torusSigmaInvFun (by decide) (by decide)

/-- **Torus Non-Example (Exclusion of Genus `g = 1` Maps):**
the 1-vertex, 2-edge, 1-face torus rotation system satisfies the fixed-point-free edge involution
and dart-graph connectivity axioms, yet has Euler characteristic `1 - 2 + 1 = 0 ≠ 2`, so no
`CombinatorialPlanarMap (Fin 4)` realizes `(torusAlpha, torusSigma)`. -/
theorem torus_not_combinatorialPlanarMap :
    (∀ d : Fin 4, torusAlpha (torusAlpha d) = d) ∧
    (∀ d : Fin 4, torusAlpha d ≠ d) ∧
    (∀ d₁ d₂ : Fin 4,
      Relation.ReflTransGen (fun x y => y = torusAlpha x ∨ y = torusSigma x) d₁ d₂) ∧
    (Nat.card (PermOrbit torusSigma) = 1 ∧
     Nat.card (PermOrbit torusAlpha) = 2 ∧
     Nat.card (PermOrbit (torusSigma * torusAlpha)) = 1) ∧
    ¬∃ M : CombinatorialPlanarMap (Fin 4), M.α = torusAlpha ∧ M.σ = torusSigma := by
  have hinv : ∀ d : Fin 4, torusAlpha (torusAlpha d) = d := by decide
  have hne : ∀ d : Fin 4, torusAlpha d ≠ d := by decide
  have hconn : ∀ d₁ d₂ : Fin 4,
      Relation.ReflTransGen (fun x y => y = torusAlpha x ∨ y = torusSigma x) d₁ d₂ :=
    dartConnected_of_bfs torusAlpha torusSigma 0 hinv (by decide)
  have hV : Nat.card (PermOrbit torusSigma) = 1 :=
    natCard_permOrbit_fin torusSigma (![0, 0, 0, 0] : Fin 4 → Fin 1)
      (by decide) (by decide) (by decide)
  have hE : Nat.card (PermOrbit torusAlpha) = 2 :=
    natCard_permOrbit_fin torusAlpha (![0, 0, 1, 1] : Fin 4 → Fin 2)
      (by decide) (by decide) (by decide)
  have hF : Nat.card (PermOrbit (torusSigma * torusAlpha)) = 1 :=
    natCard_permOrbit_fin (torusSigma * torusAlpha) (![0, 0, 0, 0] : Fin 4 → Fin 1)
      (by decide) (by decide) (by decide)
  refine ⟨hinv, hne, hconn, ⟨hV, hE, hF⟩, ?_⟩
  rintro ⟨M, hα, hσ⟩
  have heul := M.euler_sphere
  rw [hα, hσ, hV, hE, hF] at heul
  norm_num at heul

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
