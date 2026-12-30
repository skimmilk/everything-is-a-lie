/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerSmoothEmbeddings
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.MixedCurvedCornerWitnesses

/-!
# 2D Yang–Mills Large-`N` Lévy Master Field Limit for General Generic Piecewise-`C¹` Closed Loops with Corners

Unified entry point proving the **corner-preserving inscribed-polygon approximation limit**
`lim_{mesh → 0} (lim_{N → ∞} 𝔼_{G(N)}[W_{P(γ)}])` (`G(N) = U(N)` or `SU(N)`) for **ALL generic
piecewise-`C¹` closed loops with corners in `ℝ²`**, simultaneously generalizing and bridging both
`PolygonalPlanarMasterField` (`GenericPolygonalLoop`) and `CurvedC1Approximation`
(`SimpleC1ClosedLoop` and `GenericImmersedC1Loop`).

## Explicit Hypotheses (`GenericPiecewiseC1Loop`)

A `GenericPiecewiseC1Loop` consists of `m ≥ 1` regular `C¹` pieces `γ_0, …, γ_{m-1} : [0, 1] → ℝ²`
satisfying:
1. **Continuous closure and nonvanishing one-sided velocities:** `γ_k(1) = γ_{k+1}(0)` at the `m`
   corner vertices `v_k := γ_k(0)`, and `γ_k'(t) ≠ 0` on all of `[0, 1]` (including both endpoints
   `0` and `1`).
2. **Cusps explicitly excluded (`no_cusp`):** at every corner `v_k`, the outgoing tangent
   `v_out := γ_k'(0)` and backward incoming tangent `v_in := -γ_{k-1}'(1)` are not positively
   collinear (`cross2 v_out v_in = 0 → dot2 v_out v_in < 0`, equivalently corner angle
   `θ_k ∈ (0, 2π)`). Smooth `π`-angle joints satisfy `dot2 < 0` and are allowed, so smooth `C¹`
   closed curves embed directly as `m = 1` loops.
3. **No corners on crossings & finitely many transverse double crossings:** every self-intersection
   lies strictly in the open interior `(0, 1)` of its `C¹` piece(s) (never at a corner vertex), is
   transverse (`cross2 (γ'_{k₁}(t₁)) (γ'_{k₂}(t₂)) ≠ 0`), and has multiplicity `2` (no triple points
   and no overlapping segments).

## What is Proved

1. **Corner-Preserving Inscribed-Polygon Subdivision & Planar-Map Stabilization:**
   For every `γ : GenericPiecewiseC1Loop` and every admissible sequence of corner-preserving
   partitions `partSeq` (which always preserve all `m` corner vertices `v_0, …, v_{m-1}`) with
   `mesh → 0`:
   - Pigeonhole existence of admissible corner-preserving partition sequences with `mesh → 0`
     (`exists_admissible_partition_seq`),
   - automatic `GenericPolygonalLoop` for all sufficiently fine mesh (`mesh < δ_stab`), with
     corner neighborhoods protected by the non-cusp hypothesis and exact crossing bijection,
   - combinatorial planar-map stabilization `e_n : γ.toPlaneGraph.Face ≃ P_n.toStraightLineGraph.Face`
     preserving `outerFace`, automatic Euler's formula `(m + K) - (m + 2 K) + |F| = 2`, and
     automatic intrinsic curved planar map `γ.toPlanarMap` with strictly positive bounded face
     areas,
   - `O(mesh)` convergence of the 2D Lebesgue area of **every bounded face** of `P_n` to the
     corresponding bounded face area of `γ`.
2. **Order of Limits & Approximation-Independence:**
   Taking **`N → ∞` first** for each fixed fine corner-preserving inscribed polygon `P_n` yields
   `U(N)` and `SU(N)` convergence to `P_n.toPlanarMap.masterField P_n.canonicalWalk`; taking
   **`mesh → 0` second** yields convergence to `γ.toPlanarMap.masterField γ.canonicalWalk`
   (`tendsto_piecewiseC1_masterField`). Any two admissible corner-preserving partition sequences
   with `mesh → 0` yield the exact same limit (`piecewiseC1_masterField_limit_unique`). For simple
   loops (`K = 0`), no admissibility hypothesis is needed and the limit is `exp(-|A(γ)| / 2)`
   (`tendsto_simple_piecewiseC1_masterField`).
3. **Concrete Check Witnesses (Polygonal, Smooth `C¹`, and Genuine Mixed Curved-Plus-Corners):**
   - **Polygonal:** non-convex L-shape (`lShapeLoop a ha`, 6 `90°` corners) → `exp(-a / 2)` and
     self-crossing bowtie polygon (`bowtieLoop a b ha hb`, 4 sharp corners, 1 crossing) →
     `exp(-(a + b) / 2)` via `GenericPolygonalLoop.toGenericPiecewiseC1Loop`.
   - **Smooth `C¹`:** circle (`circleC1Loop r hr`) → `exp(-π r² / 2)`, non-star-shaped horseshoe
     (`horseshoeC1Loop`) → `exp(-5 π² / 24)` via `SimpleC1ClosedLoop.toGenericPiecewiseC1Loop`, and
     smooth curved figure-eight (`figureEightShiftedLoop`) → `exp(-4 / 3)`.
   - **Genuine mixed curved-plus-corners:**
     - **D-shape** (`dShapeLoop r hr`: semicircle + straight diameter, 2 genuine `90°` corners,
       exact Green & 2D Lebesgue area `π r² / 2`) → `exp(-π r² / 4)`,
     - **Curved-lobe bowtie** (`curvedBowtieLoop`: right semicircular arc + 3 straight edges,
       4 genuine sharp corners, 1 transverse crossing at `(0, 0)`, exact bounded face areas
       `1 + π / 2` and `1`) → `exp(-1 - π / 4)`.

## Order of Limits & Open Boundary

- **Order of limits:** Throughout this module, `N → ∞` is taken **first** for each fixed fine
  corner-preserving inscribed polygon `P_n`, and `mesh → 0` is taken **second**. Interchanging
  `lim_{mesh → 0}` and `lim_{N → ∞}` would require an `N`-error bound uniform across polygons of
  growing edge count and is **not** claimed here.
- **Open boundary:** General finite-length rectifiable curves (with possible cusps, corners at
  crossings, infinitely many crossings, or non-`C¹` arcs) remain open.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

/-- **Master Theorem for 2D Yang–Mills Large-`N` Lévy Master Field on General Generic Piecewise-`C¹`
Closed Loops with Corners:**
packages:
1. the general `GenericPiecewiseC1Loop` theorem (Pigeonhole admissible corner-preserving partitions,
   automatic Euler formula, planar-map stabilization, per-face Lebesgue area convergence, and
   `N → ∞` first then `mesh → 0` second `U(N)`/`SU(N)` convergence to
   `γ.toPlanarMap.masterField γ.canonicalWalk`),
2. explicit independence of the choice of corner-preserving inscribed polygon sequence,
3. the simple-loop (`K = 0`) specialization converging to `Real.exp (-|γ.curvedSignedArea| / 2)`,
4. concrete polygonal witnesses (`lShapeLoop` → `exp(-a / 2)`, `bowtieLoop` → `exp(-(a + b) / 2)`),
5. concrete smooth `C¹` witnesses (`circleC1Loop` → `exp(-π r² / 2)`,
   `horseshoeC1Loop` → `exp(-5 π² / 24)`, `figureEightShiftedLoop` → `exp(-4 / 3)`),
6. genuine mixed curved-plus-corners witnesses (`dShapeLoop` with 2 `90°` corners → `exp(-π r² / 4)`
   and self-crossing `curvedBowtieLoop` with 4 sharp corners + 1 crossing → `exp(-1 - π / 4)`). -/
theorem yang_mills_2d_piecewise_c1_corners_approximation_master :
    -- (1) General `GenericPiecewiseC1Loop` theorem (`N → ∞` first, then `mesh → 0`):
    (∀ γ : GenericPiecewiseC1Loop,
      ((Fintype.card γ.GraphVertex : ℤ) - (Fintype.card γ.GraphEdge : ℤ) +
          (Nat.card γ.toPlaneGraph.Face : ℤ) = 2) ∧
      (∃ (c_gap : ℝ) (N₀ : ℕ) (partSeq : ℕ → CornerPreservingPartition γ.numPieces),
        0 < c_gap ∧ 1 ≤ N₀ ∧
        ∀ n ≥ N₀, (partSeq n).mesh γ.numPieces_pos ≤ 1 / (n : ℝ) ∧
          γ.IsAdmissiblePartition c_gap (partSeq n)) ∧
      (∀ {c_gap : ℝ}, 0 < c_gap →
        ∃ δ_stab : ℝ, 0 < δ_stab ∧
          ∀ (partSeq : ℕ → CornerPreservingPartition γ.numPieces),
            Tendsto (fun n : ℕ => (partSeq n).mesh γ.numPieces_pos) atTop (nhds 0) →
            (∃ N_adm, ∀ n ≥ N_adm, γ.IsAdmissiblePartition c_gap (partSeq n)) →
            ∃ (N_stab : ℕ)
              (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n))
              (e : (n : ℕ) → (hn : N_stab ≤ n) →
                γ.toPlaneGraph.Face ≃
                  (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.Face),
              (∀ (n : ℕ) (hn : N_stab ≤ n),
                let P := γ.inscribedPolygon (partSeq n) (hcert n hn)
                (partSeq n).mesh γ.numPieces_pos < δ_stab ∧
                Fintype.card P.Vertex = (partSeq n).totalVertices + γ.crossings.length ∧
                Fintype.card P.Edge = (partSeq n).totalVertices + 2 * γ.crossings.length ∧
                Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2 ∧
                e n hn γ.toPlanarMap.outerFace =
                  P.toStraightLineGraph.outerFace
                    P.toStraightLineGraph_isConnected P.toStraightLineGraph_nonempty ∧
                (∀ f : γ.toPlaneGraph.Face, f ≠ γ.toPlanarMap.outerFace →
                  0 < P.toStraightLineGraph.faceShoelaceArea (e n hn f) ∧
                  volume (P.toStraightLineGraph.faceRegion
                      P.toStraightLineGraph_isConnected P.toStraightLineGraph_nonempty (e n hn f)) =
                    ENNReal.ofReal (P.toStraightLineGraph.faceShoelaceArea (e n hn f))) ∧
                Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
                  atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
                Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
                  atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
              (∀ f : γ.toPlaneGraph.Face,
                Tendsto (fun n : ℕ =>
                  if hn : N_stab ≤ n then
                    (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.faceShoelaceArea (e n hn f)
                  else 0) atTop (nhds (γ.toPlaneGraph.faceSignedArea f))) ∧
              Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then
                  (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                    (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
                else 0) atTop (nhds (γ.toPlanarMap.masterField γ.canonicalWalk)))) ∧
    -- (2) Independence of the choice of corner-preserving inscribed polygon sequence:
    (∀ (γ : GenericPiecewiseC1Loop) {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      ∀ (p₁ p₂ : ℕ → CornerPreservingPartition γ.numPieces)
        (N₁ N₂ : ℕ)
        (hcert₁ : (n : ℕ) → N₁ ≤ n → γ.InscribedGenericCert (p₁ n))
        (hcert₂ : (n : ℕ) → N₂ ≤ n → γ.InscribedGenericCert (p₂ n)),
        Tendsto (fun n : ℕ => (p₁ n).mesh γ.numPieces_pos) atTop (nhds 0) →
        Tendsto (fun n : ℕ => (p₂ n).mesh γ.numPieces_pos) atTop (nhds 0) →
        (∃ Na₁, ∀ n ≥ Na₁, γ.IsAdmissiblePartition c₁ (p₁ n)) →
        (∃ Na₂, ∀ n ≥ Na₂, γ.IsAdmissiblePartition c₂ (p₂ n)) →
        ∀ {L₁ L₂ : ℝ},
          Tendsto (fun n : ℕ => if hn : N₁ ≤ n then
              (γ.inscribedPolygon (p₁ n) (hcert₁ n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (p₁ n) (hcert₁ n hn)).canonicalWalk else 0) atTop (nhds L₁) →
          Tendsto (fun n : ℕ => if hn : N₂ ≤ n then
              (γ.inscribedPolygon (p₂ n) (hcert₂ n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (p₂ n) (hcert₂ n hn)).canonicalWalk else 0) atTop (nhds L₂) →
          L₁ = L₂ ∧ L₁ = γ.toPlanarMap.masterField γ.canonicalWalk) ∧
    -- (3) Polygonal witnesses recovered (`lShapeLoop` → `exp(-a / 2)`, `bowtieLoop` → `exp(-(a + b) / 2)`):
    (∀ (a : ℝ) (ha : 0 < a),
      (lShapeLoop a ha).toGenericPiecewiseC1Loop.toPlanarMap.masterField
        (lShapeLoop a ha).toGenericPiecewiseC1Loop.canonicalWalk = Real.exp (-a / 2)) ∧
    (∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      (bowtieLoop a b ha hb).toGenericPiecewiseC1Loop.toPlanarMap.masterField
        (bowtieLoop a b ha hb).toGenericPiecewiseC1Loop.canonicalWalk = Real.exp (-(a + b) / 2)) ∧
    -- (4) Smooth `C¹` witnesses recovered (circle, non-star-shaped horseshoe, smooth figure-eight):
    (∀ (r : ℝ) (hr : 0 < r),
      (circleC1Loop r hr).toGenericPiecewiseC1Loop.toPlanarMap.masterField
        (circleC1Loop r hr).toGenericPiecewiseC1Loop.canonicalWalk = Real.exp (-π * r ^ 2 / 2)) ∧
    (horseshoeC1Loop.toGenericPiecewiseC1Loop.toPlanarMap.masterField
        horseshoeC1Loop.toGenericPiecewiseC1Loop.canonicalWalk = Real.exp (-5 * π ^ 2 / 24)) ∧
    (figureEightShiftedLoop.toPlanarMap.masterField figureEightShiftedLoop.canonicalWalk =
        Real.exp (-4 / 3)) ∧
    -- (5) Genuine mixed curved-plus-corners witnesses (D-shape with 2 `90°` corners & self-crossing
    --     curved-lobe bowtie with 4 sharp corners and 1 transverse crossing):
    (∀ (r : ℝ) (hr : 0 < r),
      (∀ k : Fin 2,
        let v_out := (dShapeLoop r hr).pieceVel k 0
        let v_in := (-(((dShapeLoop r hr).pieceVel (finPrev (dShapeLoop r hr).numPieces_pos k) 1).1),
                     -(((dShapeLoop r hr).pieceVel (finPrev (dShapeLoop r hr).numPieces_pos k) 1).2))
        cross2 v_out v_in = 2 * π * r ^ 2 ∧ cross2 v_out v_in ≠ 0) ∧
      (dShapeLoop r hr).curvedSignedArea = π * r ^ 2 / 2 ∧
      volume (dShapeInterior r) = ENNReal.ofReal (π * r ^ 2 / 2) ∧
      (dShapeLoop r hr).toPlanarMap.masterField (dShapeLoop r hr).canonicalWalk =
        Real.exp (-π * r ^ 2 / 4)) ∧
    ((∀ k : Fin 4,
        let v_out := curvedBowtieLoop.pieceVel k 0
        let v_in := (-((curvedBowtieLoop.pieceVel (finPrev curvedBowtieLoop.numPieces_pos k) 1).1),
                     -((curvedBowtieLoop.pieceVel (finPrev curvedBowtieLoop.numPieces_pos k) 1).2))
        cross2 v_out v_in ≠ 0) ∧
      curvedBowtieLoop.crossings.length = 1 ∧
      curvedBowtieLoop.toPlaneGraph.faceSignedArea
        (permOrbitMk curvedBowtieLoop.toPlaneGraph.φ (⟨0, by decide⟩, true)) = 1 + π / 2 ∧
      curvedBowtieLoop.toPlaneGraph.faceSignedArea
        (permOrbitMk curvedBowtieLoop.toPlaneGraph.φ (⟨2, by decide⟩, false)) = 1 ∧
      curvedBowtieLoop.toPlanarMap.masterField curvedBowtieLoop.canonicalWalk =
        Real.exp (-1 - π / 4)) := by
  refine ⟨fun γ => ⟨γ.euler_planar_toPlaneGraph, γ.exists_admissible_partition_seq,
      fun hc => γ.tendsto_piecewiseC1_masterField hc⟩,
    fun γ {_ _} hc1 hc2 p1 p2 _ _ hcert1 hcert2 hm1 hm2 ha1 ha2 {_ _} hL1 hL2 =>
      (γ.piecewiseC1_masterField_limit_unique hc1 hc2 p1 p2 hm1 hm2 ha1 ha2 hcert1 hcert2 hL1 hL2).symm,
    fun a ha => (lShapeLoop_piecewiseC1_masterField a ha).2.2.1,
    fun a b ha hb => (bowtieLoop_piecewiseC1_masterField a b ha hb).2.1,
    fun r hr => (circleC1Loop_piecewiseC1_masterField r hr).2.1,
    horseshoeC1Loop_piecewiseC1_masterField.2.1,
    figureEightShiftedLoop_masterField.1,
    fun r hr => ⟨dShapeLoop_genuine_corners r hr, (dShapeLoop_masterField r hr).2.1,
      (dShapeLoop_masterField r hr).2.2.1, (dShapeLoop_masterField r hr).2.2.2.1⟩,
    ⟨curvedBowtieLoop_genuine_corners, curvedBowtieLoop_masterField.1,
      curvedBowtieLoop_masterField.2.1, curvedBowtieLoop_masterField.2.2.1,
      curvedBowtieLoop_masterField.2.2.2.1⟩⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
