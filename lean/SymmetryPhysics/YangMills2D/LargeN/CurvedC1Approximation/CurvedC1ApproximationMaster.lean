/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.CurvedC1HorseshoeWitness
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.CurvedC1StandardWitnesses

/-!
# Curved `C¹` Loop Inscribed-Polygon Approximation Limit for the 2D Yang–Mills Master Field

Unified entry point proving the **inscribed-polygon approximation limit**
`lim_{n → ∞} (lim_{N → ∞} 𝔼_{G(N)}[W_{P_n(γ)}])` (`G(N) = U(N)` or `SU(N)`) for **ALL simple `C¹`
closed loops** and **ALL generic transversely self-intersecting `C¹` closed loops** in `ℝ²`
(with no convexity, star-shapedness, or radial-parametrization assumptions).

## What is proved

1. **General Simple `C¹` Closed Loops (`SimpleC1ClosedLoop`, `SimpleC1LoopApprox.lean`):**
   For every `1`-periodic `C¹` curve `γ : ℝ → ℝ²` with continuous nonzero velocity everywhere
   (including at closure `γ'(0) = γ'(1) ≠ 0`, ruling out cusps) and injectivity on `[0, 1)`:
   - Automatic zero-crossing `GenericPolygonalLoop` for every inscribed `n`-gon (`n ≥ N₀`) with
     any phase shift `α ∈ ℝ` (`exists_inscribedPolygon_generic`),
   - Automatic strict positivity `0 < |curvedSignedArea γ|` via tubular normal boxes
     (`curvedSignedArea_ne_zero`, zero assumption that `A(γ) ≠ 0`),
   - For every phase-shift sequence `α : ℕ → ℝ`, taking **`N → ∞` first** for each fixed `n ≥ N₀`
     gives `U(N)` and `SU(N)` convergence to `exp(-|A_n| / 2)`, and taking **`n → ∞` second**
     gives `exp(-|A_n| / 2) → exp(-|curvedSignedArea γ| / 2)` (`tendsto_simpleC1_inscribed_masterField`).

2. **General Generic Transversely Self-Intersecting `C¹` Closed Loops (`GenericImmersedC1Loop`):**
   For every `1`-periodic `C¹` curve `γ : ℝ → ℝ²` with continuous nonzero velocity everywhere
   (including at closure `γ'(0) = γ'(1) ≠ 0`), `K = γ.crossings.length ≥ 1` pairwise transverse
   self-intersections, and no triple points:
   - Pigeonhole existence of admissible shifts avoiding all crossing parameters with margin
     `c_gap / n` (`exists_admissible_shift`, `exists_admissible_shift_seq`),
   - Automatic `GenericPolygonalLoop` for all `n ≥ N_stab` with exact crossing bijection,
     transverse sign preservation, `O(1/n)` crossing-point convergence, and exact PSLG counts
     `|V| = n + K`, `|E| = n + 2 K`, `|F| = K + 2` (`exists_inscribedPolygon_generic`),
   - Combinatorial planar-map stabilization `e_n : (γ.toPlaneGraph hne).Face ≃ P_n.toStraightLineGraph.Face`
     preserving `outerFace`, automatic Euler's formula `K - 2 K + |F| = 2`, automatic strict
     positivity `0 < faceSignedArea f` for EVERY bounded face, and automatic construction of the
     intrinsic curved planar map `γ.toPlanarMap hne` (`euler_planar_toPlaneGraph`, `toPlanarMap`,
     `outerFace_stabilizes`),
   - Quantitative `O(1/n)` convergence of **EVERY individual face area**
     `P_n.toStraightLineGraph.faceShoelaceArea (e_n f) → (γ.toPlaneGraph hne).faceSignedArea f`
     (even when total signed area vanishes, as on a figure-eight),
   - **Order of limits (`N → ∞` first for each fixed `P_n`, then `n → ∞`):** for EVERY
     `c_gap`-admissible shift sequence `α : ℕ → ℝ`, the polygonal `U(N)`/`SU(N)` large-`N` master
     fields converge as `n → ∞` to the intrinsic curved planar-map master field
     `(γ.toPlanarMap hne).masterField γ.canonicalWalk` — manifestly independent of the choice of
     inscribed polygon sequence (`tendsto_immersedC1_inscribed_masterField`).

3. **Concrete Curved `C¹` Witnesses:**
   - **Genuinely non-star-shaped smooth `C¹` curved horseshoe (`horseshoeC1Loop`):**
     open interior `horseshoeInterior` with `frontier horseshoeInterior = Set.range horseshoeC1Loop.pos`,
     explicit proof `¬ ∃ p : ℝ × ℝ, ∀ x ∈ horseshoeInterior, closedSeg p x ⊆ horseshoeInterior`,
     exact area `5 π² / 12`, and inscribed-polygon master-field limit `exp(-5 π² / 24)`.
   - **Smooth circle (`circleC1Loop r hr`):** exact area `π r²`, limit `exp(-π r² / 2)`.
   - **Smooth curved figure-eight (`figureEightC1Loop`):** `(sin(2 π t), sin(4 π t))`, 1 transverse
     crossing, total signed area `0`, individual bounded face areas `4/3` and `4/3`, explicit
     admissible shift `α n = 1 / (4 * n)`, and limit `exp(-4 / 3)`.
   *(Piecewise-`C¹` circle, figure-eight, and double-winding witnesses are already formalized in
   `PiecewiseC1MasterFieldMaster.lean`; the new contribution here is the general curved `C¹`
   inscribed-polygon approximation theorem and the genuinely non-star-shaped curved `C¹` witness.)*

## Order of Limits & Scope

- **Order of limits:** Throughout this module, the large-`N` limit `N → ∞` is taken **first** for
  each fixed fine inscribed polygon `P_n`, and the mesh-refinement limit `n → ∞` is taken
  **second**. Interchanging `lim_{n → ∞}` and `lim_{N → ∞}` would require an `N`-error bound
  uniform across polygons of growing edge count and is **not** claimed here.
- **Open scope:** Extending beyond `C¹` loops with everywhere nonzero velocity to arbitrary
  non-`C¹` finite-length rectifiable curves (or defining/proving the continuum curved Wilson-loop
  expectation directly without polygonal discretization) remains open.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-- **Master Theorem for Curved `C¹` Inscribed-Polygon Approximation in 2D Yang–Mills Theory:**
packages:
1. the general simple `C¹` closed-loop theorem (`SimpleC1ClosedLoop`, including automatic
   `0 < |curvedSignedArea γ|` and `N → ∞` then `n → ∞` convergence to `exp(-|curvedSignedArea γ| / 2)`
   for every shift sequence),
2. the general generic transversely self-intersecting `C¹` closed-loop theorem
   (`GenericImmersedC1Loop`, including Pigeonhole admissible shifts, automatic Euler formula &
   strict bounded-face positivity of `γ.toPlanarMap hne`, combinatorial planar-map stabilization,
   per-face area convergence for EVERY individual face, and `N → ∞` then `n → ∞` convergence to
   `(γ.toPlanarMap hne).masterField γ.canonicalWalk` independent of the admissible shift sequence),
3. the three concrete curved `C¹` witnesses (genuinely non-star-shaped curved horseshoe with
   `frontier` and non-star-shapedness proof, smooth circle, and smooth curved figure-eight). -/
theorem yang_mills_2d_curved_c1_approximation_master :
    -- (1) General theorem for ALL simple `C¹` closed loops (zero convexity/star-shapedness assumptions):
    (∀ γ : SimpleC1ClosedLoop,
      0 < |γ.curvedSignedArea| ∧
      ∀ (α : ℕ → ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧
        ∃ P : (n : ℕ) → N₀ ≤ n → GenericPolygonalLoop,
          (∀ (n : ℕ) (hn : N₀ ≤ n),
            let Pn := P n hn
            let A_n := RegularC1ClosedCurve.polyShoelaceArea Pn.numVertices_pos Pn.vertex
            Pn.numVertices = n ∧
            Pn.vertex = γ.inscribedPolygonShift (α n) Pn.numVertices ∧
            (∀ i j, ¬ Pn.Crosses i j) ∧
            Pn.toPlanarMap.masterField Pn.canonicalWalk = Real.exp (-|A_n| / 2) ∧
            Tendsto (fun N : ℕ => Pn.toPlanarMap.uNLoopExpect N [Pn.canonicalWalk]) atTop
              (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ)) ∧
            Tendsto (fun N : ℕ => if h2 : 2 ≤ N then Pn.toPlanarMap.suNLoopExpect N h2 [Pn.canonicalWalk] else 0)
              atTop (nhds ((Real.exp (-|A_n| / 2) : ℝ) : ℂ))) ∧
          Tendsto (fun n : ℕ => if hn : N₀ ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
            atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2)))) ∧
    -- (2) General theorem for ALL generic transversely self-intersecting `C¹` closed loops (`K ≥ 1`):
    (∀ (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []),
      -- Automatic Euler's formula & Pigeonhole admissible shift sequence
      ((Fintype.card (Fin γ.crossings.length) : ℤ) - (Fintype.card (Fin (2 * γ.crossings.length)) : ℤ) +
          (Nat.card (γ.toPlaneGraph hne).Face : ℤ) = 2) ∧
      (∃ (c_gap : ℝ) (α : ℕ → ℝ), 0 < c_gap ∧ ∀ n : ℕ, 1 ≤ n → γ.IsAdmissibleShift c_gap n (α n)) ∧
      -- Planar-map stabilization, EVERY face area converges, and `N → ∞` then `n → ∞` master-field limit
      -- equals `(γ.toPlanarMap hne).masterField γ.canonicalWalk` for EVERY admissible shift sequence:
      (∀ {c_gap : ℝ}, 0 < c_gap →
        ∃ N_stab : ℕ, 4 ≤ N_stab ∧
          ∀ (α : ℕ → ℝ), (∀ n : ℕ, N_stab ≤ n → γ.IsAdmissibleShift c_gap n (α n)) →
            ∃ (P : (n : ℕ) → N_stab ≤ n → GenericPolygonalLoop)
              (e : (n : ℕ) → (hn : N_stab ≤ n) →
                (γ.toPlaneGraph hne).Face ≃ (P n hn).toStraightLineGraph.Face),
              (∀ (n : ℕ) (hn : N_stab ≤ n),
                (P n hn).numVertices = n ∧
                (P n hn).vertex = γ.inscribedPolygonShift (α n) (P n hn).numVertices ∧
                Fintype.card (P n hn).Vertex = n + γ.crossings.length ∧
                Fintype.card (P n hn).Edge = n + 2 * γ.crossings.length ∧
                Nat.card (P n hn).toStraightLineGraph.Face = γ.crossings.length + 2 ∧
                e n hn (γ.toPlanarMap hne).outerFace =
                  (P n hn).toStraightLineGraph.outerFace
                    (P n hn).toStraightLineGraph_isConnected (P n hn).toStraightLineGraph_nonempty ∧
                Tendsto (fun N : ℕ => (P n hn).toPlanarMap.uNLoopExpect N [(P n hn).canonicalWalk])
                  atTop (nhds (((P n hn).toPlanarMap.masterField (P n hn).canonicalWalk : ℝ) : ℂ)) ∧
                Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
                    (P n hn).toPlanarMap.suNLoopExpect N h2 [(P n hn).canonicalWalk] else 0)
                  atTop (nhds (((P n hn).toPlanarMap.masterField (P n hn).canonicalWalk : ℝ) : ℂ))) ∧
              (∀ f : (γ.toPlaneGraph hne).Face,
                Tendsto (fun n : ℕ =>
                  if hn : N_stab ≤ n then (P n hn).toStraightLineGraph.faceShoelaceArea (e n hn f) else 0)
                  atTop (nhds ((γ.toPlaneGraph hne).faceSignedArea f))) ∧
              Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
                atTop (nhds ((γ.toPlanarMap hne).masterField γ.canonicalWalk)))) ∧
    -- (3) Concrete genuinely non-star-shaped curved `C¹` horseshoe witness (`exp(-5 π² / 24)`):
    (IsOpen horseshoeInterior ∧
      frontier horseshoeInterior = Set.range horseshoeC1Loop.pos ∧
      (¬ ∃ p : ℝ × ℝ, ∀ x ∈ horseshoeInterior, closedSeg p x ⊆ horseshoeInterior) ∧
      horseshoeC1Loop.curvedSignedArea = 5 * π ^ 2 / 12) ∧
    -- (4) Concrete smooth circle witness (`exp(-π r² / 2)` for all `r > 0`):
    (∀ (r : ℝ) (hr : 0 < r), (circleC1Loop r hr).curvedSignedArea = π * r ^ 2) ∧
    -- (5) Concrete smooth curved figure-eight witness (`0` total signed area, `+4/3` per lobe, `exp(-4 / 3)`):
    (figureEightC1Loop.curvedSignedArea = 0 ∧
      (figureEightC1Loop.toPlanarMap figureEightC1Loop_ne_nil).masterField figureEightC1Loop.canonicalWalk =
        Real.exp (-4 / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    refine ⟨γ.curvedSignedArea_ne_zero, fun α => ?_⟩
    obtain ⟨_, N₀, hN₀, P, hpoly, _, hmf⟩ := γ.tendsto_simpleC1_inscribed_masterField α
    refine ⟨N₀, hN₀, P, fun n hn => ?_, hmf⟩
    obtain ⟨h1, h2, h3, _, _, _, _, h4, h5, h6⟩ := hpoly n hn
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro γ hne
    exact ⟨(γ.euler_planar_toPlaneGraph hne).2, γ.exists_admissible_shift_seq,
      fun hc => γ.tendsto_immersedC1_inscribed_masterField hne hc⟩
  · exact ⟨isOpen_horseshoeInterior, frontier_horseshoeInterior,
      horseshoeInterior_not_starShaped, horseshoeC1Loop_curvedSignedArea⟩
  · intro r hr; exact circleC1Loop_curvedSignedArea r hr
  · exact ⟨figureEightC1Loop_lobe_areas.2.2, figureEightC1Loop_masterField_eq⟩

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
