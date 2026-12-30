/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessCircle
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessFigureEight
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessDoubleWinding
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessTwoCircleLens

/-!
# Master Entry Point: Piecewise-`C¹` Immersed Plane Loops and Lévy's 2D Yang–Mills Master Field

Transitively imports all modules in `SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField` and
packages the unified theorem `yang_mills_2d_piecewise_c1_master_field_master`:

1. **Automatic Plane-Graph & Geometric Rotation-System Construction from Immersed Curves:**
   given any closed piecewise-`C¹` immersed loop `γ : [0, 1] → ℝ²` (`ImmersedPiecewiseC1Loop`)
   with regular `C¹` pieces, non-cusp corners, and finitely many transverse self-crossings (none
   lying on a corner) — with zero graph or rotation-system data supplied as input — constructs the
   embedded plane graph `γ.toPlaneGraph`, its canonical tangent-angle rotation system
   `(α, σ_ccw, σ, φ)`, face cycles, boundary line integrals `faceSignedArea`, and canonical closed
   walk `γ.canonicalWalk`.
2. **Boundary Line-Integral Symmetries and Exact Face-Sum Cancellation:**
   proves orientation-preserving `C¹` reparametrization invariance, orientation-reversal negation,
   full Euclidean `ISO⁺(2)` (rotation and translation) invariance of `signedArea`, and exact
   face-sum cancellation `∑ f, faceSignedArea f = 0`.
3. **Transfer of Lévy's Master Field & Exact Geometric Symmetries:**
   for every `PlanarPiecewiseC1Map` `P`, transfers primal/dual spanning-tree duality, exact
   `U(N)`/`SU(N)`/`SU(2)` Haar and `SU(2)` Borel measure pushforwards, `Z = 1`, Driver's exact
   reduction, uniform compact-box `O(1 / N²)` convergence, all-tuple multi-trace factorization,
   `O(1 / N²)` two-loop covariance decay, the universal bounded-face area law
   `Φ(∂f) = exp(-A_f / 2)`, and exact invariance of `masterField`, `uNLoopExpect`, and
   `suNLoopExpect` under `reparam`, `translate`, and `rotate`.
4. **Curved `C¹` Immersed Witnesses with Per-Face Lebesgue Enclosures and Large-`N` Limits:**
   - **Simple closed circle** of arbitrary area `t > 0` (`circleImmersedLoop t ht`):
     `1 - 1 + 2 = 2`, `FaceEnclosure` with `volume Ω = ENNReal.ofReal t`, and `U(N)`/`SU(N)`
     large-`N` limit `⟨W_γ⟩_N → exp(-t / 2)` (unit circle at `t = π`: `exp(-π / 2)`).
   - **Smooth figure-eight** of arbitrary lobe areas `s, t > 0` (`figureEightImmersedLoop s t hs ht`):
     `1 - 2 + 3 = 2`, disjoint `FaceEnclosure`s with `volume Ω_R = ENNReal.ofReal s` and
     `volume Ω_L = ENNReal.ofReal t`, `U(N)`/`SU(N)` large-`N` limit `⟨W_γ⟩_N → exp(-(s + t) / 2)`,
     and exact Makeenko–Migdal crossing derivative identity.
   - **Smooth double-winding limaçon** of arbitrary face areas `s, t > 0`
     (`exists_doubleWinding_limacon_masterField_limit`): `1 - 2 + 3 = 2`, disjoint `FaceEnclosure`s
     with `volume Ω_in = ENNReal.ofReal t` and `volume Ω_out = ENNReal.ofReal s`, `U(N)`/`SU(N)`
     large-`N` limit `⟨W_γ⟩_N → exp(-s / 2 - t) * (1 - t)`, and exact Makeenko–Migdal crossing
     derivative identity.
   - **Curved two-circle overlapping lens** (`twoCircleLensMap`): `V = 2, E = 4, F = 4`
     (`2 - 4 + 4 = 2`), exact multi-face area additivity (`Area(f_R) + Area(f_M) = π`,
     `Area(f_L) + Area(f_M) = π`), and exact `U(N)`/`SU(N)` large-`N` limits on all bounded faces
     and on the composite right unit circle `C_R`.

**Scope:** Lévy proved the existence and Makeenko–Migdal equations of the 2D Yang–Mills master
field for all rectifiable loops of finite length in `ℝ²` (`arXiv:1112.2452`). Piecewise-`C¹`
immersed loops with finitely many transverse self-crossings are a strict special case. For a
general `ImmersedPiecewiseC1Loop`, only the embedded plane graph, geometric rotation system, and
boundary line integrals are constructed automatically; Euler's formula `|V| - |E| + |F| = 2`, the
choice of `outerFace`, positivity of bounded-face areas, and equality of `faceSignedArea f` with
2D Lebesgue measure `volume Ω` (`FaceEnclosure`) are proved individually on each concrete witness
curve. General non-transverse, infinitely self-intersecting, and general finite-length curves
remain open.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

noncomputable section

/-- **Unified Master Theorem for Piecewise-`C¹` Immersed Loops and Lévy's 2D Yang–Mills Master
Field:** packages the automatic immersed-curve plane-graph construction, boundary line-integral
symmetries and face-sum cancellation, transfer of Lévy's master field with exact reparametrization
and `ISO⁺(2)` invariance, and all four curved `C¹` geometric witnesses (simple circle `e^{-t/2}`,
figure-eight `e^{-(s+t)/2}`, double-winding limaçon `e^{-s/2 - t} · (1 - t)`, and two-circle
overlapping lens `2 - 4 + 4 = 2`). -/
theorem yang_mills_2d_piecewise_c1_master_field_master :
    -- (1) Automatic plane-graph construction and closed canonical walk from any immersed loop
    (∀ γ : ImmersedPiecewiseC1Loop,
      letI : Fintype γ.toPlaneGraph.Face := Fintype.ofFinite _
      γ.toPlaneGraph.IsClosedCycle (γ.vertexOfKnot ⟨0, γ.numPieces_pos⟩) γ.canonicalWalk ∧
      (∑ f : γ.toPlaneGraph.Face, γ.toPlaneGraph.faceSignedArea f = 0)) ∧
    -- (2) Exact reparametrization, reversal, and ISO⁺(2) invariance of boundary line integrals
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (G : EmbeddedPiecewiseC1Graph V E) {v₀ : V} {C : List (E × Bool)},
      G.IsClosedCycle v₀ C →
      (∀ ψ : E → C1Reparam, (G.reparam ψ).signedArea C = G.signedArea C) ∧
      (G.signedArea (EmbeddedPiecewiseC1Graph.cycleInv C) = -G.signedArea C) ∧
      (∀ a : ℝ × ℝ, (G.translate a).signedArea C = G.signedArea C) ∧
      (∀ θ : ℝ, (G.rotate θ).signedArea C = G.signedArea C)) ∧
    -- (3) Transfer of primal/dual tree duality, Haar/Borel pushforwards, Z = 1, Driver reduction,
    --     O(1/N²) convergence, factorization, covariance decay, and reparam/ISO⁺(2) invariance
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : PlanarPiecewiseC1Map V E) (Cs : List (List (E × Bool))),
      (∀ C ∈ Cs, ∃ v₀ : V, P.toEmbeddedPiecewiseC1Graph.IsClosedCycle v₀ C) →
      (Tendsto (fun N : ℕ => P.uNLoopExpect N Cs) atTop
          (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 Cs else 0) atTop
          (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod))) ∧
      (∀ ψ : E → C1Reparam,
        (∀ C, (P.reparam ψ).masterField C = P.masterField C) ∧
        (∀ N, (P.reparam ψ).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
        (∀ N (h2 : 2 ≤ N), (P.reparam ψ).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs)) ∧
      (∀ a : ℝ × ℝ,
        (∀ C, (P.translate a).masterField C = P.masterField C) ∧
        (∀ N, (P.translate a).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
        (∀ N (h2 : 2 ≤ N), (P.translate a).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs)) ∧
      (∀ θ : ℝ,
        (∀ C, (P.rotate θ).masterField C = P.masterField C) ∧
        (∀ N, (P.rotate θ).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
        (∀ N (h2 : 2 ≤ N), (P.rotate θ).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs)) ∧
      (∀ i : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
        P.masterField (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
          (P.toCombinatorialPlanarMap.peeledAnchorDart i)) =
          Real.exp (-P.toPlanarGraph.area i / 2))) ∧
    -- (4a) Mandatory Witness (a): simple closed circle of arbitrary area `t > 0` (`e^{-t/2}`)
    (∀ (t : ℝ) (ht : 0 < t),
      let γ := circleImmersedLoop t ht
      let P := circlePlanarMap t ht
      volume (circleFaceEnclosure t ht).region = ENNReal.ofReal t ∧
      P.masterField γ.canonicalWalk = Real.exp (-t / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop (nhds (Real.exp (-t / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
        atTop (nhds (Real.exp (-t / 2) : ℂ))) ∧
    -- (4b) Mandatory Witness (b): smooth figure-eight of arbitrary lobe areas `s, t > 0` (`e^{-(s+t)/2}`)
    (∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t),
      let γ := figureEightImmersedLoop s t hs ht
      let P := figureEightPlanarMap s t hs ht
      Disjoint (figureEightRightEnclosure s t hs ht).region (figureEightLeftEnclosure s t hs ht).region ∧
      volume (figureEightRightEnclosure s t hs ht).region = ENNReal.ofReal s ∧
      volume (figureEightLeftEnclosure s t hs ht).region = ENNReal.ofReal t ∧
      P.masterField γ.canonicalWalk = Real.exp (-(s + t) / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds (Real.exp (-(s + t) / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
        atTop (nhds (Real.exp (-(s + t) / 2) : ℂ)) ∧
      (-(deriv (fun a => Real.exp (-(a + t) / 2)) s + deriv (fun b => Real.exp (-(s + b) / 2)) t) =
        P.masterField [(fig8Edge0 s t hs ht, true)] * P.masterField [(fig8Edge1 s t hs ht, false)])) ∧
    -- (4c) Mandatory Witness (c): smooth double-winding limaçon of arbitrary areas `s, t > 0`
    --      (`e^{-s/2 - t} · (1 - t)`) + disjoint enclosures + crossing derivative identity
    (∀ (s t : ℝ), 0 < s → 0 < t →
      ∃ (c R : ℝ) (hc : 1 / 2 < c) (hR : 0 < R),
        let γ := limaconImmersedLoop c R hc hR
        let P := limaconPlanarMap c R hc hR
        limaconInnerArea c R = t ∧
        limaconOuterArea c R = s ∧
        Disjoint (limaconInnerEnclosure c R hc hR).region (limaconOuterEnclosure c R hc hR).region ∧
        volume (limaconInnerEnclosure c R hc hR).region = ENNReal.ofReal t ∧
        volume (limaconOuterEnclosure c R hc hR).region = ENNReal.ofReal s ∧
        P.masterField γ.canonicalWalk = Real.exp (-s / 2 - t) * (1 - t) ∧
        Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
          (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
          atTop (nhds ((Real.exp (-s / 2 - t) * (1 - t) : ℝ) : ℂ)) ∧
        (2 * deriv (fun a => Real.exp (-a / 2 - t) * (1 - t)) s -
          deriv (fun b => Real.exp (-s / 2 - b) * (1 - b)) t =
            Real.exp (-t / 2) * Real.exp (-(s + t) / 2))) ∧
    -- (4d) Multi-face Witness (d): curved two-circle overlapping lens (`2 - 4 + 4 = 2`)
    (let G := twoCircleLensGraph
      let P := twoCircleLensMap
      G.faceSignedArea (permOrbitMk G.φ (0, true)) +
        G.faceSignedArea (permOrbitMk G.φ (1, true)) = Real.pi ∧
      G.faceSignedArea (permOrbitMk G.φ (2, false)) +
        G.faceSignedArea (permOrbitMk G.φ (1, true)) = Real.pi ∧
      G.signedArea [(0, true), (2, true)] = Real.pi ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [[(0, true), (2, true)]]) atTop
        (nhds (P.masterField [(0, true), (2, true)] : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [[(0, true), (2, true)]] else 0)
        atTop (nhds (P.masterField [(0, true), (2, true)] : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    exact ⟨γ.canonicalWalk_isClosedCycle, γ.toPlaneGraph.sum_faceSignedArea_eq_zero⟩
  · intro V E _ _ _ _ G v₀ C hC
    exact ⟨fun ψ => G.signedArea_reparam ψ C, G.signedArea_cycleInv C,
      fun a => G.signedArea_translate a hC, fun θ => G.signedArea_rotate θ C⟩
  · intro V E _ _ _ _ P Cs hclosed
    refine ⟨(P.driver_reduction_and_levy_factorization Cs hclosed).2.2,
      fun ψ => ⟨(P.reparam_invariance ψ).1, fun N => (P.reparam_invariance ψ).2.1 N Cs,
        fun N h2 => (P.reparam_invariance ψ).2.2 N h2 Cs⟩,
      fun a => ⟨(P.translate_invariance a).1, fun N => (P.translate_invariance a).2.1 N Cs,
        fun N h2 => (P.translate_invariance a).2.2 N h2 Cs⟩,
      fun θ => ⟨(P.rotate_invariance θ).1, fun N => (P.rotate_invariance θ).2.1 N Cs,
        fun N h2 => (P.rotate_invariance θ).2.2 N h2 Cs⟩,
      fun i => P.masterField_peeledFaceBoundary i⟩
  · intro t ht
    obtain ⟨hmf, hu, hsu⟩ := circleImmersedLoop_masterField_limit t ht
    refine ⟨?_, hmf, hu, hsu⟩
    rw [(circleFaceEnclosure t ht).area_eq, circleImmersedLoop_innerArea t ht]
  · intro s t hs ht
    obtain ⟨hmf, hu, hsu, hcross⟩ := figureEightImmersedLoop_masterField_limit s t hs ht
    obtain ⟨hA0, hA1⟩ := fig8_faceAreas s t hs ht
    refine ⟨figureEight_enclosures_disjoint s t hs ht, ?_, ?_, hmf, hu, hsu, hcross⟩
    · rw [(figureEightRightEnclosure s t hs ht).area_eq, hA0]
    · rw [(figureEightLeftEnclosure s t hs ht).area_eq, hA1]
  · intro s t hs ht
    exact exists_doubleWinding_limacon_masterField_limit s t hs ht
  · obtain ⟨hRM, hLM, _, _, hCRa, hCRu, hCRsu, _⟩ := twoCircleLens_additivity_and_limits
    exact ⟨hRM, hLM, hCRa, hCRu, hCRsu⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
