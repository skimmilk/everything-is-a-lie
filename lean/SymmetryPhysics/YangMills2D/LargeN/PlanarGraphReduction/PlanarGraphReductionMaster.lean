/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.PlanarGraphWitnesses

/-!
# Master Entry Point: Driver's Planar-Graph-to-Independent-Faces Reduction & Lévy's Master Field

Transitively imports all modules in `SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction`
(`PlanarGraph`, `DriverPushforward`, `YangMillsReduction`, `LevyAndSU2Bridge`, and
`PlanarGraphWitnesses`) and packages the complete edge-variable 2D Yang–Mills reduction and
large-`N` Lévy master-field convergence theorem `yang_mills_2d_planar_graph_driver_reduction_master`:

1. **Bounded Face-Lasso Generation:** every root-anchored closed edge walk on any `PlanarGraph`
   evaluates identically to `wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)` in any group `G`.
2. **Driver's Axial-Gauge Spanning-Tree Haar Pushforward (`U(N)`, `SU(N)`, `SU(2)`):**
   `Γ.lassoMap` pushes the edge product Haar measure forward to the independent bounded-face
   product Haar measure.
3. **Exact `SU(2)` Borel Measure Pushforward & Probability Normalization:**
   `Measure.map Γ.lassoMap (ym2DMeasure Γ.toPlanarGraphYM)` equals the independent product of
   `su2HeatKernelMeasure (Γ.area f)`, certifying `IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM)`.
4. **Automatic Unit Partition Functions (`Z = 1`) and Driver's Exact Reduction (`U(N)` & `SU(N)`):**
   with bounded-face heat kernels only (no exterior-face weight), `Z = 1` automatically and every
   multi-loop edge-variable expectation equals `uNMultiWordExpect` / `suNMultiWordExpect` on the
   derived face words `γs.map Γ.loopToFaceWord`.
5. **Direct Composition with Lévy's Master Field on Edge Variables:**
   uniform compact-box `O(1 / N²)` convergence rates, all-tuple large-`N` factorization to
   `∏ levyMasterField (Γ.loopToFaceWord γ) Γ.area`, and `O(1 / N²)` two-loop covariance decay.
6. **Concrete Non-Vacuous Multi-Face Witnesses:**
   single-face square (`r = 1`), adjacent two-face grid (`r = 2`, 6 vertices, 7 edges, 5 tree
   edges, 2 non-tree edges), and non-diagonal shared-chord two-face grid (`r = 2`).
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

noncomputable section

/-- **Unified Master Theorem for Driver's Planar-Graph Reduction and Edge-Variable Large-`N`
Convergence to Lévy's Master Field:**
combines bounded face-lasso generation, exact Haar and `SU(2)` Borel measure pushforwards,
unit partition functions (`Z = 1`), exact `U(N)`/`SU(N)` reduction to `uNMultiWordExpect` /
`suNMultiWordExpect`, uniform compact-box `O(1 / N²)` convergence and all-tuple factorization to
`levyMasterField`, `O(1 / N²)` two-loop covariance decay, and three concrete multi-face witnesses. -/
theorem yang_mills_2d_planar_graph_driver_reduction_master :
    (∀ {G : Type} [Group G] {V E F : ℕ} (Γ : PlanarGraph V E F) (U : Fin E → G)
        {v₀ : Fin V} {γ : List (Fin E × Bool)},
      IsClosedWalk Γ.src Γ.tgt v₀ γ →
      edgePathHol U (Γ.treePath v₀ ++ γ ++ walkInv (Γ.treePath v₀)) =
        wordEval (Γ.lassoMap U) (Γ.loopToFaceWord γ)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F),
      (∀ {N : ℕ}, 1 ≤ N →
        MeasurePreserving (Γ.lassoMap (G := CompactU N))
          (Measure.pi fun _ : Fin E => uNHaarMeasure N)
          (Measure.pi fun _ : Fin F => uNHaarMeasure N)) ∧
      (∀ N : ℕ,
        MeasurePreserving (Γ.lassoMap (G := CompactSU N))
          (Measure.pi fun _ : Fin E => suNHaarMeasure N)
          (Measure.pi fun _ : Fin F => suNHaarMeasure N)) ∧
      MeasurePreserving (Γ.lassoMap (G := CompactSU 2))
        (Measure.pi fun _ : Fin E => su2HaarMeasure)
        (Measure.pi fun _ : Fin F => su2HaarMeasure)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F),
      Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
        Measure.pi (fun f : Fin F => su2HeatKernelMeasure (Γ.area f)) ∧
      IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F),
      (∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N Γ (fun _ => 1) = 1) ∧
      (∀ {N : ℕ} (h2 : 2 ≤ N), suNPlanarExpect N h2 Γ (fun _ => 1) = 1)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F) (γs : List (List (Fin E × Bool))),
      (∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) →
      (∀ {N : ℕ}, 1 ≤ N →
        uNPlanarLoopExpect N Γ γs =
          uNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area) ∧
      (∀ {N : ℕ} (h2 : 2 ≤ N),
        suNPlanarLoopExpect N h2 Γ γs =
          suNMultiWordExpect N (configOfList (γs.map Γ.loopToFaceWord)) Γ.area)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F) (γs : List (List (Fin E × Bool))),
      (∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) →
      ∀ {B : ℝ}, 0 < B →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin F → ℝ} (hA : ∀ f : Fin F, 0 < A f ∧ A f ≤ B),
        ∀ {N : ℕ}, 1 ≤ N →
          ‖uNPlanarLoopExpect N (Γ.withAreas A (fun f => (hA f).1)) γs -
            (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
            C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin F → ℝ} (hA : ∀ f : Fin F, 0 < A f ∧ A f ≤ B),
        ∀ {N : ℕ} (h2 : 2 ≤ N),
          ‖suNPlanarLoopExpect N h2 (Γ.withAreas A (fun f => (hA f).1)) γs -
            (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
            C / (N : ℝ) ^ 2)) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F) (γs : List (List (Fin E × Bool))),
      (∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) →
      Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ γs) atTop
        (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then suNPlanarLoopExpect N h2 Γ γs else 0) atTop
        (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod))) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraph V E F) {v₁ v₂ : Fin V} {γ₁ γ₂ : List (Fin E × Bool)},
      IsClosedWalk Γ.src Γ.tgt v₁ γ₁ → IsClosedWalk Γ.src Γ.tgt v₂ γ₂ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
        ‖uNPlanarLoopExpect N Γ [γ₁, γ₂] -
          uNPlanarLoopExpect N Γ [γ₁] * uNPlanarLoopExpect N Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
        ‖suNPlanarLoopExpect N h2 Γ [γ₁, γ₂] -
          suNPlanarLoopExpect N h2 Γ [γ₁] * suNPlanarLoopExpect N h2 Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2)) ∧
    (∀ {A : ℝ} (hA : 0 < A),
      (∀ k : ℕ,
        Tendsto (fun N : ℕ => uNPlanarLoopExpect N (singleFaceSquare A hA) [squareWoundWalk k])
          atTop (nhds (bianeMoment k A : ℂ)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
            suNPlanarLoopExpect N h2 (singleFaceSquare A hA) [squareWoundWalk k] else 0)
          atTop (nhds (bianeMoment k A : ℂ)))) ∧
    (∀ {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂),
      let Γ := twoFaceGrid A₁ A₂ hA₁ hA₂
      let Γsc := twoFaceSharedChordGrid A₁ A₂ hA₁ hA₂
      (Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridDisjointFig8]) atTop
          (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)) ∧
        Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridNestedFig8]) atTop
          (nhds (((1 - A₁) * Real.exp (-A₁ - A₂ / 2) : ℝ) : ℂ)) ∧
        Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [gridCommutator]) atTop
          (nhds ((Real.exp (-A₂) + Real.exp (-A₁) - Real.exp (-(A₁ + A₂)) : ℝ) : ℂ)) ∧
        Γsc.nonTreeToFaceWord 1 = [(1, true), (0, true)] ∧
        Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γsc [gridOuterPerimeter]) atTop
          (nhds (Real.exp (-(A₁ + A₂) / 2) : ℂ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ Γ U _ _ hγ
    exact edgePathHol_rootLasso_eq_wordEval_lassoMap Γ U hγ
  · intro _ _ _ Γ
    exact ⟨fun hN => measurePreserving_lassoMap_uN hN Γ,
      fun _ => measurePreserving_lassoMap_suN Γ,
      measurePreserving_lassoMap_su2 Γ⟩
  · intro _ _ _ Γ
    exact ⟨ym2DMeasure_map_lassoMap Γ, isProbabilityMeasure_ym2DMeasure_of_planarGraph Γ⟩
  · intro _ _ _ Γ
    exact ⟨fun hN => uNPlanarPartition_eq_one hN Γ, fun h2 => suNPlanarPartition_eq_one h2 Γ⟩
  · intro _ _ _ Γ γs hclosed
    exact ⟨fun hN => uNPlanarLoopExpect_eq_uNMultiWordExpect hN Γ γs hclosed,
      fun h2 => suNPlanarLoopExpect_eq_suNMultiWordExpect h2 Γ γs hclosed⟩
  · intro _ _ _ Γ γs hclosed _ hB
    exact ⟨uNPlanarLoopExpect_levy_rate_box Γ γs hclosed hB,
      suNPlanarLoopExpect_levy_rate_box Γ γs hclosed hB⟩
  · intro _ _ _ Γ γs hclosed
    exact tendsto_planarLoopExpect_factorization Γ γs hclosed
  · intro _ _ _ Γ _ _ _ _ hγ₁ hγ₂
    exact planarLoop_twoLoop_cov_rate Γ hγ₁ hγ₂
  · intro A hA
    exact (singleFaceSquare_witness hA).2.2.2.1
  · intro A₁ A₂ hA₁ hA₂
    have hG := twoFaceGrid_witness hA₁ hA₂
    have hSC := twoFaceSharedChordGrid_witness hA₁ hA₂
    exact ⟨hG.1.1, hG.2.2.1.1, hG.2.2.2.1.1, hSC.1, hSC.2.2.1⟩

end

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
