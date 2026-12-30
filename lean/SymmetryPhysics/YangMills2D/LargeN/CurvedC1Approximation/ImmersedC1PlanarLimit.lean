/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1MasterFieldEq

/-!
# Inscribed-Polygon Master-Field Convergence for All Generic Immersed `C¹` Closed Loops

Combines combinatorial planar-map stabilization (`ImmersedC1FaceEquiv`, `ImmersedC1WalkRot`),
uniform `O(1/n)` per-face area convergence (`ImmersedC1FaceAreaConv`), automatic planar map
construction and outer-face stabilization (`ImmersedC1PlanarMap`), the exact polygonal-to-curved
master-field subdivision identity (`ImmersedC1MasterFieldEq`), and continuity of Lévy's master field
(`SubdivisionMasterField`) to prove `tendsto_immersedC1_inscribed_masterField`:

For EVERY `γ : GenericImmersedC1Loop` with `K ≥ 1` crossings and EVERY `c_gap`-admissible shift
sequence `α : ℕ → ℝ`:
- for each fixed `n ≥ N_stab` (`N → ∞` FIRST), both `U(N)` and `SU(N)` Wilson-loop expectations
  on the inscribed polygon `P_n` converge to `P_n.toPlanarMap.masterField P_n.canonicalWalk`,
- as `n → ∞` (SECOND, AFTER `N → ∞`), EVERY individual face area converges to
  `(γ.toPlaneGraph hne).faceSignedArea f`, and
  `P_n.toPlanarMap.masterField P_n.canonicalWalk → (γ.toPlanarMap hne).masterField γ.canonicalWalk`,
  manifestly independent of the choice of admissible inscribed polygon sequence.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

/-- Canonical Pigeonhole admissible shift sequence for any `GenericImmersedC1Loop`. -/
theorem exists_admissible_shift_seq (γ : GenericImmersedC1Loop) :
    ∃ (c_gap : ℝ) (α : ℕ → ℝ), 0 < c_gap ∧ ∀ n : ℕ, 1 ≤ n → γ.IsAdmissibleShift c_gap n (α n) := by
  let c_gap : ℝ := 1 / (2 * ((γ.crossingParams.length + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c_gap := by positivity
  let α : ℕ → ℝ := fun n =>
    if h : 0 < n then Classical.choose (γ.exists_admissible_shift n h).2.2 else 0
  refine ⟨c_gap, α, hc_pos, fun n hn => ?_⟩
  have hpos : 0 < n := by omega
  dsimp only [α]; rw [dif_pos hpos]
  exact (Classical.choose_spec (γ.exists_admissible_shift n hpos).2.2).2.2

/-- **General Inscribed-Polygon Master-Field Approximation Limit for ALL Generic Transversely
Self-Intersecting `C¹` Closed Loops (`K = γ.crossings.length ≥ 1`):**
for EVERY `γ : GenericImmersedC1Loop` (`hne : γ.crossings ≠ []`) and EVERY gap margin `c_gap > 0`,
there exists a threshold `N_stab ≥ 4` such that for EVERY sequence of `c_gap`-admissible phase
shifts `α : ℕ → ℝ` (`∀ n ≥ N_stab, γ.IsAdmissibleShift c_gap n (α n)`), there exist generic
inscribed polygons `P_n` (`n ≥ N_stab`) and stabilized face bijections
`e_n : (γ.toPlaneGraph hne).Face ≃ (P_n).toStraightLineGraph.Face` such that:
1. For EVERY fixed `n ≥ N_stab`:
   - `P_n` is an inscribed `n`-gon with exact crossing bijection to `γ`, `|V| = n + K`,
     `|E| = n + 2 K`, `|F| = K + 2`, and `e_n` maps `(γ.toPlanarMap hne).outerFace` to
     `P_n.toStraightLineGraph.outerFace`;
   - **Order of limits (`N → ∞` FIRST for fixed `n`):** both `U(N)` and `SU(N)` finite-`N`
     Wilson-loop expectations on `P_n` converge to `P_n.toPlanarMap.masterField P_n.canonicalWalk`.
2. **Per-face area convergence (`n → ∞` SECOND):** for EVERY individual face
   `f : (γ.toPlaneGraph hne).Face`, `P_n.toStraightLineGraph.faceShoelaceArea (e_n f)` converges
   to `(γ.toPlaneGraph hne).faceSignedArea f`.
3. **Master-field convergence (`n → ∞` AFTER `N → ∞`, independent of `α`):**
   `P_n.toPlanarMap.masterField P_n.canonicalWalk` converges to
   `(γ.toPlanarMap hne).masterField γ.canonicalWalk`. -/
theorem tendsto_immersedC1_inscribed_masterField (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    {c_gap : ℝ} (hc_pos : 0 < c_gap) :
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
            atTop (nhds ((γ.toPlanarMap hne).masterField γ.canonicalWalk)) := by
  obtain ⟨v_max, N₀, hv_max, hN₀, hgen⟩ := γ.exists_inscribedPolygon_generic hc_pos
  obtain ⟨N_out, _, hout_stab⟩ := γ.outerFace_stabilizes hne v_max
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  let N_stab : ℕ := max N₀ N_out
  refine ⟨N_stab, le_trans hN₀ (le_max_left _ _), fun α hα => ?_⟩
  choose P hP using fun (n : ℕ) (hn : N_stab ≤ n) =>
    hgen n ((le_max_left _ _).trans hn) (α n) (hα n hn)
  let D : (n : ℕ) → (hn : N_stab ≤ n) → γ.FineInscribedData hne n (α n) (P n hn) :=
    fun n hn =>
      let hp := hP n hn
      FineInscribedData.mk hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        v_max hv_max hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2
  let e : (n : ℕ) → (hn : N_stab ≤ n) →
      (γ.toPlaneGraph hne).Face ≃ (P n hn).toStraightLineGraph.Face :=
    fun n hn => (D n hn).faceEquiv
  have hout_all : ∀ (n : ℕ) (hn : N_stab ≤ n),
      e n hn (γ.toPlanarMap hne).outerFace =
        (P n hn).toStraightLineGraph.outerFace
          (P n hn).toStraightLineGraph_isConnected (P n hn).toStraightLineGraph_nonempty :=
    fun n hn => hout_stab n ((le_max_right _ _).trans hn) (α n) (P n hn) (D n hn) le_rfl
  have hface_conv : ∀ f : (γ.toPlaneGraph hne).Face,
      Tendsto (fun n : ℕ =>
        if hn : N_stab ≤ n then (P n hn).toStraightLineGraph.faceShoelaceArea (e n hn f) else 0)
        atTop (nhds ((γ.toPlaneGraph hne).faceSignedArea f)) := by
    intro f
    let E_const : ℝ := (4 * (γ.crossings.length : ℝ)) * (4 * v_max * v_hi + v_hi ^ 2)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N_e, hN_e⟩ := exists_nat_gt (E_const / ε)
    refine ⟨max N_stab (max N_e 1), fun n hn => ?_⟩
    have hn_s : N_stab ≤ n := (le_max_left _ _).trans hn
    have hn_e : N_e ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [dif_pos hn_s, Real.dist_eq]
    have herr := (D n hn_s).abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi (fun t => (hbnd t).2) f
    have hgt : E_const / ε < (n : ℝ) := lt_of_lt_of_le hN_e (Nat.cast_le.mpr hn_e)
    have hlt : E_const / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_rpos]; linarith only [(div_lt_iff₀ hε).mp hgt]
    exact herr.trans_lt hlt
  refine ⟨P, e, ?_, hface_conv, ?_⟩
  · intro n hn
    have hmf := (P n hn).genericPolygonalLoop_masterField_theorem.2.2.1
    exact ⟨(D n hn).hn_eq, (D n hn).hvert, (D n hn).hcard_V, (D n hn).hcard_E, (D n hn).hcard_F,
      hout_all n hn, hmf.1, hmf.2⟩
  · set Mγ := (γ.toPlanarMap hne).toCombinatorialPlanarMap
    set Γγ := (γ.toPlanarMap hne).toPlanarGraph
    let A_seq : ℕ → Fin (Mγ.numFaces - 1) → ℝ := fun n i =>
      if hn : N_stab ≤ n then
        (P n hn).toStraightLineGraph.faceShoelaceArea (e n hn (Mγ.peeledFace i).1)
      else 0
    have hA_conv : Tendsto A_seq atTop (nhds Γγ.area) := by
      rw [tendsto_pi_nhds]
      intro i
      exact hface_conv (Mγ.peeledFace i).1
    have hcont := (continuous_levyMasterField
      (Γγ.loopToFaceWord ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk))).continuousAt.tendsto.comp hA_conv
    refine hcont.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N_stab] with n hn
    dsimp only [Function.comp_def]
    rw [dif_pos hn, (D n hn).masterField_eq_levy (hout_all n hn)]
    congr 1; funext i; dsimp only [A_seq]; rw [dif_pos hn]

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
