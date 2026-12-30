/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPlanarMap
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimplePolygonMasterField

/-!
# Large-`N` Master-Field Limit and Approximation-Independence for Generic Piecewise-`C¹` Loops with Corners

Proves the main approximation theorems for EVERY `γ : GenericPiecewiseC1Loop` (with `m ≥ 1` regular
`C¹` pieces, non-cusp corners `θ_k ∈ (0, 2π)`, and `K ≥ 0` transverse interior double crossings):

1. **`tendsto_piecewiseC1_masterField` (Order of Limits: `N → ∞` FIRST, then `mesh → 0` SECOND):**
   for EVERY `c_gap > 0` and EVERY sequence of corner-preserving partitions `partSeq n` with
   `mesh (partSeq n) → 0` that is eventually `c_gap`-admissible:
   - for each fixed sufficiently fine `n` (`N → ∞` FIRST), both `U(N)` and `SU(N)` finite-`N`
     Wilson-loop expectations on the corner-preserving inscribed polygon `P_n` converge to
     `P_n.toPlanarMap.masterField P_n.canonicalWalk`;
   - as `n → ∞` (`mesh → 0` SECOND), the combinatorial planar map stabilizes identically to
     `γ.toPlaneGraph`, the 2D Lebesgue area of EVERY bounded face of `P_n` converges to the exact
     signed area of the corresponding bounded face of `γ`, and
     `P_n.toPlanarMap.masterField P_n.canonicalWalk → γ.toPlanarMap.masterField γ.canonicalWalk`.
2. **`piecewiseC1_masterField_limit_unique` (Partition-Sequence Independence):**
   any two eventually admissible corner-preserving inscribed-polygon sequences with `mesh → 0`
   yield the exact same master-field limit `γ.toPlanarMap.masterField γ.canonicalWalk`.
3. **`tendsto_simple_piecewiseC1_masterField` (Simple Loops with Corners, `K = 0`):**
   when `γ.crossings = []`, EVERY corner-preserving partition sequence with `mesh → 0` (with zero
   admissibility hypothesis, including uniform subdivisions) converges to
   `γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|γ.curvedSignedArea| / 2)`.

**Scope note:** All results below establish the iterated limit `N → ∞` first (for each fixed
corner-preserving inscribed polygon `P_n`) and `mesh → 0` second, under the stated generic
piecewise-`C¹` regularity, non-cusp corner, and finite transverse interior crossing hypotheses.
General finite-length rectifiable loops (with possible cusps, infinitely many self-intersections,
or non-`C¹` arcs) remain open.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

/-! ### 1. General Order-of-Limits Master-Field Theorem (`N → ∞` First, `mesh → 0` Second) -/

/-- **General Corner-Preserving Inscribed-Polygon Master-Field Limit Theorem:**
for EVERY `γ : GenericPiecewiseC1Loop` and EVERY gap margin `c_gap > 0`, there exists a mesh
threshold `δ_stab > 0` such that for EVERY sequence `partSeq : ℕ → CornerPreservingPartition γ.numPieces`
whose mesh tends to `0` and which is eventually `c_gap`-admissible, there exist an index `N_stab`,
corner-preserving inscribed generic polygons `P_n` (`n ≥ N_stab`), and stabilized face bijections
`e_n : γ.toPlaneGraph.Face ≃ (P_n).toStraightLineGraph.Face` such that:
1. For EVERY fixed `n ≥ N_stab`:
   - `P_n` preserves all `m` corner vertices, has exact PSLG counts `|V| = totalVertices + K`,
     `|E| = totalVertices + 2 K`, `|F| = K + 2`, and `e_n` preserves `outerFace`;
   - for EVERY bounded face `f ≠ γ.toPlanarMap.outerFace`, the 2D Lebesgue measure of `e_n f`
     equals `ENNReal.ofReal ((P_n).toStraightLineGraph.faceShoelaceArea (e_n f))`;
   - **(`N → ∞` FIRST):** both `U(N)` and `SU(N)` finite-`N` Wilson-loop expectations on `P_n`
     converge to `(P_n).toPlanarMap.masterField (P_n).canonicalWalk`.
2. **(`mesh → 0` SECOND, per-face areas):** for EVERY face `f : γ.toPlaneGraph.Face`,
   `(P_n).toStraightLineGraph.faceShoelaceArea (e_n f) → γ.toPlaneGraph.faceSignedArea f`.
3. **(`mesh → 0` SECOND, master field):**
   `(P_n).toPlanarMap.masterField (P_n).canonicalWalk → γ.toPlanarMap.masterField γ.canonicalWalk`. -/
theorem tendsto_piecewiseC1_masterField (γ : GenericPiecewiseC1Loop)
    {c_gap : ℝ} (hc_pos : 0 < c_gap) :
    ∃ δ_stab : ℝ, 0 < δ_stab ∧
      ∀ (partSeq : ℕ → CornerPreservingPartition γ.numPieces),
        Tendsto (fun n : ℕ => (partSeq n).mesh γ.numPieces_pos) atTop (nhds 0) →
        (∃ N_adm : ℕ, ∀ n : ℕ, N_adm ≤ n → γ.IsAdmissiblePartition c_gap (partSeq n)) →
        ∃ (N_stab : ℕ)
          (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n))
          (e : (n : ℕ) → (hn : N_stab ≤ n) →
            γ.toPlaneGraph.Face ≃ (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.Face),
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
              volume (P.toStraightLineGraph.faceRegion P.toStraightLineGraph_isConnected
                P.toStraightLineGraph_nonempty (e n hn f)) =
                ENNReal.ofReal (P.toStraightLineGraph.faceShoelaceArea (e n hn f))) ∧
            Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
              atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
            Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
                P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
              atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
          (∀ f : γ.toPlaneGraph.Face,
            Tendsto (fun n : ℕ =>
              if hn : N_stab ≤ n then
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.faceShoelaceArea (e n hn f)
              else 0)
              atTop (nhds (γ.toPlaneGraph.faceSignedArea f))) ∧
          Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
            atTop (nhds (γ.toPlanarMap.masterField γ.canonicalWalk)) := by
  obtain ⟨v_max, δ₀, hv_max, hδ₀_pos, hgen⟩ := γ.exists_inscribedPolygon_generic hc_pos
  obtain ⟨δ_out, hδ_out_pos, hout_stab⟩ := γ.outerFace_stabilizes v_max hv_max
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  let δ_stab : ℝ := min (min δ₀ δ_out) 1
  have hδ_stab_pos : 0 < δ_stab := lt_min (lt_min hδ₀_pos hδ_out_pos) zero_lt_one
  refine ⟨δ_stab, hδ_stab_pos, fun partSeq hmesh_t ⟨N_adm, hadm⟩ => ?_⟩
  obtain ⟨N_mesh, hN_mesh⟩ := eventually_atTop.mp (hmesh_t.eventually (gt_mem_nhds hδ_stab_pos))
  let N_stab : ℕ := max N_adm N_mesh
  have hmesh_lt : ∀ n, N_stab ≤ n → (partSeq n).mesh γ.numPieces_pos < δ_stab :=
    fun n hn => hN_mesh n ((le_max_right _ _).trans hn)
  have hgen_n : ∀ (n : ℕ) (hn : N_stab ≤ n),
      ∃ hcert : γ.InscribedGenericCert (partSeq n),
        Nonempty (FinePartitionData γ (partSeq n) hcert) ∧
        ∃ D : FinePartitionData γ (partSeq n) hcert, D.v_max = v_max := by
    intro n hn
    have hm0 : (partSeq n).mesh γ.numPieces_pos < δ₀ :=
      lt_of_lt_of_le (hmesh_lt n hn) ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨hcert, hseg_inj, hnot_corner, hcr_iff, hsign, hdist, hV, hE, hF⟩ :=
      hgen (partSeq n) hm0 (hadm n ((le_max_left _ _).trans hn))
    let D : FinePartitionData γ (partSeq n) hcert :=
      ⟨hseg_inj, hnot_corner, hcr_iff, hsign, v_max, hv_max, hdist, hV, hE, hF⟩
    exact ⟨hcert, ⟨D⟩, D, rfl⟩
  choose hcert hD_spec using hgen_n
  choose D hDv using fun n hn => (hD_spec n hn).2
  let e : (n : ℕ) → (hn : N_stab ≤ n) →
      γ.toPlaneGraph.Face ≃ (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.Face :=
    fun n hn => (D n hn).faceEquiv
  have hout_all : ∀ (n : ℕ) (hn : N_stab ≤ n),
      e n hn γ.toPlanarMap.outerFace =
        (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.outerFace
          (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph_isConnected
          (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph_nonempty := fun n hn =>
    hout_stab (partSeq n) (hcert n hn) (D n hn)
      (lt_of_lt_of_le (hmesh_lt n hn) ((min_le_left _ _).trans (min_le_right _ _)))
      (hDv n hn).le
  have hface_conv : ∀ f : γ.toPlaneGraph.Face,
      Tendsto (fun n : ℕ =>
        if hn : N_stab ≤ n then
          (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.faceShoelaceArea (e n hn f)
        else 0)
        atTop (nhds (γ.toPlaneGraph.faceSignedArea f)) := by
    intro f
    let E_const : ℝ := (2 * (γ.numArcs : ℝ)) * (4 * v_max * v_hi + v_hi ^ 2)
    have hE_pos : 0 < E_const + 1 := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N_e, hN_e⟩ := eventually_atTop.mp (hmesh_t.eventually (gt_mem_nhds (show 0 < ε / (E_const + 1) by positivity)))
    refine ⟨max N_stab N_e, fun n hn => ?_⟩
    have hn_s : N_stab ≤ n := (le_max_left _ _).trans hn
    have hn_e : N_e ≤ n := (le_max_right _ _).trans hn
    have hm1 : (partSeq n).mesh γ.numPieces_pos ≤ 1 :=
      (lt_of_lt_of_le (hmesh_lt n hn_s) (min_le_right _ _)).le
    rw [dif_pos hn_s, Real.dist_eq]
    have herr := (D n hn_s).abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi
      (fun k t ht => (hbnd k t ht).2) hm1 f
    rw [hDv n hn_s] at herr
    have hH_pos := (partSeq n).mesh_pos γ.numPieces_pos
    have hlt_eps : E_const * (partSeq n).mesh γ.numPieces_pos < ε := by
      have h1 := (lt_div_iff₀ hE_pos).mp (hN_e n hn_e)
      nlinarith only [h1, hH_pos]
    exact herr.trans_lt hlt_eps
  refine ⟨N_stab, hcert, e, ?_, hface_conv, ?_⟩
  · intro n hn
    set P := γ.inscribedPolygon (partSeq n) (hcert n hn)
    have hmf := P.genericPolygonalLoop_masterField_theorem
    refine ⟨hmesh_lt n hn, (D n hn).hcard_V, (D n hn).hcard_E, (D n hn).hcard_F, hout_all n hn,
      fun f hf_ne => hmf.2.1 (e n hn f) fun h =>
        hf_ne ((e n hn).injective (h.trans (hout_all n hn).symm)),
      hmf.2.2.1.1, hmf.2.2.1.2⟩
  · set Mγ := γ.toPlanarMap.toCombinatorialPlanarMap
    set Γγ := γ.toPlanarMap.toPlanarGraph
    let A_seq : ℕ → Fin (Mγ.numFaces - 1) → ℝ := fun n i =>
      if hn : N_stab ≤ n then
        (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.faceShoelaceArea
          (e n hn (Mγ.peeledFace i).1)
      else 0
    have hA_conv : Tendsto A_seq atTop (nhds Γγ.area) := by
      rw [tendsto_pi_nhds]; intro i; exact hface_conv (Mγ.peeledFace i).1
    have hcont := (continuous_levyMasterField
      (Γγ.loopToFaceWord (γ.toPlanarMap.cycleToFinWalk γ.canonicalWalk))).continuousAt.tendsto.comp hA_conv
    refine hcont.congr' ?_
    filter_upwards [eventually_ge_atTop N_stab] with n hn
    dsimp only [Function.comp_def]
    rw [dif_pos hn, (D n hn).masterField_eq_levy (hout_all n hn)]
    congr 1; funext i; dsimp only [A_seq]; rw [dif_pos hn]

/-! ### 2. Explicit Independence of the Choice of Corner-Preserving Inscribed Polygon Sequence -/

/-- **Approximation-Independence Theorem:**
any two eventually admissible corner-preserving inscribed-polygon sequences `partSeq₁, partSeq₂`
with `mesh → 0` have the exact same master-field limit `L₁ = L₂ = γ.toPlanarMap.masterField γ.canonicalWalk`. -/
theorem piecewiseC1_masterField_limit_unique (γ : GenericPiecewiseC1Loop)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (partSeq₁ partSeq₂ : ℕ → CornerPreservingPartition γ.numPieces)
    (hm₁ : Tendsto (fun n => (partSeq₁ n).mesh γ.numPieces_pos) atTop (nhds 0))
    (hm₂ : Tendsto (fun n => (partSeq₂ n).mesh γ.numPieces_pos) atTop (nhds 0))
    (ha₁ : ∃ N₁, ∀ n ≥ N₁, γ.IsAdmissiblePartition c₁ (partSeq₁ n))
    (ha₂ : ∃ N₂, ∀ n ≥ N₂, γ.IsAdmissiblePartition c₂ (partSeq₂ n))
    {N₁ N₂ : ℕ}
    (hcert₁ : (n : ℕ) → N₁ ≤ n → γ.InscribedGenericCert (partSeq₁ n))
    (hcert₂ : (n : ℕ) → N₂ ≤ n → γ.InscribedGenericCert (partSeq₂ n))
    {L₁ L₂ : ℝ}
    (hL₁ : Tendsto (fun n => if hn : N₁ ≤ n then
        (γ.inscribedPolygon (partSeq₁ n) (hcert₁ n hn)).toPlanarMap.masterField
          (γ.inscribedPolygon (partSeq₁ n) (hcert₁ n hn)).canonicalWalk else 0) atTop (nhds L₁))
    (hL₂ : Tendsto (fun n => if hn : N₂ ≤ n then
        (γ.inscribedPolygon (partSeq₂ n) (hcert₂ n hn)).toPlanarMap.masterField
          (γ.inscribedPolygon (partSeq₂ n) (hcert₂ n hn)).canonicalWalk else 0) atTop (nhds L₂)) :
    L₁ = γ.toPlanarMap.masterField γ.canonicalWalk ∧ L₁ = L₂ := by
  have hmatch : ∀ {c : ℝ} (hc : 0 < c) (partSeq : ℕ → CornerPreservingPartition γ.numPieces)
      (hm : Tendsto (fun n => (partSeq n).mesh γ.numPieces_pos) atTop (nhds 0))
      (ha : ∃ N_a, ∀ n ≥ N_a, γ.IsAdmissiblePartition c (partSeq n))
      {N_0 : ℕ} (hcert0 : (n : ℕ) → N_0 ≤ n → γ.InscribedGenericCert (partSeq n)) {L : ℝ}
      (hL : Tendsto (fun n => if hn : N_0 ≤ n then
          (γ.inscribedPolygon (partSeq n) (hcert0 n hn)).toPlanarMap.masterField
            (γ.inscribedPolygon (partSeq n) (hcert0 n hn)).canonicalWalk else 0) atTop (nhds L)),
      L = γ.toPlanarMap.masterField γ.canonicalWalk := by
    intro c hc partSeq hm ha N_0 hcert0 L hL
    obtain ⟨_, _, hlim⟩ := γ.tendsto_piecewiseC1_masterField hc
    obtain ⟨N_s, hcert_s, _, _, _, htend⟩ := hlim partSeq hm ha
    have hcongr : Tendsto (fun n => if hn : N_0 ≤ n then
        (γ.inscribedPolygon (partSeq n) (hcert0 n hn)).toPlanarMap.masterField
          (γ.inscribedPolygon (partSeq n) (hcert0 n hn)).canonicalWalk else 0)
        atTop (nhds (γ.toPlanarMap.masterField γ.canonicalWalk)) := by
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop (max N_0 N_s)] with n hn
      have hn0 : N_0 ≤ n := (le_max_left _ _).trans hn
      have hns : N_s ≤ n := (le_max_right _ _).trans hn
      rw [dif_pos hns, dif_pos hn0]
    exact tendsto_nhds_unique hL hcongr
  have h1 := hmatch hc₁ partSeq₁ hm₁ ha₁ hcert₁ hL₁
  have h2 := hmatch hc₂ partSeq₂ hm₂ ha₂ hcert₂ hL₂
  exact ⟨h1, h1.trans h2.symm⟩

/-! ### 3. Simple Generic Piecewise-`C¹` Loops with Corners (`K = 0`, Zero Admissibility Hypothesis) -/

/-- For ANY simple generic piecewise-`C¹` loop with corners (`γ.crossings = []`), the exact
intrinsic master field equals `Real.exp (-|γ.curvedSignedArea| / 2)`. -/
theorem masterField_simple_eq_exp (γ : GenericPiecewiseC1Loop) (hsimple : γ.crossings = []) :
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-|γ.curvedSignedArea| / 2) := by
  obtain ⟨v_max, δ₀, hv_max, hδ₀_pos, hgen⟩ := γ.exists_inscribedPolygon_generic zero_lt_one
  obtain ⟨δ_out, hδ_out_pos, hout_stab⟩ := γ.outerFace_stabilizes v_max hv_max
  obtain ⟨_, _, hlim⟩ := γ.tendsto_piecewiseC1_masterField zero_lt_one
  let partSeq : ℕ → CornerPreservingPartition γ.numPieces :=
    fun n => CornerPreservingPartition.uniformPartition γ.numPieces (n + 1) (Nat.succ_pos n)
  have hmesh_t : Tendsto (fun n => (partSeq n).mesh γ.numPieces_pos) atTop (nhds 0) := by
    have h1 : (fun n : ℕ => (partSeq n).mesh γ.numPieces_pos) = fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹ := by
      funext n
      rw [CornerPreservingPartition.uniformPartition_mesh γ.numPieces (n + 1) γ.numPieces_pos (Nat.succ_pos n), one_div]
    rw [h1]
    exact tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hadm : ∃ N_a, ∀ n ≥ N_a, γ.IsAdmissiblePartition 1 (partSeq n) :=
    ⟨0, fun n _ => γ.isAdmissiblePartition_of_simple hsimple 1 (partSeq n)⟩
  obtain ⟨N_s, hcert, e, hprop, hface_conv, hmf_conv⟩ := hlim partSeq hmesh_t hadm
  -- Also prove `P_n.toPlanarMap.masterField P_n.canonicalWalk → Real.exp (-|γ.curvedSignedArea| / 2)`!
  -- First, since `K = 0`, `γ.toPlaneGraph` has 2 faces: `outerFace` and a unique bounded face `f_in`,
  -- whose `faceSignedArea f_in = |γ.curvedSignedArea|`!
  have hcard_F : Nat.card γ.toPlaneGraph.Face = 2 := by rw [γ.card_face_toPlaneGraph, hsimple]; rfl
  let : Fintype γ.toPlaneGraph.Face := Fintype.ofFinite _
  have hsum_green_canon : (γ.canonicalWalk.map γ.toPlaneGraph.dartGreenIntegral).sum = γ.curvedSignedArea := by
    have hno_cr : ∀ k : Fin γ.numPieces, γ.arcEnd (γ.cornerKnotIdx k) = 1 := by
      intro k
      rcases eq_or_lt_of_le (γ.arcEnd_le_one (γ.cornerKnotIdx k)) with h1 | hlt
      · exact h1
      · exfalso
        have hfn := (γ.knot_finNext_of_arcEnd_eq_one (γ.cornerKnotIdx k)).1 hlt
        obtain ⟨_, hfn_eq, hk_eq, ht_eq⟩ := hfn
        have hmem := γ.knot_mem_allKnotsList (finNext γ.numArcs_pos (γ.cornerKnotIdx k))
        have hne0 : (γ.knot (finNext γ.numArcs_pos (γ.cornerKnotIdx k))).2 ≠ 0 := by
          rw [hfn_eq, ht_eq]; linarith only [(γ.knot_mem_Ico (γ.cornerKnotIdx k)).1, γ.knot_lt_arcEnd (γ.cornerKnotIdx k)]
        have hcr := ((γ.mem_allKnotsList_iff _).mp hmem).resolve_left hne0
        rw [γ.mem_crossingParams_iff] at hcr; rcases hcr with ⟨c, hc, _⟩; rw [hsimple] at hc; cases hc
    have hnum_eq : γ.numArcs = γ.numPieces := by unfold numArcs; rw [hsimple]; simp
    have hknot_eq : ∀ r : Fin γ.numArcs, γ.knot r = (r.cast hnum_eq, 0) := by
      intro r
      have h0 : (γ.knot r).2 = 0 := by
        by_contra hne0
        have hcr := ((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList r)).resolve_left hne0
        rw [γ.mem_crossingParams_iff] at hcr; rcases hcr with ⟨c, hc, _⟩; rw [hsimple] at hc; cases hc
      -- Since `knot` is strictly monotone on `Fin numArcs` and all second coords are `0`, `(knot r).1 = r.cast hnum_eq`!
      have hfst : ∀ i : Fin γ.numArcs, (γ.knot i).1.1 = i.1 := by
        have hsm : StrictMono (fun i : Fin γ.numArcs => (γ.knot i).1.1) := by
          intro a b hab
          have hgp := γ.knot_strictMono hab; dsimp only at hgp; unfold globalParam at hgp
          have ha0 : (γ.knot a).2 = 0 := by
            by_contra h; rcases (γ.mem_crossingParams_iff _).mp (((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList a)).resolve_left h) with ⟨c, hc, _⟩
            rw [hsimple] at hc; cases hc
          have hb0 : (γ.knot b).2 = 0 := by
            by_contra h; rcases (γ.mem_crossingParams_iff _).mp (((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList b)).resolve_left h) with ⟨c, hc, _⟩
            rw [hsimple] at hc; cases hc
          rw [ha0, hb0, add_zero, add_zero] at hgp
          exact_mod_cast hgp
        intro i
        have hge : i.1 ≤ (γ.knot i).1.1 := by
          induction hval : i.1 generalizing i with
          | zero => exact Nat.zero_le _
          | succ m ih =>
            have hlt : (γ.knot ⟨m, by omega⟩).1.1 < (γ.knot i).1.1 :=
              hsm (show (⟨m, by omega⟩ : Fin γ.numArcs) < i from Fin.lt_def.mpr (by dsimp only; omega))
            have := ih ⟨m, by omega⟩ rfl; omega
        have hle : (γ.knot i).1.1 ≤ i.1 := by
          by_contra hgt; push Not at hgt
          have htop : ∀ d : ℕ, (hd : i.1 + d < γ.numArcs) →
              (γ.knot i).1.1 + d ≤ (γ.knot ⟨i.1 + d, hd⟩).1.1 := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hd
              have hlt : (γ.knot ⟨i.1 + d, by omega⟩).1.1 < (γ.knot ⟨i.1 + (d + 1), hd⟩).1.1 :=
                hsm (show (⟨i.1 + d, by omega⟩ : Fin γ.numArcs) < ⟨i.1 + (d + 1), hd⟩ from Fin.lt_def.mpr (by dsimp only; omega))
              have := ihd (by omega); omega
          have hlast := htop (γ.numArcs - 1 - i.1) (by have := i.2; omega)
          have hltm := (γ.knot ⟨i.1 + (γ.numArcs - 1 - i.1), by have := i.2; omega⟩).1.2
          omega
        omega
      exact Prod.ext (Fin.ext (hfst r)) h0
    unfold canonicalWalk curvedSignedArea
    rw [List.map_map]; dsimp only [Function.comp_def]
    rw [← Fin.sum_univ_def (fun r : Fin γ.numArcs => γ.toPlaneGraph.dartGreenIntegral (r, true))]
    refine Fintype.sum_equiv (finCongr hnum_eq) _ _ fun r => ?_
    rw [γ.dartGreenIntegral_true_eq r, hknot_eq r]
    have hcr_r : r = γ.cornerKnotIdx (r.cast hnum_eq) :=
      γ.knot_injective ((hknot_eq r).trans (γ.knot_cornerKnotIdx _).symm)
    rw [hcr_r, hno_cr]; rfl
  -- Now relate `P_n.toPlanarMap.masterField P_n.canonicalWalk` via `simplePolygon_masterField`:
  have hP_simple : ∀ (n : ℕ) (hn : N_s ≤ n),
      ∀ i j, ¬ (γ.inscribedPolygon (partSeq n) (hcert n hn)).Crosses i j := by
    intro n hn
    set P := γ.inscribedPolygon (partSeq n) (hcert n hn)
    intro i j hcr
    have hcard_E : Fintype.card P.Edge = (partSeq n).totalVertices := by
      have h := (hprop n hn).2.2.1; rw [hsimple, List.length_nil, mul_zero, add_zero] at h; exact h
    have hnv : P.numVertices = (partSeq n).totalVertices := rfl
    have hns_i : 2 ≤ P.numSub i := by
      unfold GenericPolygonalLoop.numSub GenericPolygonalLoop.crossingParamsList
      rw [Finset.length_sort]
      have hne : (P.crossingParamsFinset i).Nonempty :=
        ⟨P.crossingParam i j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcr⟩, rfl⟩⟩
      have := Finset.card_pos.mpr hne; omega
    have hsum_gt : P.numVertices < ∑ u : Fin P.numVertices, P.numSub u := by
      have hsplit := Finset.add_sum_erase Finset.univ P.numSub (Finset.mem_univ i)
      have hrest : P.numVertices - 1 ≤ ∑ u ∈ Finset.univ.erase i, P.numSub u := by
        calc P.numVertices - 1 = ∑ _u ∈ Finset.univ.erase i, 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ ∑ u ∈ Finset.univ.erase i, P.numSub u := Finset.sum_le_sum fun u _ => Nat.succ_pos _
      have := P.numVertices_pos; omega
    have hcard_sig : Fintype.card P.Edge = ∑ u : Fin P.numVertices, P.numSub u := by
      rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun u _ => Fintype.card_fin _
    omega
  -- Also `P_n.toPlanarMap.masterField P_n.canonicalWalk = Real.exp (-P_n.faceShoelaceArea (e n hn f_in) / 2)`
  -- where `f_in` is the unique bounded face of `γ.toPlaneGraph`, with `faceSignedArea f_in = |γ.curvedSignedArea|`!
  have hface_in_eq : ∃ f_in : γ.toPlaneGraph.Face, f_in ≠ γ.toPlanarMap.outerFace ∧
      γ.toPlaneGraph.faceSignedArea f_in = |γ.curvedSignedArea| ∧
      ∀ (n : ℕ) (hn : N_s ≤ n),
        let P := γ.inscribedPolygon (partSeq n) (hcert n hn)
        P.toPlanarMap.masterField P.canonicalWalk =
          Real.exp (-P.toStraightLineGraph.faceShoelaceArea (e n hn f_in) / 2) := by
    have htwo : Fintype.card γ.toPlaneGraph.Face = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard_F
    let f_out : γ.toPlaneGraph.Face := γ.toPlanarMap.outerFace
    have hne_er : (Finset.univ.erase f_out).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htwo]; norm_num)
    obtain ⟨f_in, hf_in_mem⟩ := hne_er
    have hf_in_ne : f_in ≠ γ.toPlanarMap.outerFace := (Finset.mem_erase.mp hf_in_mem).1
    have hall_faces : ∀ f : γ.toPlaneGraph.Face, f = γ.toPlanarMap.outerFace ∨ f = f_in := by
      intro f
      have hcard1 : (Finset.univ.erase f_out).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htwo]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hxin : f_in = x := Finset.mem_singleton.mp (hx ▸ hf_in_mem)
      by_cases hf : f = f_out
      · exact Or.inl hf
      · right; rw [hxin]
        exact Finset.mem_singleton.mp (hx ▸ Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩)
    have hφ_true : ∀ r : Fin γ.numArcs, γ.toPlaneGraph.φ (r, true) = (finNext γ.numArcs_pos r, true) := by
      intro r
      have h0 : (γ.knot (finNext γ.numArcs_pos r)).2 = 0 := by
        by_contra hne0
        rcases (γ.mem_crossingParams_iff _).mp (((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList _)).resolve_left hne0) with ⟨c, hc, _⟩
        rw [hsimple] at hc; cases hc
      let k := (γ.knot (finNext γ.numArcs_pos r)).1
      have hrn : finNext γ.numArcs_pos r = γ.cornerKnotIdx k :=
        γ.knot_injective (by rw [γ.knot_cornerKnotIdx k]; exact Prod.ext rfl h0)
      have hr_eq : r = finPrev γ.numArcs_pos (γ.cornerKnotIdx k) := by
        rw [← hrn, finPrev_finNext]
      rw [hrn, hr_eq]; exact (γ.toPlaneGraph_σ_at_corner k).2.2.1
    have horbit_cw : permOrbitList γ.toPlaneGraph.φ (⟨0, γ.numArcs_pos⟩, true) = γ.canonicalWalk := by
      have hcw_ne : γ.canonicalWalk ≠ [] := by
        intro h; have := congrArg List.length h; simp [canonicalWalk, numArcs] at this; exact γ.numPieces_pos.ne' this.1
      have hcw_nd : γ.canonicalWalk.Nodup :=
        (List.nodup_finRange _).map fun a b hab => congrArg Prod.fst hab
      have hcw_len : γ.canonicalWalk.length = γ.numArcs := by simp [canonicalWalk]
      have hcw_get : ∀ (k : ℕ) (hk : k < γ.canonicalWalk.length),
          γ.canonicalWalk[k]'hk = (⟨k, by omega⟩, true) := fun k hk => by simp [canonicalWalk]
      have horb := (permOrbitList_of_cycle γ.toPlaneGraph.φ hcw_ne hcw_nd (fun k hk => by
        rw [hcw_get k hk, hcw_get ((k + 1) % γ.canonicalWalk.length) (Nat.mod_lt _ (by omega)), hφ_true]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp only [finNext]; rw [hcw_len])).2.1
      have h0_lt : 0 < γ.canonicalWalk.length := by rw [hcw_len]; exact γ.numArcs_pos
      have hhd : γ.canonicalWalk[0]'h0_lt = (⟨0, γ.numArcs_pos⟩, true) := hcw_get 0 h0_lt
      rwa [hhd] at horb
    have hface_cw_area : γ.toPlaneGraph.faceSignedArea (permOrbitMk γ.toPlaneGraph.φ (⟨0, γ.numArcs_pos⟩, true)) =
        γ.curvedSignedArea := by
      rw [γ.toPlaneGraph.faceSignedArea_eq_signedArea_orbitList]
      unfold EmbeddedPiecewiseC1Graph.signedArea
      rw [horbit_cw, hsum_green_canon]
    have hfin_area : γ.toPlaneGraph.faceSignedArea f_in = |γ.curvedSignedArea| := by
      have hpos : 0 < γ.toPlaneGraph.faceSignedArea f_in := γ.toPlanarMap.boundedFace_area_pos f_in hf_in_ne
      have hsum0 : γ.toPlaneGraph.faceSignedArea f_out + γ.toPlaneGraph.faceSignedArea f_in = 0 := by
        have h0 := γ.toPlaneGraph.sum_faceSignedArea_eq_zero
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f_out)] at h0
        have heq_er : Finset.univ.erase f_out = {f_in} := by
          ext f; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
          exact ⟨fun hne => (hall_faces f).resolve_left hne, fun h => h ▸ hf_in_ne⟩
        rwa [heq_er, Finset.sum_singleton] at h0
      rcases hall_faces (permOrbitMk γ.toPlaneGraph.φ (⟨0, γ.numArcs_pos⟩, true)) with h | h
      · rw [h] at hface_cw_area
        rw [← show -γ.toPlaneGraph.faceSignedArea γ.toPlanarMap.outerFace = γ.toPlaneGraph.faceSignedArea f_in by linarith only [hsum0],
          hface_cw_area, abs_of_neg (by linarith only [hpos, hsum0, hface_cw_area])]
      · rw [h] at hface_cw_area; rw [hface_cw_area, abs_of_pos (hface_cw_area ▸ hpos)]
    refine ⟨f_in, hf_in_ne, hfin_area, fun n hn => ?_⟩
    set P := γ.inscribedPolygon (partSeq n) (hcert n hn)
    have hsp := simplePolygon_masterField P (hP_simple n hn)
    obtain ⟨fP, hfP_ne, hfP_area, _⟩ := hsp.2.2.2.2.1
    have hfP_eq : fP = e n hn f_in := by
      have hf_pre := hall_faces ((e n hn).symm fP)
      rcases hf_pre with hout_p | hin_p
      · exfalso; apply hfP_ne
        have h1 : fP = e n hn γ.toPlanarMap.outerFace := by rw [← hout_p, (e n hn).apply_symm_apply]
        exact h1.trans (hprop n hn).2.2.2.2.1
      · rw [← hin_p, (e n hn).apply_symm_apply]
    dsimp only; rw [hsp.2.2.2.2.2, ← hfP_area, hfP_eq]
  rcases hface_in_eq with ⟨f_in, _, hfin_area, hP_fin⟩
  have hexp_conv : Tendsto (fun n : ℕ =>
      if hn : N_s ≤ n then
        (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
          (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
      else 0) atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2))) := by
    have hcont : Continuous (fun x : ℝ => Real.exp (-x / 2)) := by fun_prop
    have h1 := (hcont.continuousAt.tendsto.comp (hface_conv f_in))
    rw [hfin_area] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop N_s] with n hn
    dsimp only [Function.comp_def]
    rw [dif_pos hn, dif_pos hn, hP_fin n hn]
  exact tendsto_nhds_unique hmf_conv hexp_conv

/-- **Simple Corner-Preserving Inscribed-Polygon Master-Field Limit (`K = 0`, Zero Admissibility):**
for EVERY simple generic piecewise-`C¹` loop with corners (`γ.crossings = []`) and EVERY sequence
of corner-preserving partitions `partSeq` with `mesh → 0` (including uniform subdivisions),
the `N → ∞` `U(N)` and `SU(N)` master fields converge as `mesh → 0` to `Real.exp (-|γ.curvedSignedArea| / 2)`. -/
theorem tendsto_simple_piecewiseC1_masterField (γ : GenericPiecewiseC1Loop)
    (hsimple : γ.crossings = [])
    (partSeq : ℕ → CornerPreservingPartition γ.numPieces)
    (hmesh_t : Tendsto (fun n : ℕ => (partSeq n).mesh γ.numPieces_pos) atTop (nhds 0)) :
    ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
      (∀ (n : ℕ) (hn : N_stab ≤ n),
        let P := γ.inscribedPolygon (partSeq n) (hcert n hn)
        Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
          atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
        Tendsto (fun N : ℕ => if h2 : 2 ≤ N then
            P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
          atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
      Tendsto (fun n : ℕ =>
        if hn : N_stab ≤ n then
          (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
            (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
        else 0)
        atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2))) := by
  obtain ⟨_, _, hlim⟩ := γ.tendsto_piecewiseC1_masterField zero_lt_one
  obtain ⟨N_stab, hcert, _, hprop, _, hmf_conv⟩ :=
    hlim partSeq hmesh_t ⟨0, fun n _ => γ.isAdmissiblePartition_of_simple hsimple 1 (partSeq n)⟩
  rw [γ.masterField_simple_eq_exp hsimple] at hmf_conv
  exact ⟨N_stab, hcert, fun n hn => ⟨(hprop n hn).2.2.2.2.2.2.1, (hprop n hn).2.2.2.2.2.2.2⟩, hmf_conv⟩

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
