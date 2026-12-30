/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.Bowtie4Eval
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessLShape
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessBowtie

/-!
# Embedding Generic Polygons into `GenericPiecewiseC1Loop`

1. `GenericPolygonalLoop.toGenericPiecewiseC1Loop`: embeds EVERY generic transversely
   self-intersecting closed polygonal curve `P : GenericPolygonalLoop` as a `GenericPiecewiseC1Loop`
   with `P.numVertices` linear pieces (`no_cusp` directly from `P.no_foldback`, `crossings` from
   ordered crossing pairs `i < j`, exact `curvedSignedArea = polyShoelaceArea`).
2. Concrete polygonal check witnesses recovered through the corner-preserving piecewise-`C¹`
   pipeline:
   - **Non-convex L-shape (`lShapeLoop a ha`)** → `Real.exp (-a / 2)`,
   - **Self-crossing bowtie polygon (`bowtieLoop a b ha hb`)** → `Real.exp (-(a + b) / 2)`.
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

/-! ### 1. General Embedding of Every `GenericPolygonalLoop` -/

/-- Ordered list of pairwise crossings `((i, t_ij), (j, t_ji))` with `i < j` of a
`GenericPolygonalLoop`. -/
def _root_.SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField.GenericPolygonalLoop.orderedCrossings
    (P : GenericPolygonalLoop) :
    List ((Fin P.numVertices × ℝ) × (Fin P.numVertices × ℝ)) :=
  (List.finRange P.numVertices).flatMap fun i =>
    (List.finRange P.numVertices).filterMap fun j =>
      if i.1 < j.1 ∧ P.Crosses i j then
        some ((i, P.crossingParam i j), (j, P.crossingParam j i))
      else none

lemma mem_orderedCrossings_iff (P : GenericPolygonalLoop)
    (c : (Fin P.numVertices × ℝ) × (Fin P.numVertices × ℝ)) :
    c ∈ P.orderedCrossings ↔
      ∃ (i j : Fin P.numVertices), i.1 < j.1 ∧ P.Crosses i j ∧
        c = ((i, P.crossingParam i j), (j, P.crossingParam j i)) := by
  unfold GenericPolygonalLoop.orderedCrossings
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i, j, hj⟩
    split_ifs at hj with h
    · exact ⟨i, j, h.1, h.2, (Option.some.inj hj).symm⟩
  · rintro ⟨i, j, hlt, hcr, rfl⟩
    exact ⟨i, j, by rw [if_pos ⟨hlt, hcr⟩]⟩

lemma orderedCrossings_params_nodup (P : GenericPolygonalLoop) :
    (P.orderedCrossings.flatMap fun c => [c.1, c.2]).Nodup := by
  have h1 : ∀ (L : List ((Fin P.numVertices × ℝ) × (Fin P.numVertices × ℝ))),
      L.Nodup →
      (∀ c ∈ L, c.1 ≠ c.2) →
      (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.1 ≠ c₂.2 ∧ c₁.2 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2) →
      (L.flatMap fun c => [c.1, c.2]).Nodup := by
    intro L hnd hself hdisj
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ?_, ih hnd.2 (fun c hc => hself c (List.mem_cons_of_mem x hc))
          (fun c₁ h1 c₂ h2 hne => hdisj c₁ (List.mem_cons_of_mem x h1) c₂ (List.mem_cons_of_mem x h2) hne)⟩
      · intro hm
        rcases List.mem_cons.mp hm with h12 | hmxs
        · exact hself x List.mem_cons_self h12
        · rw [List.mem_flatMap] at hmxs
          rcases hmxs with ⟨c, hc, hmc⟩
          have hne : x ≠ c := fun h => hnd.1 (h ▸ hc)
          have hd := hdisj x List.mem_cons_self c (List.mem_cons_of_mem x hc) hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
          rcases hmc with h | h
          · exact hd.1 h
          · exact hd.2.1 h
      · intro hmxs
        rw [List.mem_flatMap] at hmxs
        rcases hmxs with ⟨c, hc, hmc⟩
        have hne : x ≠ c := fun h => hnd.1 (h ▸ hc)
        have hd := hdisj x List.mem_cons_self c (List.mem_cons_of_mem x hc) hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
        rcases hmc with h | h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
  apply h1
  · unfold GenericPolygonalLoop.orderedCrossings
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · refine (List.nodup_finRange P.numVertices).filterMap (fun j₁ j₂ c h1 h2 => ?_)
      split_ifs at h1 h2
      · have h' : ((i, P.crossingParam i j₁), (j₁, P.crossingParam j₁ i)) =
            ((i, P.crossingParam i j₂), (j₂, P.crossingParam j₂ i)) :=
          (Option.some.inj h1).trans (Option.some.inj h2).symm
        exact congrArg (fun p => p.2.1) h'
      · simp at h2
      · simp at h1
      · simp at h1
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro c hc1 hc2
      rw [List.mem_filterMap] at hc1 hc2
      rcases hc1 with ⟨j₁, _, hj1⟩; rcases hc2 with ⟨j₂, _, hj2⟩
      split_ifs at hj1 hj2
      have h' := (Option.some.inj hj1).trans (Option.some.inj hj2).symm
      have hi : (List.finRange P.numVertices)[a]'ha = (List.finRange P.numVertices)[b]'hb :=
        congrArg (fun p => p.1.1) h'
      simp only [List.getElem_finRange] at hi
      exact hab.ne (congrArg Fin.val hi)
  · intro c hc h12
    rcases (mem_orderedCrossings_iff P c).mp hc with ⟨i, j, hlt, _, rfl⟩
    exact hlt.ne (congrArg (fun p => p.1.1) h12)
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases (mem_orderedCrossings_iff P c₁).mp hc₁ with ⟨i₁, j₁, hlt₁, hcr₁, rfl⟩
    rcases (mem_orderedCrossings_iff P c₂).mp hc₂ with ⟨i₂, j₂, hlt₂, hcr₂, rfl⟩
    refine ⟨fun h => hne ?_, fun h => hne ?_, fun h => hne ?_, fun h => hne ?_⟩
    · rcases Prod.mk.inj h with ⟨rfl, ht⟩
      have hj : j₁ = j₂ := P.crossingParam_inj_on_seg i₁ hcr₁ hcr₂ ht
      subst hj; rfl
    · rcases Prod.mk.inj h with ⟨hi, ht⟩
      have hj : j₁ = i₂ := P.crossingParam_inj_on_seg i₁ hcr₁ (hi ▸ P.crosses_symm hcr₂) (by subst hi; exact ht)
      have h1 : i₁.1 = j₂.1 := congrArg Fin.val hi
      have h2 : j₁.1 = i₂.1 := congrArg Fin.val hj
      omega
    · rcases Prod.mk.inj h with ⟨hi, ht⟩
      have hj : i₁ = j₂ := P.crossingParam_inj_on_seg j₁ (P.crosses_symm hcr₁) (hi ▸ hcr₂) (by subst hi; exact ht)
      have h1 : j₁.1 = i₂.1 := congrArg Fin.val hi
      have h2 : i₁.1 = j₂.1 := congrArg Fin.val hj
      omega
    · rcases Prod.mk.inj h with ⟨rfl, ht⟩
      have hi : i₁ = i₂ := P.crossingParam_inj_on_seg j₁ (P.crosses_symm hcr₁) (P.crosses_symm hcr₂) ht
      subst hi; rfl

/-- Embed ANY `GenericPolygonalLoop` as a `GenericPiecewiseC1Loop` with `P.numVertices` linear
pieces (`no_cusp` directly from `P.no_foldback`). -/
def _root_.SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField.GenericPolygonalLoop.toGenericPiecewiseC1Loop
    (P : GenericPolygonalLoop) : GenericPiecewiseC1Loop where
  numPieces := P.numVertices
  numPieces_pos := P.numVertices_pos
  piecePos k t := segPos (P.vertex k) (P.vertex (P.nextIdx k)) t
  pieceVel k _ := P.segVec k
  piece_hasDeriv k t _ := by
    constructor
    · have h1 : (fun s : ℝ => (segPos (P.vertex k) (P.vertex (P.nextIdx k)) s).1) =
          fun s => (P.vertex k).1 + s * (P.segVec k).1 := funext fun s => by
        unfold segPos GenericPolygonalLoop.segVec sub2; ring
      rw [h1]
      exact (((hasDerivAt_id t).mul_const (P.segVec k).1).const_add (P.vertex k).1).congr_deriv (by ring)
    · have h2 : (fun s : ℝ => (segPos (P.vertex k) (P.vertex (P.nextIdx k)) s).2) =
          fun s => (P.vertex k).2 + s * (P.segVec k).2 := funext fun s => by
        unfold segPos GenericPolygonalLoop.segVec sub2; ring
      rw [h2]
      exact (((hasDerivAt_id t).mul_const (P.segVec k).2).const_add (P.vertex k).2).congr_deriv (by ring)
  piece_contVel _ := continuousOn_const
  piece_vel_ne_zero k _ _ := P.segVec_ne_zero k
  piece_join k := by rw [segPos_one, segPos_zero]; rfl
  no_cusp k := by
    intro v_out v_in hcr
    have hv_out : v_out = sub2 (P.vertex (finNext (by have := P.numVertices_ge; omega) k)) (P.vertex k) := rfl
    have hv_in : v_in = sub2 (P.vertex (finPrev (by have := P.numVertices_ge; omega) k)) (P.vertex k) := by
      dsimp only [v_in, GenericPolygonalLoop.segVec, GenericPolygonalLoop.nextIdx, sub2]
      rw [finNext_finPrev]; ext <;> ring
    rw [hv_out, hv_in] at hcr ⊢
    exact P.no_foldback k hcr
  crossings := P.orderedCrossings
  crossings_spec c hc := by
    rcases (mem_orderedCrossings_iff P c).mp hc with ⟨i, j, hlt, hcr, rfl⟩
    have hsp := P.crossing_spec hcr
    have hsp' := P.crossing_spec (P.crosses_symm hcr)
    refine ⟨hsp.1, hsp.2.1, hsp'.1, hsp'.2.1, ?_, hsp.2.2.1,
      P.transverse_intersections i j hcr.1.1 hcr.1.2.1 hcr.1.2.2 hcr.2⟩
    have hij : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [hij, hsp.2.1, hsp'.1]
  crossingParams_nodup := orderedCrossings_params_nodup P
  selfIntersections_complete := by
    intro i j t₁ t₂ ht1_0 ht1_1 ht2_0 ht2_1 hlt heq
    have hij_ne : i ≠ j := by
      intro h; subst h
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      unfold segPos at h1 h2
      have hdx : (t₁ - t₂) * (P.segVec i).1 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
      have hdy : (t₁ - t₂) * (P.segVec i).2 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
      have ht_ne : t₁ - t₂ ≠ 0 := by linarith
      exact P.segVec_ne_zero i (Prod.ext ((mul_eq_zero.mp hdx).resolve_left ht_ne)
        ((mul_eq_zero.mp hdy).resolve_left ht_ne))
    have hij_lt : i.1 < j.1 := by
      by_contra hge; push Not at hge
      have hgt : j.1 < i.1 := lt_of_le_of_ne hge fun h => hij_ne (Fin.ext h.symm)
      have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
    have hmem_i : segPos (P.vertex i) (P.vertex (P.nextIdx i)) t₁ ∈ P.segClosed i := ⟨t₁, ⟨ht1_0, ht1_1.le⟩, rfl⟩
    have hmem_j : segPos (P.vertex i) (P.vertex (P.nextIdx i)) t₁ ∈ P.segClosed j := ⟨t₂, ⟨ht2_0, ht2_1.le⟩, heq.symm⟩
    have ht1_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht1_0 with rfl | hpos
      · exfalso; rw [segPos_zero] at heq
        by_cases hj : i = P.nextIdx j
        · subst hj; rw [← segPos_one (P.vertex j) (P.vertex (P.nextIdx j))] at heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          unfold segPos at h1 h2
          have hdx : (1 - t₂) * (P.segVec j).1 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
          have hdy : (1 - t₂) * (P.segVec j).2 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
          exact P.segVec_ne_zero j (Prod.ext ((mul_eq_zero.mp hdx).resolve_left (by linarith))
            ((mul_eq_zero.mp hdy).resolve_left (by linarith)))
        · exact P.vertex_not_on_other_seg i j hij_ne hj ⟨t₂, ⟨ht2_0, ht2_1.le⟩, heq.symm⟩
      · exact hpos
    have ht2_pos : 0 < t₂ := by
      rcases eq_or_lt_of_le ht2_0 with rfl | hpos
      · exfalso; rw [segPos_zero] at heq
        by_cases hi : j = P.nextIdx i
        · subst hi; rw [← segPos_one (P.vertex i) (P.vertex (P.nextIdx i))] at heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          unfold segPos at h1 h2
          have hdx : (t₁ - 1) * (P.segVec i).1 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
          have hdy : (t₁ - 1) * (P.segVec i).2 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
          exact P.segVec_ne_zero i (Prod.ext ((mul_eq_zero.mp hdx).resolve_left (by linarith))
            ((mul_eq_zero.mp hdy).resolve_left (by linarith)))
        · exact P.vertex_not_on_other_seg j i hij_ne.symm hi ⟨t₁, ⟨ht1_0, ht1_1.le⟩, heq⟩
      · exact hpos
    have hna : P.NonAdjacent i j := by
      refine ⟨hij_ne, fun h => ?_, fun h => ?_⟩
      · subst h
        exact Set.disjoint_left.mp (P.openSeg_disjoint_next i)
          ⟨t₁, ⟨ht1_pos, ht1_1⟩, rfl⟩ ⟨t₂, ⟨ht2_pos, ht2_1⟩, heq.symm⟩
      · subst h
        exact Set.disjoint_left.mp (P.openSeg_disjoint_next j)
          ⟨t₂, ⟨ht2_pos, ht2_1⟩, heq.symm⟩ ⟨t₁, ⟨ht1_pos, ht1_1⟩, rfl⟩
    have hcr : P.Crosses i j := ⟨hna, _, hmem_i, hmem_j⟩
    have hsp := P.crossing_spec hcr
    have hp1 : segPos (P.vertex i) (P.vertex (P.nextIdx i)) t₁ = P.crossingPoint i j := hsp.2.2.2.2.2 _ hmem_i hmem_j
    have hp2 : segPos (P.vertex j) (P.vertex (P.nextIdx j)) t₂ = P.crossingPoint j i :=
      (heq.symm.trans hp1).trans hsp.2.2.1
    have hseg_inj : ∀ k s₁ s₂, segPos (P.vertex k) (P.vertex (P.nextIdx k)) s₁ =
        segPos (P.vertex k) (P.vertex (P.nextIdx k)) s₂ → s₁ = s₂ := by
      intro k s₁ s₂ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; unfold segPos at h1 h2
      by_contra hne
      have hdx : (s₁ - s₂) * (P.segVec k).1 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
      have hdy : (s₁ - s₂) * (P.segVec k).2 = 0 := by unfold GenericPolygonalLoop.segVec sub2; linarith
      exact P.segVec_ne_zero k (Prod.ext ((mul_eq_zero.mp hdx).resolve_left (sub_ne_zero.mpr hne))
        ((mul_eq_zero.mp hdy).resolve_left (sub_ne_zero.mpr hne)))
    rw [mem_orderedCrossings_iff]
    exact ⟨i, j, hij_lt, hcr, by rw [hseg_inj i t₁ _ hp1, hseg_inj j t₂ _ hp2]⟩

lemma poly_toGenericPiecewiseC1Loop_curvedSignedArea (P : GenericPolygonalLoop) :
    P.toGenericPiecewiseC1Loop.curvedSignedArea =
      RegularC1ClosedCurve.polyShoelaceArea P.numVertices_pos P.vertex := by
  unfold GenericPiecewiseC1Loop.curvedSignedArea RegularC1ClosedCurve.polyShoelaceArea
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : (fun t : ℝ => cross2 (segPos (P.vertex k) (P.vertex (P.nextIdx k)) t) (P.segVec k)) =
      fun _ => cross2 (P.vertex k) (P.vertex (P.nextIdx k)) := funext fun t => by
    unfold cross2 segPos GenericPolygonalLoop.segVec sub2; ring
  change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      cross2 (segPos (P.vertex k) (P.vertex (P.nextIdx k)) t) (P.segVec k) =
    (1 / 2 : ℝ) * cross2 (P.vertex k) (P.vertex (P.nextIdx k))
  rw [hconst, intervalIntegral.integral_const]; simp

/-! ### 2. Concrete Polygonal Witnesses Recovered (`lShapeLoop` & `bowtieLoop`) -/

/-- **Polygonal Simple Witness with Corners (`lShapeLoop a ha` → `Real.exp (-a / 2)`):**
recovering the non-convex L-shaped polygon (six `90°` corners, `K = 0`, exact area `a > 0`)
through the general corner-preserving piecewise-`C¹` pipeline. -/
theorem lShapeLoop_piecewiseC1_masterField (a : ℝ) (ha : 0 < a) :
    let γ := (lShapeLoop a ha).toGenericPiecewiseC1Loop
    γ.crossings = [] ∧
    γ.curvedSignedArea = a ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-a / 2) ∧
    ∀ (partSeq : ℕ → CornerPreservingPartition 6),
      Tendsto (fun n : ℕ => (partSeq n).mesh (by decide : 0 < 6)) atTop (nhds 0) →
      ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
        Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
          atTop (nhds (Real.exp (-a / 2))) := by
  set γ := (lShapeLoop a ha).toGenericPiecewiseC1Loop
  have hsimple : γ.crossings = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    rcases (mem_orderedCrossings_iff (lShapeLoop a ha) c).mp hc with ⟨i, j, _, hcr, _⟩
    exact lShapeLoop_not_crosses a ha i j hcr
  have hA : γ.curvedSignedArea = a := by
    rw [poly_toGenericPiecewiseC1Loop_curvedSignedArea]
    unfold RegularC1ClosedCurve.polyShoelaceArea
    change (1 / 2 : ℝ) * ∑ k : Fin 6,
      cross2 (lShapeVert (Real.sqrt (a / 3)) k)
        (lShapeVert (Real.sqrt (a / 3)) (finNext (by decide) k)) = a
    rw [Fin.sum_univ_six]
    simp only [lShapeVert, finNext, cross2]
    have hsq : Real.sqrt (a / 3) ^ 2 = a / 3 := Real.sq_sqrt (by positivity)
    nlinarith only [hsq]
  have hmf : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-a / 2) := by
    rw [γ.masterField_simple_eq_exp hsimple, hA, abs_of_pos ha]
  refine ⟨hsimple, hA, hmf, fun partSeq hmesh => ?_⟩
  obtain ⟨N_s, hcert, _, hlim⟩ := γ.tendsto_simple_piecewiseC1_masterField hsimple partSeq hmesh
  rw [hA, abs_of_pos ha] at hlim
  exact ⟨N_s, hcert, hlim⟩

/-- **Polygonal Self-Crossing Witness with Corners (`bowtieLoop a b ha hb` → `Real.exp (-(a + b) / 2)`):**
4 genuine sharp corners, 1 transverse crossing at `(0, 0)`, exact bounded face areas `a > 0` and
`b > 0`, exact intrinsic master field `Real.exp (-(a + b) / 2)`, and full corner-preserving
approximation convergence. -/
theorem bowtieLoop_piecewiseC1_masterField (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let γ := (bowtieLoop a b ha hb).toGenericPiecewiseC1Loop
    γ.crossings.length = 1 ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-(a + b) / 2) ∧
    ∀ {c_gap : ℝ}, 0 < c_gap →
      ∃ δ_stab : ℝ, 0 < δ_stab ∧
        ∀ (partSeq : ℕ → CornerPreservingPartition 4),
          Tendsto (fun n : ℕ => (partSeq n).mesh (by decide : 0 < 4)) atTop (nhds 0) →
          (∃ N_adm, ∀ n ≥ N_adm, γ.IsAdmissiblePartition c_gap (partSeq n)) →
          ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
            Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then
                  (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                    (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
                else 0)
              atTop (nhds (Real.exp (-(a + b) / 2))) := by
  let P := bowtieLoop a b ha hb
  let γ := P.toGenericPiecewiseC1Loop
  let r := Real.sqrt a; let s := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hnv4 : P.numVertices = 4 := rfl
  let k0 : Fin P.numVertices := ⟨0, by rw [hnv4]; decide⟩
  let k1 : Fin P.numVertices := ⟨1, by rw [hnv4]; decide⟩
  let k2 : Fin P.numVertices := ⟨2, by rw [hnv4]; decide⟩
  let k3 : Fin P.numVertices := ⟨3, by rw [hnv4]; decide⟩
  have hcr13 : P.Crosses k1 k3 := (bowtieLoop_crosses_iff a b ha hb 1 3).mpr (Or.inl ⟨rfl, rfl⟩)
  have hcr_eq : γ.crossings = [((k1, P.crossingParam k1 k3), (k3, P.crossingParam k3 k1))] := by
    have hsub_map : ∀ L : List ((Fin P.numVertices × ℝ) × (Fin P.numVertices × ℝ)),
        (L.map fun c => c.1).Sublist (L.flatMap fun c => [c.1, c.2]) := fun L => by
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.flatMap_cons]; exact List.Sublist.cons_cons _ (List.Sublist.cons _ ih)
    have hnd : P.orderedCrossings.Nodup :=
      List.Nodup.of_map (fun c => c.1) ((orderedCrossings_params_nodup P).sublist (hsub_map _))
    have hmem : ∀ c, c ∈ P.orderedCrossings ↔
        c = ((k1, P.crossingParam k1 k3), (k3, P.crossingParam k3 k1)) := by
      intro c; rw [mem_orderedCrossings_iff]
      constructor
      · rintro ⟨i, j, hlt, hcr, rfl⟩
        rcases (bowtieLoop_crosses_iff a b ha hb i j).mp hcr with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : i = k1 := hi; have hj' : j = k3 := hj; subst hi'; subst hj'; rfl
        · exfalso; have hi' : i.1 = 3 := congrArg Fin.val hi; have hj' : j.1 = 1 := congrArg Fin.val hj; omega
      · rintro rfl; exact ⟨k1, k3, by dsimp [k1, k3]; omega, hcr13, rfl⟩
    change P.orderedCrossings = _
    cases hl : P.orderedCrossings with
    | nil => exact absurd ((hmem _).mpr rfl) (by rw [hl]; simp)
    | cons x xs =>
      have hx : x = ((k1, P.crossingParam k1 k3), (k3, P.crossingParam k3 k1)) :=
        (hmem x).mp (by rw [hl]; exact List.mem_cons_self)
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          have hy : y = x := ((hmem y).mp (by rw [hl]; simp)).trans hx.symm
          rw [hl, List.nodup_cons] at hnd
          exact absurd (hy ▸ List.mem_cons_self) hnd.1
      rw [hx, hxs]
  have hnx0 : P.nextIdx k0 = k1 := Fin.ext (by simp [GenericPolygonalLoop.nextIdx, finNext, k0, k1, hnv4])
  have hnx1 : P.nextIdx k1 = k2 := Fin.ext (by simp [GenericPolygonalLoop.nextIdx, finNext, k1, k2, hnv4])
  have hnx2 : P.nextIdx k2 = k3 := Fin.ext (by simp [GenericPolygonalLoop.nextIdx, finNext, k2, k3, hnv4])
  have hnx3 : P.nextIdx k3 = k0 := Fin.ext (by simp [GenericPolygonalLoop.nextIdx, finNext, k3, k0, hnv4])
  have hpos_cr : 0 < cross2 (γ.pieceVel k1 (P.crossingParam k1 k3)) (γ.pieceVel k3 (P.crossingParam k3 k1)) := by
    change 0 < cross2 (sub2 (P.vertex (P.nextIdx k1)) (P.vertex k1)) (sub2 (P.vertex (P.nextIdx k3)) (P.vertex k3))
    rw [hnx1, hnx3]
    change 0 < cross2 (sub2 (bowtieVert r s 2) (bowtieVert r s 1)) (sub2 (bowtieVert r s 0) (bowtieVert r s 3))
    unfold bowtieVert sub2 cross2; nlinarith only [hr, hs]
  have hlin_int : ∀ (k : Fin γ.numPieces) (u v : ℝ),
      (1 / 2 : ℝ) * (∫ t in u..v, cross2 (γ.piecePos k t) (γ.pieceVel k t)) =
        (1 / 2 : ℝ) * (v - u) * cross2 (P.vertex k) (P.vertex (P.nextIdx k)) := fun k u v => by
    have hconst : (fun t : ℝ => cross2 (γ.piecePos k t) (γ.pieceVel k t)) =
        fun _ => cross2 (P.vertex k) (P.vertex (P.nextIdx k)) := funext fun t => by
      change cross2 (segPos (P.vertex k) (P.vertex (P.nextIdx k)) t) (P.segVec k) = _
      unfold cross2 segPos GenericPolygonalLoop.segVec sub2; ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcr0 : cross2 (P.vertex k0) (P.vertex (P.nextIdx k0)) = 2 * a := by
    rw [hnx0]; change cross2 (bowtieVert r s 0) (bowtieVert r s 1) = 2 * a
    unfold bowtieVert cross2; nlinarith only [Real.sq_sqrt ha.le]
  have hcr1 : cross2 (P.vertex k1) (P.vertex (P.nextIdx k1)) = 0 := by
    rw [hnx1]; change cross2 (bowtieVert r s 1) (bowtieVert r s 2) = 0; unfold bowtieVert cross2; ring
  have hcr2 : cross2 (P.vertex k2) (P.vertex (P.nextIdx k2)) = -2 * b := by
    rw [hnx2]; change cross2 (bowtieVert r s 2) (bowtieVert r s 3) = -2 * b
    unfold bowtieVert cross2; nlinarith only [Real.sq_sqrt hb.le]
  have hcr3 : cross2 (P.vertex k3) (P.vertex (P.nextIdx k3)) = 0 := by
    rw [hnx3]; change cross2 (bowtieVert r s 3) (bowtieVert r s 0) = 0; unfold bowtieVert cross2; ring
  have hnv4' : γ.numPieces = 4 := rfl
  have hbow := bowtie4_masterField_eq_exp γ hnv4' hcr_eq rfl rfl hpos_cr ha hb
    (by dsimp only; rw [hlin_int k3, hlin_int ⟨0, by omega⟩, hlin_int k1]
        change (1 / 2 : ℝ) * (1 - P.crossingParam k3 k1) * cross2 (P.vertex k3) (P.vertex (P.nextIdx k3)) +
          (1 / 2 : ℝ) * (1 - 0) * cross2 (P.vertex k0) (P.vertex (P.nextIdx k0)) +
          (1 / 2 : ℝ) * (P.crossingParam k1 k3 - 0) * cross2 (P.vertex k1) (P.vertex (P.nextIdx k1)) = a
        rw [hcr3, hcr0, hcr1]; ring)
    (by dsimp only; rw [hlin_int k1, hlin_int ⟨2, by omega⟩, hlin_int k3]
        change -((1 / 2 : ℝ) * (1 - P.crossingParam k1 k3) * cross2 (P.vertex k1) (P.vertex (P.nextIdx k1)) +
          (1 / 2 : ℝ) * (1 - 0) * cross2 (P.vertex k2) (P.vertex (P.nextIdx k2)) +
          (1 / 2 : ℝ) * (P.crossingParam k3 k1 - 0) * cross2 (P.vertex k3) (P.vertex (P.nextIdx k3))) = b
        rw [hcr1, hcr2, hcr3]; ring)
  refine ⟨by rw [hcr_eq]; rfl, hbow.2.2, fun hc => ?_⟩
  obtain ⟨δ_s, hδ_s, hlim⟩ := γ.tendsto_piecewiseC1_masterField hc
  refine ⟨δ_s, hδ_s, fun partSeq hmesh hadm => ?_⟩
  obtain ⟨N_s, hcert, _, _, _, hconv⟩ := hlim partSeq hmesh hadm
  exact ⟨N_s, hcert, hbow.2.2 ▸ hconv⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
