/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPlanarSubdivision
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.OrbitSubdivision

/-!
# Combinatorial Planar-Map Stabilization, Automatic Euler Formula, and Canonical-Walk Identity

Instantiates `permOrbit_subdivision` on `FinePartitionData.dartChain` to prove, for EVERY
`γ : GenericPiecewiseC1Loop` (both simple `K = 0` and self-crossing `K ≥ 1`) and EVERY fine
admissible corner-preserving inscribed polygon `P := γ.inscribedPolygon part hcert`:
1. Step compatibility (`dartChain_step`) inside every chain via `P.φ_original_vertex`;
2. Jump compatibility (`dartChain_jump`) at BOTH degree-2 corner vertices (`Sum.inl k`) and
   degree-4 crossing vertices (`Sum.inr v`);
3. Canonical face bijection `D.faceEquiv : γ.toPlaneGraph.Face ≃ P.toStraightLineGraph.Face`
   with exact flatMap orbit-list and cyclic-rotation identities;
4. **Automatic Euler's formula** `((m + K : ℕ) : ℤ) - (m + 2 K : ℤ) + |F| = 2` and
   `Nat.card γ.toPlaneGraph.Face = K + 2` unconditionally for EVERY `γ : GenericPiecewiseC1Loop`;
5. Exact canonical-walk identity `γ.canonicalWalk.flatMap D.dartChain = P.canonicalWalk`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

namespace FinePartitionData

variable {γ : GenericPiecewiseC1Loop} {part : CornerPreservingPartition γ.numPieces}
  {hcert : γ.InscribedGenericCert part}

private lemma edge_ext {P : GenericPolygonalLoop} {e₁ e₂ : P.Edge}
    (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨u₁, k₁⟩; rcases e₂ with ⟨u₂, k₂⟩
  dsimp only at h1 h2; subst h1; exact congrArg (Sigma.mk u₁) (Fin.ext h2)

/-! ### 1. `φ`-Step Compatibility Inside Chains -/

lemma fwdChain_step (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (t : ℕ) (ht : t + 1 < (D.fwdChain r).length) :
    D.poly.toStraightLineGraph.φ ((D.fwdChain r)[t]'(by omega)) = (D.fwdChain r)[t + 1]'ht := by
  have ht_lt : t < D.hiIdx r - D.loIdx r := by rw [D.fwdChain_length] at ht; omega
  have hj1_lt : D.loIdx r + (t + 1) < part.subCount (γ.knot r).1 := by
    have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega
  have hj0_lt : D.loIdx r + t < part.subCount (γ.knot r).1 := by omega
  set j₀ : Fin (part.subCount (γ.knot r).1) := ⟨D.loIdx r + t, hj0_lt⟩
  set j₁ : Fin (part.subCount (γ.knot r).1) := ⟨D.loIdx r + (t + 1), hj1_lt⟩
  set u₀ : Fin part.totalVertices := part.toLinearIdx ⟨(γ.knot r).1, j₀⟩
  set u₁ : Fin part.totalVertices := part.toLinearIdx ⟨(γ.knot r).1, j₁⟩
  have hnext_u0 : finNext (part.totalVertices_pos γ.numPieces_pos) u₀ = u₁ := by
    dsimp only [u₀, u₁]
    rw [part.toLinearIdx_next γ.numPieces_pos (γ.knot r).1 j₀,
      dif_pos (show j₀.1 + 1 < part.subCount (γ.knot r).1 by dsimp [j₀]; omega)]
    congr 1
  have hprev_u1 : D.poly.prevIdx u₁ = u₀ := by
    change finPrev (part.totalVertices_pos γ.numPieces_pos) u₁ = u₀
    rw [← hnext_u0, finPrev_finNext]
  have hφ := (D.poly.φ_original_vertex u₁).1
  have hg0 := D.fwdChain_getElem r t (by omega)
  have hg1 := D.fwdChain_getElem r (t + 1) ht
  have hsub0 : ((D.fwdChain r)[t]'(by omega)).1.2.1 = D.poly.numSub (D.poly.prevIdx u₁) - 1 := by
    rw [hg0.2.1, hprev_u1]
    by_cases hc : t = 0 ∧ (γ.knot r).2 ≠ 0
    · rw [if_pos hc]
      have hu0_eq : u₀ = part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩ := by
        dsimp only [u₀, j₀]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hc.1])))
      rw [hu0_eq, D.numSub_loIdx_of_ne_zero r hc.2]
    · rw [if_neg hc]
      have hunc : ∀ p ∈ γ.crossingParams, u₀ ≠ γ.crossingSegIdx part p :=
        D.seg_uncrossed_of_strict_between r j₀
          (fun h0 => by
            dsimp [j₀]
            have ht_ne0 : t ≠ 0 := fun ht0 => hc ⟨ht0, h0⟩
            omega)
          (fun _ => by dsimp [j₀]; omega)
      rw [D.numSub_uncrossed hunc]
  have hleft : (D.fwdChain r)[t]'(by omega) =
      (⟨D.poly.prevIdx u₁, ⟨D.poly.numSub (D.poly.prevIdx u₁) - 1,
        Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) :=
    Prod.ext (edge_ext (hg0.1.trans hprev_u1.symm) hsub0) hg0.2.2
  have hright : (D.fwdChain r)[t + 1]'ht = (⟨u₁, ⟨0, Nat.succ_pos _⟩⟩, true) := by
    refine Prod.ext (edge_ext hg1.1 ?_) hg1.2.2
    rw [hg1.2.1, if_neg (by intro h; exact Nat.succ_ne_zero t h.1)]
  rw [hleft, hright]; exact hφ

lemma dartChain_step (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool)
    (t : ℕ) (ht : t + 1 < (D.dartChain d).length) :
    D.poly.toStraightLineGraph.φ ((D.dartChain d)[t]'(by omega)) = (D.dartChain d)[t + 1]'ht := by
  rcases d with ⟨r, b⟩; cases b
  · simp only [dartChain, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    set L := D.fwdChain r
    have hlen : t + 1 < L.length := by simpa using ht
    have hidx : (L.reverse.map D.poly.toStraightLineGraph.α)[t]'(by simp; omega) =
        D.poly.toStraightLineGraph.α (L[L.length - 1 - t]'(by omega)) := by
      rw [List.getElem_map, List.getElem_reverse]
    have hidx1 : (L.reverse.map D.poly.toStraightLineGraph.α)[t + 1]'ht =
        D.poly.toStraightLineGraph.α (L[L.length - 1 - (t + 1)]'(by omega)) := by
      rw [List.getElem_map, List.getElem_reverse]
    rw [hidx, hidx1]
    set j := L.length - 1 - (t + 1)
    have hj : j + 1 < L.length := by omega
    have hstep := D.fwdChain_step r j hj
    have hj1 : L.length - 1 - t = j + 1 := by omega
    simp only [hj1]
    have hσ_inv : D.poly.toStraightLineGraph.σ (L[j + 1]'hj) =
        D.poly.toStraightLineGraph.α (L[j]'(by omega)) := by
      set u : Fin part.totalVertices := (L[j + 1]'hj).1.1
      have hφ2 := (D.poly.φ_original_vertex u).2
      have hgj1 := D.fwdChain_getElem r (j + 1) hj
      have hLj1 : L[j + 1]'hj = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) := by
        refine Prod.ext (edge_ext rfl ?_) hgj1.2.2
        rw [hgj1.2.1, if_neg (by intro h; exact Nat.succ_ne_zero j h.1)]
      have hLj_eq : D.poly.toStraightLineGraph.φ (L[j]'(by omega)) = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) :=
        hstep.trans hLj1
      have hLj_is_prev : L[j]'(by omega) =
          (⟨D.poly.prevIdx u, ⟨D.poly.numSub (D.poly.prevIdx u) - 1,
            Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) :=
        D.poly.toStraightLineGraph.φ.injective (hLj_eq.trans (D.poly.φ_original_vertex u).1.symm)
      rw [hLj1, hLj_is_prev]; exact hφ2
    change D.poly.toStraightLineGraph.σ (D.poly.toStraightLineGraph.α
      (D.poly.toStraightLineGraph.α (L[j + 1]'hj))) = _
    have hαα : D.poly.toStraightLineGraph.α (D.poly.toStraightLineGraph.α (L[j + 1]'hj)) = L[j + 1]'hj := by
      cases h : L[j + 1]'hj with | mk e b => cases b <;> rfl
    rw [hαα]; exact hσ_inv
  · exact D.fwdChain_step r t ht

/-! ### 2. `φ`-Jump Compatibility at Both Corners (Degree 2) and Crossings (Degree 4) -/

lemma dartChain_jump (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) :
    D.poly.toStraightLineGraph.φ ((D.dartChain d).getLast (D.dartChain_ne_nil d)) =
      (D.dartChain (γ.toPlaneGraph.φ d)).head (D.dartChain_ne_nil _) := by
  set Gγ := γ.toPlaneGraph
  set Gn := D.poly.toStraightLineGraph
  let outDart : γ.GraphEdge × Bool → D.poly.Edge × Bool := fun a =>
    (D.dartChain a).head (D.dartChain_ne_nil a)
  have hlast_eq : ∀ a : γ.GraphEdge × Bool,
      Gn.α ((D.dartChain a).getLast (D.dartChain_ne_nil a)) = outDart (Gγ.α a) := by
    intro ⟨r, b⟩; cases b
    · simp only [outDart, dartChain, Bool.false_eq_true, ↓reduceIte,
        List.getLast_map, List.getLast_reverse]
      have hαα : ∀ x : D.poly.Edge × Bool, Gn.α (Gn.α x) = x := fun ⟨e, dir⟩ => by cases dir <;> rfl
      exact hαα _
    · simp only [outDart, dartChain, Gγ, EmbeddedPiecewiseC1Graph.α_apply,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head_map, List.head_reverse]; rfl
  change Gn.σ (Gn.α ((D.dartChain d).getLast (D.dartChain_ne_nil d))) = outDart (Gγ.σ (Gγ.α d))
  rw [hlast_eq d]
  set a := Gγ.α d
  cases hv : Gγ.dartVertex a with
  | inl k =>
    -- Corner vertex `Sum.inl k` (degree 2):
    set r_c := γ.cornerKnotIdx k
    set rp := finPrev γ.numArcs_pos r_c
    have hσc := γ.toPlaneGraph_σ_at_corner k
    have ha_cases : a = (r_c, true) ∨ a = (rp, false) := by
      rcases a with ⟨e, b⟩; cases b
      · right
        change γ.vertexOfKnot (finNext γ.numArcs_pos e) = Sum.inl k at hv
        have hkr : γ.knot (finNext γ.numArcs_pos e) = (k, 0) := by
          unfold vertexOfKnot at hv
          by_cases h0 : (γ.knot (finNext γ.numArcs_pos e)).2 = 0
          · rw [dif_pos h0] at hv; exact Prod.ext (Sum.inl.inj hv) h0
          · rw [dif_neg h0] at hv; cases hv
        have heq : finNext γ.numArcs_pos e = r_c := γ.knot_injective (hkr.trans (γ.knot_cornerKnotIdx k).symm)
        exact Prod.ext (by rw [← finPrev_finNext γ.numArcs_pos e, heq]) rfl
      · left
        change γ.vertexOfKnot e = Sum.inl k at hv
        have hkr : γ.knot e = (k, 0) := by
          unfold vertexOfKnot at hv
          by_cases h0 : (γ.knot e).2 = 0
          · rw [dif_pos h0] at hv; exact Prod.ext (Sum.inl.inj hv) h0
          · rw [dif_neg h0] at hv; cases hv
        exact Prod.ext (γ.knot_injective (hkr.trans (γ.knot_cornerKnotIdx k).symm)) rfl
    set u_k : Fin part.totalVertices := part.toLinearIdx ⟨k, ⟨0, part.subCount_pos k⟩⟩
    have hout_rc : outDart (r_c, true) = (⟨u_k, ⟨0, Nat.succ_pos _⟩⟩, true) := by
      have hhd := D.fwdChain_head_spec r_c
      have hk0 : (γ.knot r_c).2 = 0 := by rw [γ.knot_cornerKnotIdx]
      have hlo0 : D.loIdx r_c = 0 := D.loIdx_of_eq_zero hk0
      have hk1 : (γ.knot r_c).1 = k := by rw [γ.knot_cornerKnotIdx]
      have hlin_eq : part.toLinearIdx ⟨(γ.knot r_c).1, ⟨D.loIdx r_c, D.loIdx_lt_subCount r_c⟩⟩ = u_k := by
        have h : ∀ {a b : Fin γ.numPieces} (hab : a = b) {i j : ℕ} (hij : i = j)
            (hi1 : i < part.subCount a) (hi2 : j < part.subCount b),
            part.toLinearIdx ⟨a, ⟨i, hi1⟩⟩ = part.toLinearIdx ⟨b, ⟨j, hi2⟩⟩ := by
          rintro a _ rfl i _ rfl _ _; rfl
        exact h hk1 hlo0 _ _
      simp only [outDart, dartChain, ↓reduceIte]
      refine Prod.ext (edge_ext (hhd.1.trans hlin_eq) ?_) hhd.2.2
      rw [hhd.2.1, if_neg (not_not.mpr hk0)]
    have hout_rp : outDart (rp, false) =
        (⟨D.poly.prevIdx u_k, ⟨D.poly.numSub (D.poly.prevIdx u_k) - 1,
          Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, false) := by
      have hfn_rp : finNext γ.numArcs_pos rp = r_c := finNext_finPrev γ.numArcs_pos r_c
      have hkr_c : γ.knot r_c = (k, 0) := γ.knot_cornerKnotIdx k
      have harc1 : γ.arcEnd rp = 1 := by
        rcases eq_or_lt_of_le (γ.arcEnd_le_one rp) with h1 | hlt
        · exact h1
        · exfalso; obtain ⟨_, hfn, _, ht⟩ := (γ.knot_finNext_of_arcEnd_eq_one rp).1 hlt
          have h0 : (γ.knot (finNext γ.numArcs_pos rp)).2 = 0 := by rw [hfn_rp, hkr_c]
          rw [hfn, ht] at h0; linarith only [(γ.knot_mem_Ico rp).1, γ.knot_lt_arcEnd rp, h0]
      have hcor_rp := (γ.knot_finNext_of_arcEnd_eq_one rp).2 harc1
      rw [hfn_rp, hkr_c] at hcor_rp
      have hkp : (γ.knot rp).1 = finPrev γ.numPieces_pos k := by
        have h1 : finNext γ.numPieces_pos (γ.knot rp).1 = k := (Prod.mk.inj hcor_rp).1.symm
        rw [← finPrev_finNext γ.numPieces_pos (γ.knot rp).1, h1]
      have hhi_rp : D.hiIdx rp = part.subCount (γ.knot rp).1 - 1 := D.hiIdx_of_eq_one harc1
      have hu_prev : part.toLinearIdx ⟨(γ.knot rp).1, ⟨D.hiIdx rp, D.hiIdx_lt_subCount rp⟩⟩ = D.poly.prevIdx u_k := by
        change _ = finPrev (part.totalVertices_pos γ.numPieces_pos) u_k
        rw [part.toLinearIdx_prev_zero γ.numPieces_pos k]
        have h : ∀ {a b : Fin γ.numPieces} (hab : a = b) {i j : ℕ} (hij : i = j)
            (hi1 : i < part.subCount a) (hi2 : j < part.subCount b),
            part.toLinearIdx ⟨a, ⟨i, hi1⟩⟩ = part.toLinearIdx ⟨b, ⟨j, hi2⟩⟩ := by
          rintro a _ rfl i _ rfl _ _; rfl
        exact h hkp (by rw [hhi_rp, hkp]) _ _
      have hunc_prev : ∀ p ∈ γ.crossingParams, D.poly.prevIdx u_k ≠ γ.crossingSegIdx part p := by
        intro p hp heq
        have hnc := D.hnot_corner p hp
        have hq : part.vertexEquiv.symm (γ.crossingSegIdx part p) =
            ⟨finPrev γ.numPieces_pos k, ⟨part.subCount (finPrev γ.numPieces_pos k) - 1,
              Nat.sub_lt (part.subCount_pos _) Nat.zero_lt_one⟩⟩ := by
          rw [← heq]; change part.vertexEquiv.symm (finPrev _ u_k) = _
          rw [part.toLinearIdx_prev_zero γ.numPieces_pos k]
          exact part.vertexEquiv.symm_apply_apply _
        have h2 := hnc.2.2; rw [← hnc.1, hq] at h2; dsimp at h2
        have := part.subCount_pos (finPrev γ.numPieces_pos k); omega
      have hns1 : D.poly.numSub (D.poly.prevIdx u_k) = 1 := D.numSub_uncrossed hunc_prev
      have hlast := D.fwdChain_getLast_spec rp
      simp only [outDart, dartChain, Bool.false_eq_true, ↓reduceIte, List.head_map, List.head_reverse]
      change ((((D.fwdChain rp).getLast (D.fwdChain_ne_nil rp)).1),
        !((D.fwdChain rp).getLast (D.fwdChain_ne_nil rp)).2) = _
      refine Prod.ext (edge_ext (hlast.1.trans hu_prev) (by change _ = D.poly.numSub (D.poly.prevIdx u_k) - 1; rw [hlast.2.1, hns1])) ?_
      rw [hlast.2.2]; rfl
    have hφ_c := D.poly.φ_original_vertex u_k
    rcases ha_cases with ha | ha <;> rw [ha]
    · rw [hσc.1, hout_rc, hout_rp]; exact hφ_c.2
    · rw [hσc.2.1, hout_rc, hout_rp]
      change Gn.σ (Gn.α (⟨D.poly.prevIdx u_k, ⟨D.poly.numSub (D.poly.prevIdx u_k) - 1,
        Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true)) = _
      exact hφ_c.1
  | inr v =>
    -- Crossing vertex `Sum.inr v` (degree 4):
    set c := γ.crossings[v.1]'v.2
    have hc : c ∈ γ.crossings := List.getElem_mem v.2
    have hsp := γ.crossings_spec c hc
    have hD_ne : cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) ≠ 0 := hsp.2.2.2.2.2.2
    have hcr1 : c.1 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩
    have hcr2 : c.2 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩
    set r₁ := γ.knotIdx ((γ.mem_allKnotsList_iff c.1).mpr (Or.inr hcr1))
    set r₂ := γ.knotIdx ((γ.mem_allKnotsList_iff c.2).mpr (Or.inr hcr2))
    have hr₁ : γ.knot r₁ = c.1 := γ.knot_knotIdx _
    have hr₂ : γ.knot r₂ = c.2 := γ.knot_knotIdx _
    have hr1_ne0 : (γ.knot r₁).2 ≠ 0 := by rw [hr₁]; exact hsp.1.ne'
    have hr2_ne0 : (γ.knot r₂).2 ≠ 0 := by rw [hr₂]; exact hsp.2.2.1.ne'
    set d1p : γ.GraphEdge × Bool := (r₁, true)
    set d1m : γ.GraphEdge × Bool := (finPrev γ.numArcs_pos r₁, false)
    set d2p : γ.GraphEdge × Bool := (r₂, true)
    set d2m : γ.GraphEdge × Bool := (finPrev γ.numArcs_pos r₂, false)
    have hσγ := γ.toPlaneGraph_σ_at_crossing v
    have hσn := D.crossing_σ_match v
    have hout_p : ∀ (r : Fin γ.numArcs) (p : Fin γ.numPieces × ℝ) (hp : p ∈ γ.crossingParams),
        γ.knot r = p → p.2 ≠ 0 →
        outDart (r, true) = (⟨γ.crossingSegIdx part p, ⟨1, by rw [D.numSub_crSeg hp]; omega⟩⟩, true) := by
      intro r p hp hkr hp0
      have hr0 : (γ.knot r).2 ≠ 0 := hkr.symm ▸ hp0
      have hhd := D.fwdChain_head_spec r
      simp only [outDart, dartChain, ↓reduceIte]
      refine Prod.ext (edge_ext ?_ ?_) hhd.2.2
      · rw [hhd.1, (D.loIdx_of_ne_zero hr0).2.2.2.1, hkr]
      · rw [hhd.2.1, if_pos hr0]
    have hout_m : ∀ (r : Fin γ.numArcs) (p : Fin γ.numPieces × ℝ),
        γ.knot r = p → p.2 ≠ 0 →
        outDart (finPrev γ.numArcs_pos r, false) = (⟨γ.crossingSegIdx part p, ⟨0, Nat.succ_pos _⟩⟩, false) := by
      intro r p hkr hp0
      set rp := finPrev γ.numArcs_pos r
      have hfn_rp : finNext γ.numArcs_pos rp = r := finNext_finPrev γ.numArcs_pos r
      have hrp_lt1 : γ.arcEnd rp < 1 := by
        rcases eq_or_lt_of_le (γ.arcEnd_le_one rp) with h1 | hlt
        · exfalso; have hcor := (γ.knot_finNext_of_arcEnd_eq_one rp).2 h1
          rw [hfn_rp, hkr] at hcor; exact hp0 (congrArg Prod.snd hcor)
        · exact hlt
      obtain ⟨_, hfn, hk_rp, ht_rp⟩ := (γ.knot_finNext_of_arcEnd_eq_one rp).1 hrp_lt1
      have hkp : ((γ.knot rp).1, γ.arcEnd rp) = p := by
        rw [← hkr, ← hfn_rp, hfn]; exact Prod.ext hk_rp.symm ht_rp.symm
      have hlast := D.fwdChain_getLast_spec rp
      simp only [outDart, dartChain, Bool.false_eq_true, ↓reduceIte, List.head_map, List.head_reverse]
      change ((((D.fwdChain rp).getLast (D.fwdChain_ne_nil rp)).1),
        !((D.fwdChain rp).getLast (D.fwdChain_ne_nil rp)).2) = _
      refine Prod.ext (edge_ext ?_ hlast.2.1) ?_
      · rw [hlast.1, (D.hiIdx_of_lt_one hrp_lt1).2.2.2.1, hkp]
      · rw [hlast.2.2]; rfl
    have ho1p := hout_p r₁ c.1 hcr1 hr₁ hsp.1.ne'
    have ho2p := hout_p r₂ c.2 hcr2 hr₂ hsp.2.2.1.ne'
    have ho1m := hout_m r₁ c.1 hr₁ hsp.1.ne'
    have ho2m := hout_m r₂ c.2 hr₂ hsp.2.2.1.ne'
    have ha_cases : a = d1p ∨ a = d2p ∨ a = d1m ∨ a = d2m := by
      rcases a with ⟨e, b⟩; cases b
      · change γ.vertexOfKnot (finNext γ.numArcs_pos e) = Sum.inr v at hv
        rcases γ.vertexOfKnot_crossing_spec hv with h1 | h2
        · right; right; left
          exact Prod.ext (by rw [← finPrev_finNext γ.numArcs_pos e, γ.knot_injective (h1.trans hr₁.symm)]) rfl
        · right; right; right
          exact Prod.ext (by rw [← finPrev_finNext γ.numArcs_pos e, γ.knot_injective (h2.trans hr₂.symm)]) rfl
      · change γ.vertexOfKnot e = Sum.inr v at hv
        rcases γ.vertexOfKnot_crossing_spec hv with h1 | h2
        · left; exact Prod.ext (γ.knot_injective (h1.trans hr₁.symm)) rfl
        · right; left; exact Prod.ext (γ.knot_injective (h2.trans hr₂.symm)) rfl
    rcases lt_or_gt_of_ne hD_ne with hneg | hpos
    · have h1 := hσγ.2 hneg; have h2 := hσn.2 hneg
      rcases ha_cases with ha | ha | ha | ha <;> rw [ha]
      · rw [h1.2.2.2, ho1p, ho2p]; exact h2.2.2.2
      · rw [h1.2.2.1, ho2p, ho1m]; exact h2.2.2.1
      · rw [h1.2.1, ho1m, ho2m]; exact h2.2.1
      · rw [h1.1, ho2m, ho1p]; exact h2.1
    · have h1 := hσγ.1 hpos; have h2 := hσn.1 hpos
      rcases ha_cases with ha | ha | ha | ha <;> rw [ha]
      · rw [h1.2.2.2, ho1p, ho2m]; exact h2.2.2.2
      · rw [h1.1, ho2p, ho1p]; exact h2.1
      · rw [h1.2.1, ho1m, ho2p]; exact h2.2.1
      · rw [h1.2.2.1, ho2m, ho1m]; exact h2.2.2.1

/-! ### 3. Canonical Face Bijection, Automatic Euler Formula, and Exact Canonical Walk -/

/-- Canonical face bijection `γ.toPlaneGraph.Face ≃ D.poly.toStraightLineGraph.Face` induced by
`permOrbit_subdivision`. -/
def faceEquiv (D : FinePartitionData γ part hcert) :
    γ.toPlaneGraph.Face ≃ D.poly.toStraightLineGraph.Face :=
  Classical.choose (permOrbit_subdivision γ.toPlaneGraph.φ D.poly.toStraightLineGraph.φ
    D.dartChain D.dartChain_ne_nil D.dartChain_nodup (fun _ _ h => D.dartChain_disjoint h)
    D.dartChain_cover D.dartChain_step D.dartChain_jump)

lemma faceEquiv_spec (D : FinePartitionData γ part hcert) :
    (∀ d, D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ d) =
      permOrbitMk D.poly.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d))) ∧
    (∀ d, permOrbitList D.poly.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) =
      (permOrbitList γ.toPlaneGraph.φ d).flatMap D.dartChain) ∧
    (∀ d x, permOrbitMk D.poly.toStraightLineGraph.φ x =
        permOrbitMk D.poly.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) →
      ∃ A B, (permOrbitList γ.toPlaneGraph.φ d).flatMap D.dartChain = A ++ B ∧
        permOrbitList D.poly.toStraightLineGraph.φ x = B ++ A) :=
  Classical.choose_spec (permOrbit_subdivision γ.toPlaneGraph.φ D.poly.toStraightLineGraph.φ
    D.dartChain D.dartChain_ne_nil D.dartChain_nodup (fun _ _ h => D.dartChain_disjoint h)
    D.dartChain_cover D.dartChain_step D.dartChain_jump)

/-- Exact canonical-walk equality: `γ.canonicalWalk.flatMap D.dartChain = D.poly.canonicalWalk`. -/
theorem canonicalWalk_flatMap_eq (D : FinePartitionData γ part hcert) :
    γ.canonicalWalk.flatMap D.dartChain = D.poly.canonicalWalk := by
  let key : D.poly.Edge × Bool → ℕ := fun x => 2 * x.1.1.1 + x.1.2.1
  have hsub_le2 : ∀ u : Fin part.totalVertices, D.poly.numSub u ≤ 2 := by
    intro u
    by_cases hcr : ∃ p ∈ γ.crossingParams, u = γ.crossingSegIdx part p
    · rcases hcr with ⟨p, hp, rfl⟩; rw [D.numSub_crSeg hp]
    · push Not at hcr; rw [D.numSub_uncrossed hcr]; omega
  let L₁ := γ.canonicalWalk.flatMap D.dartChain
  let L₂ := D.poly.canonicalWalk
  have hL₁_eq : L₁ = (List.finRange γ.numArcs).flatMap D.fwdChain := by
    simp only [L₁, canonicalWalk, List.flatMap_map]; rfl
  have hL₁_true : ∀ x ∈ L₁, x.2 = true := by
    intro x hx; rw [hL₁_eq, List.mem_flatMap] at hx
    rcases hx with ⟨r, _, hxr⟩; exact D.fwdChain_snd_true r hxr
  have hL₂_true : ∀ x ∈ L₂, x.2 = true := by
    intro x hx; unfold L₂ GenericPolygonalLoop.canonicalWalk GenericPolygonalLoop.segWalk at hx
    rw [List.mem_flatten] at hx; rcases hx with ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
    rcases List.mem_map.mp hxl with ⟨s, _, rfl⟩; rfl
  have hL₁_pw : L₁.Pairwise (fun x y => key x < key y) := by
    rw [hL₁_eq, List.pairwise_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hgi := D.fwdChain_getElem r i hi
      have hgj := D.fwdChain_getElem r j hj
      have hv1 : ((D.fwdChain r)[i]'hi).1.1.1 = part.pieceOffset (γ.knot r).1 + (D.loIdx r + i) :=
        congrArg Fin.val hgi.1
      have hv2 : ((D.fwdChain r)[j]'hj).1.1.1 = part.pieceOffset (γ.knot r).1 + (D.loIdx r + j) :=
        congrArg Fin.val hgj.1
      dsimp only [key]; rw [hv1, hv2, hgi.2.1, hgj.2.1]
      split_ifs <;> omega
    · refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [List.getElem_finRange]; exact Fin.lt_def.mpr hab).imp ?_
      intro r₁ r₂ hlt x hx y hy
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_iff_getElem.mp hy
      have hg₁ := D.fwdChain_getElem r₁ t₁ ht₁
      have hg₂ := D.fwdChain_getElem r₂ t₂ ht₂
      have hlt₁ : D.loIdx r₁ + t₁ ≤ D.hiIdx r₁ := by
        have := lt_of_lt_of_eq ht₁ (D.fwdChain_length r₁); have := D.loIdx_le_hiIdx r₁; omega
      have hle₂ : D.loIdx r₂ ≤ D.loIdx r₂ + t₂ := Nat.le_add_right _ _
      set k₁ := (γ.knot r₁).1; set k₂ := (γ.knot r₂).1
      have hgp := γ.knot_strictMono hlt
      dsimp only at hgp; unfold globalParam at hgp
      have hk_le : k₁.1 ≤ k₂.1 := by
        by_contra hgt; push Not at hgt
        have hcast : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast (show k₂.1 + 1 ≤ k₁.1 by omega)
        linarith only [hgp, hcast, (γ.knot_mem_Ico r₁).1, (γ.knot_mem_Ico r₂).2]
      have hv1 : ((D.fwdChain r₁)[t₁]'ht₁).1.1.1 = part.pieceOffset k₁ + (D.loIdx r₁ + t₁) :=
        congrArg Fin.val hg₁.1
      have hv2 : ((D.fwdChain r₂)[t₂]'ht₂).1.1.1 = part.pieceOffset k₂ + (D.loIdx r₂ + t₂) :=
        congrArg Fin.val hg₂.1
      dsimp only [key]; rw [hv1, hv2, hg₁.2.1, hg₂.2.1]
      rcases lt_or_eq_of_le hk_le with hk_lt | hk_eq
      · have hpo : part.pieceOffset k₁ + part.subCount k₁ ≤ part.pieceOffset k₂ := by
          rw [← part.pieceOffset_succ (by have := k₂.2; omega : k₁.1 + 1 < γ.numPieces)]
          exact part.pieceOffset_mono (by dsimp; omega)
        have hhi_lt : D.hiIdx r₁ < part.subCount k₁ := D.hiIdx_lt_subCount r₁
        split_ifs <;> omega
      · have hk_eq' : k₁ = k₂ := Fin.ext hk_eq
        rw [hk_eq']
        have hlt1_e : γ.arcEnd r₁ < 1 := by
          rcases eq_or_lt_of_le (γ.arcEnd_le_one r₁) with heq1 | hlt1
          · exfalso
            have hsucc_lt : r₁.1 + 1 < γ.numArcs := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) r₂.2
            have hcor := (γ.knot_finNext_of_arcEnd_eq_one r₁).2 heq1
            have hfn_eq : finNext γ.numArcs_pos r₁ = ⟨r₁.1 + 1, hsucc_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hsucc_lt)
            rw [hfn_eq] at hcor
            have hle_gp := γ.knot_strictMono.monotone (show (⟨r₁.1 + 1, hsucc_lt⟩ : Fin γ.numArcs) ≤ r₂ from Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
            have hlt_gp := γ.knot_strictMono (show r₁ < ⟨r₁.1 + 1, hsucc_lt⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r₁.1))
            dsimp only at hle_gp hlt_gp; rw [hcor] at hle_gp hlt_gp; unfold globalParam at hle_gp hlt_gp
            have hkn : k₁.1 < (finNext γ.numPieces_pos k₁).1 := by
              by_contra hle'; push Not at hle'
              have : ((finNext γ.numPieces_pos k₁).1 : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast hle'
              linarith only [hlt_gp, this, (γ.knot_mem_Ico r₁).1]
            have hcast : (k₁.1 : ℝ) + 1 ≤ ((finNext γ.numPieces_pos k₁).1 : ℝ) := by exact_mod_cast hkn
            have hle_gp' : ((finNext γ.numPieces_pos k₁).1 : ℝ) + 0 ≤ (k₂.1 : ℝ) + (γ.knot r₂).2 := hle_gp
            rw [← hk_eq'] at hle_gp'
            linarith only [hle_gp', hcast, (γ.knot_mem_Ico r₂).2]
          · exact hlt1
        obtain ⟨hsucc_lt, hfn_r1, hk_fn, ht_fn⟩ := (γ.knot_finNext_of_arcEnd_eq_one r₁).1 hlt1_e
        have hle_gp := γ.knot_strictMono.monotone (show ⟨r₁.1 + 1, hsucc_lt⟩ ≤ r₂ from Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
        unfold globalParam at hle_gp; rw [hk_fn, ht_fn] at hle_gp
        have hle_gp' : (k₁.1 : ℝ) + γ.arcEnd r₁ ≤ (k₂.1 : ℝ) + (γ.knot r₂).2 := hle_gp
        rw [hk_eq'] at hle_gp'
        have hle_end : γ.arcEnd r₁ ≤ (γ.knot r₂).2 := by linarith only [hle_gp']
        have hr2_ne0 : (γ.knot r₂).2 ≠ 0 := by linarith only [(γ.knot_mem_Ico r₁).1, γ.knot_lt_arcEnd r₁, hle_end]
        have hh₁ := D.hiIdx_of_lt_one hlt1_e
        have hl₂ := D.loIdx_of_ne_zero hr2_ne0
        have hhi_le_lo : D.hiIdx r₁ ≤ D.loIdx r₂ := by
          have hhi_lt1 : D.hiIdx r₁ < part.subCount k₁ := D.hiIdx_lt_subCount r₁
          have hhi_lt2 : D.hiIdx r₁ < part.subCount k₂ := by rw [← hk_eq']; exact hhi_lt1
          have hlo_lt2 : D.loIdx r₂ < part.subCount k₂ := D.loIdx_lt_subCount r₂
          by_contra hgt; push Not at hgt
          have hmono : part.node k₂ ⟨D.loIdx r₂ + 1, by omega⟩ ≤ part.node k₂ ⟨D.hiIdx r₁, by omega⟩ :=
            (part.node_strictMono k₂).monotone (Fin.le_def.mpr (by dsimp; omega))
          have hnode_eq : ∀ {a b : Fin γ.numPieces} (hab : a = b) {i : ℕ}
              (hi1 : i < part.subCount a + 1) (hi2 : i < part.subCount b + 1),
              part.node a ⟨i, hi1⟩ = part.node b ⟨i, hi2⟩ := by rintro a _ rfl _ _ _; rfl
          have hle_n : part.node k₂ ⟨D.hiIdx r₁, by omega⟩ ≤ γ.arcEnd r₁ :=
            (hnode_eq hk_eq'.symm _ _).trans_le hh₁.2.2.2.2.1
          linarith only [hl₂.2.2.2.2.2, hmono, hle_n, hle_end]
        have ht1_not_both : ¬ (t₁ = 0 ∧ D.loIdx r₁ + t₁ = D.hiIdx r₁) := by
          rintro ⟨ht0, heq⟩; have := D.loIdx_lt_hiIdx_of_crossing r₁ (Or.inr hlt1_e); omega
        by_cases c1 : t₁ = 0 ∧ (γ.knot r₁).2 ≠ 0 <;> by_cases c2 : t₂ = 0 ∧ (γ.knot r₂).2 ≠ 0
        · rw [if_pos c1, if_pos c2]
          have : D.loIdx r₁ + t₁ < D.hiIdx r₁ := lt_of_le_of_ne hlt₁ fun heq => ht1_not_both ⟨c1.1, heq⟩
          omega
        · rw [if_pos c1, if_neg c2]
          have : D.loIdx r₁ + t₁ < D.hiIdx r₁ := lt_of_le_of_ne hlt₁ fun heq => ht1_not_both ⟨c1.1, heq⟩
          omega
        · rw [if_neg c1, if_pos c2]; omega
        · rw [if_neg c1, if_neg c2]
          by_cases hsame : D.loIdx r₁ + t₁ = D.loIdx r₂ + t₂
          · exfalso; exact c2 ⟨by omega, hr2_ne0⟩
          · omega
  have hL₂_pw : L₂.Pairwise (fun x y => key x < key y) := by
    unfold L₂ GenericPolygonalLoop.canonicalWalk GenericPolygonalLoop.segWalk
    rw [← List.flatMap_def, List.pairwise_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, key]; omega
    · refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [List.getElem_finRange]; exact Fin.lt_def.mpr hab).imp ?_
      intro u₁ u₂ hlt x hx y hy
      rcases List.mem_map.mp hx with ⟨s₁, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨s₂, _, rfl⟩
      have hs₁ : s₁.1 < 2 := lt_of_lt_of_le s₁.2 (hsub_le2 u₁)
      dsimp only [key]; have : u₁.1 < u₂.1 := hlt; omega
  have hmem_iff : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := by
    intro ⟨e, b⟩; cases b
    · exact ⟨fun h => (by have := hL₁_true _ h; cases this), fun h => (by have := hL₂_true _ h; cases this)⟩
    · constructor
      · intro _; unfold L₂ GenericPolygonalLoop.canonicalWalk GenericPolygonalLoop.segWalk
        rw [← List.flatMap_def, List.mem_flatMap]
        exact ⟨e.1, List.mem_finRange _, List.mem_map.mpr ⟨e.2, List.mem_finRange _, rfl⟩⟩
      · intro _; rw [hL₁_eq, List.mem_flatMap]
        obtain ⟨r, hr, _⟩ := D.edge_mem_fwdChain_unique e
        exact ⟨r, List.mem_finRange r, hr⟩
  have hnd₁ : L₁.Nodup :=
    List.Pairwise.imp (fun {a b} (h : key a < key b) (heq : a = b) => Nat.lt_irrefl (key a) (heq ▸ h)) hL₁_pw
  have hnd₂ : L₂.Nodup :=
    List.Pairwise.imp (fun {a b} (h : key a < key b) (heq : a = b) => Nat.lt_irrefl (key a) (heq ▸ h)) hL₂_pw
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem_iff
  have heq_of_pw : ∀ (A B : List (D.poly.Edge × Bool)),
      A.Perm B → (∀ x ∈ A, x.2 = true) → (∀ x ∈ B, x.2 = true) →
      A.Pairwise (fun x y => key x < key y) → B.Pairwise (fun x y => key x < key y) → A = B := by
    intro A; induction A with
    | nil => intro B hp _ _ _ _; exact (List.perm_nil.mp hp.symm).symm
    | cons a as ih =>
      intro B hp hAt hBt hApw hBpw
      cases B with
      | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
      | cons b bs =>
        have ha_mem : a ∈ b :: bs := hp.subset (List.mem_cons_self ..)
        have hb_mem : b ∈ a :: as := hp.symm.subset (List.mem_cons_self ..)
        have hab : a = b := by
          rcases List.mem_cons.mp ha_mem with rfl | ha_bs
          · rfl
          · rcases List.mem_cons.mp hb_mem with rfl | hb_as
            · rfl
            · exfalso
              have h1 := (List.pairwise_cons.mp hApw).1 b hb_as
              have h2 := (List.pairwise_cons.mp hBpw).1 a ha_bs
              omega
        subst hab
        exact congrArg (List.cons a) (ih bs (hp.cons_inv) (fun x hx => hAt x (List.mem_cons_of_mem _ hx))
          (fun x hx => hBt x (List.mem_cons_of_mem _ hx)) (List.pairwise_cons.mp hApw).2
          (List.pairwise_cons.mp hBpw).2)
  exact heq_of_pw L₁ L₂ hperm hL₁_true hL₂_true hL₁_pw hL₂_pw

end FinePartitionData

/-! ### 4. Unconditional Face Count and Automatic Euler Formula for `γ.toPlaneGraph` -/

/-- For EVERY `γ : GenericPiecewiseC1Loop`, `Nat.card γ.toPlaneGraph.Face = γ.crossings.length + 2`. -/
theorem card_face_toPlaneGraph (γ : GenericPiecewiseC1Loop) :
    Nat.card γ.toPlaneGraph.Face = γ.crossings.length + 2 := by
  obtain ⟨c_gap, N₀, partSeq, hc_pos, hN₀, hseq⟩ := γ.exists_admissible_partition_seq
  obtain ⟨v_max, δ₀, hv_max, hδ₀_pos, hgen⟩ := γ.exists_inscribedPolygon_generic hc_pos
  obtain ⟨N_δ, hN_δ⟩ := exists_nat_gt (1 / δ₀)
  let N₁ := max N₀ (max N_δ 1)
  have hN₁_ge : N₀ ≤ N₁ := le_max_left _ _
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hN₁_rpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  have hmesh_lt : (partSeq N₁).mesh γ.numPieces_pos < δ₀ := by
    have hle := (hseq N₁ hN₁_ge).1
    have hgt : 1 / δ₀ < (N₁ : ℝ) := lt_of_lt_of_le hN_δ (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have h1 : 1 / (N₁ : ℝ) < δ₀ := by rw [div_lt_iff₀ hN₁_rpos]; linarith only [(div_lt_iff₀ hδ₀_pos).mp hgt]
    exact hle.trans_lt h1
  obtain ⟨hcert, hseg_inj, hnot_corner, hcr_iff, hsign, hdist, hV, hE, hF⟩ :=
    hgen (partSeq N₁) hmesh_lt (hseq N₁ hN₁_ge).2
  let D : FinePartitionData γ (partSeq N₁) hcert :=
    ⟨hseg_inj, hnot_corner, hcr_iff, hsign, v_max, hv_max, hdist, hV, hE, hF⟩
  rw [Nat.card_congr D.faceEquiv, D.hcard_F]

/-- **Automatic Euler's Formula for `γ.toPlaneGraph`:**
for EVERY `γ : GenericPiecewiseC1Loop` (both simple `K = 0` and self-crossing `K ≥ 1`),
`|V| - |E| + |F| = 2`, where `|V| = m + K`, `|E| = m + 2 K`, and `|F| = K + 2`. -/
theorem euler_planar_toPlaneGraph (γ : GenericPiecewiseC1Loop) :
    (Fintype.card γ.GraphVertex : ℤ) - (Fintype.card γ.GraphEdge : ℤ) +
      (Nat.card γ.toPlaneGraph.Face : ℤ) = 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    γ.card_face_toPlaneGraph]
  unfold numArcs; omega

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
