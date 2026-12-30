/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerChainIndex

/-!
# Edge-Subdivision Chains `fwdChain` and Dart-Partition Bijection `dartChain`

For any `FinePartitionData γ part hcert`:
1. Constructs the explicit non-wrapping forward edge chains `D.fwdChain r` (`r : Fin γ.numArcs`)
   and oriented dart chains `D.dartChain d` (`d : γ.GraphEdge × Bool`);
2. Proves `edge_mem_fwdChain_unique`, `dartChain_nodup`, `dartChain_disjoint`, and
   `dartChain_cover`, showing that `D.dartChain` cleanly partitions all darts of `D.poly`.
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

/-- Single element of `D.fwdChain r` at step `t`. -/
def fwdChainElem (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (t : Fin (D.hiIdx r - D.loIdx r + 1)) : D.poly.Edge × Bool :=
  let j : Fin (part.subCount (γ.knot r).1) :=
    ⟨D.loIdx r + t.1, by
      have h1 := D.hiIdx_lt_subCount r
      have h2 := D.loIdx_le_hiIdx r
      have h3 := t.2
      omega⟩
  let u : Fin D.poly.numVertices := part.toLinearIdx ⟨(γ.knot r).1, j⟩
  let sub : Fin (D.poly.numSub u) :=
    if h : t.1 = 0 ∧ (γ.knot r).2 ≠ 0 then
      ⟨1, by
        have hu : u = part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩ := by
          dsimp only [u, j]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [h.1])))
        rw [hu, D.numSub_loIdx_of_ne_zero r h.2]; omega⟩
    else
      ⟨0, Nat.succ_pos _⟩
  (⟨u, sub⟩, true)

/-- Forward chain of polygonal darts (all oriented `true`) tracing the `r`-th smooth curved arc
`[(γ.knot r).2, γ.arcEnd r]` on piece `(γ.knot r).1`. -/
def fwdChain (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    List (D.poly.Edge × Bool) :=
  (List.finRange (D.hiIdx r - D.loIdx r + 1)).map (D.fwdChainElem r)

/-- Full dart subdivision map `dartChain : (γ.GraphEdge × Bool) → List (D.poly.Edge × Bool)`. -/
def dartChain (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) :
    List (D.poly.Edge × Bool) :=
  if d.2 then D.fwdChain d.1 else (D.fwdChain d.1).reverse.map D.poly.toStraightLineGraph.α

lemma fwdChain_length (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    (D.fwdChain r).length = D.hiIdx r - D.loIdx r + 1 := by
  unfold fwdChain; simp

lemma fwdChain_ne_nil (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.fwdChain r ≠ [] := by
  intro h; have := congrArg List.length h; rw [D.fwdChain_length] at this; simp at this

lemma dartChain_ne_nil (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) :
    D.dartChain d ≠ [] := by
  rcases d with ⟨r, b⟩; cases b <;> simp [dartChain, D.fwdChain_ne_nil]

lemma fwdChain_snd_true (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    {x : D.poly.Edge × Bool} (hx : x ∈ D.fwdChain r) : x.2 = true := by
  unfold fwdChain at hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl

lemma fwdChain_getElem (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (t : ℕ) (ht : t < (D.fwdChain r).length) :
    ((D.fwdChain r)[t]'ht).1.1 =
      part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r + t, by
        have := lt_of_lt_of_eq ht (D.fwdChain_length r)
        have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩⟩ ∧
    ((D.fwdChain r)[t]'ht).1.2.1 = (if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0) ∧
    ((D.fwdChain r)[t]'ht).2 = true := by
  have heq : (D.fwdChain r)[t]'ht = D.fwdChainElem r ⟨t, lt_of_lt_of_eq ht (D.fwdChain_length r)⟩ := by
    simp only [fwdChain, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  rw [heq]; dsimp only [fwdChainElem]
  refine ⟨rfl, ?_, rfl⟩
  split_ifs <;> rfl

lemma fwdChain_head_spec (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    let x := (D.fwdChain r).head (D.fwdChain_ne_nil r)
    x.1.1 = part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩ ∧
    x.1.2.1 = (if (γ.knot r).2 ≠ 0 then 1 else 0) ∧
    x.2 = true := by
  have h := D.fwdChain_getElem r 0 (List.length_pos_iff.mpr (D.fwdChain_ne_nil r))
  rw [List.head_eq_getElem_zero]
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]; simp

lemma fwdChain_getLast_spec (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    let x := (D.fwdChain r).getLast (D.fwdChain_ne_nil r)
    x.1.1 = part.toLinearIdx ⟨(γ.knot r).1, ⟨D.hiIdx r, D.hiIdx_lt_subCount r⟩⟩ ∧
    x.1.2.1 = 0 ∧
    x.2 = true := by
  rw [List.getLast_eq_getElem]
  set t := (D.fwdChain r).length - 1
  have ht : t < (D.fwdChain r).length :=
    Nat.sub_lt (List.length_pos_iff.mpr (D.fwdChain_ne_nil r)) Nat.zero_lt_one
  have ht_eq : t = D.hiIdx r - D.loIdx r := by dsimp only [t]; rw [D.fwdChain_length]; omega
  have h := D.fwdChain_getElem r t ht
  refine ⟨?_, ?_, h.2.2⟩
  · rw [h.1]; congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; rw [ht_eq]; exact Nat.add_sub_of_le (D.loIdx_le_hiIdx r))))
  · rw [h.2.1]
    split_ifs with hc
    · exfalso; have hlt := D.loIdx_lt_hiIdx_of_crossing r (Or.inl hc.2); omega
    · rfl

lemma fwdChain_nodup (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    (D.fwdChain r).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha := D.fwdChain_getElem r a.1 a.2
  have hb := D.fwdChain_getElem r b.1 b.2
  have hu : ((D.fwdChain r)[a.1]'a.2).1.1 = ((D.fwdChain r)[b.1]'b.2).1.1 :=
    congrArg (fun x : D.poly.Edge × Bool => x.1.1) hab
  rw [ha.1, hb.1] at hu
  have hsig := part.toLinearIdx_injective hu
  have hval : D.loIdx r + a.1 = D.loIdx r + b.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hsig).2)
  exact Fin.ext (Nat.add_left_cancel hval)

private lemma node_congr_piece {a b : Fin γ.numPieces} (hab : a = b)
    {i : ℕ} (hi1 : i < part.subCount a + 1) (hi2 : i < part.subCount b + 1) :
    part.node a ⟨i, hi1⟩ = part.node b ⟨i, hi2⟩ := by
  subst hab; rfl

private lemma toLinearIdx_congr_piece {a b : Fin γ.numPieces} (hab : a = b)
    {i j : ℕ} (hij : i = j) (hi1 : i < part.subCount a) (hi2 : j < part.subCount b) :
    part.toLinearIdx ⟨a, ⟨i, hi1⟩⟩ = part.toLinearIdx ⟨b, ⟨j, hi2⟩⟩ := by
  subst hab; subst hij; rfl

/-- Every polygonal edge `e : D.poly.Edge` appears in a UNIQUE `D.fwdChain r`. -/
lemma edge_mem_fwdChain_unique (D : FinePartitionData γ part hcert) (e : D.poly.Edge) :
    ∃! r : Fin γ.numArcs, (e, true) ∈ D.fwdChain r := by
  rcases e with ⟨u, s⟩
  have hu_surj : ∃ p : Σ k : Fin γ.numPieces, Fin (part.subCount k), part.toLinearIdx p = u :=
    part.vertexEquiv.surjective u
  rcases hu_surj with ⟨⟨k, j⟩, rfl⟩
  by_cases hcr : ∃ p ∈ γ.crossingParams, part.toLinearIdx ⟨k, j⟩ = γ.crossingSegIdx part p
  · rcases hcr with ⟨p, hp, hpeq⟩
    have hr_mem : p ∈ γ.allKnotsList := (γ.mem_allKnotsList_iff p).mpr (Or.inr hp)
    set r₀ := γ.knotIdx hr_mem
    have hkr0 : γ.knot r₀ = p := γ.knot_knotIdx hr_mem
    have hp0 : p.2 ≠ 0 := by
      rcases (γ.mem_crossingParams_iff p).mp hp with ⟨c, hc, rfl | rfl⟩
      · exact (γ.crossings_spec c hc).1.ne'
      · exact (γ.crossings_spec c hc).2.2.1.ne'
    have hkr0_ne : (γ.knot r₀).2 ≠ 0 := hkr0.symm ▸ hp0
    have hnc := D.hnot_corner p hp
    have hq : part.vertexEquiv.symm (γ.crossingSegIdx part p) = ⟨k, j⟩ := by
      rw [← hpeq]; exact part.vertexEquiv.symm_apply_apply _
    have hpk : p.1 = k := by rw [← hnc.1, hq]
    have hns2 : D.poly.numSub (part.toLinearIdx ⟨k, j⟩) = 2 := by rw [hpeq]; exact D.numSub_crSeg hp
    have hs2 : s.1 < 2 := lt_of_lt_of_eq s.2 hns2
    by_cases hs0 : s.1 = 0
    · -- `s = 0`: uniquely the LAST element of `fwdChain (finPrev r₀)`!
      set rp := finPrev γ.numArcs_pos r₀
      have hrp_next : finNext γ.numArcs_pos rp = r₀ := finNext_finPrev γ.numArcs_pos r₀
      have hrp_lt1 : γ.arcEnd rp < 1 := by
        by_contra hge; have heq1 : γ.arcEnd rp = 1 := le_antisymm (γ.arcEnd_le_one rp) (not_lt.mp hge)
        have hcor := (γ.knot_finNext_of_arcEnd_eq_one rp).2 heq1
        rw [hrp_next] at hcor; exact hkr0_ne (by rw [hcor])
      obtain ⟨_, hfn, hk_rp, ht_rp⟩ := (γ.knot_finNext_of_arcEnd_eq_one rp).1 hrp_lt1
      have hkrp1 : (γ.knot rp).1 = k := by rw [← hpk, ← hkr0, ← hrp_next, hfn, hk_rp]
      have harc_rp : γ.arcEnd rp = p.2 := by rw [← hkr0, ← hrp_next, hfn, ht_rp]
      have hhi_rp : part.toLinearIdx ⟨(γ.knot rp).1, ⟨D.hiIdx rp, D.hiIdx_lt_subCount rp⟩⟩ =
          part.toLinearIdx ⟨k, j⟩ := by
        rw [(D.hiIdx_of_lt_one hrp_lt1).2.2.2.1, hpeq]
        congr 1; exact Prod.ext (hkrp1.trans hpk.symm) harc_rp
      refine ⟨rp, ?_, ?_⟩
      · have hlast := D.fwdChain_getLast_spec rp
        have heq_e : (D.fwdChain rp).getLast (D.fwdChain_ne_nil rp) = (⟨part.toLinearIdx ⟨k, j⟩, s⟩, true) :=
          Prod.ext (edge_ext (hlast.1.trans hhi_rp) (hlast.2.1.trans hs0.symm)) hlast.2.2
        exact heq_e ▸ List.getLast_mem (D.fwdChain_ne_nil rp)
      · intro r hr
        obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hr
        have hg := D.fwdChain_getElem r t ht
        have ht_le : D.loIdx r + t ≤ D.hiIdx r := by
          have := lt_of_lt_of_eq ht (D.fwdChain_length r); have := D.loIdx_le_hiIdx r; omega
        have hj_r_lt : D.loIdx r + t < part.subCount (γ.knot r).1 :=
          lt_of_le_of_lt ht_le (D.hiIdx_lt_subCount r)
        have hu_eq : part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r + t, hj_r_lt⟩⟩ =
            part.toLinearIdx ⟨k, j⟩ := hg.1.symm.trans (congrArg (fun x : D.poly.Edge × Bool => x.1.1) hteq)
        have hsub_eq : (if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0) = 0 :=
          hg.2.1.symm.trans ((congrArg (fun x : D.poly.Edge × Bool => x.1.2.1) hteq).trans hs0)
        have ht_last : D.loIdx r + t = D.hiIdx r ∧ γ.arcEnd r < 1 := by
          by_contra hnot
          have hlo_ne : (γ.knot r).2 ≠ 0 → D.loIdx r < D.loIdx r + t := by
            intro h0; by_contra hle; have ht0 : t = 0 := by omega
            simp [ht0, h0] at hsub_eq
          have hhi_lt : γ.arcEnd r < 1 → D.loIdx r + t < D.hiIdx r := by
            intro hlt1; by_contra hge; exact hnot ⟨by omega, hlt1⟩
          exact D.seg_uncrossed_of_strict_between r ⟨D.loIdx r + t, hj_r_lt⟩ hlo_ne hhi_lt p hp
            (hu_eq.trans hpeq)
        have hh := D.hiIdx_of_lt_one ht_last.2
        have hcr_end : γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r) = γ.crossingSegIdx part p := by
          rw [← hh.2.2.2.1, ← hpeq, ← hu_eq]; congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_last.1.symm))
        have hp_end := D.hseg_inj _ hh.2.2.1 _ hp hcr_end
        obtain ⟨_, hfn_r, hk_r, ht_r⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 ht_last.2
        have hnext_eq : γ.knot (finNext γ.numArcs_pos r) = γ.knot r₀ := by
          rw [hfn_r, hkr0, ← hp_end]; exact Prod.ext hk_r ht_r
        have hfn_eq : finNext γ.numArcs_pos r = r₀ := γ.knot_injective hnext_eq
        rw [← finPrev_finNext γ.numArcs_pos r, hfn_eq]
    · -- `s = 1`: uniquely the FIRST element of `fwdChain r₀`!
      have hs1 : s.1 = 1 := by omega
      have hlo_r0 : part.toLinearIdx ⟨(γ.knot r₀).1, ⟨D.loIdx r₀, D.loIdx_lt_subCount r₀⟩⟩ =
          part.toLinearIdx ⟨k, j⟩ := by
        rw [(D.loIdx_of_ne_zero hkr0_ne).2.2.2.1, hkr0, hpeq]
      refine ⟨r₀, ?_, ?_⟩
      · have hhd := D.fwdChain_head_spec r₀
        have heq_e : (D.fwdChain r₀).head (D.fwdChain_ne_nil r₀) = (⟨part.toLinearIdx ⟨k, j⟩, s⟩, true) :=
          Prod.ext (edge_ext (hhd.1.trans hlo_r0) (by rw [hhd.2.1, if_pos hkr0_ne, hs1])) hhd.2.2
        exact heq_e ▸ List.head_mem (D.fwdChain_ne_nil r₀)
      · intro r hr
        obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hr
        have hg := D.fwdChain_getElem r t ht
        have hsub_eq : (if t = 0 ∧ (γ.knot r).2 ≠ 0 then 1 else 0) = 1 :=
          hg.2.1.symm.trans ((congrArg (fun x : D.poly.Edge × Bool => x.1.2.1) hteq).trans hs1)
        have hc : t = 0 ∧ (γ.knot r).2 ≠ 0 := by by_contra h; rw [if_neg h] at hsub_eq; omega
        have h1 : part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r + t, by
            have := lt_of_lt_of_eq ht (D.fwdChain_length r)
            have := D.hiIdx_lt_subCount r; have := D.loIdx_le_hiIdx r; omega⟩⟩ = part.toLinearIdx ⟨k, j⟩ :=
          hg.1.symm.trans (congrArg (fun x : D.poly.Edge × Bool => x.1.1) hteq)
        have hu_eq : part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩ =
            part.toLinearIdx ⟨k, j⟩ := (toLinearIdx_congr_piece rfl (by omega) _ _).trans h1
        have hl := D.loIdx_of_ne_zero hc.2
        have hseg_r : γ.crossingSegIdx part (γ.knot r) = γ.crossingSegIdx part p := by
          rw [← hl.2.2.2.1, hu_eq, hpeq]
        exact γ.knot_injective ((D.hseg_inj _ hl.2.2.1 _ hp hseg_r).trans hkr0.symm)
  · -- Uncrossed segment `⟨k, j⟩`: `s = 0`, unique arc `r₀` covering `[node k j, node k (j+1))`!
    push Not at hcr
    have hns1 : D.poly.numSub (part.toLinearIdx ⟨k, j⟩) = 1 := D.numSub_uncrossed hcr
    have hs0 : s.1 = 0 := by have := lt_of_lt_of_eq s.2 hns1; omega
    set S : Finset (Fin γ.numArcs) :=
      Finset.univ.filter fun r : Fin γ.numArcs => (γ.knot r).1 = k ∧ (γ.knot r).2 ≤ part.node k j.castSucc
    have hS_ne : S.Nonempty := by
      refine ⟨γ.cornerKnotIdx k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · rw [γ.knot_cornerKnotIdx]
      · rw [γ.knot_cornerKnotIdx]; exact (part.node_mem_Icc k j.castSucc).1
    set r₀ := S.max' hS_ne
    have hr₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hr₀_k : (γ.knot r₀).1 = k := hr₀_mem.2.1
    have hr₀_le : (γ.knot r₀).2 ≤ part.node k j.castSucc := hr₀_mem.2.2
    have hr₀_end : part.node k j.succ ≤ γ.arcEnd r₀ := by
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r₀) with heq1 | hlt1
      · rw [heq1]; exact (part.node_mem_Icc k j.succ).2
      · by_contra hlt; push Not at hlt
        obtain ⟨_, hfn, hk_eq, ht_eq⟩ := (γ.knot_finNext_of_arcEnd_eq_one r₀).1 hlt1
        have hlt_r : r₀ < finNext γ.numArcs_pos r₀ := by
          rw [hfn]; exact Fin.lt_def.mpr (Nat.lt_succ_self r₀.1)
        have hgt_node : part.node k j.castSucc < γ.arcEnd r₀ := by
          by_contra hle; push Not at hle
          have hmem_nxt : finNext γ.numArcs_pos r₀ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfn, hk_eq, hr₀_k], by rw [hfn, ht_eq]; exact hle⟩
          exact not_le_of_gt hlt_r (Finset.le_max' S _ hmem_nxt)
        have hp_cr : (k, γ.arcEnd r₀) ∈ γ.crossingParams := by
          rw [← hr₀_k]; exact (D.hiIdx_of_lt_one hlt1).2.2.1
        have heq_seg := γ.crossingSegIdx_eq_of_mem part (p := (k, γ.arcEnd r₀)) (j := j) hgt_node.le hlt
        exact hcr _ hp_cr heq_seg.symm
    have hj_lo : D.loIdx r₀ ≤ j.1 := by
      by_cases h0 : (γ.knot r₀).2 = 0
      · rw [D.loIdx_of_eq_zero h0]; exact Nat.zero_le _
      · have hl := D.loIdx_of_ne_zero h0
        have hlo_lt : D.loIdx r₀ < part.subCount k := by rw [← hr₀_k]; exact D.loIdx_lt_subCount r₀
        by_contra hgt; push Not at hgt
        have hmono : part.node k j.castSucc < part.node k ⟨D.loIdx r₀, by omega⟩ :=
          part.node_strictMono k (Fin.lt_def.mpr (by dsimp; omega))
        have hle_n : part.node k ⟨D.loIdx r₀, by omega⟩ ≤ (γ.knot r₀).2 :=
          (node_congr_piece hr₀_k.symm _ _).trans_le hl.2.2.2.2.1
        linarith only [hmono, hle_n, hr₀_le]
    have hj_hi : j.1 ≤ D.hiIdx r₀ := by
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r₀) with heq1 | hlt1
      · rw [D.hiIdx_of_eq_one heq1, hr₀_k]; have := j.2; omega
      · have hh := D.hiIdx_of_lt_one hlt1
        have hhi_lt : D.hiIdx r₀ < part.subCount k := by rw [← hr₀_k]; exact D.hiIdx_lt_subCount r₀
        by_contra hgt; push Not at hgt
        have hmono : part.node k ⟨D.hiIdx r₀ + 1, by omega⟩ ≤ part.node k j.succ :=
          (part.node_strictMono k).monotone (Fin.le_def.mpr (by dsimp; omega))
        have hlt_n : γ.arcEnd r₀ < part.node k ⟨D.hiIdx r₀ + 1, by omega⟩ :=
          lt_of_lt_of_eq hh.2.2.2.2.2 (node_congr_piece hr₀_k _ _)
        linarith only [hmono, hlt_n, hr₀_end]
    have hnot_lo_cr : ¬ (j.1 = D.loIdx r₀ ∧ (γ.knot r₀).2 ≠ 0) := by
      rintro ⟨heq, h0⟩
      have hl := D.loIdx_of_ne_zero h0
      apply hcr (γ.knot r₀) hl.2.2.1
      rw [← hl.2.2.2.1]
      exact toLinearIdx_congr_piece hr₀_k.symm heq j.2 (D.loIdx_lt_subCount r₀)
    refine ⟨r₀, ?_, ?_⟩
    · set t := j.1 - D.loIdx r₀
      have ht : t < (D.fwdChain r₀).length := by rw [D.fwdChain_length]; omega
      have hg := D.fwdChain_getElem r₀ t ht
      have hsub0 : ((D.fwdChain r₀)[t]'ht).1.2.1 = 0 := by
        rw [hg.2.1]; split_ifs with hc
        · exact absurd ⟨by omega, hc.2⟩ hnot_lo_cr
        · rfl
      have hu_eq : ((D.fwdChain r₀)[t]'ht).1.1 = part.toLinearIdx ⟨k, j⟩ :=
        hg.1.trans (toLinearIdx_congr_piece hr₀_k (by dsimp [t]; omega) _ j.2)
      have heq_e : (D.fwdChain r₀)[t]'ht = (⟨part.toLinearIdx ⟨k, j⟩, s⟩, true) :=
        Prod.ext (edge_ext hu_eq (hsub0.trans hs0.symm)) hg.2.2
      exact heq_e ▸ List.getElem_mem ht
    · intro r hr
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hr
      have hg := D.fwdChain_getElem r t ht
      have ht_le : D.loIdx r + t ≤ D.hiIdx r := by
        have := lt_of_lt_of_eq ht (D.fwdChain_length r); have := D.loIdx_le_hiIdx r; omega
      have hj_r_lt : D.loIdx r + t < part.subCount (γ.knot r).1 :=
        lt_of_le_of_lt ht_le (D.hiIdx_lt_subCount r)
      have hu_eq : part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r + t, hj_r_lt⟩⟩ =
          part.toLinearIdx ⟨k, j⟩ := hg.1.symm.trans (congrArg (fun x : D.poly.Edge × Bool => x.1.1) hteq)
      have hsig := part.toLinearIdx_injective hu_eq
      have hkr_eq : (γ.knot r).1 = k := congrArg Sigma.fst hsig
      have hj_eq : D.loIdx r + t = j.1 := congrArg (fun p : Σ k, Fin (part.subCount k) => p.2.1) hsig
      have hlt_mid1 : (γ.knot r).2 < part.node k j.succ := by
        by_cases h0 : (γ.knot r).2 = 0
        · rw [h0]; exact lt_of_le_of_lt (part.node_mem_Icc k j.castSucc).1 (part.node_strictMono k Fin.castSucc_lt_succ)
        · have hl := D.loIdx_of_ne_zero h0
          have hlo_lt : D.loIdx r < part.subCount k := by rw [← hkr_eq]; exact D.loIdx_lt_subCount r
          have hmono : part.node k ⟨D.loIdx r + 1, by omega⟩ ≤ part.node k j.succ :=
            (part.node_strictMono k).monotone (Fin.le_def.mpr (by dsimp; omega))
          have hlt_n : (γ.knot r).2 < part.node k ⟨D.loIdx r + 1, by omega⟩ :=
            lt_of_lt_of_eq hl.2.2.2.2.2 (node_congr_piece hkr_eq _ _)
          exact lt_of_lt_of_le hlt_n hmono
      have hlt_mid2 : part.node k j.castSucc < γ.arcEnd r := by
        rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
        · rw [heq1]; exact lt_of_lt_of_le (part.node_strictMono k Fin.castSucc_lt_succ) (part.node_mem_Icc k j.succ).2
        · have hh := D.hiIdx_of_lt_one hlt1
          have hhi_lt : D.hiIdx r < part.subCount k := by rw [← hkr_eq]; exact D.hiIdx_lt_subCount r
          have hle_j : j.1 < D.hiIdx r := by
            refine lt_of_le_of_ne (by omega) fun heq_hi => ?_
            apply hcr ((γ.knot r).1, γ.arcEnd r) hh.2.2.1
            rw [← hh.2.2.2.1]
            exact toLinearIdx_congr_piece hkr_eq.symm heq_hi j.2 (D.hiIdx_lt_subCount r)
          have hmono : part.node k j.castSucc < part.node k ⟨D.hiIdx r, by omega⟩ :=
            part.node_strictMono k (Fin.lt_def.mpr (by dsimp; omega))
          have hle_n : part.node k ⟨D.hiIdx r, by omega⟩ ≤ γ.arcEnd r :=
            (node_congr_piece hkr_eq.symm _ _).trans_le hh.2.2.2.2.1
          exact lt_of_lt_of_le hmono hle_n
      have hr_le_node : (γ.knot r).2 ≤ part.node k j.castSucc := by
        by_contra hgt; push Not at hgt
        have h0 : (γ.knot r).2 ≠ 0 := by linarith only [(part.node_mem_Icc k j.castSucc).1, hgt]
        have hcr_r : γ.knot r ∈ γ.crossingParams :=
          ((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList r)).resolve_left h0
        have hlo_j : part.node (γ.knot r).1 (j.cast (by rw [hkr_eq])).castSucc ≤ (γ.knot r).2 :=
          (node_congr_piece hkr_eq _ _).trans_le hgt.le
        have hhi_j : (γ.knot r).2 < part.node (γ.knot r).1 (j.cast (by rw [hkr_eq])).succ :=
          lt_of_lt_of_eq hlt_mid1 (node_congr_piece hkr_eq.symm _ _)
        have heq_s : γ.crossingSegIdx part (γ.knot r) = part.toLinearIdx ⟨k, j⟩ :=
          (γ.crossingSegIdx_eq_of_mem part (p := γ.knot r) (j := j.cast (by rw [hkr_eq])) hlo_j hhi_j).trans
            (toLinearIdx_congr_piece hkr_eq rfl _ j.2)
        exact hcr _ hcr_r heq_s.symm
      have hr_in_S : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr_eq, hr_le_node⟩
      have hr_le_r0 : r ≤ r₀ := Finset.le_max' S r hr_in_S
      by_contra hne
      have hr_lt_r0 : r < r₀ := lt_of_le_of_ne hr_le_r0 hne
      have hsucc_lt : r.1 + 1 < γ.numArcs := lt_of_le_of_lt (Nat.succ_le_of_lt hr_lt_r0) r₀.2
      have hgp_le := γ.knot_strictMono.monotone (show (⟨r.1 + 1, hsucc_lt⟩ : Fin γ.numArcs) ≤ r₀ from
        Fin.le_def.mpr (Nat.succ_le_of_lt hr_lt_r0))
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
      · have hcor := (γ.knot_finNext_of_arcEnd_eq_one r).2 heq1
        have hfn_eq : finNext γ.numArcs_pos r = ⟨r.1 + 1, hsucc_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hsucc_lt)
        rw [hfn_eq] at hcor; rw [hcor] at hgp_le
        have hlt_r := γ.knot_strictMono (show r < ⟨r.1 + 1, hsucc_lt⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r.1))
        dsimp only at hlt_r; rw [hcor] at hlt_r; unfold globalParam at hlt_r hgp_le
        have hk_lt : (γ.knot r).1.1 < (finNext γ.numPieces_pos (γ.knot r).1).1 := by
          by_contra hle'; push Not at hle'
          have : ((finNext γ.numPieces_pos (γ.knot r).1).1 : ℝ) ≤ ((γ.knot r).1.1 : ℝ) := by exact_mod_cast hle'
          linarith only [hlt_r, this, (γ.knot_mem_Ico r).1]
        have hcast : ((γ.knot r).1.1 : ℝ) + 1 ≤ ((finNext γ.numPieces_pos (γ.knot r).1).1 : ℝ) := by exact_mod_cast hk_lt
        rw [hkr_eq] at hcast hgp_le; rw [hr₀_k] at hgp_le
        dsimp only at hgp_le
        linarith only [hgp_le, hcast, (γ.knot_mem_Ico r₀).2]
      · obtain ⟨_, _, hk_e, ht_e⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 hlt1
        unfold globalParam at hgp_le; rw [hk_e, ht_e, hkr_eq, hr₀_k] at hgp_le
        linarith only [hgp_le, hlt_mid2, hr₀_le]

lemma dartChain_nodup (D : FinePartitionData γ part hcert) (d : γ.GraphEdge × Bool) :
    (D.dartChain d).Nodup := by
  rcases d with ⟨r, b⟩; cases b
  · dsimp only [dartChain]
    exact List.Nodup.map D.poly.toStraightLineGraph.α.injective (List.nodup_reverse.mpr (D.fwdChain_nodup r))
  · exact D.fwdChain_nodup r

lemma dartChain_disjoint (D : FinePartitionData γ part hcert)
    {d₁ d₂ : γ.GraphEdge × Bool} (hne_d : d₁ ≠ d₂) :
    List.Disjoint (D.dartChain d₁) (D.dartChain d₂) := by
  intro x hx₁ hx₂
  rcases d₁ with ⟨r₁, b₁⟩; rcases d₂ with ⟨r₂, b₂⟩
  cases b₁ <;> cases b₂
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨y₂, hy₂, hα⟩
    have hy_eq : y₁ = y₂ := D.poly.toStraightLineGraph.α.injective hα.symm
    rw [List.mem_reverse] at hy₁ hy₂; subst hy_eq
    have hy_eq' : y₁ = (y₁.1, true) := Prod.ext rfl (D.fwdChain_snd_true r₁ hy₁)
    rw [hy_eq'] at hy₁ hy₂
    obtain ⟨_, _, hu⟩ := D.edge_mem_fwdChain_unique y₁.1
    exact hne_d (Prod.ext ((hu r₁ hy₁).trans (hu r₂ hy₂).symm) rfl)
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rw [List.mem_reverse] at hy₁
    have h1 := D.fwdChain_snd_true r₁ hy₁
    have h2 := D.fwdChain_snd_true r₂ hx₂
    change (!y₁.2) = true at h2; rw [h1] at h2; cases h2
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₂ with ⟨y₂, hy₂, rfl⟩
    rw [List.mem_reverse] at hy₂
    have h1 := D.fwdChain_snd_true r₁ hx₁
    have h2 := D.fwdChain_snd_true r₂ hy₂
    change (!y₂.2) = true at h1; rw [h2] at h1; cases h1
  · have hx_eq : x = (x.1, true) := Prod.ext rfl (D.fwdChain_snd_true r₁ hx₁)
    rw [hx_eq] at hx₁ hx₂
    obtain ⟨_, _, hu⟩ := D.edge_mem_fwdChain_unique x.1
    exact hne_d (Prod.ext ((hu r₁ hx₁).trans (hu r₂ hx₂).symm) rfl)

lemma dartChain_cover (D : FinePartitionData γ part hcert) (x : D.poly.Edge × Bool) :
    ∃ d : γ.GraphEdge × Bool, x ∈ D.dartChain d := by
  rcases x with ⟨e, b⟩
  obtain ⟨r, hr, _⟩ := D.edge_mem_fwdChain_unique e
  cases b
  · refine ⟨(r, false), ?_⟩
    dsimp only [dartChain]
    exact List.mem_map.mpr ⟨(e, true), List.mem_reverse.mpr hr, rfl⟩
  · exact ⟨(r, true), hr⟩

end FinePartitionData

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
