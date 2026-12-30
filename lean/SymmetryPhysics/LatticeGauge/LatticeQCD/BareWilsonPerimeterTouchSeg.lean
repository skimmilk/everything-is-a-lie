/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterSegs

/-!
# Touching-Vertex Cycle Partition (`touchSort`, `bareSegs`, `remSegs`, `plaqSegs`)

Splits the boundary cycle `Fin rp.perim` at the sorted touched vertices `touchSort rp S` into
segments `[segStart j, segEnd j)` partitioned into `bareSegs rp S`, `remSegs rp S`, and
`plaqSegs rp S`, and establishes the exact segment-length sum, matrix product, covering bijection,
and bare-link product factorization used in `BareWilsonPerimeterSuperBound`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section TouchSegPartition
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

abbrev touchSort (rp : RectParams L) (S : Finset (OrbitAtom L)) : List ℕ :=
  (touchIdx rp S).sort (· ≤ ·)

def segStart (rp : RectParams L) (S : Finset (OrbitAtom L)) (j : Fin (touchSort rp S).length) : ℕ :=
  (touchSort rp S)[j.1]

def segEnd (rp : RectParams L) (S : Finset (OrbitAtom L)) (j : Fin (touchSort rp S).length) : ℕ :=
  if h : j.1 + 1 < (touchSort rp S).length then (touchSort rp S)[j.1 + 1]
  else (touchSort rp S)[0]'(by omega) + rp.perim

def segLen (rp : RectParams L) (S : Finset (OrbitAtom L)) (j : Fin (touchSort rp S).length) : ℕ :=
  segEnd rp S j - segStart rp S j

def bareSegs (rp : RectParams L) (S : Finset (OrbitAtom L)) : Finset (Fin (touchSort rp S).length) :=
  Finset.univ.filter fun j => 2 ≤ segLen rp S j ∨ rectLinkAt rp (rectIdx rp (segStart rp S j)) ∉ polymerLinks S

def remSegs (rp : RectParams L) (S : Finset (OrbitAtom L)) : Finset (Fin (touchSort rp S).length) :=
  Finset.univ.filter fun j => segLen rp S j = 1 ∧ onLoopAtom rp (rectIdx rp (segStart rp S j)) ∈ S

def plaqSegs (rp : RectParams L) (S : Finset (OrbitAtom L)) : Finset (Fin (touchSort rp S).length) :=
  Finset.univ.filter fun j => segLen rp S j = 1 ∧ rectLinkAt rp (rectIdx rp (segStart rp S j)) ∈ plaqAtomLinks S

lemma touchSort_props (rp : RectParams L) (S : Finset (OrbitAtom L)) :
    (∀ j : Fin (touchSort rp S).length, (touchSort rp S)[j.1] ∈ touchIdx rp S) ∧
    (∀ j : Fin (touchSort rp S).length, (touchSort rp S)[j.1] < rp.perim) ∧
    (touchSort rp S).Pairwise (· < ·) := by
  have hmem : ∀ j : Fin (touchSort rp S).length, (touchSort rp S)[j.1] ∈ touchIdx rp S := fun j =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.2)
  refine ⟨hmem, fun j => Finset.mem_range.mp (Finset.mem_filter.mp (hmem j)).1, ?_⟩
  have h1 := Finset.pairwise_sort (touchIdx rp S) (· ≤ ·)
  have h2 := Finset.sort_nodup (touchIdx rp S) (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
      (fun heq => (ne_of_lt hij) (congrArg Fin.val (List.nodup_iff_injective_getElem.mp h2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))

lemma segLen_bounds (rp : RectParams L) (S : Finset (OrbitAtom L))
    (j : Fin (touchSort rp S).length) :
    segStart rp S j < segEnd rp S j ∧ 1 ≤ segLen rp S j ∧ segLen rp S j ≤ rp.perim := by
  obtain ⟨_, hltP, hsorted⟩ := touchSort_props rp S
  have hlt : segStart rp S j < segEnd rp S j := by
    unfold segStart segEnd; split_ifs with h
    · exact List.pairwise_iff_getElem.mp hsorted j.1 (j.1 + 1) j.2 h (Nat.lt_succ_self _)
    · have := hltP j; omega
  refine ⟨hlt, by unfold segLen; omega, ?_⟩
  unfold segLen segStart segEnd; split_ifs with h
  · have hjp : (touchSort rp S)[j.1 + 1] < rp.perim := hltP ⟨j.1 + 1, h⟩
    omega
  · have : (touchSort rp S)[0]'(by omega) ≤ (touchSort rp S)[j.1] := by
      by_cases hj0 : j.1 = 0; (simp [hj0])
      exact (List.pairwise_iff_getElem.mp hsorted 0 j.1 (by omega) j.2 (by omega)).le
    omega

lemma seg_noTouch (rp : RectParams L) (S : Finset (OrbitAtom L))
    (j : Fin (touchSort rp S).length) {r : ℕ} (hr0 : 0 < r) (hrL : r < segLen rp S j) :
    rectVertAt rp (rectIdx rp (segStart rp S j + r)) ∉ polymerSites S := fun hv => by
  obtain ⟨_, hltP, hsorted⟩ := touchSort_props rp S
  have hP := rp.perim_pos
  let idx := (segStart rp S j + r) % rp.perim
  have hidxP : idx < rp.perim := Nat.mod_lt _ hP
  have hidx_ts : idx ∈ touchSort rp S :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidxP, hidxP, by
      have : (⟨idx, hidxP⟩ : Fin rp.perim) = rectIdx rp (segStart rp S j + r) := rfl
      rwa [this]⟩)
  rcases List.mem_iff_getElem.mp hidx_ts with ⟨q, hq, hqeq⟩
  have h1 : (touchSort rp S)[j.1] < rp.perim := hltP j
  have h0 : (touchSort rp S)[0]'(by omega) < rp.perim := hltP ⟨0, by omega⟩
  unfold segLen segStart segEnd at hrL; split_ifs at hrL with h
  · have h2 : (touchSort rp S)[j.1 + 1] < rp.perim := hltP ⟨j.1 + 1, h⟩
    have hidx_eq : idx = (touchSort rp S)[j.1] + r := Nat.mod_eq_of_lt (by unfold segStart; omega)
    rw [hidx_eq] at hqeq
    have hqj : j.1 < q := by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := List.pairwise_iff_getElem.mp hsorted q j.1 hq j.2 hlt; omega
    have hqj1 : q < j.1 + 1 := by
      by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hlt
      · omega
      · have := List.pairwise_iff_getElem.mp hsorted (j.1 + 1) q h hq hlt; omega
    omega
  · by_cases hwrap : (touchSort rp S)[j.1] + r < rp.perim
    · have hidx_eq : idx = (touchSort rp S)[j.1] + r := Nat.mod_eq_of_lt (by unfold segStart; omega)
      rw [hidx_eq] at hqeq
      have hqj : j.1 < q := by
        by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := List.pairwise_iff_getElem.mp hsorted q j.1 hq j.2 hlt; omega
      omega
    · have hidx_eq : idx = (touchSort rp S)[j.1] + r - rp.perim := by
        have hadd : segStart rp S j + r = ((touchSort rp S)[j.1] + r - rp.perim) + rp.perim := by
          unfold segStart; omega
        change (segStart rp S j + r) % rp.perim = _
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hidx_eq] at hqeq
      by_cases hq0 : q = 0
      · subst hq0; omega
      · have := List.pairwise_iff_getElem.mp hsorted 0 q (by omega) hq (by omega); omega

lemma sum_segLen_and_rectProd (rp : RectParams L) (S : Finset (OrbitAtom L))
    (hm1 : 1 ≤ (touchSort rp S).length) :
    (∑ j : Fin (touchSort rp S).length, segLen rp S j = rp.perim) ∧
    (∀ U : Config4D N L, rectArcMat rp U ((touchSort rp S)[0]'(by omega)) rp.perim =
      ((List.finRange (touchSort rp S).length).map fun j => rectArcMat rp U (segStart rp S j) (segLen rp S j)).prod) := by
  obtain ⟨_, hltP, hsorted⟩ := touchSort_props rp S
  let m := (touchSort rp S).length
  have h0k : ∀ k (hk : k < m), (touchSort rp S)[0]'(by omega) ≤ (touchSort rp S)[k] := fun k hk => by
    by_cases hk0 : k = 0; (simp [hk0])
    exact (List.pairwise_iff_getElem.mp hsorted 0 k (by omega) hk (by omega)).le
  have hstep : ∀ k (hk : k < m),
      (touchSort rp S)[k] ≤ if h : k + 1 < m then (touchSort rp S)[k + 1] else (touchSort rp S)[0]'(by omega) + rp.perim := fun k hk => by
    split_ifs with h
    · exact (List.pairwise_iff_getElem.mp hsorted k (k + 1) hk h (Nat.lt_succ_self _)).le
    · have hkp : (touchSort rp S)[k] < rp.perim := hltP ⟨k, hk⟩
      omega
  refine ⟨?_, fun U => ?_⟩
  · have htele : ∀ k (hk : k ≤ m),
        ∑ j ∈ Finset.range k, (if h : j < m then
            (if h1 : j + 1 < m then (touchSort rp S)[j + 1] else (touchSort rp S)[0]'(by omega) + rp.perim) -
              (touchSort rp S)[j] else 0) =
          (if h : k < m then (touchSort rp S)[k] else (touchSort rp S)[0]'(by omega) + rp.perim) - (touchSort rp S)[0]'(by omega) := fun k => by
      induction k with
      | zero => intro _; simp [show 0 < m by omega]
      | succ k ih =>
        intro hk; rw [Finset.sum_range_succ, ih (by omega)]
        have hlt1 : k < m := by omega
        have h0k' := h0k k hlt1; have hst' := hstep k hlt1
        simp only [hlt1, ↓reduceDIte]; omega
    have h1 := htele m le_rfl; simp only [lt_irrefl, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
    rw [← h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [dif_pos j.2]; rfl
  · have haux : ∀ k (hk : k ≤ m),
        rectArcMat rp U ((touchSort rp S)[0]'(by omega))
            ((if h : k < m then (touchSort rp S)[k] else (touchSort rp S)[0]'(by omega) + rp.perim) - (touchSort rp S)[0]'(by omega)) =
          (((List.finRange m).take k).map fun j => rectArcMat rp U (segStart rp S j) (segLen rp S j)).prod := fun k => by
      induction k with
      | zero => intro _; simp [show 0 < m by omega, rectArcMat]
      | succ k ih =>
        intro hk; have hlt : k < m := by omega
        have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ih (by omega)]
        have h0k' := h0k k hlt; have hst' := hstep k hlt; simp only [hlt, ↓reduceDIte]
        have hlen_eq : ((if h : k + 1 < m then (touchSort rp S)[k + 1] else (touchSort rp S)[0]'(by omega) + rp.perim) -
              (touchSort rp S)[0]'(by omega)) =
            ((touchSort rp S)[k] - (touchSort rp S)[0]'(by omega)) + segLen rp S ⟨k, hlt⟩ := by
          change _ = _ + ((if h : k + 1 < m then (touchSort rp S)[k + 1] else (touchSort rp S)[0]'(by omega) + rp.perim) - (touchSort rp S)[k])
          omega
        have hst_eq : (touchSort rp S)[0]'(by omega) + ((touchSort rp S)[k] - (touchSort rp S)[0]'(by omega)) = segStart rp S ⟨k, hlt⟩ := by
          change _ = (touchSort rp S)[k]; omega
        rw [hlen_eq, rectArcMat_add, hst_eq]
    have h1 := haux m le_rfl
    simp only [lt_irrefl, ↓reduceDIte, Nat.add_sub_cancel_left,
      List.take_of_length_le (show (List.finRange m).length ≤ m by simp)] at h1
    exact h1

lemma seg_cover_unique (rp : RectParams L) (S : Finset (OrbitAtom L))
    (hm1 : 1 ≤ (touchSort rp S).length) (k : Fin rp.perim) :
    ∃! p : Σ j : Fin (touchSort rp S).length, Fin (segLen rp S j),
      rectIdx rp (segStart rp S p.1 + p.2.1) = k := by
  obtain ⟨_, hltP, hsorted⟩ := touchSort_props rp S
  let m := (touchSort rp S).length
  have huniq : ∀ p₁ p₂ : Σ j : Fin m, Fin (segLen rp S j),
      rectIdx rp (segStart rp S p₁.1 + p₁.2.1) = rectIdx rp (segStart rp S p₂.1 + p₂.2.1) → p₁ = p₂ := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    have hbd : ∀ j : Fin m, ∀ r : Fin (segLen rp S j),
        (touchSort rp S)[0]'(by omega) ≤ segStart rp S j + r.1 ∧ segStart rp S j + r.1 < (touchSort rp S)[0]'(by omega) + rp.perim := fun j r => by
      have h0j : (touchSort rp S)[0]'(by omega) ≤ segStart rp S j := by
        by_cases hj0 : j.1 = 0; (simp [segStart, hj0])
        exact (List.pairwise_iff_getElem.mp hsorted 0 j.1 (by omega) j.2 (by omega)).le
      have hend : segEnd rp S j ≤ (touchSort rp S)[0]'(by omega) + rp.perim := by
        unfold segEnd; split_ifs with h
        · have hjp : (touchSort rp S)[j.1 + 1] < rp.perim := hltP ⟨j.1 + 1, h⟩; omega
        · exact le_rfl
      have hr2 := r.2; unfold segLen at hr2; omega
    have h1 := hbd j₁ r₁; have h2 := hbd j₂ r₂
    have heq_nat : segStart rp S j₁ + r₁.1 = segStart rp S j₂ + r₂.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact rectIdx_add_ne_of_lt rp (a := (touchSort rp S)[0]'(by omega))
          (i := segStart rp S j₁ + r₁.1 - (touchSort rp S)[0]'(by omega))
          (j := segStart rp S j₂ + r₂.1 - (touchSort rp S)[0]'(by omega)) (by omega) (by omega)
          (by rwa [show (touchSort rp S)[0]'(by omega) + (segStart rp S j₁ + r₁.1 - (touchSort rp S)[0]'(by omega)) = segStart rp S j₁ + r₁.1 by omega,
            show (touchSort rp S)[0]'(by omega) + (segStart rp S j₂ + r₂.1 - (touchSort rp S)[0]'(by omega)) = segStart rp S j₂ + r₂.1 by omega])
      · exact rectIdx_add_ne_of_lt rp (a := (touchSort rp S)[0]'(by omega))
          (i := segStart rp S j₂ + r₂.1 - (touchSort rp S)[0]'(by omega))
          (j := segStart rp S j₁ + r₁.1 - (touchSort rp S)[0]'(by omega)) (by omega) (by omega)
          (by rw [show (touchSort rp S)[0]'(by omega) + (segStart rp S j₂ + r₂.1 - (touchSort rp S)[0]'(by omega)) = segStart rp S j₂ + r₂.1 by omega,
            show (touchSort rp S)[0]'(by omega) + (segStart rp S j₁ + r₁.1 - (touchSort rp S)[0]'(by omega)) = segStart rp S j₁ + r₁.1 by omega]; exact heq.symm)
    have hj_eq : j₁ = j₂ := by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : segEnd rp S j₁ ≤ segStart rp S j₂ := by
          unfold segEnd segStart; rw [dif_pos (show j₁.1 + 1 < (touchSort rp S).length by omega)]
          rcases eq_or_lt_of_le (show j₁.1 + 1 ≤ j₂.1 by omega) with he | hl; (simp [he])
          exact (List.pairwise_iff_getElem.mp hsorted (j₁.1 + 1) j₂.1 (by omega) j₂.2 hl).le
        have hr1 := r₁.2; unfold segLen at hr1; omega
      · have hle : segEnd rp S j₂ ≤ segStart rp S j₁ := by
          unfold segEnd segStart; rw [dif_pos (show j₂.1 + 1 < (touchSort rp S).length by omega)]
          rcases eq_or_lt_of_le (show j₂.1 + 1 ≤ j₁.1 by omega) with he | hl; (simp [he])
          exact (List.pairwise_iff_getElem.mp hsorted (j₂.1 + 1) j₁.1 (by omega) j₁.2 hl).le
        have hr2 := r₂.2; unfold segLen at hr2; omega
    subst hj_eq; congr 1; exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Σ j : Fin m, Fin (segLen rp S j)) = Fintype.card (Fin rp.perim) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact (sum_segLen_and_rectProd (N := 1) rp S hm1).1
  have hbij := (Fintype.bijective_iff_injective_and_card (fun p : Σ j : Fin m, Fin (segLen rp S j) =>
    rectIdx rp (segStart rp S p.1 + p.2.1))).mpr ⟨huniq, hcard_eq⟩
  rcases hbij.2 k with ⟨p, hp⟩; exact ⟨p, hp, fun q hq => huniq q p (hq.trans hp.symm)⟩

lemma link_mem_polymerLinks_iff (rp : RectParams L) {S : Finset (OrbitAtom L)}
    (hSall : S ⊆ allOrbitAtoms L) (k : Fin rp.perim) :
    rectLinkAt rp k ∈ polymerLinks S ↔ rectLinkAt rp k ∈ plaqAtomLinks S ∨ onLoopAtom rp k ∈ S := by
  constructor
  · intro hk; rcases Finset.mem_biUnion.mp hk with ⟨a, haS, hea⟩
    cases a with
    | inl o_p => left; exact Finset.mem_biUnion.mpr ⟨Sum.inl o_p, Finset.mem_filter.mpr ⟨haS, rfl⟩, hea⟩
    | inr o_l =>
      right
      have ho : o_l ∈ allLinkOrbits L := by
        rcases Finset.mem_union.mp (hSall haS) with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
        · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
      rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
      have heq : Sum.inr (linkOrbit e₀) = onLoopAtom rp k := by
        rw [← linkOrbit_eq_of_mem hea, linkOrbit_rectLinkAt]; rfl
      rwa [← heq]
  · rintro (hp | hr)
    · exact plaqAtomLinks_subset_polymerLinks S hp
    · exact Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, hr, Finset.mem_singleton_self _⟩

lemma bareSegs_all_notIn (rp : RectParams L) {S : Finset (OrbitAtom L)}
    {j : Fin (touchSort rp S).length} (hj : j ∈ bareSegs rp S) {r : ℕ} (hr : r < segLen rp S j) :
    rectLinkAt rp (rectIdx rp (segStart rp S j + r)) ∉ polymerLinks S := fun hm => by
  have hge2_case : 2 ≤ segLen rp S j → False := fun hge2 => by
    by_cases hr0 : r = 0
    · subst hr0; rcases Finset.mem_biUnion.mp hm with ⟨a, haS, hea⟩
      exact seg_noTouch rp S j (r := 1) (by omega) (by omega) (by
        rw [← rectNextIdx_rectIdx]
        exact Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_biUnion.mpr ⟨_, hea, by
          simpa only [add_zero] using rectVertAt_next_mem_linkSites_rectLinkAt rp (rectIdx rp (segStart rp S j))⟩⟩)
    · rcases Finset.mem_biUnion.mp hm with ⟨a, haS, hea⟩
      exact seg_noTouch rp S j (by omega) hr
        (Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_biUnion.mpr ⟨_, hea, rectVertAt_mem_linkSites_rectLinkAt rp _⟩⟩)
  rcases (Finset.mem_filter.mp hj).2 with hge2 | hnot
  · exact hge2_case hge2
  · by_cases h2 : 2 ≤ segLen rp S j
    · exact hge2_case h2
    · have h1 := (segLen_bounds rp S j).2.1
      have hr0 : r = 0 := by omega
      subst hr0; simpa using hnot hm

lemma seg_partition_props (rp : RectParams L) {S : Finset (OrbitAtom L)}
    (hS : S ∈ SuperBox rp) (hm1 : 1 ≤ (touchSort rp S).length) :
    let K_rem := (Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ S
    let K_plaq := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S
    Disjoint (bareSegs rp S) (remSegs rp S) ∧ Disjoint (bareSegs rp S) (plaqSegs rp S) ∧
    Disjoint (remSegs rp S) (plaqSegs rp S) ∧
    (Finset.univ : Finset (Fin (touchSort rp S).length)) = bareSegs rp S ∪ remSegs rp S ∪ plaqSegs rp S ∧
    Function.Injective (fun j : Fin (touchSort rp S).length => rectIdx rp (segStart rp S j)) ∧
    K_rem = (remSegs rp S).image (fun j => rectIdx rp (segStart rp S j)) ∧
    K_plaq = (plaqSegs rp S).image (fun j => rectIdx rp (segStart rp S j)) ∧
    (∀ (U : Config4D N L) (κ : ℝ), bareLinksWeightE (Nf := Nf) rp S U κ =
      ∏ j ∈ bareSegs rp S, bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ) := by
  intro K_rem K_plaq
  have hSall := (mem_SuperBox.mp hS).1; have hSadm := (mem_SuperBox.mp hS).2.2.1
  have hdj_BR : Disjoint (bareSegs rp S) (remSegs rp S) := Finset.disjoint_left.mpr fun j hB hR => by
    rcases (Finset.mem_filter.mp hR).2 with ⟨h1, hrem⟩
    exact bareSegs_all_notIn rp hB (r := 0) (by omega) (by simpa using (link_mem_polymerLinks_iff rp hSall _).mpr (Or.inr hrem))
  have hdj_BP : Disjoint (bareSegs rp S) (plaqSegs rp S) := Finset.disjoint_left.mpr fun j hB hPl => by
    rcases (Finset.mem_filter.mp hPl).2 with ⟨h1, hpl⟩
    exact bareSegs_all_notIn rp hB (r := 0) (by omega) (by simpa using (link_mem_polymerLinks_iff rp hSall _).mpr (Or.inl hpl))
  have hdj_RP : Disjoint (remSegs rp S) (plaqSegs rp S) := Finset.disjoint_left.mpr fun j hR hPl =>
    hSadm.2 _ (Finset.mem_filter.mp hR).2.2 (Finset.mem_filter.mp hPl).2.2
  have hpart : (Finset.univ : Finset (Fin (touchSort rp S).length)) = bareSegs rp S ∪ remSegs rp S ∪ plaqSegs rp S := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, bareSegs, remSegs, plaqSegs, Finset.mem_filter, true_and, true_iff]
    by_cases h2 : 2 ≤ segLen rp S j
    · left; left; exact Or.inl h2
    · have h1 : segLen rp S j = 1 := by have := (segLen_bounds rp S j).2.1; omega
      by_cases hnot : rectLinkAt rp (rectIdx rp (segStart rp S j)) ∉ polymerLinks S
      · left; left; exact Or.inr hnot
      · push Not at hnot; rcases (link_mem_polymerLinks_iff rp hSall _).mp hnot with hp | hr
        · right; exact ⟨h1, hp⟩
        · left; right; exact ⟨h1, hr⟩
  have hinj : Function.Injective (fun j : Fin (touchSort rp S).length => rectIdx rp (segStart rp S j)) := fun j₁ j₂ h => by
    have h1 := (seg_cover_unique rp S hm1 (rectIdx rp (segStart rp S j₁))).unique
      (y₁ := ⟨j₁, ⟨0, (segLen_bounds rp S j₁).2.1⟩⟩) (y₂ := ⟨j₂, ⟨0, (segLen_bounds rp S j₂).2.1⟩⟩)
      (by simp) (by simpa using h.symm)
    exact congrArg Sigma.fst h1
  have hKrem : K_rem = (remSegs rp S).image (fun j => rectIdx rp (segStart rp S j)) := by
    ext k; simp only [K_rem, remSegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk; rcases (seg_cover_unique rp S hm1 k).exists with ⟨⟨j, r⟩, hjk⟩
      have hnotB : j ∉ bareSegs rp S := fun hB =>
        bareSegs_all_notIn rp hB r.2 (by rw [hjk]; exact (link_mem_polymerLinks_iff rp hSall k).mpr (Or.inr hk))
      have hlen1 : segLen rp S j = 1 := by
        have := (segLen_bounds rp S j).2.1; by_contra hne
        exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩)
      have hr0 : r.1 = 0 := by have := r.2; omega
      rw [hr0, add_zero] at hjk; exact ⟨j, ⟨hlen1, hjk ▸ hk⟩, hjk⟩
    · rintro ⟨j, ⟨_, hrem⟩, rfl⟩; exact hrem
  have hKplaq : K_plaq = (plaqSegs rp S).image (fun j => rectIdx rp (segStart rp S j)) := by
    ext k; simp only [K_plaq, plaqSegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk; rcases (seg_cover_unique rp S hm1 k).exists with ⟨⟨j, r⟩, hjk⟩
      have hnotB : j ∉ bareSegs rp S := fun hB =>
        bareSegs_all_notIn rp hB r.2 (by rw [hjk]; exact (link_mem_polymerLinks_iff rp hSall k).mpr (Or.inl hk))
      have hlen1 : segLen rp S j = 1 := by
        have := (segLen_bounds rp S j).2.1; by_contra hne
        exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩)
      have hr0 : r.1 = 0 := by have := r.2; omega
      rw [hr0, add_zero] at hjk; exact ⟨j, ⟨hlen1, hjk ▸ hk⟩, hjk⟩
    · rintro ⟨j, ⟨_, hpl⟩, rfl⟩; exact hpl
  refine ⟨hdj_BR, hdj_BP, hdj_RP, hpart, hinj, hKrem, hKplaq, fun U κ => ?_⟩
  unfold bareLinksWeightE bareArcE
  let emb : Fin (touchSort rp S).length → Finset (Fin rp.perim) := fun j =>
    (Finset.range (segLen rp S j)).image fun r => rectIdx rp (segStart rp S j + r)
  have hset : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks S) = (bareSegs rp S).biUnion emb := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, emb, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hk; rcases (seg_cover_unique rp S hm1 k).exists with ⟨⟨j, r⟩, hjk⟩
      have hjB : j ∈ bareSegs rp S := by
        by_cases h2 : 2 ≤ segLen rp S j; (exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
        have h1 : segLen rp S j = 1 := by have := (segLen_bounds rp S j).2.1; omega
        have hr0 : r.1 = 0 := by have := r.2; omega
        rw [hr0, add_zero] at hjk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hjk ▸ hk)⟩
      exact ⟨j, hjB, r.1, r.2, hjk⟩
    · rintro ⟨j, hjB, r, hr, rfl⟩; exact bareSegs_all_notIn rp hjB hr
  have hpw : Set.PairwiseDisjoint (bareSegs rp S : Set (Fin (touchSort rp S).length)) emb := fun j₁ _ j₂ _ hne =>
    Finset.disjoint_left.mpr fun k h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, h1e⟩; rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, h2e⟩
      have := (seg_cover_unique rp S hm1 k).unique
        (y₁ := ⟨j₁, ⟨r₁, Finset.mem_range.mp hr₁⟩⟩) (y₂ := ⟨j₂, ⟨r₂, Finset.mem_range.mp hr₂⟩⟩) h1e h2e
      exact hne (congrArg Sigma.fst this)
  rw [hset, Finset.prod_biUnion hpw]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_image fun r₁ hr₁ r₂ hr₂ heq => by
    have := (seg_cover_unique rp S hm1 (rectIdx rp (segStart rp S j + r₁))).unique
      (y₁ := ⟨j, ⟨r₁, Finset.mem_range.mp hr₁⟩⟩) (y₂ := ⟨j, ⟨r₂, Finset.mem_range.mp hr₂⟩⟩) rfl heq.symm
    exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp this).2)

/-- Per-segment bare-arc, remainder-link, and residual polymer factors for a color cycle `c`. -/
def segBareE (rp : RectParams L) (S : Finset (OrbitAtom L)) (hm1 : 1 ≤ (touchSort rp S).length)
    (c : Fin (touchSort rp S).length → Fin N) (κ : ℝ) (j : Fin (touchSort rp S).length) (U : Config4D N L) :
    EvenGrassmann (2 * nQ L Nf N) :=
  smulE (rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (c ⟨(j.1 + 1) % (touchSort rp S).length, Nat.mod_lt _ (by omega)⟩))
    (bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ)

def segRemE (rp : RectParams L) (S : Finset (OrbitAtom L)) (hm1 : 1 ≤ (touchSort rp S).length)
    (c : Fin (touchSort rp S).length → Fin N) (κ : ℝ) (j : Fin (touchSort rp S).length) (U : Config4D N L) :
    EvenGrassmann (2 * nQ L Nf N) :=
  smulE (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (c ⟨(j.1 + 1) % (touchSort rp S).length, Nat.mod_lt _ (by omega)⟩))
    (remLoopE (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ)

def segRestE (rp : RectParams L) (S : Finset (OrbitAtom L)) (hm1 : 1 ≤ (touchSort rp S).length)
    (c : Fin (touchSort rp S).length → Fin N) (β κ : ℝ) (U : Config4D N L) :
    EvenGrassmann (2 * nQ L Nf N) :=
  let K_plaq := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S
  smulE (∏ j ∈ plaqSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j)
      (c ⟨(j.1 + 1) % (touchSort rp S).length, Nat.mod_lt _ (by omega)⟩))
    ((∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
     (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)))

lemma seg_cont_and_fac_eq (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp)
    (hm1 : 1 ≤ (touchSort rp S).length) (c : Fin (touchSort rp S).length → Fin N) (β κ : ℝ) :
    let m := (touchSort rp S).length
    let cNext : Fin m → Fin N := fun j => c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    (∀ j ∈ bareSegs rp S, ∀ T, Continuous fun U => (segBareE (Nf := Nf) rp S hm1 c κ j U).1 T) ∧
    (∀ T, Continuous fun U => (segRestE (Nf := Nf) rp S hm1 c β κ U).1 T) ∧
    (∀ T, Continuous fun U : Config4D N L =>
      ((∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
        (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1) T) ∧
    gIntCfg N (fun U : Config4D N L =>
      (∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
        (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1) =
      (∏ j ∈ bareSegs rp S, gIntCfgE N (segBareE (Nf := Nf) rp S hm1 c κ j)).1 *
      ((∏ j ∈ remSegs rp S, gIntCfgE N (segRemE (Nf := Nf) rp S hm1 c κ j)).1 *
        (gIntCfgE N (segRestE (Nf := Nf) rp S hm1 c β κ)).1) := by
  intro m cNext
  obtain ⟨hdj_BR, hdj_BP, hdj_RP, hpart, hstart_inj, hK_rem_eq, _, hbare_prod⟩ := seg_partition_props (N := N) (Nf := Nf) rp hS hm1
  have hSall := (mem_SuperBox.mp hS).1; have hSadm := (mem_SuperBox.mp hS).2.2.1
  let K_rem := (Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ S
  let K_plaq := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S
  let bareSegE := segBareE (Nf := Nf) rp S hm1 c κ
  let remSegE := segRemE (Nf := Nf) rp S hm1 c κ
  let restE := segRestE (Nf := Nf) rp S hm1 c β κ
  have hpt : ∀ U : Config4D N L,
      (∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
        (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1 =
      ((∏ j ∈ bareSegs rp S, bareSegE j U) * (∏ j ∈ remSegs rp S, remSegE j U) * restE U).1 := fun U => by
    have hlen1_mat : ∀ j : Fin m, segLen rp S j = 1 →
        rectArcMat rp U (segStart rp S j) (segLen rp S j) = orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) := fun j h1 => by
      rw [h1, rectArcMat, rectArcMat, Matrix.one_mul, add_zero]
    have hprod_mat : (∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) =
        (∏ j ∈ bareSegs rp S, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) *
        (∏ j ∈ remSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j)) *
        (∏ j ∈ plaqSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j)) := by
      conv_lhs => rw [hpart, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdj_BP, hdj_RP⟩), Finset.prod_union hdj_BR]
      congr 1; congr 1
      · exact Finset.prod_congr rfl fun j hj => by rw [hlen1_mat j (Finset.mem_filter.mp hj).2.1]
      · exact Finset.prod_congr rfl fun j hj => by rw [hlen1_mat j (Finset.mem_filter.mp hj).2.1]
    have hrem_prod : (∏ k ∈ K_rem, remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
        ∏ j ∈ remSegs rp S, remLoopE (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ := by
      dsimp only [K_rem]; rw [hK_rem_eq, Finset.prod_image fun _ _ _ _ h => hstart_inj h]
    dsimp only [bareSegE, remSegE, segBareE, segRemE]
    rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul, smul_prod_even_val, smul_prod_even_val]
    simp only [restE, segRestE, smulE_val, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← mul_assoc]
    rw [hprod_mat, hbare_prod U κ]; unfold numWeightE; rw [hrem_prod]
    have hre : ((∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
        (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) *
        (∏ j ∈ remSegs rp S, remLoopE (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ)) *
        (∏ j ∈ bareSegs rp S, bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ) =
        (∏ j ∈ bareSegs rp S, bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ) *
        (∏ j ∈ remSegs rp S, remLoopE (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ) *
        ((∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
         (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ))) := by ring
    refine congrArg₂ (· • ·) (by ring) ?_
    change (((∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
        (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) *
        (∏ j ∈ remSegs rp S, remLoopE (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ)) *
        (∏ j ∈ bareSegs rp S, bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ)).1 = _
    rw [hre, EvenGrassmann.val_mul, EvenGrassmann.val_mul]
  let E_bare : Fin m → Finset (Link4D L) := fun j => (Finset.range (segLen rp S j)).image fun r => rectLinkAt rp (rectIdx rp (segStart rp S j + r))
  let E_rem : Fin m → Finset (Link4D L) := fun j => {rectLinkAt rp (rectIdx rp (segStart rp S j))}
  let E_rest : Finset (Link4D L) := polymerLinks (S \ onLoopAtoms rp) ∪ K_plaq.image (rectLinkAt rp)
  have hcont_bare : ∀ j ∈ bareSegs rp S, ∀ T, Continuous fun U => (bareSegE j U).1 T := fun j _ T => by
    change Continuous fun U => rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j) *
      (bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ).1 T
    exact (continuous_rectArcMat_entry rp _ _ (c j) (cNext j)).mul (continuous_bareArcE rp _ _ κ T)
  have hcont_rem : ∀ j ∈ remSegs rp S, ∀ T, Continuous fun U => (remSegE j U).1 T := fun j _ T => by
    change Continuous fun U => orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j) *
      ((gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp (rectIdx rp (segStart rp S j))) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ)) T -
        bareOppG (Nf := Nf) rp (rectIdx rp (segStart rp S j)) (U (rectLinkAt rp (rectIdx rp (segStart rp S j)))) κ T)
    exact (continuous_orientedLinkMat_entry _ (c j) (cNext j)).mul
      ((continuous_gExp_cfg (continuous_linkHoppingG_cfg _ κ) T).sub (continuous_bareOppG_cfg rp _ κ T))
  have hcont_rest : ∀ T, Continuous fun U => (restE U).1 T := fun T => by
    change Continuous fun U =>
      (∏ j ∈ plaqSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j)) *
      ((∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
        (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ))).1 T
    exact (continuous_finsetProd _ fun j _ => continuous_orientedLinkMat_entry _ (c j) (cNext j)).mul
      (continuous_mul_cfg (continuous_bulkWeightE (S \ onLoopAtoms rp) β κ)
        (continuous_prod_even_cfg K_plaq (fun k U => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ))
          fun k _ => continuous_gExp_cfg (continuous_linkHoppingG_cfg _ κ)) T)
  have hdep_bare : ∀ j ∈ bareSegs rp S, ∀ U V, (∀ e ∈ E_bare j, U e = V e) → bareSegE j U = bareSegE j V := fun j _ U V h => by
    apply EvenGrassmann.ext; dsimp only [bareSegE, segBareE, smulE_val]
    have hM := rectArcMat_linkDep rp (segStart rp S j) (segLen rp S j) fun r hr => h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr))
    have hE : bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) U κ = bareArcE (Nf := Nf) rp (segStart rp S j) (segLen rp S j) V κ :=
      Finset.prod_congr rfl fun r hr => by rw [h _ (Finset.mem_image_of_mem _ hr)]
    rw [hM, hE]
  have hdep_rem : ∀ j ∈ remSegs rp S, ∀ U V, (∀ e ∈ E_rem j, U e = V e) → remSegE j U = remSegE j V := fun j _ U V h => by
    apply EvenGrassmann.ext; dsimp only [remSegE, segRemE, smulE_val]
    have he := h _ (Finset.mem_singleton_self _)
    have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) =
        orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) := by
      unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at he; rw [he])
    rw [ho, he]
  have hdep_rest : ∀ U V, (∀ e ∈ E_rest, U e = V e) → restE U = restE V := fun U V h => by
    apply EvenGrassmann.ext; dsimp only [restE, segRestE, smulE_val]
    have hP1 : (∏ j ∈ plaqSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j)) =
        ∏ j ∈ plaqSegs rp S, orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j) :=
      Finset.prod_congr rfl fun j hj => by
        have hk : rectIdx rp (segStart rp S j) ∈ K_plaq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        have he := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) =
            orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) := by
          unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at he; rw [he])
        rw [ho]
    have hB1 := bulkWeightE_linkDep (Nf := Nf) (S \ onLoopAtoms rp) β κ fun e he => h e (Finset.mem_union_left _ he)
    have hG1 : (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) =
        ∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (V (rectLinkAt rp k)) κ) :=
      Finset.prod_congr rfl fun k hk => by rw [h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))]
    change _ • ((bulkWeightE (Nf := Nf) (S \ onLoopAtoms rp) U β κ) * _).1 =
      _ • ((bulkWeightE (Nf := Nf) (S \ onLoopAtoms rp) V β κ) * _).1
    rw [hP1, hB1, hG1]
  have hdj_bare : Set.PairwiseDisjoint (bareSegs rp S : Set (Fin m)) E_bare := fun j₁ _ j₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
      have := (seg_cover_unique rp S hm1 (rectIdx rp (segStart rp S j₁ + r₁))).unique
        (y₁ := ⟨j₁, ⟨r₁, Finset.mem_range.mp hr₁⟩⟩) (y₂ := ⟨j₂, ⟨r₂, Finset.mem_range.mp hr₂⟩⟩) rfl (rectLinkAt_injective rp heq)
      exact hne (congrArg Sigma.fst this)
  have hdj_rem : Set.PairwiseDisjoint (remSegs rp S : Set (Fin m)) E_rem := fun j₁ _ j₂ _ hne =>
    Finset.disjoint_singleton.mpr fun heq => hne (hstart_inj (rectLinkAt_injective rp heq))
  have hdj_B_RR : Disjoint ((bareSegs rp S).biUnion E_bare) ((remSegs rp S).biUnion E_rem ∪ E_rest) :=
    Finset.disjoint_left.mpr fun e he hm => by
      rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩; rcases Finset.mem_image.mp hej with ⟨r, hr, rfl⟩
      have hnotS := bareSegs_all_notIn rp hj (Finset.mem_range.mp hr)
      rcases Finset.mem_union.mp hm with hR | hE
      · rcases Finset.mem_biUnion.mp hR with ⟨j', hj', he'⟩
        exact hnotS (Finset.mem_singleton.mp he' ▸ (link_mem_polymerLinks_iff rp hSall _).mpr (Or.inr (Finset.mem_filter.mp hj').2.2))
      · rcases Finset.mem_union.mp hE with hOff | hPl
        · exact hnotS (Finset.biUnion_subset_biUnion_of_subset_left atomLinks Finset.sdiff_subset hOff)
        · rcases Finset.mem_image.mp hPl with ⟨k, hk, heq⟩
          exact hnotS (heq ▸ plaqAtomLinks_subset_polymerLinks S (Finset.mem_filter.mp hk).2)
  have hdj_R_rest : Disjoint ((remSegs rp S).biUnion E_rem) E_rest :=
    Finset.disjoint_left.mpr fun e he hm => by
      rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩; rw [Finset.mem_singleton.mp hej] at hm
      have hrem : onLoopAtom rp (rectIdx rp (segStart rp S j)) ∈ S := (Finset.mem_filter.mp hj).2.2
      rcases Finset.mem_union.mp hm with hOff | hPl
      · rcases Finset.mem_biUnion.mp hOff with ⟨a, ha, hea⟩; rcases Finset.mem_sdiff.mp ha with ⟨haS, haNotOn⟩
        cases a with
        | inl o_p => exact hSadm.2 _ hrem (Finset.mem_biUnion.mpr ⟨Sum.inl o_p, Finset.mem_filter.mpr ⟨haS, rfl⟩, hea⟩)
        | inr o_l =>
          have ho : o_l ∈ allLinkOrbits L := by
            rcases Finset.mem_union.mp (hSall haS) with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
            · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
          rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
          exact haNotOn (Finset.mem_image.mpr ⟨rectIdx rp (segStart rp S j), Finset.mem_univ _,
            by rw [← linkOrbit_eq_of_mem hea, linkOrbit_rectLinkAt]; rfl⟩)
      · rcases Finset.mem_image.mp hPl with ⟨k, hk, heq⟩
        exact hSadm.2 _ hrem (rectLinkAt_injective rp heq ▸ (Finset.mem_filter.mp hk).2)
  have hcont_B := continuous_prod_even_cfg (bareSegs rp S) bareSegE hcont_bare
  have hcont_R := continuous_prod_even_cfg (remSegs rp S) remSegE hcont_rem
  refine ⟨hcont_bare, hcont_rest, fun T => by simp_rw [hpt, EvenGrassmann.val_mul, mul_assoc]; exact continuous_mul_cfg hcont_B (continuous_mul_cfg hcont_R hcont_rest) T, ?_⟩
  simp_rw [hpt, EvenGrassmann.val_mul, mul_assoc]
  rw [gIntCfg_mul_of_disjoint_linkDeps (N := N) ((bareSegs rp S).biUnion E_bare)
    (fun U V h => congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
      (Finset.prod_congr rfl fun j hj => hdep_bare j hj U V fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)))
    (fun U V h => by
      have hR : (∏ j ∈ remSegs rp S, remSegE j U) = ∏ j ∈ remSegs rp S, remSegE j V :=
        Finset.prod_congr rfl fun j hj => hdep_rem j hj U V fun e he =>
          h e (Finset.disjoint_right.mp hdj_B_RR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)))
      have hE := hdep_rest U V fun e he => h e (Finset.disjoint_right.mp hdj_B_RR (Finset.mem_union_right _ he))
      rw [hR, hE])
    hcont_B (continuous_mul_cfg hcont_R hcont_rest),
    gIntCfg_mul_of_disjoint_linkDeps (N := N) ((remSegs rp S).biUnion E_rem)
    (fun U V h => congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
      (Finset.prod_congr rfl fun j hj => hdep_rem j hj U V fun e he => h e (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)))
    (fun U V h => congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
      (hdep_rest U V fun e he => h e (Finset.disjoint_right.mp hdj_R_rest he)))
    hcont_R hcont_rest]
  rw [← congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
      (gIntCfgE_prod_of_disjoint_linkDeps (bareSegs rp S) E_bare bareSegE hdep_bare hcont_bare hdj_bare),
    ← congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => x.1)
      (gIntCfgE_prod_of_disjoint_linkDeps (remSegs rp S) E_rem remSegE hdep_rem hcont_rem hdj_rem)]; rfl

end TouchSegPartition

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
