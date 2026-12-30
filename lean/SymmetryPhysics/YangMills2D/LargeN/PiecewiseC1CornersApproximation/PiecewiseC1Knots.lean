/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.PiecewiseC1Loop
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1PlaneGraph

/-!
# Sorted Knot Decomposition and Regular `C¹` Sub-Arcs for Generic Piecewise-`C¹` Loops

For EVERY `γ : GenericPiecewiseC1Loop` with `m = γ.numPieces ≥ 1` pieces and `K = γ.crossings.length ≥ 0`
transverse self-crossings (unifying simple `K = 0` and self-crossing `K ≥ 1` loops):
1. Forms the sorted list of all `M := m + 2 K` knots (the `m` corners `(k, 0)` plus the `2 K`
   interior crossing parameters) strictly ordered by `globalParam (k, t) = k + t ∈ [0, m)`.
2. Proves that every consecutive arc `[knot r, arcEnd r]` stays inside a SINGLE `C¹` piece
   `(knot r).1`, contains no knot in its open interior, and closes continuously to `knot (finNext r)`.
3. Constructs the `M` regular `C¹` sub-arcs `γ.arcOfIdx r : PiecewiseC1Arc` and maps each knot to
   its intrinsic vertex `γ.vertexOfKnot r : Fin m ⊕ Fin K`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-! ### 1. Sorted Corner-and-Crossing Knot List -/

/-- Number of smooth `C¹` sub-arcs `m + 2 K` (`≥ 1` unconditionally, for both `K = 0` and `K ≥ 1`). -/
abbrev numArcs : ℕ := γ.numPieces + 2 * γ.crossings.length

lemma numArcs_pos : 0 < γ.numArcs := by
  dsimp only [numArcs]; have := γ.numPieces_pos; omega

/-- Unsorted list of all `m` corner knots `(k, 0)` followed by all `2 K` crossing knots. -/
def allKnotsList : List (Fin γ.numPieces × ℝ) :=
  ((List.finRange γ.numPieces).map fun k => (k, (0 : ℝ))) ++ γ.crossingParams

lemma mem_allKnotsList_iff (p : Fin γ.numPieces × ℝ) :
    p ∈ γ.allKnotsList ↔ p.2 = 0 ∨ p ∈ γ.crossingParams := by
  unfold allKnotsList
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨k, rfl⟩ | hcr)
    · exact Or.inl rfl
    · exact Or.inr hcr
  · rintro (h0 | hcr)
    · exact Or.inl ⟨p.1, Prod.ext rfl h0.symm⟩
    · exact Or.inr hcr

lemma allKnotsList_mem_Ico {p : Fin γ.numPieces × ℝ} (hp : p ∈ γ.allKnotsList) :
    p.2 ∈ Set.Ico (0 : ℝ) 1 := by
  rcases (γ.mem_allKnotsList_iff p).mp hp with h0 | hcr
  · exact ⟨h0.symm.le, by rw [h0]; exact zero_lt_one⟩
  · have h := γ.crossingParams_mem_Ioo hcr; exact ⟨h.1.le, h.2⟩

lemma allKnotsList_length : γ.allKnotsList.length = γ.numArcs := by
  simp [allKnotsList, γ.crossingParams_length, numArcs]

lemma allKnotsList_nodup : γ.allKnotsList.Nodup := by
  unfold allKnotsList
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun _ _ h => congrArg Prod.fst h),
    γ.crossingParams_nodup, fun p hp₁ q hp₂ heq => ?_⟩
  subst heq
  rcases List.mem_map.mp hp₁ with ⟨k, -, hkeq⟩
  rw [← hkeq] at hp₂; exact (γ.crossingParams_mem_Ioo hp₂).1.ne' rfl

/-- All `m + 2 K` knots sorted in strictly increasing order of `globalParam`. -/
def sortedKnotsList : List (Fin γ.numPieces × ℝ) :=
  γ.allKnotsList.mergeSort (fun p q => decide (γ.globalParam p ≤ γ.globalParam q))

lemma sortedKnotsList_perm : γ.sortedKnotsList.Perm γ.allKnotsList :=
  List.mergeSort_perm _ _

lemma sortedKnotsList_length : γ.sortedKnotsList.length = γ.numArcs := by
  rw [γ.sortedKnotsList_perm.length_eq, γ.allKnotsList_length]

lemma sortedKnotsList_nodup : γ.sortedKnotsList.Nodup :=
  γ.sortedKnotsList_perm.nodup_iff.mpr γ.allKnotsList_nodup

lemma mem_sortedKnotsList_iff (p : Fin γ.numPieces × ℝ) :
    p ∈ γ.sortedKnotsList ↔ p ∈ γ.allKnotsList :=
  γ.sortedKnotsList_perm.mem_iff

lemma sortedKnotsList_pairwise_lt :
    γ.sortedKnotsList.Pairwise (fun p q => γ.globalParam p < γ.globalParam q) := by
  have hle : γ.sortedKnotsList.Pairwise (fun p q => γ.globalParam p ≤ γ.globalParam q) := by
    have hs := List.pairwise_mergeSort
      (le := fun p q => decide (γ.globalParam p ≤ γ.globalParam q))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        rcases le_total (γ.globalParam a) (γ.globalParam b) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      γ.allKnotsList
    exact hs.imp fun h => of_decide_eq_true h
  have hne : γ.sortedKnotsList.Pairwise (· ≠ ·) := γ.sortedKnotsList_nodup
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
    have h2 := List.pairwise_iff_getElem.mp hne i j hi hj hij
    refine lt_of_le_of_ne h1 fun heq => h2 ?_
    exact γ.globalParam_injOn_Ico
      (γ.allKnotsList_mem_Ico ((γ.mem_sortedKnotsList_iff _).mp (List.getElem_mem hi)))
      (γ.allKnotsList_mem_Ico ((γ.mem_sortedKnotsList_iff _).mp (List.getElem_mem hj))) heq

/-- The `r`-th sorted knot `(k, t)` (`r : Fin γ.numArcs`). -/
def knot (r : Fin γ.numArcs) : Fin γ.numPieces × ℝ :=
  γ.sortedKnotsList[r.1]'(by rw [γ.sortedKnotsList_length]; exact r.2)

lemma knot_mem_allKnotsList (r : Fin γ.numArcs) : γ.knot r ∈ γ.allKnotsList :=
  (γ.mem_sortedKnotsList_iff _).mp (List.getElem_mem _)

lemma knot_mem_Ico (r : Fin γ.numArcs) : (γ.knot r).2 ∈ Set.Ico (0 : ℝ) 1 :=
  γ.allKnotsList_mem_Ico (γ.knot_mem_allKnotsList r)

lemma knot_strictMono : StrictMono (fun r : Fin γ.numArcs => γ.globalParam (γ.knot r)) :=
  fun i j hij => List.pairwise_iff_getElem.mp γ.sortedKnotsList_pairwise_lt i.1 j.1 _ _ hij

lemma knot_injective : Function.Injective γ.knot :=
  fun _ _ h => γ.knot_strictMono.injective (congrArg γ.globalParam h)

/-- Index `r : Fin γ.numArcs` of any knot `p ∈ γ.allKnotsList`. -/
def knotIdx {p : Fin γ.numPieces × ℝ} (hp : p ∈ γ.allKnotsList) : Fin γ.numArcs :=
  have hmem : p ∈ γ.sortedKnotsList := (γ.mem_sortedKnotsList_iff p).mpr hp
  ⟨γ.sortedKnotsList.idxOf p, by
    rw [← γ.sortedKnotsList_length]; exact List.idxOf_lt_length_of_mem hmem⟩

lemma knot_knotIdx {p : Fin γ.numPieces × ℝ} (hp : p ∈ γ.allKnotsList) :
    γ.knot (γ.knotIdx hp) = p := by
  unfold knot knotIdx; exact List.getElem_idxOf _

lemma knotIdx_knot (r : Fin γ.numArcs) : γ.knotIdx (γ.knot_mem_allKnotsList r) = r :=
  γ.knot_injective (γ.knot_knotIdx _)

/-- Index of corner vertex `k : Fin γ.numPieces` in the sorted knot list. -/
def cornerKnotIdx (k : Fin γ.numPieces) : Fin γ.numArcs :=
  γ.knotIdx ((γ.mem_allKnotsList_iff (k, 0)).mpr (Or.inl rfl))

lemma knot_cornerKnotIdx (k : Fin γ.numPieces) : γ.knot (γ.cornerKnotIdx k) = (k, 0) :=
  γ.knot_knotIdx _

lemma cornerKnotIdx_zero : γ.cornerKnotIdx ⟨0, γ.numPieces_pos⟩ = ⟨0, γ.numArcs_pos⟩ := by
  apply Fin.ext
  by_contra hne
  have hpos : (⟨0, γ.numArcs_pos⟩ : Fin γ.numArcs) < γ.cornerKnotIdx ⟨0, γ.numPieces_pos⟩ :=
    Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
  have hlt := γ.knot_strictMono hpos
  dsimp only at hlt
  rw [γ.knot_cornerKnotIdx] at hlt
  have hgp0 : γ.globalParam (⟨0, γ.numPieces_pos⟩, (0 : ℝ)) = 0 := by unfold globalParam; simp
  have hnn : 0 ≤ γ.globalParam (γ.knot ⟨0, γ.numArcs_pos⟩) := by
    unfold globalParam; have := (γ.knot_mem_Ico ⟨0, γ.numArcs_pos⟩).1; positivity
  linarith only [hlt, hgp0, hnn]

/-! ### 2. Piece-Local Arc Endpoint `arcEnd` and Regular `C¹` Sub-Arcs `arcOfIdx` -/

/-- Endpoint `b ∈ (0, 1]` on piece `(γ.knot r).1` of the `r`-th smooth sub-arc. -/
def arcEnd (r : Fin γ.numArcs) : ℝ :=
  if h : r.1 + 1 < γ.numArcs then
    if (γ.knot ⟨r.1 + 1, h⟩).1 = (γ.knot r).1 then (γ.knot ⟨r.1 + 1, h⟩).2 else 1
  else 1

lemma knot_lt_arcEnd (r : Fin γ.numArcs) : (γ.knot r).2 < γ.arcEnd r := by
  unfold arcEnd; split_ifs with h1 h2
  · have hlt := γ.knot_strictMono (show r < ⟨r.1 + 1, h1⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r.1))
    dsimp only [globalParam] at hlt; rw [h2] at hlt; linarith only [hlt]
  · exact (γ.knot_mem_Ico r).2
  · exact (γ.knot_mem_Ico r).2

lemma arcEnd_le_one (r : Fin γ.numArcs) : γ.arcEnd r ≤ 1 := by
  unfold arcEnd; split_ifs with h1 h2
  · exact (γ.knot_mem_Ico ⟨r.1 + 1, h1⟩).2.le
  · exact le_rfl
  · exact le_rfl

/-- If `arcEnd r = 1`, then the cyclic next knot is the corner `(finNext (knot r).1, 0)`. -/
lemma knot_finNext_of_arcEnd_eq_one (r : Fin γ.numArcs) :
    (γ.arcEnd r < 1 → ∃ h : r.1 + 1 < γ.numArcs,
      finNext γ.numArcs_pos r = ⟨r.1 + 1, h⟩ ∧
      (γ.knot ⟨r.1 + 1, h⟩).1 = (γ.knot r).1 ∧
      (γ.knot ⟨r.1 + 1, h⟩).2 = γ.arcEnd r) ∧
    (γ.arcEnd r = 1 → γ.knot (finNext γ.numArcs_pos r) = (finNext γ.numPieces_pos (γ.knot r).1, 0)) := by
  have hnext_case : ∀ (r : Fin γ.numArcs),
      (∃ h : r.1 + 1 < γ.numArcs, (γ.knot ⟨r.1 + 1, h⟩).1 = (γ.knot r).1) ∨
      γ.knot (finNext γ.numArcs_pos r) = (finNext γ.numPieces_pos (γ.knot r).1, 0) := by
    intro r
    by_cases h1 : r.1 + 1 < γ.numArcs
    · by_cases h2 : (γ.knot ⟨r.1 + 1, h1⟩).1 = (γ.knot r).1
      · exact Or.inl ⟨h1, h2⟩
      · right
        have hfn : finNext γ.numArcs_pos r = ⟨r.1 + 1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
        rw [hfn]
        have hlt := γ.knot_strictMono (show r < ⟨r.1 + 1, h1⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r.1))
        have hk_lt : (γ.knot r).1.1 < (γ.knot ⟨r.1 + 1, h1⟩).1.1 := by
          by_contra hge; push Not at hge
          have hle : (γ.knot ⟨r.1 + 1, h1⟩).1.1 < (γ.knot r).1.1 :=
            lt_of_le_of_ne hge (fun h => h2 (Fin.ext h))
          have hcast : ((γ.knot ⟨r.1 + 1, h1⟩).1.1 : ℝ) + 1 ≤ ((γ.knot r).1.1 : ℝ) := by exact_mod_cast hle
          unfold globalParam at hlt
          linarith only [hlt, hcast, (γ.knot_mem_Ico ⟨r.1 + 1, h1⟩).2, (γ.knot_mem_Ico r).1]
        have hk_succ_lt : (γ.knot r).1.1 + 1 < γ.numPieces := lt_of_le_of_lt hk_lt (γ.knot ⟨r.1 + 1, h1⟩).1.2
        let k_next : Fin γ.numPieces := ⟨(γ.knot r).1.1 + 1, hk_succ_lt⟩
        have hk_next_eq : finNext γ.numPieces_pos (γ.knot r).1 = k_next :=
          Fin.ext (Nat.mod_eq_of_lt hk_succ_lt)
        rw [hk_next_eq]
        -- Since `(k_next, 0)` is a knot with `globalParam r < globalParam (k_next, 0) ≤ globalParam (r+1)`:
        let r_cn := γ.cornerKnotIdx k_next
        have hr_lt : r < r_cn := γ.knot_strictMono.lt_iff_lt.mp (by
          rw [γ.knot_cornerKnotIdx]; unfold globalParam
          have : ((k_next.1 : ℕ) : ℝ) = ((γ.knot r).1.1 : ℝ) + 1 := by simp [k_next]
          linarith only [this, (γ.knot_mem_Ico r).2])
        have hr_le : r_cn ≤ ⟨r.1 + 1, h1⟩ := γ.knot_strictMono.le_iff_le.mp (by
          rw [γ.knot_cornerKnotIdx]; unfold globalParam
          have : ((k_next.1 : ℕ) : ℝ) ≤ ((γ.knot ⟨r.1 + 1, h1⟩).1.1 : ℝ) := by exact_mod_cast hk_lt
          linarith only [this, (γ.knot_mem_Ico ⟨r.1 + 1, h1⟩).1])
        have heq_idx : ⟨r.1 + 1, h1⟩ = r_cn := Fin.ext (by
          have h1' : r.1 < r_cn.1 := Fin.lt_def.mp hr_lt
          have h2' : r_cn.1 ≤ r.1 + 1 := Fin.le_def.mp hr_le
          dsimp only; omega)
        rw [heq_idx, γ.knot_cornerKnotIdx]
    · right
      have hr_last : r.1 + 1 = γ.numArcs := by have := r.2; omega
      have hfn : finNext γ.numArcs_pos r = ⟨0, γ.numArcs_pos⟩ := Fin.ext (by simp [finNext, hr_last])
      rw [hfn, ← γ.cornerKnotIdx_zero, γ.knot_cornerKnotIdx]
      congr 1; symm
      have hk_last : (γ.knot r).1.1 + 1 = γ.numPieces := by
        by_contra hne
        have hlt_m : (γ.knot r).1.1 + 1 < γ.numPieces := by have := (γ.knot r).1.2; omega
        let k_next : Fin γ.numPieces := ⟨(γ.knot r).1.1 + 1, hlt_m⟩
        have hgt : r < γ.cornerKnotIdx k_next := γ.knot_strictMono.lt_iff_lt.mp (by
          rw [γ.knot_cornerKnotIdx]; unfold globalParam
          have : ((k_next.1 : ℕ) : ℝ) = ((γ.knot r).1.1 : ℝ) + 1 := by simp [k_next]
          linarith only [this, (γ.knot_mem_Ico r).2])
        have : r.1 < (γ.cornerKnotIdx k_next).1 := hgt
        have := (γ.cornerKnotIdx k_next).2
        omega
      exact Fin.ext (by simp [finNext, hk_last])
  constructor
  · intro hlt1
    unfold arcEnd at hlt1 ⊢
    split_ifs at hlt1 with h1 h2
    · exact ⟨h1, Fin.ext (Nat.mod_eq_of_lt h1), h2, by simp [h1, h2]⟩
    · exact absurd hlt1 (lt_irrefl 1)
    · exact absurd hlt1 (lt_irrefl 1)
  · intro heq1
    rcases hnext_case r with ⟨h1, h2⟩ | hcor
    · exfalso; unfold arcEnd at heq1; simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at heq1
      exact (γ.knot_mem_Ico ⟨r.1 + 1, h1⟩).2.ne heq1
    · exact hcor

lemma arcEnd_pos_eq (r : Fin γ.numArcs) :
    γ.piecePos (γ.knot r).1 (γ.arcEnd r) =
      γ.piecePos (γ.knot (finNext γ.numArcs_pos r)).1 (γ.knot (finNext γ.numArcs_pos r)).2 := by
  rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
  · rw [heq1, (γ.knot_finNext_of_arcEnd_eq_one r).2 heq1, γ.piece_join]
  · obtain ⟨h1, hfn, hk, ht⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 hlt1
    rw [hfn, hk, ht]

/-- No knot lies strictly inside the open sub-arc `((γ.knot r).2, γ.arcEnd r)` on piece `(γ.knot r).1`. -/
lemma no_knot_in_open_arc (r : Fin γ.numArcs) {t : ℝ}
    (ht : t ∈ Set.Ioo (γ.knot r).2 (γ.arcEnd r)) :
    ((γ.knot r).1, t) ∉ γ.allKnotsList := by
  intro hmem
  let q := γ.knotIdx hmem
  have hkq : γ.knot q = ((γ.knot r).1, t) := γ.knot_knotIdx hmem
  have hr_lt_q : r < q := γ.knot_strictMono.lt_iff_lt.mp (by
    rw [hkq]; unfold globalParam; linarith only [ht.1])
  by_cases h1 : r.1 + 1 < γ.numArcs
  · have hq_ge : (⟨r.1 + 1, h1⟩ : Fin γ.numArcs) ≤ q := Fin.le_def.mpr (Nat.succ_le_of_lt hr_lt_q)
    have hgp_le := γ.knot_strictMono.monotone hq_ge
    rw [hkq] at hgp_le; unfold globalParam at hgp_le
    by_cases h2 : (γ.knot ⟨r.1 + 1, h1⟩).1 = (γ.knot r).1
    · have hae : γ.arcEnd r = (γ.knot ⟨r.1 + 1, h1⟩).2 := by unfold arcEnd; simp [h1, h2]
      rw [h2] at hgp_le; linarith only [ht.2, hae, hgp_le]
    · have hae : γ.arcEnd r = 1 := by unfold arcEnd; simp [h1, h2]
      have hcor := (γ.knot_finNext_of_arcEnd_eq_one r).2 hae
      have hfn : finNext γ.numArcs_pos r = ⟨r.1 + 1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
      rw [hfn] at hcor; rw [hcor] at hgp_le
      have hk_lt : (γ.knot r).1.1 < (finNext γ.numPieces_pos (γ.knot r).1).1 := by
        have hlt := γ.knot_strictMono (show r < ⟨r.1 + 1, h1⟩ from Fin.lt_def.mpr (Nat.lt_succ_self r.1))
        dsimp only at hlt; rw [hcor] at hlt; unfold globalParam at hlt
        by_contra hle; push Not at hle
        have : ((finNext γ.numPieces_pos (γ.knot r).1).1 : ℝ) ≤ ((γ.knot r).1.1 : ℝ) := by exact_mod_cast hle
        linarith only [hlt, this, (γ.knot_mem_Ico r).1]
      have hcast : ((γ.knot r).1.1 : ℝ) + 1 ≤ ((finNext γ.numPieces_pos (γ.knot r).1).1 : ℝ) := by
        exact_mod_cast hk_lt
      linarith only [hgp_le, hcast, ht.2, hae]
  · have : r.1 < q.1 := hr_lt_q; have := q.2; omega

/-- Smooth `C¹` sub-arc `γ.arcOfIdx r : PiecewiseC1Arc` traversing `[(γ.knot r).2, γ.arcEnd r]`
on piece `(γ.knot r).1`. -/
def arcOfIdx (r : Fin γ.numArcs) : PiecewiseC1Arc where
  pos s := γ.piecePos (γ.knot r).1 ((γ.knot r).2 + s * (γ.arcEnd r - (γ.knot r).2))
  vel s :=
    let L := γ.arcEnd r - (γ.knot r).2
    let v := γ.pieceVel (γ.knot r).1 ((γ.knot r).2 + s * L)
    (L * v.1, L * v.2)
  hasDeriv s hs := by
    set L := γ.arcEnd r - (γ.knot r).2
    have hL_pos : 0 < L := sub_pos.mpr (γ.knot_lt_arcEnd r)
    have hmem : (γ.knot r).2 + s * L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith only [(γ.knot_mem_Ico r).1, hs.1, hL_pos],
       by have := γ.arcEnd_le_one r; nlinarith only [hs.2, hL_pos, this]⟩
    have hlin : HasDerivAt (fun x : ℝ => (γ.knot r).2 + x * L) L s := by
      simpa [one_mul] using ((hasDerivAt_id s).mul_const L).const_add (γ.knot r).2
    have hd := γ.piece_hasDeriv (γ.knot r).1 _ hmem
    have h1 := (HasDerivAt.comp s hd.1 hlin).congr_deriv (mul_comm _ _)
    have h2 := (HasDerivAt.comp s hd.2 hlin).congr_deriv (mul_comm _ _)
    exact ⟨by simpa only [Function.comp_def] using h1,
           by simpa only [Function.comp_def] using h2⟩
  cont_vel := by
    set L := γ.arcEnd r - (γ.knot r).2
    have hL_pos : 0 < L := sub_pos.mpr (γ.knot_lt_arcEnd r)
    have hmaps : Set.MapsTo (fun s : ℝ => (γ.knot r).2 + s * L) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun s hs => ⟨by nlinarith only [(γ.knot_mem_Ico r).1, hs.1, hL_pos],
                   by have := γ.arcEnd_le_one r; nlinarith only [hs.2, hL_pos, this]⟩
    have hcomp : ContinuousOn (fun s => γ.pieceVel (γ.knot r).1 ((γ.knot r).2 + s * L)) (Set.Icc 0 1) :=
      (γ.piece_contVel (γ.knot r).1).comp (by fun_prop) hmaps
    exact (continuousOn_const.mul (continuous_fst.comp_continuousOn hcomp)).prodMk
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hcomp))
  vel_ne_zero s hs h0 := by
    set L := γ.arcEnd r - (γ.knot r).2
    have hL_pos : 0 < L := sub_pos.mpr (γ.knot_lt_arcEnd r)
    have hmem : (γ.knot r).2 + s * L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith only [(γ.knot_mem_Ico r).1, hs.1, hL_pos],
       by have := γ.arcEnd_le_one r; nlinarith only [hs.2, hL_pos, this]⟩
    apply γ.piece_vel_ne_zero (γ.knot r).1 _ hmem
    exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hL_pos.ne')
      ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hL_pos.ne')
  injOn_Ioo s₁ hs₁ s₂ hs₂ heq := by
    by_contra hne
    set L := γ.arcEnd r - (γ.knot r).2
    have hL_pos : 0 < L := sub_pos.mpr (γ.knot_lt_arcEnd r)
    set t₁ := (γ.knot r).2 + s₁ * L; set t₂ := (γ.knot r).2 + s₂ * L
    have ht₁ : t₁ ∈ Set.Ioo (γ.knot r).2 (γ.arcEnd r) :=
      ⟨by dsimp only [t₁]; nlinarith only [hs₁.1, hL_pos], by dsimp only [t₁]; nlinarith only [hs₁.2, hL_pos]⟩
    have ht₂ : t₂ ∈ Set.Ioo (γ.knot r).2 (γ.arcEnd r) :=
      ⟨by dsimp only [t₂]; nlinarith only [hs₂.1, hL_pos], by dsimp only [t₂]; nlinarith only [hs₂.2, hL_pos]⟩
    have ht_ne : t₁ ≠ t₂ := fun h => hne (mul_right_cancel₀ hL_pos.ne' (add_left_cancel h))
    have h1_ico : 0 ≤ t₁ ∧ t₁ < 1 := ⟨(γ.knot_mem_Ico r).1.trans ht₁.1.le, ht₁.2.trans_le (γ.arcEnd_le_one r)⟩
    have h2_ico : 0 ≤ t₂ ∧ t₂ < 1 := ⟨(γ.knot_mem_Ico r).1.trans ht₂.1.le, ht₂.2.trans_le (γ.arcEnd_le_one r)⟩
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hc := γ.selfIntersections_complete h1_ico.1 h1_ico.2 h2_ico.1 h2_ico.2 (by linarith only [hlt]) heq
      exact γ.no_knot_in_open_arc r ht₁ ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inl rfl⟩)))
    · have hc := γ.selfIntersections_complete h2_ico.1 h2_ico.2 h1_ico.1 h1_ico.2 (by linarith only [hgt]) heq.symm
      exact γ.no_knot_in_open_arc r ht₁ ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inr rfl⟩)))

/-! ### 3. Intrinsic Vertex Map `vertexOfKnot : Fin γ.numArcs → Fin m ⊕ Fin K` -/

/-- Intrinsic vertex type of `γ.toPlaneGraph`: `m` corners `Sum.inl k` plus `K` crossings `Sum.inr v`. -/
abbrev GraphVertex : Type := Fin γ.numPieces ⊕ Fin γ.crossings.length

/-- Intrinsic edge type of `γ.toPlaneGraph`: `m + 2 K` smooth `C¹` sub-arcs. -/
abbrev GraphEdge : Type := Fin γ.numArcs

private lemma exists_crossingIdx_of_ne_zero (r : Fin γ.numArcs) (h0 : (γ.knot r).2 ≠ 0) :
    ∃ v : Fin γ.crossings.length,
      γ.knot r = (γ.crossings[v.1]'v.2).1 ∨ γ.knot r = (γ.crossings[v.1]'v.2).2 := by
  have hcr : γ.knot r ∈ γ.crossingParams :=
    ((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList r)).resolve_left h0
  rcases (γ.mem_crossingParams_iff _).mp hcr with ⟨c, hc, h12⟩
  obtain ⟨v, hv, hveq⟩ := List.getElem_of_mem hc
  exact ⟨⟨v, hv⟩, hveq.symm ▸ h12⟩

/-- Maps each sorted knot `r : Fin γ.numArcs` to its corner (`Sum.inl k`) or crossing (`Sum.inr v`). -/
def vertexOfKnot (r : Fin γ.numArcs) : γ.GraphVertex :=
  if h0 : (γ.knot r).2 = 0 then
    Sum.inl (γ.knot r).1
  else
    Sum.inr (Classical.choose (γ.exists_crossingIdx_of_ne_zero r h0))

/-- Euclidean position of each vertex of `γ.toPlaneGraph`. -/
def graphVertexPos : γ.GraphVertex → ℝ × ℝ
  | Sum.inl k => γ.corner k
  | Sum.inr v => γ.piecePos (γ.crossings[v.1]'v.2).1.1 (γ.crossings[v.1]'v.2).1.2

lemma vertexOfKnot_corner (k : Fin γ.numPieces) :
    γ.vertexOfKnot (γ.cornerKnotIdx k) = Sum.inl k := by
  unfold vertexOfKnot
  have h : (γ.knot (γ.cornerKnotIdx k)).2 = 0 := by rw [γ.knot_cornerKnotIdx]
  rw [dif_pos h, γ.knot_cornerKnotIdx]

lemma vertexOfKnot_crossing_spec {r : Fin γ.numArcs} {v : Fin γ.crossings.length}
    (h : γ.vertexOfKnot r = Sum.inr v) :
    γ.knot r = (γ.crossings[v.1]'v.2).1 ∨ γ.knot r = (γ.crossings[v.1]'v.2).2 := by
  unfold vertexOfKnot at h
  by_cases h0 : (γ.knot r).2 = 0
  · rw [dif_pos h0] at h; cases h
  · rw [dif_neg h0] at h; cases h
    exact Classical.choose_spec (γ.exists_crossingIdx_of_ne_zero r h0)

lemma vertexOfKnot_eq_inr_of_mem {r : Fin γ.numArcs} {v : Fin γ.crossings.length}
    (h : γ.knot r = (γ.crossings[v.1]'v.2).1 ∨ γ.knot r = (γ.crossings[v.1]'v.2).2) :
    γ.vertexOfKnot r = Sum.inr v := by
  have hsp := γ.crossings_spec _ (List.getElem_mem v.2)
  have h0 : (γ.knot r).2 ≠ 0 := by
    rcases h with h1 | h2
    · rw [h1]; linarith only [hsp.1]
    · rw [h2]; linarith only [hsp.2.2.1]
  unfold vertexOfKnot; rw [dif_neg h0]; congr 1
  set w := Classical.choose (γ.exists_crossingIdx_of_ne_zero r h0)
  have hw := Classical.choose_spec (γ.exists_crossingIdx_of_ne_zero r h0)
  have hc_eq : γ.crossings[w.1]'w.2 = γ.crossings[v.1]'v.2 := by
    rcases hw with hw1 | hw2 <;> rcases h with hv1 | hv2
    · exact γ.crossings_fst_inj (List.getElem_mem w.2) (List.getElem_mem v.2) (hw1.symm.trans hv1)
    · exact absurd (hw1.symm.trans hv2) (γ.crossings_fst_ne_snd (List.getElem_mem w.2) (List.getElem_mem v.2))
    · exact absurd (hv1.symm.trans hw2) (γ.crossings_fst_ne_snd (List.getElem_mem v.2) (List.getElem_mem w.2))
    · exact γ.crossings_snd_inj (List.getElem_mem w.2) (List.getElem_mem v.2) (hw2.symm.trans hv2)
  exact List.nodup_iff_injective_getElem.mp γ.crossings_nodup hc_eq

lemma graphVertexPos_vertexOfKnot (r : Fin γ.numArcs) :
    γ.graphVertexPos (γ.vertexOfKnot r) = γ.piecePos (γ.knot r).1 (γ.knot r).2 := by
  unfold vertexOfKnot; split_ifs with h0
  · unfold graphVertexPos corner; rw [h0]
  · set w := Classical.choose (γ.exists_crossingIdx_of_ne_zero r h0)
    have hw := Classical.choose_spec (γ.exists_crossingIdx_of_ne_zero r h0)
    unfold graphVertexPos
    rcases hw with h1 | h2
    · rw [h1]
    · rw [h2]; exact (γ.crossings_spec _ (List.getElem_mem w.2)).2.2.2.2.2.1

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
