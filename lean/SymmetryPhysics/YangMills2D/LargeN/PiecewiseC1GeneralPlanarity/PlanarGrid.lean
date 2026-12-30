/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.PlanarGridBase

/-!
# Family 3: Automatic Euler Formula, Face Count, and Positive Cell Areas for `m × n` Planar Grids

Derives automatically from `gridGraph hm hn dx dy hdx hdy` (`PlanarGridBase.lean`):
1. Exact face classification (`gridDartFaceLabel`, `gridCellFace`, `gridOuterFace`) and face count
   `Nat.card (gridGraph ...).Face = m * n + 1` (`gridGraph_card_face`);
2. Automatic Euler sphere formula `(m + 1)(n + 1) - (m(n + 1) + (m + 1)n) + (m n + 1) = 2`;
3. Exact per-cell Green's-theorem signed area `faceSignedArea (gridCellFace i j) = dx i * dy j > 0`
   (`gridGraph_cell_faceSignedArea`), packaging `gridPlanarMap : PlanarPiecewiseC1Map`.

**Scope note:** Because boundary vertices of an `m × n` grid have odd degree `3` whenever `m ≥ 2`
or `n ≥ 2`, the `m × n` grid is formalized as a purely geometric plane graph
(`EmbeddedPiecewiseC1Graph`), not a single Eulerian immersed loop.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

private lemma cycleOfList_eq_of_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (idx : ℕ) (hi : idx < L.length) {x y : α} (hx : L[idx]'hi = x)
    (hy : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = y) :
    cycleOfList L x = y := by
  rw [← hx, cycleOfList_getElem hnd idx hi, hy]

private lemma grid_σ_of_cycle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    {d₁ d₂ : GridEdge m n × Bool}
    (hccw : (gridFiber m n ((gridGraph hm hn dx dy hdx hdy).dartVertex d₂)).Nodup →
      cycleOfList (gridFiber m n ((gridGraph hm hn dx dy hdx hdy).dartVertex d₂)) d₂ = d₁) :
    (gridGraph hm hn dx dy hdx hdy).σ d₁ = d₂ := by
  let G := gridGraph hm hn dx dy hdx hdy
  have hnd : (gridFiber m n (G.dartVertex d₂)).Nodup := by
    rw [← gridGraph_fiberList hm hn dx dy hdx hdy]; exact G.fiberList_nodup _
  rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]
  change d₁ = cycleOfList (G.fiberList (G.dartVertex d₂)) d₂
  rw [gridGraph_fiberList hm hn dx dy hdx hdy]
  exact (hccw hnd).symm

/-- Exact closed-form face-boundary permutation `φ` of the `m × n` grid on all bounded cell darts
(each cell `(i, j) : Fin m × Fin n` is a counterclockwise 4-cycle). -/
lemma gridGraph_φ_cell {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) :
    let G := gridGraph hm hn dx dy hdx hdy
    G.φ (Sum.inl (i, ⟨j.1, by omega⟩), true) = (Sum.inr (⟨i.1 + 1, by omega⟩, j), true) ∧
    G.φ (Sum.inr (⟨i.1 + 1, by omega⟩, j), true) = (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false) ∧
    G.φ (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false) = (Sum.inr (⟨i.1, by omega⟩, j), false) ∧
    G.φ (Sum.inr (⟨i.1, by omega⟩, j), false) = (Sum.inl (i, ⟨j.1, by omega⟩), true) := by
  intro G
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
    have hv : G.dartVertex (Sum.inr (⟨i.1 + 1, by omega⟩, j), true) = (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) := rfl
    have hpos_i : 0 < i.1 + 1 := by omega
    have hlt_j : j.1 < n := j.isLt
    rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
    by_cases hj0 : 0 < j.1 <;> by_cases hi1 : i.1 + 1 < m <;>
      simp only [hj0, hi1, hlt_j, hpos_i, ↓reduceDIte, Nat.add_sub_cancel,
        List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
    · exact cycleOfList_eq_of_getElem hnd 2 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
  · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
    have hv : G.dartVertex (Sum.inl (i, ⟨j.1 + 1, by omega⟩), false) = (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) := rfl
    have hpos_i : 0 < i.1 + 1 := by omega
    have hpos_j : 0 < j.1 + 1 := by omega
    rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < n <;>
      simp only [hpos_j, hi1, hj1, hpos_i, ↓reduceDIte, Nat.add_sub_cancel,
        List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
    · exact cycleOfList_eq_of_getElem hnd 3 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 2 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 2 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
  · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
    have hv : G.dartVertex (Sum.inr (⟨i.1, by omega⟩, j), false) = (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) := rfl
    have hpos_j : 0 < j.1 + 1 := by omega
    have hlt_i : i.1 < m := i.isLt
    rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
    by_cases hj1 : j.1 + 1 < n <;> by_cases hi0 : 0 < i.1 <;>
      simp only [hpos_j, hlt_i, hj1, hi0, ↓reduceDIte, Nat.add_sub_cancel,
        List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
  · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
    have hv : G.dartVertex (Sum.inl (i, ⟨j.1, by omega⟩), true) = (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) := rfl
    have hlt_i : i.1 < m := i.isLt
    have hlt_j : j.1 < n := j.isLt
    rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
    by_cases hj0 : 0 < j.1 <;> by_cases hi0 : 0 < i.1 <;>
      simp only [hj0, hlt_i, hlt_j, hi0, ↓reduceDIte,
        List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
    · exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
    · exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])

/-- Exact closed-form face-boundary permutation `φ` of the `m × n` grid on all outer-boundary darts
(forming one clockwise `(2m + 2n)`-cycle). -/
lemma gridGraph_φ_outer {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    let G := gridGraph hm hn dx dy hdx hdy
    (∀ i : Fin m, G.φ (Sum.inl (i, ⟨0, Nat.succ_pos n⟩), false) =
      if h : 0 < i.1 then (Sum.inl (⟨i.1 - 1, by omega⟩, ⟨0, Nat.succ_pos n⟩), false)
      else (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true)) ∧
    (∀ j : Fin n, G.φ (Sum.inr (⟨0, Nat.succ_pos m⟩, j), true) =
      if h : j.1 + 1 < n then (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨j.1 + 1, h⟩), true)
      else (Sum.inl (⟨0, hm⟩, ⟨n, Nat.lt_succ_self n⟩), true)) ∧
    (∀ i : Fin m, G.φ (Sum.inl (i, ⟨n, Nat.lt_succ_self n⟩), true) =
      if h : i.1 + 1 < m then (Sum.inl (⟨i.1 + 1, h⟩, ⟨n, Nat.lt_succ_self n⟩), true)
      else (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨n - 1, by omega⟩), false)) ∧
    (∀ j : Fin n, G.φ (Sum.inr (⟨m, Nat.lt_succ_self m⟩, j), false) =
      if h : 0 < j.1 then (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨j.1 - 1, by omega⟩), false)
      else (Sum.inl (⟨m - 1, by omega⟩, ⟨0, Nat.succ_pos n⟩), false)) := by
  intro G
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    split_ifs with h
    · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inl (⟨i.1 - 1, by omega⟩, ⟨0, Nat.succ_pos n⟩), false) =
          (⟨i.1, by omega⟩, ⟨0, Nat.succ_pos n⟩) :=
        Prod.ext (Fin.ext (by simp only [G, EmbeddedPiecewiseC1Graph.dartVertex, gridGraph,
          Bool.false_eq_true, ↓reduceIte]; omega)) rfl
      have hlt : i.1 < m := i.isLt
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [lt_irrefl, hlt, hn0, h, ↓reduceDIte, List.nil_append, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 2 (by simp) (by simp) (by simp [G])
    · have hi_eq : i = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
      refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true) =
          (⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩) := rfl
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [lt_irrefl, hm0, hn0, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
  · intro j
    split_ifs with h
    · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨j.1 + 1, h⟩), true) =
          (⟨0, Nat.succ_pos m⟩, ⟨j.1 + 1, by omega⟩) := rfl
      have hpos : 0 < j.1 + 1 := by omega
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [hpos, hm0, h, lt_irrefl, ↓reduceDIte, Nat.add_sub_cancel, List.nil_append,
        List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 2 (by simp) (by simp) (by simp [G])
    · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj_eq]
      refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inl (⟨0, hm⟩, ⟨n, Nat.lt_succ_self n⟩), true) =
          (⟨0, Nat.succ_pos m⟩, ⟨n, Nat.lt_succ_self n⟩) := rfl
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [hm0, hn0, lt_irrefl, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
  · intro i
    split_ifs with h
    · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inl (⟨i.1 + 1, h⟩, ⟨n, Nat.lt_succ_self n⟩), true) =
          (⟨i.1 + 1, by omega⟩, ⟨n, Nat.lt_succ_self n⟩) := rfl
      have hpos : 0 < i.1 + 1 := by omega
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [hn0, h, lt_irrefl, hpos, ↓reduceDIte, Nat.add_sub_cancel, List.nil_append,
        List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
      refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨n - 1, by omega⟩), false) =
          (⟨m, Nat.lt_succ_self m⟩, ⟨n, Nat.lt_succ_self n⟩) :=
        Prod.ext rfl (Fin.ext (by simp only [G, EmbeddedPiecewiseC1Graph.dartVertex, gridGraph,
          Bool.false_eq_true, ↓reduceIte]; omega))
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [hm0, hn0, lt_irrefl, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
  · intro j
    split_ifs with h
    · refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨j.1 - 1, by omega⟩), false) =
          (⟨m, Nat.lt_succ_self m⟩, ⟨j.1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by simp only [G, EmbeddedPiecewiseC1Graph.dartVertex, gridGraph,
          Bool.false_eq_true, ↓reduceIte]; omega))
      have hlt : j.1 < n := j.isLt
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [h, hlt, hm0, lt_irrefl, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 0 (by simp) (by simp) (by simp [G])
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      rw [hj_eq]
      refine grid_σ_of_cycle hm hn dx dy hdx hdy fun hnd => ?_
      have hv : G.dartVertex (Sum.inl (⟨m - 1, by omega⟩, ⟨0, Nat.succ_pos n⟩), false) =
          (⟨m, Nat.lt_succ_self m⟩, ⟨0, Nat.succ_pos n⟩) :=
        Prod.ext (Fin.ext (by simp only [G, EmbeddedPiecewiseC1Graph.dartVertex, gridGraph,
          Bool.false_eq_true, ↓reduceIte]; omega)) rfl
      rw [hv] at hnd ⊢; unfold gridFiber at hnd ⊢
      simp only [hm0, hn0, lt_irrefl, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at hnd ⊢
      exact cycleOfList_eq_of_getElem hnd 1 (by simp) (by simp) (by simp [G])

/-- Face label mapping each dart to its bounded cell `(i, j) : Fin m × Fin n` (`Sum.inl`) or the
unique outer face (`Sum.inr ()`). -/
def gridDartFaceLabel (m n : ℕ) : GridEdge m n × Bool → (Fin m × Fin n) ⊕ Unit
  | (Sum.inl (i, j), true) =>
    if h : j.1 < n then Sum.inl (i, ⟨j.1, h⟩) else Sum.inr ()
  | (Sum.inl (i, j), false) =>
    if h : 0 < j.1 then Sum.inl (i, ⟨j.1 - 1, by omega⟩) else Sum.inr ()
  | (Sum.inr (i, j), true) =>
    if h : 0 < i.1 then Sum.inl (⟨i.1 - 1, by omega⟩, j) else Sum.inr ()
  | (Sum.inr (i, j), false) =>
    if h : i.1 < m then Sum.inl (⟨i.1, h⟩, j) else Sum.inr ()

/-- Bounded cell face corresponding to cell `(i, j) : Fin m × Fin n`. -/
def gridCellFace {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) : (gridGraph hm hn dx dy hdx hdy).Face :=
  permOrbitMk (gridGraph hm hn dx dy hdx hdy).φ (Sum.inl (i, ⟨j.1, by omega⟩), true)

/-- Outer unbounded face of the `m × n` grid. -/
def gridOuterFace {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    (gridGraph hm hn dx dy hdx hdy).Face :=
  permOrbitMk (gridGraph hm hn dx dy hdx hdy).φ (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true)

private lemma gridGraph_cell_reaches_anchor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (ci : Fin m) (cj : Fin n) (d : GridEdge m n × Bool)
    (hd : gridDartFaceLabel m n d = Sum.inl (ci, cj)) :
    permReach (gridGraph hm hn dx dy hdx hdy).φ d (Sum.inl (ci, ⟨cj.1, by omega⟩), true) := by
  let G := gridGraph hm hn dx dy hdx hdy
  obtain ⟨hc1, hc2, hc3, hc4⟩ := gridGraph_φ_cell hm hn dx dy hdx hdy ci cj
  have hstep : ∀ d₁ d₂, G.φ d₁ = d₂ → permReach G.φ d₁ d₂ := fun d₁ d₂ h => ⟨1, by simpa using h⟩
  rcases d with ⟨e, b⟩
  cases e with
  | inl p =>
    rcases p with ⟨i, j⟩
    cases b
    · by_cases hpos : 0 < j.1
      · simp only [gridDartFaceLabel, hpos, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hd
        have hi : i = ci := hd.1
        have hjval : j.1 - 1 = cj.1 := congrArg Fin.val hd.2
        have hj : j = ⟨cj.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hp : (Sum.inl (i, j) : GridEdge m n) = Sum.inl (ci, ⟨cj.1 + 1, by omega⟩) :=
          congrArg Sum.inl (Prod.ext hi hj)
        rw [hp]
        exact permReach_trans G.φ (hstep _ _ hc3) (hstep _ _ hc4)
      · simp [gridDartFaceLabel, hpos] at hd
    · by_cases hlt : j.1 < n
      · simp only [gridDartFaceLabel, hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hd
        have hi : i = ci := hd.1
        have hjval : j.1 = cj.1 := congrArg Fin.val hd.2
        have hj : j = ⟨cj.1, by omega⟩ := Fin.ext hjval
        have hp : (Sum.inl (i, j) : GridEdge m n) = Sum.inl (ci, ⟨cj.1, by omega⟩) :=
          congrArg Sum.inl (Prod.ext hi hj)
        rw [hp]; exact ⟨0, rfl⟩
      · simp [gridDartFaceLabel, hlt] at hd
  | inr p =>
    rcases p with ⟨i, j⟩
    cases b
    · by_cases hlt : i.1 < m
      · simp only [gridDartFaceLabel, hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hd
        have hival : i.1 = ci.1 := congrArg Fin.val hd.1
        have hi : i = ⟨ci.1, by omega⟩ := Fin.ext hival
        have hj : j = cj := hd.2
        have hp : (Sum.inr (i, j) : GridEdge m n) = Sum.inr (⟨ci.1, by omega⟩, cj) :=
          congrArg Sum.inr (Prod.ext hi hj)
        rw [hp]; exact hstep _ _ hc4
      · simp [gridDartFaceLabel, hlt] at hd
    · by_cases hpos : 0 < i.1
      · simp only [gridDartFaceLabel, hpos, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hd
        have hival : i.1 - 1 = ci.1 := congrArg Fin.val hd.1
        have hi : i = ⟨ci.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj : j = cj := hd.2
        have hp : (Sum.inr (i, j) : GridEdge m n) = Sum.inr (⟨ci.1 + 1, by omega⟩, cj) :=
          congrArg Sum.inr (Prod.ext hi hj)
        rw [hp]
        exact permReach_trans G.φ (hstep _ _ hc2)
          (permReach_trans G.φ (hstep _ _ hc3) (hstep _ _ hc4))
      · simp [gridDartFaceLabel, hpos] at hd

private lemma gridGraph_outer_reaches_anchor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    let G := gridGraph hm hn dx dy hdx hdy
    let anchor : GridEdge m n × Bool := (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true)
    ∀ d : GridEdge m n × Bool, gridDartFaceLabel m n d = Sum.inr () →
      permReach G.φ d anchor := by
  intro G anchor
  obtain ⟨hbot, hleft, htop, hright⟩ := gridGraph_φ_outer hm hn dx dy hdx hdy
  have hstep : ∀ d₁ d₂, G.φ d₁ = d₂ → permReach G.φ d₁ d₂ := fun d₁ d₂ h => ⟨1, by simpa using h⟩
  have hbot_reach : ∀ (a : ℕ) (ha : a < m),
      permReach G.φ (Sum.inl (⟨a, ha⟩, ⟨0, Nat.succ_pos n⟩), false) anchor := fun a => by
    induction a with
    | zero => intro ha; exact hstep _ _ (by simpa [anchor] using hbot ⟨0, ha⟩)
    | succ a ih =>
      intro ha
      have h1 : G.φ (Sum.inl (⟨a + 1, ha⟩, ⟨0, Nat.succ_pos n⟩), false) =
          (Sum.inl (⟨a, by omega⟩, ⟨0, Nat.succ_pos n⟩), false) := by simpa using hbot ⟨a + 1, ha⟩
      exact permReach_trans G.φ (hstep _ _ h1) (ih (by omega))
  have hright_reach : ∀ (b : ℕ) (hb : b < n),
      permReach G.φ (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨b, hb⟩), false) anchor := fun b => by
    induction b with
    | zero =>
      intro hb
      have h1 : G.φ (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨0, hb⟩), false) =
          (Sum.inl (⟨m - 1, by omega⟩, ⟨0, Nat.succ_pos n⟩), false) := by simpa using hright ⟨0, hb⟩
      exact permReach_trans G.φ (hstep _ _ h1) (hbot_reach (m - 1) (by omega))
    | succ b ih =>
      intro hb
      have h1 : G.φ (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨b + 1, hb⟩), false) =
          (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨b, by omega⟩), false) := by simpa using hright ⟨b + 1, hb⟩
      exact permReach_trans G.φ (hstep _ _ h1) (ih (by omega))
  have htop_reach : ∀ (r : ℕ) (hr : r < m),
      permReach G.φ (Sum.inl (⟨m - 1 - r, by omega⟩, ⟨n, Nat.lt_succ_self n⟩), true) anchor := fun r => by
    induction r with
    | zero =>
      intro hr
      have h1 : G.φ (Sum.inl (⟨m - 1, by omega⟩, ⟨n, Nat.lt_succ_self n⟩), true) =
          (Sum.inr (⟨m, Nat.lt_succ_self m⟩, ⟨n - 1, by omega⟩), false) := by
        simpa [show ¬(m - 1 + 1 < m) by omega] using htop ⟨m - 1, by omega⟩
      exact permReach_trans G.φ (hstep _ _ h1) (hright_reach (n - 1) (by omega))
    | succ r ih =>
      intro hr
      have h1 : G.φ (Sum.inl (⟨m - 1 - (r + 1), by omega⟩, ⟨n, Nat.lt_succ_self n⟩), true) =
          (Sum.inl (⟨m - 1 - r, by omega⟩, ⟨n, Nat.lt_succ_self n⟩), true) := by
        have hlt : m - 1 - (r + 1) + 1 < m := by omega
        have heq : (⟨m - 1 - (r + 1) + 1, hlt⟩ : Fin m) = ⟨m - 1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [hlt, heq] using htop ⟨m - 1 - (r + 1), by omega⟩
      exact permReach_trans G.φ (hstep _ _ h1) (ih (by omega))
  have hleft_reach : ∀ (r : ℕ) (hr : r < n),
      permReach G.φ (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨n - 1 - r, by omega⟩), true) anchor := fun r => by
    induction r with
    | zero =>
      intro hr
      have h1 : G.φ (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨n - 1, by omega⟩), true) =
          (Sum.inl (⟨0, hm⟩, ⟨n, Nat.lt_succ_self n⟩), true) := by
        simpa [show ¬(n - 1 + 1 < n) by omega] using hleft ⟨n - 1, by omega⟩
      have h0 : (⟨0, hm⟩ : Fin m) = ⟨m - 1 - (m - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0] at h1
      exact permReach_trans G.φ (hstep _ _ h1) (htop_reach (m - 1) (by omega))
    | succ r ih =>
      intro hr
      have h1 : G.φ (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨n - 1 - (r + 1), by omega⟩), true) =
          (Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨n - 1 - r, by omega⟩), true) := by
        have hlt : n - 1 - (r + 1) + 1 < n := by omega
        have heq : (⟨n - 1 - (r + 1) + 1, hlt⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [hlt, heq] using hleft ⟨n - 1 - (r + 1), by omega⟩
      exact permReach_trans G.φ (hstep _ _ h1) (ih (by omega))
  intro ⟨e, b⟩ hlab
  cases e with
  | inl p =>
    rcases p with ⟨i, j⟩
    cases b
    · by_cases hpos : 0 < j.1
      · simp [gridDartFaceLabel, hpos] at hlab
      · have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
        rw [hj0]; exact hbot_reach i.1 i.isLt
    · by_cases hlt : j.1 < n
      · simp [gridDartFaceLabel, hlt] at hlab
      · have hjn : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
        have hi : i = ⟨m - 1 - (m - 1 - i.1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjn, hi]; exact htop_reach (m - 1 - i.1) (by omega)
  | inr p =>
    rcases p with ⟨i, j⟩
    cases b
    · by_cases hlt : i.1 < m
      · simp [gridDartFaceLabel, hlt] at hlab
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [him]; exact hright_reach j.1 j.isLt
    · by_cases hpos : 0 < i.1
      · simp [gridDartFaceLabel, hpos] at hlab
      · have hi0 : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext (by dsimp only; omega)
        have hj : j = ⟨n - 1 - (n - 1 - j.1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi0, hj]; exact hleft_reach (n - 1 - j.1) (by omega)

lemma gridGraph_card_face {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    Nat.card (gridGraph hm hn dx dy hdx hdy).Face = m * n + 1 := by
  let G := gridGraph hm hn dx dy hdx hdy
  obtain ⟨hbot, hleft, htop, hright⟩ := gridGraph_φ_outer hm hn dx dy hdx hdy
  rw [natCard_permOrbit_of_label G.φ (gridDartFaceLabel m n)
    (fun s => by
      cases s with
      | inl p => exact ⟨(Sum.inl (p.1, ⟨p.2.1, by omega⟩), true), by simp [gridDartFaceLabel, p.2.isLt]⟩
      | inr _ => exact ⟨(Sum.inr (⟨0, Nat.succ_pos m⟩, ⟨0, hn⟩), true), by simp [gridDartFaceLabel]⟩)
    (fun ⟨e, b⟩ => by
      cases e with
      | inl p =>
        rcases p with ⟨i, j⟩
        cases b
        · by_cases hpos : 0 < j.1
          · have hj : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj, (gridGraph_φ_cell hm hn dx dy hdx hdy i ⟨j.1 - 1, by omega⟩).2.2.1]
            simp [gridDartFaceLabel, i.isLt]
          · have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
            rw [hj0, hbot i]; split_ifs <;> simp [gridDartFaceLabel]
        · by_cases hlt : j.1 < n
          · rw [(gridGraph_φ_cell hm hn dx dy hdx hdy i ⟨j.1, hlt⟩).1]
            simp [gridDartFaceLabel, hlt]
          · have hjn : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
            rw [hjn, htop i]; split_ifs <;> simp [gridDartFaceLabel]
      | inr p =>
        rcases p with ⟨i, j⟩
        cases b
        · by_cases hlt : i.1 < m
          · rw [(gridGraph_φ_cell hm hn dx dy hdx hdy ⟨i.1, hlt⟩ j).2.2.2]
            simp [gridDartFaceLabel, hlt, j.isLt]
          · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
            rw [him, hright j]; split_ifs <;> simp [gridDartFaceLabel]
        · by_cases hpos : 0 < i.1
          · have hi : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi, (gridGraph_φ_cell hm hn dx dy hdx hdy ⟨i.1 - 1, by omega⟩ j).2.1]
            simp [gridDartFaceLabel]
          · have hi0 : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext (by dsimp only; omega)
            rw [hi0, hleft j]; split_ifs <;> simp [gridDartFaceLabel])
    (fun d₁ d₂ hlab => by
      cases h : gridDartFaceLabel m n d₁ with
      | inr _ =>
        have h1 := gridGraph_outer_reaches_anchor hm hn dx dy hdx hdy d₁ h
        have h2 := gridGraph_outer_reaches_anchor hm hn dx dy hdx hdy d₂ (hlab.symm.trans h)
        exact permReach_trans G.φ h1 (permReach_symm G.φ h2)
      | inl cell =>
        have h1 := gridGraph_cell_reaches_anchor hm hn dx dy hdx hdy cell.1 cell.2 d₁ h
        have h2 := gridGraph_cell_reaches_anchor hm hn dx dy hdx hdy cell.1 cell.2 d₂ (hlab.symm.trans h)
        exact permReach_trans G.φ h1 (permReach_symm G.φ h2))]
  simp

lemma gridGraph_cell_faceSignedArea {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (i : Fin m) (j : Fin n) :
    (gridGraph hm hn dx dy hdx hdy).faceSignedArea (gridCellFace hm hn dx dy hdx hdy i j) =
      dx i * dy j := by
  let G := gridGraph hm hn dx dy hdx hdy
  let d₀ : GridEdge m n × Bool := (Sum.inl (i, ⟨j.1, by omega⟩), true)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := gridGraph_φ_cell hm hn dx dy hdx hdy i j
  have hper : permPeriod G.φ d₀ = 4 := by
    have h4 : 0 < 4 ∧ (G.φ ^ 4) d₀ = d₀ := by
      refine ⟨by norm_num, ?_⟩
      change G.φ (G.φ (G.φ (G.φ d₀))) = d₀
      rw [hc1, hc2, hc3, hc4]
    have hle : permPeriod G.φ d₀ ≤ 4 := @Nat.find_min' _ (Classical.decPred _) _ 4 h4
    have hpos := permPeriod_pos G.φ d₀
    by_contra hne
    have hlt : permPeriod G.φ d₀ < 4 := lt_of_le_of_ne hle hne
    have hfix := pow_permPeriod G.φ d₀
    interval_cases (permPeriod G.φ d₀)
    · change G.φ d₀ = d₀ at hfix; rw [hc1] at hfix; dsimp only [d₀] at hfix; cases hfix
    · change G.φ (G.φ d₀) = d₀ at hfix; rw [hc1, hc2] at hfix; exact Bool.noConfusion (congrArg Prod.snd hfix)
    · change G.φ (G.φ (G.φ d₀)) = d₀ at hfix; rw [hc1, hc2, hc3] at hfix; dsimp only [d₀] at hfix; cases hfix
  rw [gridCellFace, G.faceSignedArea_eq_signedArea_orbitList d₀]
  unfold permOrbitList EmbeddedPiecewiseC1Graph.signedArea
  rw [hper]
  change ([d₀, G.φ d₀, G.φ (G.φ d₀), G.φ (G.φ (G.φ d₀))].map G.dartGreenIntegral).sum = dx i * dy j
  rw [hc1, hc2, hc3]
  simp only [d₀, G, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EmbeddedPiecewiseC1Graph.dartGreenIntegral, EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte,
    Bool.false_eq_true, arcGreenIntegral_reverse, gridGraph, arcGreenIntegral_horizSegArc,
    arcGreenIntegral_vertSegArc, gridCoord_succ]
  ring

/-- **Family 3 Automatic Planar Map (`∀ m, n ≥ 1`, arbitrary `dx, dy > 0`):**
proves automatically `(m + 1)(n + 1) - (m(n + 1) + (m + 1)n) + (m n + 1) = 2` and strict
positivity `dx i * dy j > 0` on every bounded cell face. -/
def gridPlanarMap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (dx : Fin m → ℝ) (dy : Fin n → ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) :
    PlanarPiecewiseC1Map (GridVertex m n) (GridEdge m n) where
  toEmbeddedPiecewiseC1Graph := gridGraph hm hn dx dy hdx hdy
  euler_planar := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      gridGraph_card_face hm hn dx dy hdx hdy]
    push_cast; ring
  outerFace := gridOuterFace hm hn dx dy hdx hdy
  boundedFace_area_pos := by
    intro f hf
    let G := gridGraph hm hn dx dy hdx hdy
    obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ f
    cases h : gridDartFaceLabel m n d with
    | inr _ =>
      exfalso; apply hf
      rw [gridOuterFace, permOrbitMk_eq_iff]
      exact gridGraph_outer_reaches_anchor hm hn dx dy hdx hdy d h
    | inl cell =>
      have hreach := gridGraph_cell_reaches_anchor hm hn dx dy hdx hdy cell.1 cell.2 d h
      have hfeq : permOrbitMk G.φ d = gridCellFace hm hn dx dy hdx hdy cell.1 cell.2 :=
        (permOrbitMk_eq_iff G.φ).mpr hreach
      rw [hfeq, gridGraph_cell_faceSignedArea hm hn dx dy hdx hdy cell.1 cell.2]
      exact mul_pos (hdx cell.1) (hdy cell.2)

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
