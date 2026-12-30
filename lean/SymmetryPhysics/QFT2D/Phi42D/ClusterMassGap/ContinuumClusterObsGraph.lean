/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsSetup

/-!
# Observable-Block Graph Integral Identification

Defines the per-assignment term `obsTermSum` arising from expanding `treeExpect` on an arbitrary
disjoint block family `V` with smeared-product observables `obsBlockW`, and identifies it via
`obsTermSum_eq_graphIntegral` with the exact Wick-graph integral bounded by
`abs_integral_mul_wick_graph_sum_le`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Per-Assignment Term `obsTermSum` and Graph Identification -/

/-- Endpoint site selected by an edge-site map `edgeSites` at incidence slot `s = (e, side)`. -/
def edgeSiteOf {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)} {V : Finset (Finset (ℤ × ℤ))}
    {B₀ : Finset (ℤ × ℤ)}
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (s : ↥(V.erase B₀) × Bool) : ↥(unionUnitSquares M Λ₀) :=
  if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2

/-- Vertex type for an observable-block Wick graph: observable vertices `inl ⟨u, r⟩` and
bulk Faà-di-Bruno vertices `inr ⟨u, Δ, v⟩`. -/
abbrev ObsGraphVert {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length) :=
  (Σ u : ↥V, Fin (nObs u)) ⊕ (Σ u : ↥V, Σ Δ : ↥u.1, Fin (P u Δ).nVert)

/-- Square assigned to each vertex in `ObsGraphVert`. -/
def obsVertSq {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length) :
    ObsGraphVert p nObs sqAssign hit P → ℤ × ℤ
  | Sum.inl ⟨u, r⟩ =>
      if h : ∃ a, hit u a = some r then (sqAssign u h.choose).1 else (obsSq u ⟨r, h⟩).1
  | Sum.inr ⟨_, Δ, _⟩ => Δ.1

/-- Block `u : ↥V` containing a vertex of `ObsGraphVert`. -/
def obsVertBlock {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length) :
    ObsGraphVert p nObs sqAssign hit P → ↥V
  | Sum.inl ⟨u, _⟩ => u
  | Sum.inr ⟨u, _, _⟩ => u

/-- Vertex in `ObsGraphVert` hit by a block-slot pair `ia = ⟨u, a⟩`. -/
def obsSlotVertOf {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (ia : Σ u : ↥V, Fin (treeIncSlots V B₀ p u).length) : ObsGraphVert p nObs sqAssign hit P :=
  match h : hit ia.1 ia.2 with
  | some r => Sum.inl ⟨ia.1, r⟩
  | none =>
      let Δ := sqAssign ia.1 ia.2
      let k := bulkSlotPos (sqAssign ia.1) (hit ia.1) Δ ia.2 ⟨h, rfl⟩
      Sum.inr ⟨ia.1, Δ, (P ia.1 Δ).assign k⟩

/-- Vertex in `ObsGraphVert` hit by tree-incidence slot `s = (e, side)`. -/
def obsSlotVert {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (s : ↥(V.erase B₀) × Bool) : ObsGraphVert p nObs sqAssign hit P :=
  obsSlotVertOf p nObs sqAssign hit P ((treeSlotEquiv V B₀ p).symm s)

theorem obsSlotVertOf_bulkSlot {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (u : ↥V) (Δ : ↥u.1) (k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length) :
    obsSlotVertOf p nObs sqAssign hit P ⟨u, (bulkSlotList (sqAssign u) (hit u) Δ).get k⟩ =
      Sum.inr ⟨u, Δ, (P u Δ).assign k⟩ := by
  set a := (bulkSlotList (sqAssign u) (hit u) Δ).get k
  have ha := (mem_bulkSlotList_iff (sqAssign u) (hit u) Δ a).mp (List.get_mem _ k)
  unfold obsSlotVertOf; dsimp only
  split
  · rename_i r hr; rw [ha.1] at hr; cases hr
  · rename_i hnone
    have haux : ∀ (Δ' : ↥u.1) (hΔ : Δ' = Δ) (hpos : hit u a = none ∧ sqAssign u a = Δ'),
        (⟨Δ', (P u Δ').assign (bulkSlotPos (sqAssign u) (hit u) Δ' a hpos)⟩ :
          Σ Δ : ↥u.1, Fin (P u Δ).nVert) = ⟨Δ, (P u Δ).assign k⟩ := by
      intro Δ' hΔ; subst hΔ; intro hpos
      rw [bulkSlotPos_get (sqAssign u) (hit u) Δ' k]
    congr 1; exact Sigma.ext rfl (heq_of_eq (haux (sqAssign u a) ha.2 ⟨hnone, rfl⟩))

theorem obsVertBlock_slotVert {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (s : ↥(V.erase B₀) × Bool) :
    obsVertBlock p nObs sqAssign hit P (obsSlotVert p nObs sqAssign hit P s) =
      ((treeSlotEquiv V B₀ p).symm s).1 := by
  unfold obsSlotVert obsSlotVertOf; dsimp only
  split <;> rfl

theorem obsVertSq_slotVert {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (nObs : ↥V → ℕ)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (hhit : ∀ u, HitAssignValid (hit u))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (s : ↥(V.erase B₀) × Bool) :
    obsVertSq p nObs sqAssign hit obsSq P (obsSlotVert p nObs sqAssign hit P s) =
      (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 := by
  unfold obsSlotVert obsSlotVertOf; dsimp only
  split
  · rename_i r h
    dsimp only [obsVertSq]
    have hex : ∃ a, hit ((treeSlotEquiv V B₀ p).symm s).1 a = some r := ⟨_, h⟩
    rw [dif_pos hex]
    have hch : hex.choose = ((treeSlotEquiv V B₀ p).symm s).2 :=
      hhit _ _ _ r hex.choose_spec h
    rw [hch]
  · rfl

/-- Per-assignment term in the expansion of `treeExpect` for observable block weights `obsBlockW`. -/
def obsTermSum (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V)
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → Bool) : ℝ :=
  ∑ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
    if ∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
      (∏ e : ↥(V.erase B₀),
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (edgeSites e).1.1 (edgeSites e).2.1) *
      ∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
        ((∏ u : ↥V, ∏ r : Fin (nObs u),
          if h : ∃ a, hit u a = some r then
            ((M : ℝ)⁻¹) ^ 2 * fs u r (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get h.choose))
          else
            ∑ x : ↥(unionUnitSquares M Λ₀),
              if sqOf M x.1 = (obsSq u ⟨r, h⟩).1 then
                (((M : ℝ)⁻¹) ^ 2 * fs u r x) * wickPoly 1 (C x x) (φ x)
              else 0) *
        (∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
          ∑ x : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 = Δ.1 ∧
                ∀ k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length,
                  (P u Δ).assign k = v →
                  edgeSiteOf edgeSites
                    ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) (hit u) Δ).get k)) = x then
              ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v)) *
              (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
                (shiftHPow ((P u Δ).deg v) (b u Δ v))) *
              wickPoly (shiftWickDeg ((P u Δ).deg v) (b u Δ v)) (C x x) (φ x)
            else 0))
        ∂gaussianMeasureOfCov C hC
    else 0

/-- **Graph Integral Identification (`obsTermSum_eq_graphIntegral`):**
rewrites `obsTermSum` into the exact Wick-graph integral form required by
`abs_integral_mul_wick_graph_sum_le`. -/
theorem obsTermSum_eq_graphIntegral {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)}
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V)
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (hhit : ∀ u, HitAssignValid (hit u))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → Bool)
    {nV nE : ℕ}
    (eV : Fin nV ≃ ObsGraphVert p nObs sqAssign hit P)
    (eE : Fin nE ≃ ↥(V.erase B₀)) :
    let sqV : Fin nV → ℤ × ℤ := fun w => obsVertSq p nObs sqAssign hit obsSq P (eV w)
    let uE : Fin nE → Fin nV := fun e => eV.symm (obsSlotVert p nObs sqAssign hit P (eE e, true))
    let wE : Fin nE → Fin nV := fun e => eV.symm (obsSlotVert p nObs sqAssign hit P (eE e, false))
    let locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ := fun w x =>
      match eV w with
      | Sum.inl ⟨u, r⟩ => fs u r x
      | Sum.inr ⟨u, Δ, v⟩ =>
          (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
            (shiftHPow ((P u Δ).deg v) (b u Δ v))
    let wdegOf : Fin nV → ℕ := fun w =>
      match eV w with
      | Sum.inl ⟨u, r⟩ => if ∃ a, hit u a = some r then 0 else 1
      | Sum.inr ⟨u, Δ, v⟩ => shiftWickDeg ((P u Δ).deg v) (b u Δ v)
    obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq P b =
      (∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
        ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v))) *
      ∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
        (∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
          if ∀ w : Fin nV, sqOf M (x w).1 = sqV w then
            (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
            (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
              (x (uE e)).1 (x (wE e)).1) *
            (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
          else 0)
        ∂gaussianMeasureOfCov C hC := by
  intro sqV uE wE locW wdegOf
  classical
  let Ω₀ := unionUnitSquares M Λ₀
  let K_prod : (↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀) → ℝ := fun edgeSites =>
    ∏ e : ↥(V.erase B₀), latticeDirichletGreen (M : ℝ)⁻¹ m Ω₀ (edgeSites e).1.1 (edgeSites e).2.1
  let obsFac : (↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀) → (↥Ω₀ → ℝ) → ℝ := fun edgeSites φ =>
    ∏ u : ↥V, ∏ r : Fin (nObs u),
      if h : ∃ a, hit u a = some r then
        ((M : ℝ)⁻¹) ^ 2 * fs u r (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get h.choose))
      else
        ∑ x : ↥Ω₀, if sqOf M x.1 = (obsSq u ⟨r, h⟩).1 then
          (((M : ℝ)⁻¹) ^ 2 * fs u r x) * wickPoly 1 (C x x) (φ x) else 0
  let bulkFac : (↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀) → (↥Ω₀ → ℝ) → ℝ := fun edgeSites φ =>
    ∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
      ∑ x : ↥Ω₀, if sqOf M x.1 = Δ.1 ∧
          ∀ k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length,
            (P u Δ).assign k = v →
            edgeSiteOf edgeSites
              ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) (hit u) Δ).get k)) = x then
        ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v)) *
        (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
          (shiftHPow ((P u Δ).deg v) (b u Δ v))) *
        wickPoly (shiftWickDeg ((P u Δ).deg v) (b u Δ v)) (C x x) (φ x)
      else 0
  have hint_edge : ∀ edgeSites,
      Integrable (fun φ => if ∀ s : ↥(V.erase B₀) × Bool,
          sqOf M (edgeSiteOf edgeSites s).1 =
            (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
        K_prod edgeSites * (blockBulkW M m Λ₀ lam (V.biUnion id) φ *
          (obsFac edgeSites φ * bulkFac edgeSites φ)) else 0) (gaussianMeasureOfCov C hC) := fun edgeSites => by
    by_cases hc : ∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1
    · simp_rw [if_pos hc]
      have hsp_obs : IsSmoothPoly (obsFac edgeSites) :=
        IsSmoothPoly.finsetProd Finset.univ fun u _ =>
          IsSmoothPoly.finsetProd Finset.univ fun r _ => by
            by_cases hr : ∃ a, hit u a = some r
            · simp_rw [dif_pos hr]; exact isSmoothPoly_const _
            · simp_rw [dif_neg hr]
              exact IsSmoothPoly.finsetSum Finset.univ fun x _ => by
                split_ifs
                · exact (isSmoothPoly_wickPoly_eval 1 (C x x) x).const_mul _
                · exact isSmoothPoly_const 0
      have hsp_blk : IsSmoothPoly (bulkFac edgeSites) :=
        IsSmoothPoly.finsetProd Finset.univ fun u _ =>
          IsSmoothPoly.finsetProd Finset.univ fun Δ _ =>
            IsSmoothPoly.finsetProd Finset.univ fun v _ =>
              IsSmoothPoly.finsetSum Finset.univ fun x _ => by
                split_ifs
                · exact (isSmoothPoly_wickPoly_eval _ _ x).const_mul _
                · exact isSmoothPoly_const 0
      have hsp := ((isSmoothPoly_blockBulkW M m Λ₀ hlam0 (V.biUnion id)).mul
        (hsp_obs.mul hsp_blk)).const_mul (K_prod edgeSites)
      exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
    · simp_rw [if_neg hc]; exact integrable_zero _ _ _
  have hpull : obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq P b =
      ∫ φ, ∑ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
        (if ∀ s : ↥(V.erase B₀) × Bool,
            sqOf M (edgeSiteOf edgeSites s).1 =
              (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
          K_prod edgeSites * (blockBulkW M m Λ₀ lam (V.biUnion id) φ *
            (obsFac edgeSites φ * bulkFac edgeSites φ))
        else 0) ∂gaussianMeasureOfCov C hC := by
    rw [integral_finsetSum _ fun edgeSites _ => hint_edge edgeSites]
    unfold obsTermSum
    refine Finset.sum_congr rfl fun edgeSites _ => ?_
    by_cases hc : ∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1
    · simp_rw [if_pos hc]; rw [integral_const_mul]
    · simp_rw [if_neg hc]; simp
  rw [hpull, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  -- Pointwise algebraic identity matching `edgeSites` against vertex assignments `x : Fin nV → ↥Ω₀`
  let cCoeff : ℝ := ∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
    ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v))
  -- Rewrite `obsFac * bulkFac` as a product over `w : Fin nV` of a sum over `x : ↥Ω₀`
  let vertTerm : (↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀) → Fin nV → ↥Ω₀ → ℝ := fun edgeSites w x =>
    if sqOf M x.1 = sqV w ∧
        ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s = eV w →
          edgeSiteOf edgeSites s = x then
      (((M : ℝ)⁻¹) ^ 2 * locW w x) * wickPoly (wdegOf w) (C x x) (φ x)
    else 0
  have hprod_eq : ∀ edgeSites,
      (∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1) →
      obsFac edgeSites φ * bulkFac edgeSites φ =
      cCoeff * ∏ w : Fin nV, ∑ x : ↥Ω₀, vertTerm edgeSites w x := fun edgeSites hmatch => by
    have hL : obsFac edgeSites φ =
        ∏ ur : (Σ u : ↥V, Fin (nObs u)), ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm (Sum.inl ur)) x := by
      unfold obsFac
      rw [← Fintype.prod_sigma']
      refine Finset.prod_congr rfl fun ⟨u, r⟩ _ => ?_
      simp only [vertTerm, locW, wdegOf, sqV, obsVertSq, eV.apply_symm_apply]
      by_cases hr : ∃ a, hit u a = some r
      · rw [dif_pos hr]
        set z₀ := edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get hr.choose)
        have hz₀_sq : sqOf M z₀.1 = (sqAssign u hr.choose).1 := by
          have hs := hmatch ((treeIncSlots V B₀ p u).get hr.choose)
          have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get hr.choose) = ⟨u, hr.choose⟩ :=
            (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, hr.choose⟩
          rw [hsym] at hs; exact hs
        rw [Finset.sum_eq_single z₀]
        · have hcond : sqOf M z₀.1 = (sqAssign u hr.choose).1 ∧
              ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s = Sum.inl ⟨u, r⟩ →
                edgeSiteOf edgeSites s = z₀ := by
            refine ⟨hz₀_sq, fun s hs => ?_⟩
            unfold obsSlotVert at hs
            rcases hia : (treeSlotEquiv V B₀ p).symm s with ⟨u', a'⟩
            rw [hia] at hs; unfold obsSlotVertOf at hs; dsimp only at hs
            split at hs
            · rename_i r' hst
              have hmk := Sum.inl.inj hs
              have hu' : u' = u := congrArg Sigma.fst hmk
              subst hu'
              have hr_eq : r' = r := eq_of_heq (Sigma.mk.inj_iff.mp hmk).2
              subst hr_eq
              have hch : a' = hr.choose := hhit u' a' hr.choose r' hst hr.choose_spec
              have hs_eq : s = (treeIncSlots V B₀ p u').get hr.choose := by
                have := congrArg (treeSlotEquiv V B₀ p) hia
                rw [(treeSlotEquiv V B₀ p).apply_symm_apply, hch] at this
                exact this
              rw [hs_eq]
            · cases hs
          simp only [dif_pos hr, if_pos hr, if_pos hcond, wickPoly, mul_one]
        · intro x _ hne
          rw [if_neg]; rintro ⟨_, hall⟩
          have hs_hit : obsSlotVert p nObs sqAssign hit P ((treeIncSlots V B₀ p u).get hr.choose) =
              Sum.inl ⟨u, r⟩ := by
            unfold obsSlotVert
            have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get hr.choose) = ⟨u, hr.choose⟩ :=
              (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, hr.choose⟩
            rw [hsym]; unfold obsSlotVertOf; dsimp only
            split
            · rename_i r' hr'; rw [hr.choose_spec] at hr'; cases hr'; rfl
            · rename_i hnone; rw [hr.choose_spec] at hnone; cases hnone
          exact hne (hall _ hs_hit).symm
        · intro h; exact absurd (Finset.mem_univ z₀) h
      · rw [dif_neg hr]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hno : ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s ≠ Sum.inl ⟨u, r⟩ := by
          intro s hs; unfold obsSlotVert at hs
          rcases hia : (treeSlotEquiv V B₀ p).symm s with ⟨u', a'⟩
          rw [hia] at hs; unfold obsSlotVertOf at hs; dsimp only at hs
          split at hs
          · rename_i r' hst
            have hmk := Sum.inl.inj hs
            have hu' : u' = u := congrArg Sigma.fst hmk
            subst hu'
            have hr' : r' = r := eq_of_heq (Sigma.mk.inj_iff.mp hmk).2
            subst hr'
            exact hr ⟨a', hst⟩
          · cases hs
        simp only [dif_neg hr, if_neg hr]
        by_cases hx : sqOf M x.1 = (obsSq u ⟨r, hr⟩).1
        · rw [if_pos hx, if_pos ⟨hx, fun s hs => absurd hs (hno s)⟩]
        · rw [if_neg hx, if_neg (fun h => hx h.1)]
    have hR : bulkFac edgeSites φ =
        cCoeff * ∏ udv : (Σ u : ↥V, Σ Δ : ↥u.1, Fin (P u Δ).nVert),
          ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm (Sum.inr udv)) x := by
      unfold bulkFac
      dsimp only [cCoeff]
      have hpull_c : ∀ (u : ↥V) (Δ : ↥u.1) (v : Fin (P u Δ).nVert),
          (∑ x : ↥Ω₀, if sqOf M x.1 = Δ.1 ∧
              ∀ k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length,
                (P u Δ).assign k = v →
                edgeSiteOf edgeSites
                  ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) (hit u) Δ).get k)) = x then
            ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v)) *
            (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
              (shiftHPow ((P u Δ).deg v) (b u Δ v))) *
            wickPoly (shiftWickDeg ((P u Δ).deg v) (b u Δ v)) (C x x) (φ x)
          else 0) =
          ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v)) *
          ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm (Sum.inr ⟨u, Δ, v⟩)) x := fun u Δ v => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [vertTerm, locW, wdegOf, sqV, obsVertSq, eV.apply_symm_apply]
        have hcond_iff : (sqOf M x.1 = Δ.1 ∧
            ∀ k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length,
              (P u Δ).assign k = v →
              edgeSiteOf edgeSites
                ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) (hit u) Δ).get k)) = x) ↔
            (sqOf M x.1 = Δ.1 ∧
            ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s = Sum.inr ⟨u, Δ, v⟩ →
              edgeSiteOf edgeSites s = x) := by
          refine and_congr_right fun _ => ⟨fun hall s hs => ?_, fun hall k hk => ?_⟩
          · unfold obsSlotVert at hs
            rcases hia : (treeSlotEquiv V B₀ p).symm s with ⟨u', a'⟩
            rw [hia] at hs; unfold obsSlotVertOf at hs; dsimp only at hs
            split at hs
            · cases hs
            · rename_i hst
              have hmk := Sum.inr.inj hs
              have hu' : u' = u := congrArg Sigma.fst hmk
              subst hu'
              have hmk2 : (⟨sqAssign u' a', (P u' (sqAssign u' a')).assign
                  (bulkSlotPos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩)⟩ :
                  Σ Δ : ↥u'.1, Fin (P u' Δ).nVert) = ⟨Δ, v⟩ :=
                eq_of_heq (Sigma.mk.inj_iff.mp hmk).2
              have hΔ' : sqAssign u' a' = Δ := congrArg Sigma.fst hmk2
              subst hΔ'
              have hv' : (P u' (sqAssign u' a')).assign
                  (bulkSlotPos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩) = v :=
                eq_of_heq (Sigma.mk.inj_iff.mp hmk2).2
              have hs_eq : s = (treeIncSlots V B₀ p u').get a' := by
                have := congrArg (treeSlotEquiv V B₀ p) hia
                rwa [(treeSlotEquiv V B₀ p).apply_symm_apply] at this
              rw [hs_eq, ← bulkSlotList_get_pos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩]
              exact hall _ hv'
          · set a := (bulkSlotList (sqAssign u) (hit u) Δ).get k
            refine hall ((treeIncSlots V B₀ p u).get a) ?_
            unfold obsSlotVert
            have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get a) = ⟨u, a⟩ :=
              (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩
            rw [hsym, obsSlotVertOf_bulkSlot, hk]
        by_cases hc : sqOf M x.1 = Δ.1 ∧
            ∀ k : Fin (bulkSlotList (sqAssign u) (hit u) Δ).length,
              (P u Δ).assign k = v →
              edgeSiteOf edgeSites
                ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) (hit u) Δ).get k)) = x
        · rw [if_pos hc, if_pos (hcond_iff.mp hc)]; ring
        · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h)), mul_zero]
      simp_rw [hpull_c, Finset.prod_mul_distrib]
      congr 1
      rw [← Fintype.prod_sigma', ← Fintype.prod_sigma']
      exact Fintype.prod_equiv (Equiv.sigmaAssoc fun (u : ↥V) (Δ : ↥u.1) => Fin (P u Δ).nVert) _ _ fun _ => rfl
    rw [hL, hR]
    have hcomb : (∏ w : Fin nV, ∑ x : ↥Ω₀, vertTerm edgeSites w x) =
        (∏ ur : (Σ u : ↥V, Fin (nObs u)), ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm (Sum.inl ur)) x) *
        (∏ udv : (Σ u : ↥V, Σ Δ : ↥u.1, Fin (P u Δ).nVert),
          ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm (Sum.inr udv)) x) := by
      rw [Fintype.prod_equiv eV _ (fun v => ∑ x : ↥Ω₀, vertTerm edgeSites (eV.symm v) x) (fun w => by simp),
        Fintype.prod_sum_type]
    rw [hcomb]; ring
  have hstep1 :
      (∑ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
        if ∀ s : ↥(V.erase B₀) × Bool,
            sqOf M (edgeSiteOf edgeSites s).1 =
              (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
          K_prod edgeSites * (blockBulkW M m Λ₀ lam (V.biUnion id) φ *
            (obsFac edgeSites φ * bulkFac edgeSites φ))
        else 0) =
      cCoeff * (blockBulkW M m Λ₀ lam (V.biUnion id) φ *
        ∑ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
          ∑ x : Fin nV → ↥Ω₀,
            if (∀ w : Fin nV, sqOf M (x w).1 = sqV w) ∧
                (∀ s : ↥(V.erase B₀) × Bool,
                  edgeSiteOf edgeSites s = x (eV.symm (obsSlotVert p nObs sqAssign hit P s))) then
              (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
              (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m Ω₀ (x (uE e)).1 (x (wE e)).1) *
              (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
            else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun edgeSites _ => ?_
    by_cases hmatch : ∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1
    · rw [if_pos hmatch, hprod_eq edgeSites hmatch, Fintype.prod_sum]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcond : (∀ w : Fin nV, sqOf M (x w).1 = sqV w ∧
            ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s = eV w →
              edgeSiteOf edgeSites s = x w) ↔
          ((∀ w : Fin nV, sqOf M (x w).1 = sqV w) ∧
            ∀ s : ↥(V.erase B₀) × Bool,
              edgeSiteOf edgeSites s = x (eV.symm (obsSlotVert p nObs sqAssign hit P s))) := by
        constructor
        · intro h
          refine ⟨fun w => (h w).1, fun s => (h (eV.symm (obsSlotVert p nObs sqAssign hit P s))).2 s
            (eV.apply_symm_apply _).symm⟩
        · rintro ⟨hsq, hsite⟩ w
          refine ⟨hsq w, fun s hs => ?_⟩
          rw [hsite s, hs, eV.symm_apply_apply]
      by_cases hx : (∀ w : Fin nV, sqOf M (x w).1 = sqV w) ∧
          ∀ s : ↥(V.erase B₀) × Bool,
            edgeSiteOf edgeSites s = x (eV.symm (obsSlotVert p nObs sqAssign hit P s))
      · rw [if_pos hx]
        have hvert_prod : (∏ w : Fin nV, vertTerm edgeSites w (x w)) =
            (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
            (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun w _ => if_pos (hcond.mpr hx w)
        have hK_eq : K_prod edgeSites =
            ∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m Ω₀ (x (uE e)).1 (x (wE e)).1 := by
          unfold K_prod
          symm
          exact Fintype.prod_equiv eE _ _ fun e => by
            have h1 := hx.2 (eE e, true)
            have h2 := hx.2 (eE e, false)
            simp only [edgeSiteOf, ite_true, Bool.false_eq_true, ite_false] at h1 h2
            dsimp only [uE, wE]; rw [h1, h2]
        rw [hvert_prod, hK_eq]; ring
      · rw [if_neg hx, mul_zero, mul_zero]
        have hex : ∃ w : Fin nV, ¬ (sqOf M (x w).1 = sqV w ∧
            ∀ s : ↥(V.erase B₀) × Bool, obsSlotVert p nObs sqAssign hit P s = eV w →
              edgeSiteOf edgeSites s = x w) := by
          by_contra hall; push Not at hall; exact hx (hcond.mp hall)
        obtain ⟨w₀, hw₀⟩ := hex
        have hz : (∏ w : Fin nV, vertTerm edgeSites w (x w)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ w₀) (if_neg hw₀)
        rw [hz, mul_zero, mul_zero, mul_zero]
    · rw [if_neg hmatch]
      symm
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun x _ => if_neg ?_
      rintro ⟨hsq, hsite⟩
      apply hmatch; intro s
      rw [hsite s, hsq]
      dsimp only [sqV]; rw [eV.apply_symm_apply]
      exact obsVertSq_slotVert p nObs sqAssign hit hhit obsSq P s
  dsimp only
  rw [hstep1, Finset.sum_comm]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hsq : ∀ w : Fin nV, sqOf M (x w).1 = sqV w
  · rw [if_pos hsq]
    let eSites₀ : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀ := fun e =>
      (x (eV.symm (obsSlotVert p nObs sqAssign hit P (e, true))),
       x (eV.symm (obsSlotVert p nObs sqAssign hit P (e, false))))
    rw [Finset.sum_eq_single eSites₀]
    · rw [if_pos ⟨hsq, fun ⟨e, b⟩ => by cases b <;> rfl⟩]
    · intro es _ hne
      rw [if_neg]; rintro ⟨_, hsite⟩
      apply hne; funext e
      exact Prod.ext (hsite (e, true)) (hsite (e, false))
    · intro h; exact absurd (Finset.mem_univ eSites₀) h
  · rw [if_neg hsq]
    exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hsq h.1

end

end SymmetryPhysics.QFT2D.Phi42D
