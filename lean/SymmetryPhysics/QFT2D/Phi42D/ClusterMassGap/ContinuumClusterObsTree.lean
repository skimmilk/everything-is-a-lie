/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsTerm

/-!
# Observable-Block Constants and Exact `treeExpect` Expansion

Defines the `(M, Λ₀, m, lam)`-free observable-block activity constants (`obsDegBase`,
`obsBlockRawConst`, `obsBlockConst`, `blockShift`) and expands `treeExpect` for any disjoint
block family `V` carrying smeared-product observables `obsBlockW` into the finite sum of
`obsTermSum` terms (`treeExpect_obs_eq_sum`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Explicit `(M, Λ₀, m, lam)`-Free Observable Block Constants -/

/-- Distance-shift padding for a block `B`: `0` on singletons, `polyDiam B + 2` otherwise. -/
def blockShift (B : Finset (ℤ × ℤ)) : ℕ :=
  if B.card = 1 then 0 else polyDiam B + 2

/-- Per-block degree base constant crushed by `deg_pow_mul_exp_sum_gridDist_le`. -/
def obsDegBase (s D q : ℕ) : ℝ :=
  max bulkDegBase
    (((s : ℝ) * ((q + 1 : ℕ) : ℝ) * 48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 *
      (Real.exp 1 * ((3 + q : ℕ) : ℝ)) ^ 3 * Real.exp ((9 / 4 : ℝ) * ((D + 2 : ℕ) : ℝ))))

/-- Pre-normalization `(M, Λ₀, m, lam)`-free constant for an observable block `(s, D, q, Mf)`. -/
def obsBlockRawConst (s D q : ℕ) (Mf : ℝ) : ℝ :=
  ((max 1 (s : ℝ)) * (max 1 Mf) * bulkWickLegBound * (((3 + q) * (q + 1) : ℕ) : ℝ)) ^ q *
    degCrushConst (obsDegBase s D q) (1 / 4) * (max 1 (Real.sqrt sqNeuStabConst)) ^ s

/-- Normalized `(M, Λ₀, m, lam)`-free constant for an observable block `(s, D, q, Mf)`. -/
def obsBlockConst (s D q : ℕ) (Mf : ℝ) : ℝ :=
  obsBlockRawConst s D q Mf * (Real.exp (3 * wickShiftL2Const)) ^ s

theorem one_le_obsDegBase (s D q : ℕ) : 1 ≤ obsDegBase s D q :=
  one_le_bulkDegBase.trans (le_max_left _ _)

theorem obsBlockRawConst_nonneg (s D q : ℕ) (Mf : ℝ) : 0 ≤ obsBlockRawConst s D q Mf := by
  unfold obsBlockRawConst
  have h1 : 0 ≤ max 1 (s : ℝ) := le_trans zero_le_one (le_max_left _ _)
  have h2 : 0 ≤ max 1 Mf := le_trans zero_le_one (le_max_left _ _)
  have h3 : 0 ≤ bulkWickLegBound := le_trans zero_le_one one_le_bulkWickLegBound
  have h4 : 0 ≤ degCrushConst (obsDegBase s D q) (1 / 4) :=
    le_trans zero_le_one (one_le_degCrushConst (one_le_obsDegBase s D q))
  have h5 : 0 ≤ max 1 (Real.sqrt sqNeuStabConst) := le_trans zero_le_one (le_max_left _ _)
  positivity

theorem obsBlockConst_nonneg (s D q : ℕ) (Mf : ℝ) : 0 ≤ obsBlockConst s D q Mf :=
  mul_nonneg (obsBlockRawConst_nonneg s D q Mf) (pow_nonneg (Real.exp_pos _).le s)

/-! ### 2. Exact Expansion of `treeExpect` into `obsTermSum` -/

private theorem smearedField_eq_sum_sq {M : ℕ} {Λ₀ B : Finset (ℤ × ℤ)}
    {f : ↥(unionUnitSquares M Λ₀) → ℝ} (hsupp : ∀ x, sqOf M x.1 ∉ B → f x = 0)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    smearedField M Λ₀ f φ =
      ∑ Δ : ↥B, ∑ x : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 = Δ.1 then (((M : ℝ)⁻¹) ^ 2 * f x) * wickPoly 1 (C x x) (φ x) else 0 := by
  unfold smearedField
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : sqOf M x.1 ∈ B
  · rw [Finset.sum_eq_single (⟨sqOf M x.1, hx⟩ : ↥B)]
    · simp [wickPoly]; ring
    · intro Δ _ hne; exact if_neg fun h => hne (Subtype.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hsupp x hx, zero_mul, mul_zero]
    symm; exact Finset.sum_eq_zero fun Δ _ => if_neg fun h => hx (by rw [h]; exact Δ.2)

private def obsUnitFac {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)} {V : Finset (Finset (ℤ × ℤ))}
    {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V) (u : ↥V) {q : ℕ}
    (fs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (hit_u : Fin (treeIncSlots V B₀ p u).length → Option (Fin q))
    (obsSq_u : {r : Fin q // ¬ ∃ a, hit_u a = some r} → ↥u.1)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∏ r : Fin q,
    if h : ∃ a, hit_u a = some r then
      ((M : ℝ)⁻¹) ^ 2 * fs r (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get h.choose))
    else
      ∑ x : ↥(unionUnitSquares M Λ₀), if sqOf M x.1 = (obsSq_u ⟨r, h⟩).1 then
        (((M : ℝ)⁻¹) ^ 2 * fs r x) * wickPoly 1 (C x x) (φ x) else 0

private def bulkUnitFac {M : ℕ} (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V) (u : ↥V) {q : ℕ}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (sq_u : Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit_u : Fin (treeIncSlots V B₀ p u).length → Option (Fin q))
    (P_u : ∀ Δ : ↥u.1, FaaPart (bulkSlotList sq_u hit_u Δ).length)
    (b_u : ∀ Δ : ↥u.1, Fin (P_u Δ).nVert → Bool)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∏ Δ : ↥u.1, ∏ v : Fin (P_u Δ).nVert,
    ∑ x : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 = Δ.1 ∧
          ∀ k : Fin (bulkSlotList sq_u hit_u Δ).length, (P_u Δ).assign k = v →
            edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get ((bulkSlotList sq_u hit_u Δ).get k)) = x then
        ((-lam) * shiftCoeff ((P_u Δ).deg v) (b_u Δ v)) *
        (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^
          (shiftHPow ((P_u Δ).deg v) (b_u Δ v))) *
        wickPoly (shiftWickDeg ((P_u Δ).deg v) (b_u Δ v)) (C x x) (φ x)
      else 0

private theorem isSmoothPoly_obsUnitFac {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V) (u : ↥V) {q : ℕ}
    (fs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (hit_u : Fin (treeIncSlots V B₀ p u).length → Option (Fin q))
    (obsSq_u : {r : Fin q // ¬ ∃ a, hit_u a = some r} → ↥u.1) :
    IsSmoothPoly (obsUnitFac p u fs C edgeSites hit_u obsSq_u) :=
  IsSmoothPoly.finsetProd Finset.univ fun r _ => by
    by_cases hr : ∃ a, hit_u a = some r
    · simp_rw [dif_pos hr]; exact isSmoothPoly_const _
    · simp_rw [dif_neg hr]
      exact IsSmoothPoly.finsetSum Finset.univ fun x _ => by
        split_ifs
        · exact (isSmoothPoly_wickPoly_eval 1 (C x x) x).const_mul _
        · exact isSmoothPoly_const 0

private theorem isSmoothPoly_bulkUnitFac {M : ℕ} (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V) (u : ↥V) {q : ℕ}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (sq_u : Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit_u : Fin (treeIncSlots V B₀ p u).length → Option (Fin q))
    (P_u : ∀ Δ : ↥u.1, FaaPart (bulkSlotList sq_u hit_u Δ).length)
    (b_u : ∀ Δ : ↥u.1, Fin (P_u Δ).nVert → Bool) :
    IsSmoothPoly (bulkUnitFac m lam p u C edgeSites sq_u hit_u P_u b_u) :=
  IsSmoothPoly.finsetProd Finset.univ fun Δ _ =>
    IsSmoothPoly.finsetProd Finset.univ fun v _ =>
      IsSmoothPoly.finsetSum Finset.univ fun x _ => by
        split_ifs
        · exact (isSmoothPoly_wickPoly_eval _ _ x).const_mul _
        · exact isSmoothPoly_const 0

/-- Exact expansion of `treeExpect` for observable block weights `obsBlockW` into a finite sum of
`obsTermSum` terms. -/
theorem treeExpect_obs_eq_sum {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)} {lam : ℝ} (hlam0 : 0 ≤ lam)
    {V : Finset (Finset (ℤ × ℤ))} (hdisj : DisjointBlockFamily V)
    {B₀ : Finset (ℤ × ℤ)} {p : ↥V → ↥V}
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ u r x, sqOf M x.1 ∉ u.1 → fs u r x = 0)
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (hw_eq : ∀ u : ↥V, w u.1 = obsBlockW M m Λ₀ lam u.1 (fs u))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) :
    let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
    treeExpect (m := m) (B₀ := B₀) Λ₀ w V p C hC =
      ∑ sqAssign : (∀ u : ↥V, Fin (d u) → ↥u.1),
      ∑ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
        if ∀ u, HitAssignValid (hit u) then
          ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
          ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
          ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
            obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq
              (fun u Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) b
        else 0 := by
  intro d
  classical
  let Ω₀ := unionUnitSquares M Λ₀
  have hpart : ∀ (G : (↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀) → ℝ),
      (∑ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
        if ∀ e : ↥(V.erase B₀),
            sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
            sqOf M (edgeSites e).2.1 ∈ e.1 then G edgeSites else 0) =
      ∑ sqAssign : (∀ u : ↥V, Fin (d u) → ↥u.1),
        ∑ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
          if ∀ s : ↥(V.erase B₀) × Bool,
              sqOf M (edgeSiteOf edgeSites s).1 =
                (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1
          then G edgeSites else 0 := fun G => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun edgeSites _ => ?_
    by_cases hval : ∀ e : ↥(V.erase B₀),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1
    · rw [if_pos hval]
      have hmem_s : ∀ (u : ↥V) (a : Fin (d u)),
          sqOf M (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get a)).1 ∈ u.1 := fun u a => by
        set s := (treeIncSlots V B₀ p u).get a
        have hsym : ((treeSlotEquiv V B₀ p).symm s).1 = u :=
          congrArg Sigma.fst ((treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩)
        cases hb : s.2 with
        | true =>
          have hp_eq : (p ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩) = u := by
            rw [← hsym]; exact (treeSlotEquiv_symm_fst_true V B₀ p s.1).symm.trans (by
              have hs_eq : (s.1, true) = s := Prod.ext rfl hb.symm
              rw [hs_eq])
          rw [← hp_eq]; simp only [edgeSiteOf, hb, ite_true]; exact (hval s.1).1
        | false =>
          have he_eq : s.1.1 = u.1 := by
            rw [← hsym]
            have h := congrArg Subtype.val (treeSlotEquiv_symm_fst_false V B₀ p s.1)
            have hs_eq : (s.1, false) = s := Prod.ext rfl hb.symm
            rw [hs_eq] at h; exact h.symm
          rw [← he_eq]; simp only [edgeSiteOf, hb, Bool.false_eq_true, ite_false]; exact (hval s.1).2
      let sq₀ : ∀ u : ↥V, Fin (d u) → ↥u.1 := fun u a =>
        ⟨sqOf M (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get a)).1, hmem_s u a⟩
      rw [Finset.sum_eq_single sq₀]
      · rw [if_pos fun s => by
          dsimp only [sq₀]
          have heq : (treeIncSlots V B₀ p ((treeSlotEquiv V B₀ p).symm s).1).get
              ((treeSlotEquiv V B₀ p).symm s).2 = s := (treeSlotEquiv V B₀ p).apply_symm_apply s
          rw [heq]]
      · intro sq' _ hne
        rw [if_neg]; intro hm; apply hne; funext u a; apply Subtype.ext
        have h1 := hm ((treeIncSlots V B₀ p u).get a)
        have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get a) = ⟨u, a⟩ :=
          (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩
        rw [hsym] at h1; exact h1.symm
      · intro h; exact absurd (Finset.mem_univ sq₀) h
    · rw [if_neg hval]; symm
      refine Finset.sum_eq_zero fun sq' _ => if_neg fun hm => hval fun e => ⟨?_, ?_⟩
      · have h1 := hm (e, true)
        simp only [edgeSiteOf, ite_true] at h1
        rw [h1, ← treeSlotEquiv_symm_fst_true V B₀ p e]
        exact (sq' ((treeSlotEquiv V B₀ p).symm (e, true)).1 ((treeSlotEquiv V B₀ p).symm (e, true)).2).2
      · have h1 := hm (e, false)
        simp only [edgeSiteOf, Bool.false_eq_true, ite_false] at h1
        have h3 : ((treeSlotEquiv V B₀ p).symm (e, false)).1.1 = e.1 :=
          congrArg Subtype.val (treeSlotEquiv_symm_fst_false V B₀ p e)
        rw [h1, ← h3]
        exact (sq' ((treeSlotEquiv V B₀ p).symm (e, false)).1 ((treeSlotEquiv V B₀ p).symm (e, false)).2).2
  unfold treeExpect
  rw [hpart]
  refine Finset.sum_congr rfl fun sqAssign _ => ?_
  have hterm : ∀ edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀,
      (if ∀ s : ↥(V.erase B₀) × Bool,
          sqOf M (edgeSiteOf edgeSites s).1 =
            (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
        (∏ e : ↥(V.erase B₀),
          latticeDirichletGreen (M : ℝ)⁻¹ m Ω₀ (edgeSites e).1.1 (edgeSites e).2.1) *
        ∫ φ, ∏ u : ↥V, iterCoordDeriv (treeIncSites (B₀ := B₀) V p edgeSites u) (w u.1) φ
          ∂gaussianMeasureOfCov C hC
      else 0) =
      ∑ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
        if ∀ u, HitAssignValid (hit u) then
          ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
          ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
          ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
            if ∀ s : ↥(V.erase B₀) × Bool,
                sqOf M (edgeSiteOf edgeSites s).1 =
                  (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1 then
              (∏ e : ↥(V.erase B₀),
                latticeDirichletGreen (M : ℝ)⁻¹ m Ω₀ (edgeSites e).1.1 (edgeSites e).2.1) *
              ∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
                ((∏ u : ↥V, obsUnitFac p u (fs u) C edgeSites (hit u) (obsSq u) φ) *
                 (∏ u : ↥V, bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
                   (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ))
                   (b u) φ))
                ∂gaussianMeasureOfCov C hC
            else 0
        else 0 := fun edgeSites => by
    by_cases hmatch : ∀ s : ↥(V.erase B₀) × Bool,
        sqOf M (edgeSiteOf edgeSites s).1 =
          (sqAssign ((treeSlotEquiv V B₀ p).symm s).1 ((treeSlotEquiv V B₀ p).symm s).2).1
    · rw [if_pos hmatch]; simp_rw [if_pos hmatch]
      have hlen_u : ∀ u : ↥V, (treeIncSites (B₀ := B₀) V p edgeSites u).length = d u := fun u => by
        rw [treeIncSites_eq_map_slots, List.length_map]
      have hget_u : ∀ (u : ↥V) (a : Fin (d u)),
          (treeIncSites (B₀ := B₀) V p edgeSites u).get (a.cast (hlen_u u).symm) =
            edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get a) := fun u a => by
        simp [treeIncSites_eq_map_slots, edgeSiteOf]
      have hsq_u : ∀ (u : ↥V) (a : Fin (d u)),
          sqOf M ((treeIncSites (B₀ := B₀) V p edgeSites u).get (a.cast (hlen_u u).symm)).1 =
            (sqAssign u a).1 := fun u a => by
        rw [hget_u u a]
        have h1 := hmatch ((treeIncSlots V B₀ p u).get a)
        have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get a) = ⟨u, a⟩ :=
          (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩
        rwa [hsym] at h1
      have hblk_biUnion : ∀ φ, (∏ u : ↥V, blockBulkW M m Λ₀ lam u.1 φ) =
          blockBulkW M m Λ₀ lam (V.biUnion id) φ := fun φ => by
        unfold blockBulkW
        rw [Finset.prod_biUnion (t := id) (fun B₁ hB₁ B₂ hB₂ hne => hdisj B₁ hB₁ B₂ hB₂ hne)]
        exact Finset.prod_attach V (fun B => ∏ Δ ∈ B, bulkW M m Λ₀ lam Δ φ)
      have hinteg_eq : ∀ φ : ↥Ω₀ → ℝ,
          (∏ u : ↥V, iterCoordDeriv (treeIncSites (B₀ := B₀) V p edgeSites u) (w u.1) φ) =
          ∑ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
            if ∀ u, HitAssignValid (hit u) then
              ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
              ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
                Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
              ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
                Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
                blockBulkW M m Λ₀ lam (V.biUnion id) φ *
                ((∏ u : ↥V, obsUnitFac p u (fs u) C edgeSites (hit u) (obsSq u) φ) *
                 (∏ u : ↥V, bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
                   (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ))
                   (b u) φ))
            else 0 := fun φ => by
        have hfac_u : ∀ u : ↥V,
            iterCoordDeriv (treeIncSites (B₀ := B₀) V p edgeSites u) (w u.1) φ =
            ∑ hit_u : (Fin (d u) → Option (Fin (nObs u))),
              if HitAssignValid hit_u then
                blockBulkW M m Λ₀ lam u.1 φ *
                ((∑ obsSq_u : ({r : Fin (nObs u) // ¬ ∃ a, hit_u a = some r} → ↥u.1),
                    obsUnitFac p u (fs u) C edgeSites hit_u obsSq_u φ) *
                 (∑ idx_u : (∀ Δ : ↥u.1, Fin (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).length),
                  ∑ b_u : (∀ Δ : ↥u.1,
                    Fin ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get (idx_u Δ)).nVert → Bool),
                    bulkUnitFac m lam p u C edgeSites (sqAssign u) hit_u
                      (fun Δ => (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get (idx_u Δ))
                      b_u φ))
              else 0 := fun u => by
          rw [hw_eq u]
          have hzs_in : ∀ z ∈ treeIncSites (B₀ := B₀) V p edgeSites u, sqOf M z.1 ∈ u.1 := fun z hz => by
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
            rw [show i = (i.cast (hlen_u u)).cast (hlen_u u).symm from by ext; rfl, hsq_u]
            exact (sqAssign u _).2
          rw [iterCoordDeriv_obsBlockW_eq_sum hlam0 (fs u) _ hzs_in φ]
          let eLen : (Fin (treeIncSites (B₀ := B₀) V p edgeSites u).length → Option (Fin (nObs u))) ≃
              (Fin (d u) → Option (Fin (nObs u))) :=
            Equiv.arrowCongr (finCongr (hlen_u u)) (Equiv.refl _)
          refine Fintype.sum_equiv eLen _ _ fun f => ?_
          have hv_iff : HitAssignValid f ↔ HitAssignValid (eLen f) := by
            constructor
            · intro hf a b r ha hb; exact (finCongr (hlen_u u)).symm.injective (hf _ _ r ha hb)
            · intro hf a b r ha hb
              have := hf (a.cast (hlen_u u)) (b.cast (hlen_u u)) r (by simpa [eLen] using ha) (by simpa [eLen] using hb)
              exact Fin.ext (by simpa [Fin.ext_iff] using this)
          by_cases hvf : HitAssignValid f
          · rw [if_pos hvf, if_pos (hv_iff.mp hvf)]
            set hit_u := eLen f
            have hobs_exp :
                (∏ r : Fin (nObs u),
                  if h : ∃ a, f a = some r then
                    ((M : ℝ)⁻¹) ^ 2 * fs u r ((treeIncSites (B₀ := B₀) V p edgeSites u).get h.choose)
                  else smearedField M Λ₀ (fs u r) φ) =
                ∑ obsSq_u : ({r : Fin (nObs u) // ¬ ∃ a, hit_u a = some r} → ↥u.1),
                  obsUnitFac p u (fs u) C edgeSites hit_u obsSq_u φ := by
              have hsplit_r : ∀ r : Fin (nObs u),
                  (if h : ∃ a, f a = some r then
                    ((M : ℝ)⁻¹) ^ 2 * fs u r ((treeIncSites (B₀ := B₀) V p edgeSites u).get h.choose)
                  else smearedField M Λ₀ (fs u r) φ) =
                  if h : ∃ a, hit_u a = some r then
                    ((M : ℝ)⁻¹) ^ 2 * fs u r (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get h.choose))
                  else ∑ Δ : ↥u.1, ∑ x : ↥Ω₀, if sqOf M x.1 = Δ.1 then
                    (((M : ℝ)⁻¹) ^ 2 * fs u r x) * wickPoly 1 (C x x) (φ x) else 0 := fun r => by
                have hex_iff : (∃ a, f a = some r) ↔ (∃ a, hit_u a = some r) :=
                  ⟨fun ⟨a, ha⟩ => ⟨a.cast (hlen_u u), by simpa [hit_u, eLen] using ha⟩,
                   fun ⟨a, ha⟩ => ⟨a.cast (hlen_u u).symm, ha⟩⟩
                by_cases hr : ∃ a, hit_u a = some r
                · rw [dif_pos (hex_iff.mpr hr), dif_pos hr]
                  have hch : (hex_iff.mpr hr).choose = hr.choose.cast (hlen_u u).symm :=
                    hvf _ _ r (hex_iff.mpr hr).choose_spec hr.choose_spec
                  rw [hch, hget_u u hr.choose]
                · rw [dif_neg (fun h => hr (hex_iff.mp h)), dif_neg hr]
                  exact smearedField_eq_sum_sq (hfs_supp u r) C φ
              simp_rw [hsplit_r]
              let unhitR := Finset.univ.filter (fun r : Fin (nObs u) => ¬ ∃ a, hit_u a = some r)
              let eUnhit : ↥unhitR ≃ {r : Fin (nObs u) // ¬ ∃ a, hit_u a = some r} :=
                { toFun := fun r => ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
                  invFun := fun r => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (nObs u) => ∃ a, hit_u a = some r)]
              have h2 : (∏ r ∈ unhitR, if h : ∃ a, hit_u a = some r then
                  ((M : ℝ)⁻¹) ^ 2 * fs u r (edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get h.choose))
                  else ∑ Δ : ↥u.1, ∑ x : ↥Ω₀, if sqOf M x.1 = Δ.1 then
                    (((M : ℝ)⁻¹) ^ 2 * fs u r x) * wickPoly 1 (C x x) (φ x) else 0) =
                  ∑ obsSq_u : ({r : Fin (nObs u) // ¬ ∃ a, hit_u a = some r} → ↥u.1),
                    ∏ r : {r : Fin (nObs u) // ¬ ∃ a, hit_u a = some r},
                      ∑ x : ↥Ω₀, if sqOf M x.1 = (obsSq_u r).1 then
                        (((M : ℝ)⁻¹) ^ 2 * fs u r.1 x) * wickPoly 1 (C x x) (φ x) else 0 := by
                rw [← Finset.prod_coe_sort unhitR, Fintype.prod_equiv eUnhit _ (fun r => ∑ Δ : ↥u.1,
                    ∑ x : ↥Ω₀, if sqOf M x.1 = Δ.1 then (((M : ℝ)⁻¹) ^ 2 * fs u r.1 x) * wickPoly 1 (C x x) (φ x) else 0)
                    (fun r => by simp only [eUnhit, Equiv.coe_fn_mk]; exact dif_neg (Finset.mem_filter.mp r.2).2),
                  Fintype.prod_sum]
              rw [show (Finset.univ.filter fun r : Fin (nObs u) => ¬ ∃ a, hit_u a = some r) = unhitR from rfl,
                h2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun obsSq_u _ => ?_
              unfold obsUnitFac; symm
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (nObs u) => ∃ a, hit_u a = some r)]
              congr 1
              · exact Finset.prod_congr rfl fun r hr => by
                  rw [dif_pos (Finset.mem_filter.mp hr).2, dif_pos (Finset.mem_filter.mp hr).2]
              · rw [show (Finset.univ.filter fun r : Fin (nObs u) => ¬ ∃ a, hit_u a = some r) = unhitR from rfl,
                  ← Finset.prod_coe_sort unhitR]
                exact Fintype.prod_equiv eUnhit _ _ fun r => by
                  simp only [eUnhit, Equiv.coe_fn_mk]; exact dif_neg (Finset.mem_filter.mp r.2).2
            have hblk_exp :
                (∏ Δ ∈ u.1, iterCoordDeriv
                  (((List.finRange (treeIncSites (B₀ := B₀) V p edgeSites u).length).filter
                    (fun a => decide (f a = none ∧ sqOf M ((treeIncSites (B₀ := B₀) V p edgeSites u).get a).1 = Δ))).map
                    (fun a => (treeIncSites (B₀ := B₀) V p edgeSites u).get a))
                  (bulkW M m Λ₀ lam Δ) φ) =
                blockBulkW M m Λ₀ lam u.1 φ *
                ∑ idx_u : (∀ Δ : ↥u.1, Fin (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).length),
                ∑ b_u : (∀ Δ : ↥u.1,
                  Fin ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get (idx_u Δ)).nVert → Bool),
                  bulkUnitFac m lam p u C edgeSites (sqAssign u) hit_u
                    (fun Δ => (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get (idx_u Δ)) b_u φ := by
              rw [← Finset.prod_coe_sort u.1]
              have hper_Δ : ∀ Δ : ↥u.1,
                  iterCoordDeriv
                    (((List.finRange (treeIncSites (B₀ := B₀) V p edgeSites u).length).filter
                      (fun a => decide (f a = none ∧ sqOf M ((treeIncSites (B₀ := B₀) V p edgeSites u).get a).1 = Δ.1))).map
                      (fun a => (treeIncSites (B₀ := B₀) V p edgeSites u).get a))
                    (bulkW M m Λ₀ lam Δ.1) φ =
                  bulkW M m Λ₀ lam Δ.1 φ *
                  ∑ i : Fin (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).length,
                  ∑ b_Δ : Fin ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).nVert → Bool,
                    ∏ v : Fin ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).nVert,
                    ∑ x : ↥Ω₀,
                      if sqOf M x.1 = Δ.1 ∧
                          ∀ k : Fin (bulkSlotList (sqAssign u) hit_u Δ).length,
                            ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).assign k = v →
                            edgeSiteOf edgeSites
                              ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) hit_u Δ).get k)) = x then
                        ((-lam) * shiftCoeff (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) (b_Δ v)) *
                        (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
                          (shiftHPow (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) (b_Δ v))) *
                        wickPoly (shiftWickDeg (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) (b_Δ v))
                          (C x x) (φ x)
                      else 0 := fun Δ => by
                let zs_Δ : Fin (bulkSlotList (sqAssign u) hit_u Δ).length → ↥Ω₀ := fun k =>
                  edgeSiteOf edgeSites ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) hit_u Δ).get k))
                have hlist_eq :
                    (((List.finRange (treeIncSites (B₀ := B₀) V p edgeSites u).length).filter
                      (fun a => decide (f a = none ∧ sqOf M ((treeIncSites (B₀ := B₀) V p edgeSites u).get a).1 = Δ.1))).map
                      (fun a => (treeIncSites (B₀ := B₀) V p edgeSites u).get a)) = List.ofFn zs_Δ := by
                  have hfr : List.finRange (treeIncSites (B₀ := B₀) V p edgeSites u).length =
                      (List.finRange (d u)).map (fun a : Fin (d u) => a.cast (hlen_u u).symm) :=
                    List.ext_getElem (by simp [hlen_u]) fun i hi1 hi2 => by simp
                  rw [hfr, List.filter_map, List.map_map]
                  have hf_comp : ((fun a : Fin (treeIncSites (B₀ := B₀) V p edgeSites u).length =>
                      decide (f a = none ∧ sqOf M ((treeIncSites (B₀ := B₀) V p edgeSites u).get a).1 = Δ.1)) ∘
                      fun a : Fin (d u) => a.cast (hlen_u u).symm) =
                      fun a : Fin (d u) => decide (hit_u a = none ∧ sqAssign u a = Δ) := funext fun a => by
                    simp only [Function.comp_apply, hsq_u u a, Subtype.ext_iff]; rfl
                  rw [hf_comp]
                  change List.map _ (bulkSlotList (sqAssign u) hit_u Δ) = List.ofFn zs_Δ
                  conv_lhs => rw [← List.ofFn_get (bulkSlotList (sqAssign u) hit_u Δ), List.map_ofFn]
                  congr 1; funext k; exact hget_u u _
                have hzs_Δ : ∀ k : Fin (bulkSlotList (sqAssign u) hit_u Δ).length, sqOf M (zs_Δ k).1 = Δ.1 := fun k => by
                  set a := (bulkSlotList (sqAssign u) hit_u Δ).get k
                  have ha := (mem_bulkSlotList_iff (sqAssign u) hit_u Δ a).mp (List.get_mem _ k)
                  have h1 := hmatch ((treeIncSlots V B₀ p u).get a)
                  have hsym : (treeSlotEquiv V B₀ p).symm ((treeIncSlots V B₀ p u).get a) = ⟨u, a⟩ :=
                    (treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩
                  rw [hsym] at h1; exact h1.trans (congrArg Subtype.val ha.2)
                rw [hlist_eq, iterCoordDeriv_bulkW_eq_faaSum M m Λ₀ lam Δ.1 _ zs_Δ hzs_Δ φ]
                congr 1
                have hmap_sum :
                    ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).map
                      fun P => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ.1 zs_Δ P v φ).sum =
                    ∑ i : Fin (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).length,
                      ∏ v : Fin ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).nVert,
                        faaVertTerm M m lam Δ.1 zs_Δ
                          ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i) v φ := by
                  conv_lhs =>
                    rw [← List.ofFn_get (faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length), List.map_ofFn]
                  exact List.sum_ofFn
                rw [hmap_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Fintype.prod_sum (fun v (b_v : Bool) =>
                  ∑ x : ↥Ω₀,
                    if sqOf M x.1 = Δ.1 ∧
                        ∀ k : Fin (bulkSlotList (sqAssign u) hit_u Δ).length,
                          ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).assign k = v →
                          edgeSiteOf edgeSites
                            ((treeIncSlots V B₀ p u).get ((bulkSlotList (sqAssign u) hit_u Δ).get k)) = x then
                      ((-lam) * shiftCoeff (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) b_v) *
                      (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
                        (shiftHPow (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) b_v)) *
                      wickPoly (shiftWickDeg (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v) b_v)
                        (C x x) (φ x)
                    else 0)]
                refine Finset.prod_congr rfl fun v _ => ?_
                unfold faaVertTerm sqVertWeight
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hc : sqOf M x.1 = Δ.1 ∧
                    ∀ k : Fin (bulkSlotList (sqAssign u) hit_u Δ).length,
                      ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).assign k = v → zs_Δ k = x
                · rw [if_pos hc, Finset.sum_congr rfl fun _ _ => if_pos hc]
                  have hfree : freeLatticeGreen (M : ℝ)⁻¹ m 0 = C x x + latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1 := by
                    rw [hC_diag x]; unfold latticeWickShift; ring
                  rw [hfree, wick4Deriv_shift_split
                    (r := ((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg v)
                    (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg_pos v)
                    (((faaPartList (bulkSlotList (sqAssign u) hit_u Δ).length).get i).deg_le_four v),
                    Fintype.sum_bool, Fintype.sum_bool]
                  ring
                · rw [if_neg hc]; exact (Finset.sum_eq_zero fun _ _ => if_neg hc).symm
              simp_rw [hper_Δ, Finset.prod_mul_distrib]
              congr 1
              · unfold blockBulkW; exact Finset.prod_coe_sort u.1 (fun Δ => bulkW M m Λ₀ lam Δ φ)
              · rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun idx_u _ => Fintype.prod_sum _
            rw [hobs_exp, hblk_exp]; ring
          · rw [if_neg hvf, if_neg (fun h => hvf (hv_iff.mpr h))]
        simp_rw [hfac_u]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun hit _ => ?_
        by_cases hval : ∀ u, HitAssignValid (hit u)
        · rw [if_pos hval]
          have hprod_t : (∏ u : ↥V, if HitAssignValid (hit u) then
              blockBulkW M m Λ₀ lam u.1 φ *
              ((∑ obsSq_u : ({r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
                  obsUnitFac p u (fs u) C edgeSites (hit u) obsSq_u φ) *
               (∑ idx_u : (∀ Δ : ↥u.1, Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
                ∑ b_u : (∀ Δ : ↥u.1,
                  Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx_u Δ)).nVert → Bool),
                  bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
                    (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx_u Δ)) b_u φ))
            else 0) =
            blockBulkW M m Λ₀ lam (V.biUnion id) φ *
            ((∏ u : ↥V, ∑ obsSq_u : ({r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
                obsUnitFac p u (fs u) C edgeSites (hit u) obsSq_u φ) *
             (∏ u : ↥V, ∑ idx_u : (∀ Δ : ↥u.1, Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
              ∑ b_u : (∀ Δ : ↥u.1,
                Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx_u Δ)).nVert → Bool),
                bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
                  (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx_u Δ)) b_u φ)) := by
            rw [← hblk_biUnion φ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun u _ => if_pos (hval u)
          rw [hprod_t, Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun obsSq _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
        · rw [if_neg hval]
          push Not at hval; obtain ⟨u₀, hu₀⟩ := hval
          exact Finset.prod_eq_zero (Finset.mem_univ u₀) (if_neg hu₀)
      simp_rw [hinteg_eq]
      have hint_term : ∀ (hit : ∀ u : ↥V, Fin (d u) → Option (Fin (nObs u)))
          (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
          (idx : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length)
          (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
          Integrable (fun φ => blockBulkW M m Λ₀ lam (V.biUnion id) φ *
            ((∏ u : ↥V, obsUnitFac p u (fs u) C edgeSites (hit u) (obsSq u) φ) *
             (∏ u : ↥V, bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
               (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ))
               (b u) φ))) (gaussianMeasureOfCov C hC) := fun hit obsSq idx b => by
        have hsp := (isSmoothPoly_blockBulkW M m Λ₀ hlam0 (V.biUnion id)).mul
          ((IsSmoothPoly.finsetProd Finset.univ fun u _ => isSmoothPoly_obsUnitFac p u (fs u) C edgeSites (hit u) (obsSq u)).mul
           (IsSmoothPoly.finsetProd Finset.univ fun u _ => isSmoothPoly_bulkUnitFac m lam p u C edgeSites (sqAssign u) (hit u)
             (fun Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) (b u)))
        exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
      rw [integral_finsetSum _ fun hit _ => by
        by_cases hv : ∀ u, HitAssignValid (hit u)
        · simp_rw [if_pos hv]
          exact integrable_finsetSum _ fun obsSq _ => integrable_finsetSum _ fun idx _ =>
            integrable_finsetSum _ fun b _ => hint_term hit obsSq idx b
        · simp_rw [if_neg hv]; exact integrable_zero _ _ _]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun hit _ => ?_
      by_cases hv : ∀ u, HitAssignValid (hit u)
      · rw [if_pos hv]; simp_rw [if_pos hv]
        rw [integral_finsetSum _ fun obsSq _ => integrable_finsetSum _ fun idx _ =>
          integrable_finsetSum _ fun b _ => hint_term hit obsSq idx b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun obsSq _ => ?_
        rw [integral_finsetSum _ fun idx _ => integrable_finsetSum _ fun b _ => hint_term hit obsSq idx b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [integral_finsetSum _ fun b _ => hint_term hit obsSq idx b, Finset.mul_sum]
      · rw [if_neg hv]; simp_rw [if_neg hv]; simp
    · rw [if_neg hmatch]; symm
      refine Finset.sum_eq_zero fun hit _ => ?_
      by_cases hv : ∀ u, HitAssignValid (hit u)
      · rw [if_pos hv]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => if_neg hmatch
      · exact if_neg hv
  rw [Finset.sum_congr rfl fun edgeSites _ => hterm edgeSites]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hit _ => ?_
  by_cases hv : ∀ u, HitAssignValid (hit u)
  · simp_rw [if_pos hv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun obsSq _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_comm]; rfl
  · simp_rw [if_neg hv]; simp only [Finset.sum_const_zero]

end

end SymmetryPhysics.QFT2D.Phi42D
