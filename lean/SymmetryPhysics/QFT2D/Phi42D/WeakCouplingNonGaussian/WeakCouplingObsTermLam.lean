/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsTerm
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingBulkTermLam

/-!
# `lam²` Factor for Single-Assignment Observable-Block Tree Expectations

Refines `abs_treeExpect_obs_term_le` with the explicit `lam ^ 2` factor whenever the total
number of bulk Faà di Bruno vertices satisfies `2 ≤ ∑ u, ∑ Δ, (P u Δ).nVert` (`0 ≤ lam ≤ 1`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private theorem abs_obs_blk_coeff_le_lam_sq
    {V : Finset (Finset (ℤ × ℤ))} {d : ↥V → ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {nSlot : ∀ u : ↥V, ↥u.1 → ℕ} (hslot_sum : ∀ u : ↥V, ∑ Δ : ↥u.1, nSlot u Δ ≤ d u)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (nSlot u Δ))
    (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → Bool)
    (hlocVal : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → ℝ)
    (hloc_nn : ∀ u Δ v, 0 ≤ hlocVal u Δ v)
    (hloc_le : ∀ u Δ v, hlocVal u Δ v ≤ bulkShiftL4Bound)
    (hlam_cnt : 2 ≤ ∑ u : ↥V, ∑ Δ : ↥u.1, (P u Δ).nVert) :
    |∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
        ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v))| *
      (∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert, hlocVal u Δ v) ≤
      lam ^ 2 * ∏ u : ↥V, (24 * bulkShiftL4Bound) ^ (d u) := by
  have hsplit : (∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
        ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v))) =
      (-lam) ^ (∑ u : ↥V, ∑ Δ : ↥u.1, (P u Δ).nVert) *
      ∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert, shiftCoeff ((P u Δ).deg v) (b u Δ v) := by
    have hinner : ∀ u : ↥V,
        (∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert, (-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v)) =
        (-lam) ^ (∑ Δ : ↥u.1, (P u Δ).nVert) *
          ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert, shiftCoeff ((P u Δ).deg v) (b u Δ v) := fun u => by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [prod_const_pow_eq_pow_sum]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, prod_const_pow_eq_pow_sum]
  rw [hsplit, abs_mul, abs_pow, abs_neg, abs_of_nonneg hlam0, mul_assoc]
  have hlam_pow : lam ^ (∑ u : ↥V, ∑ Δ : ↥u.1, (P u Δ).nVert) ≤ lam ^ 2 :=
    pow_le_pow_of_le_one hlam0 hlam1 hlam_cnt
  have hrest_le : |∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
        shiftCoeff ((P u Δ).deg v) (b u Δ v)| *
      (∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert, hlocVal u Δ v) ≤
      ∏ u : ↥V, (24 * bulkShiftL4Bound) ^ (d u) := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hloc_nn _ _ _)) fun u _ => ?_
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    calc (∏ Δ : ↥u.1, |∏ v : Fin (P u Δ).nVert, shiftCoeff ((P u Δ).deg v) (b u Δ v)| *
            ∏ v : Fin (P u Δ).nVert, hlocVal u Δ v)
        ≤ ∏ Δ : ↥u.1, (24 * bulkShiftL4Bound) ^ (P u Δ).nVert :=
          Finset.prod_le_prod (fun _ _ => mul_nonneg (abs_nonneg _)
            (Finset.prod_nonneg fun _ _ => hloc_nn _ _ _)) fun Δ _ => by
            rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
            calc _ ≤ ∏ _v : Fin (P u Δ).nVert, (24 * bulkShiftL4Bound) :=
                  Finset.prod_le_prod (fun _ _ => mul_nonneg (abs_nonneg _) (hloc_nn _ _ _)) fun v _ =>
                    mul_le_mul (abs_shiftCoeff_le _ _) (hloc_le u Δ v) (hloc_nn u Δ v) (by norm_num)
              _ = (24 * bulkShiftL4Bound) ^ (P u Δ).nVert := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (24 * bulkShiftL4Bound) ^ (∑ Δ : ↥u.1, (P u Δ).nVert) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ (24 * bulkShiftL4Bound) ^ (d u) := pow_le_pow_right₀ (by linarith [one_le_bulkShiftL4Bound])
            ((Finset.sum_le_sum fun Δ _ => (P u Δ).nVert_le).trans (hslot_sum u))
  exact mul_le_mul hlam_pow hrest_le
    (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => hloc_nn _ _ _)) (sq_nonneg lam)

set_option maxHeartbeats 400000 in
private theorem abs_obsTermSum_le_lam_sq_aux {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {V : Finset (Finset (ℤ × ℤ))} (hdisj : DisjointBlockFamily V) (hV_sub : ∀ B ∈ V, B ⊆ Λ₀)
    {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (Mf : ↥V → ℝ) (hMf1 : ∀ u, 1 ≤ Mf u) (hfs_bd : ∀ u r x, |fs u r x| ≤ Mf u)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (hhit : ∀ u, HitAssignValid (hit u))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → Bool)
    (hlam_cnt : 2 ≤ ∑ u : ↥V, ∑ Δ : ↥u.1, (P u Δ).nVert)
    {nV nE nLegs : ℕ}
    (eV : Fin nV ≃ ObsGraphVert p nObs sqAssign hit P)
    (eE : Fin nE ≃ ↥(V.erase B₀))
    (eL : Fin nLegs ≃ Σ w : Fin nV, Fin (match eV w with
      | Sum.inl ⟨u, r⟩ => if ∃ a, hit u a = some r then 0 else 1
      | Sum.inr ⟨u, Δ, v⟩ => shiftWickDeg ((P u Δ).deg v) (b u Δ v))) :
    let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
    |obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq P b| ≤
      lam ^ 2 * ((∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ))) *
      (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
        ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u))) := by
  intro d
  classical
  have hm1 : 1 ≤ m := by linarith
  let sqV : Fin nV → ℤ × ℤ := fun w => obsVertSq p nObs sqAssign hit obsSq P (eV w)
  let blkV : Fin nV → ↥V := fun w => obsVertBlock p nObs sqAssign hit P (eV w)
  have hsqV_blk : ∀ w : Fin nV, sqV w ∈ (blkV w).1 := fun w => by
    dsimp only [sqV, blkV]
    cases hv : eV w with
    | inl ur =>
      rcases ur with ⟨u, r⟩; dsimp only [obsVertSq, obsVertBlock]
      split_ifs with h
      · exact (sqAssign u h.choose).2
      · exact (obsSq u ⟨r, h⟩).2
    | inr udv => rcases udv with ⟨u, Δ, v⟩; exact Δ.2
  have hsqV_mem : ∀ w : Fin nV, sqV w ∈ Λ₀ := fun w => hV_sub (blkV w).1 (blkV w).2 (hsqV_blk w)
  let uE : Fin nE → Fin nV := fun e => eV.symm (obsSlotVert p nObs sqAssign hit P (eE e, true))
  let wE : Fin nE → Fin nV := fun e => eV.symm (obsSlotVert p nObs sqAssign hit P (eE e, false))
  have hE_ne : ∀ e : Fin nE, uE e ≠ wE e := fun e h => by
    have h1 := congrArg (obsVertBlock p nObs sqAssign hit P) (eV.symm.injective h)
    rw [obsVertBlock_slotVert, obsVertBlock_slotVert, treeSlotEquiv_symm_fst_true,
      treeSlotEquiv_symm_fst_false] at h1
    exact hp.2.1 ⟨(eE e).1, Finset.mem_of_mem_erase (eE e).2⟩ (Finset.mem_erase.mp (eE e).2).1 h1
  let KE : Fin nE → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ := fun _ x y =>
    latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1
  let wdegOf : Fin nV → ℕ := fun w => match eV w with
    | Sum.inl ⟨u, r⟩ => if ∃ a, hit u a = some r then 0 else 1
    | Sum.inr ⟨u, Δ, v⟩ => shiftWickDeg ((P u Δ).deg v) (b u Δ v)
  let hasLoc : Fin nV → Bool := fun w => match eV w with
    | Sum.inl _ => true
    | Sum.inr ⟨u, Δ, v⟩ => decide (shiftHPow ((P u Δ).deg v) (b u Δ v) = 1)
  let locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ := fun w x => match eV w with
    | Sum.inl ⟨u, r⟩ => fs u r x
    | Sum.inr ⟨u, Δ, v⟩ =>
        (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^ (shiftHPow ((P u Δ).deg v) (b u Δ v))
  have hloc_one : ∀ w, hasLoc w = false → ∀ x, locW w x = 1 := fun w hw x => by
    dsimp only [hasLoc, locW] at hw ⊢
    cases hv : eV w with
    | inl _ => rw [hv] at hw; cases hw
    | inr udv =>
      rcases udv with ⟨u, Δ, v⟩; rw [hv] at hw
      have hle : shiftHPow ((P u Δ).deg v) (b u Δ v) ≤ 1 := shiftHPow_le_one _ _
      have hne : shiftHPow ((P u Δ).deg v) (b u Δ v) ≠ 1 := by simpa using hw
      have h0 : shiftHPow ((P u Δ).deg v) (b u Δ v) = 0 := by omega
      simp [h0]
  let vert : Fin nLegs → Fin nV := fun a => (eL a).1
  have hlegDeg : ∀ w : Fin nV, legDeg vert w = wdegOf w := fun w => by
    unfold legDeg; symm
    have hbij : (Finset.univ : Finset (Fin (wdegOf w))).card =
        (Finset.univ.filter fun a : Fin nLegs => vert a = w).card :=
      Finset.card_bij (fun j _ => eL.symm ⟨w, j⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vert]⟩)
        (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (eL.symm.injective h)).2)
        (fun a ha => by
          rcases hL : eL a with ⟨w', j⟩
          have hw' : w' = w := by simpa [vert, hL] using (Finset.mem_filter.mp ha).2
          subst hw'
          exact ⟨j, Finset.mem_univ _, by rw [← hL, eL.symm_apply_apply]⟩)
    simpa using hbij
  have hedgeDeg_eq : ∀ w : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card =
      (Finset.univ.filter fun ia : (Σ u : ↥V, Fin (d u)) =>
        obsSlotVertOf p nObs sqAssign hit P ia = eV w).card := fun w => by
    have h1 : (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card =
        (Finset.univ.filter fun s : ↥(V.erase B₀) × Bool =>
          obsSlotVert p nObs sqAssign hit P s = eV w).card := by
      refine Finset.card_bij (fun e _ => (eE e, decide (uE e = w)))
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases (Finset.mem_filter.mp he).2 with h | h
          · simp only [h, decide_true]; exact eV.symm.injective (by simp [uE, h])
          · have hne : uE e ≠ w := fun hu => hE_ne e (hu.trans h.symm)
            simp only [hne, decide_false]; exact eV.symm.injective (by simp [wE, h])⟩)
        (fun e₁ _ e₂ _ heq => eE.injective (Prod.mk.inj heq).1)
        (fun s hs => by
          have hse := (Finset.mem_filter.mp hs).2
          refine ⟨eE.symm s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · cases hb : s.2 with
            | true => left; dsimp only [uE]; rw [eE.apply_symm_apply, ← hb, hse, eV.symm_apply_apply]
            | false => right; dsimp only [wE]; rw [eE.apply_symm_apply, ← hb, hse, eV.symm_apply_apply]
          · apply Prod.ext
            · simp
            · cases hb : s.2 with
              | true =>
                have hu : uE (eE.symm s.1) = w := by
                  dsimp only [uE]; rw [eE.apply_symm_apply, ← hb, hse, eV.symm_apply_apply]
                simp [hu]
              | false =>
                have hw' : wE (eE.symm s.1) = w := by
                  dsimp only [wE]; rw [eE.apply_symm_apply, ← hb, hse, eV.symm_apply_apply]
                have hne : uE (eE.symm s.1) ≠ w := fun hu => hE_ne (eE.symm s.1) (hu.trans hw'.symm)
                simp [hne])
    rw [h1]
    exact Finset.card_bij (fun s _ => (treeSlotEquiv V B₀ p).symm s)
      (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h => (treeSlotEquiv V B₀ p).symm.injective h)
      (fun ia hia => ⟨treeSlotEquiv V B₀ p ia,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          unfold obsSlotVert; rw [(treeSlotEquiv V B₀ p).symm_apply_apply]
          exact (Finset.mem_filter.mp hia).2⟩,
        (treeSlotEquiv V B₀ p).symm_apply_apply ia⟩)
  have hdeg : ∀ w : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card +
        legDeg vert w + (if hasLoc w then 1 else 0) ≤ 4 := fun w => by
    rw [hedgeDeg_eq w, hlegDeg w]
    have hdeg_vert : ∀ vv : ObsGraphVert p nObs sqAssign hit P,
        (Finset.univ.filter fun ia : (Σ u : ↥V, Fin (d u)) =>
          obsSlotVertOf p nObs sqAssign hit P ia = vv).card +
        (match vv with
          | Sum.inl ⟨u, r⟩ => if ∃ a, hit u a = some r then 0 else 1
          | Sum.inr ⟨u, Δ, v⟩ => shiftWickDeg ((P u Δ).deg v) (b u Δ v)) +
        (if (match vv with
          | Sum.inl _ => true
          | Sum.inr ⟨u, Δ, v⟩ => decide (shiftHPow ((P u Δ).deg v) (b u Δ v) = 1)) = true then 1 else 0) ≤ 4 := by
      intro vv; cases vv with
      | inl ur =>
        rcases ur with ⟨u, r⟩; dsimp only
        by_cases hr : ∃ a, hit u a = some r
        · have hcard1 : (Finset.univ.filter fun ia : (Σ u : ↥V, Fin (d u)) =>
              obsSlotVertOf p nObs sqAssign hit P ia = Sum.inl ⟨u, r⟩).card ≤ 1 := by
            refine (Finset.card_le_card (s := _) (t := {⟨u, hr.choose⟩}) fun ia hia => ?_).trans (by simp)
            have hs := (Finset.mem_filter.mp hia).2
            rcases ia with ⟨u', a'⟩; unfold obsSlotVertOf at hs; dsimp only at hs
            split at hs
            · rename_i r' hst
              have hmk := Sum.inl.inj hs
              have hu' : u' = u := congrArg Sigma.fst hmk; subst hu'
              have hr' : r' = r := eq_of_heq (Sigma.mk.inj_iff.mp hmk).2; subst hr'
              exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (hhit u' a' hr.choose r' hst hr.choose_spec)))
            · cases hs
          rw [if_pos hr]; simp only [ite_true]; omega
        · have hcard0 : (Finset.univ.filter fun ia : (Σ u : ↥V, Fin (d u)) =>
              obsSlotVertOf p nObs sqAssign hit P ia = Sum.inl ⟨u, r⟩).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ia _ hs; rcases ia with ⟨u', a'⟩; unfold obsSlotVertOf at hs; dsimp only at hs
            split at hs
            · rename_i r' hst
              have hmk := Sum.inl.inj hs
              have hu' : u' = u := congrArg Sigma.fst hmk; subst hu'
              have hr' : r' = r := eq_of_heq (Sigma.mk.inj_iff.mp hmk).2; subst hr'
              exact hr ⟨a', hst⟩
            · cases hs
          rw [hcard0, if_neg hr]; simp
      | inr udv =>
        rcases udv with ⟨u, Δ, v⟩; dsimp only
        have hcard_blk : (Finset.univ.filter fun ia : (Σ u : ↥V, Fin (d u)) =>
              obsSlotVertOf p nObs sqAssign hit P ia = Sum.inr ⟨u, Δ, v⟩).card = (P u Δ).deg v := by
          symm; unfold FaaPart.deg
          refine Finset.card_bij (fun k _ => ⟨u, (bulkSlotList (sqAssign u) (hit u) Δ).get k⟩)
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [obsSlotVertOf_bulkSlot, (Finset.mem_filter.mp hk).2]⟩)
            (fun k₁ _ k₂ _ heq =>
              (List.Nodup.get_inj_iff (bulkSlotList_nodup (sqAssign u) (hit u) Δ) (i := k₁) (j := k₂)).mp
                (eq_of_heq (Sigma.mk.inj_iff.mp heq).2))
            (fun ia hia => by
              rcases ia with ⟨u', a'⟩; have hs := (Finset.mem_filter.mp hia).2
              unfold obsSlotVertOf at hs; dsimp only at hs
              split at hs
              · cases hs
              · rename_i hst
                have hmk := Sum.inr.inj hs
                have hu' : u' = u := congrArg Sigma.fst hmk; subst hu'
                have hmk2 : (⟨sqAssign u' a', (P u' (sqAssign u' a')).assign
                    (bulkSlotPos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩)⟩ :
                    Σ Δ : ↥u'.1, Fin (P u' Δ).nVert) = ⟨Δ, v⟩ := eq_of_heq (Sigma.mk.inj_iff.mp hmk).2
                have hΔ' : sqAssign u' a' = Δ := congrArg Sigma.fst hmk2; subst hΔ'
                have hv' : (P u' (sqAssign u' a')).assign
                    (bulkSlotPos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩) = v :=
                  eq_of_heq (Sigma.mk.inj_iff.mp hmk2).2
                exact ⟨bulkSlotPos (sqAssign u') (hit u') (sqAssign u' a') a' ⟨hst, rfl⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩,
                  Sigma.ext rfl (heq_of_eq (bulkSlotList_get_pos _ _ _ a' ⟨hst, rfl⟩))⟩)
        rw [hcard_blk]
        exact shift_deg_le_four ((P u Δ).deg_pos v) ((P u Δ).deg_le_four v) (b u Δ v)
    exact hdeg_vert (eV w)
  rw [obsTermSum_eq_graphIntegral hlam0 p nObs fs C hC sqAssign hit hhit obsSq P b eV eE, abs_mul]
  have hB_card : (V.biUnion id).card = ∑ u : ↥V, u.1.card := by
    rw [Finset.card_biUnion (t := id) (fun B₁ hB₁ B₂ hB₂ hne => hdisj B₁ hB₁ B₂ hB₂ hne)]
    exact (Finset.sum_attach V (fun B => B.card)).symm
  have hB_le := blockBulkW_L2_le hM hm1 hmδ Λ₀ hlam0 hlam1
    (Finset.biUnion_subset (t := id).mpr fun B hB => hV_sub B hB) C hC hC_le hC_diag
  rw [hB_card] at hB_le
  have hB_eq : (max 1 (Real.sqrt sqNeuStabConst)) ^ (∑ u : ↥V, u.1.card) =
      ∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card := by rw [Finset.prod_pow_eq_pow_sum]
  have hgraph := abs_integral_mul_wick_graph_sum_le hM hm8 hmδ Λ₀ C hC hC_entry
    (isSmoothPoly_blockBulkW M m Λ₀ hlam0 (V.biUnion id))
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hB_le
    sqV hsqV_mem uE wE hE_ne KE hasLoc locW hloc_one vert hdeg
  have hgraph_eq :
      (∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
        (∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
          if ∀ w : Fin nV, sqOf M (x w).1 = sqV w then
            (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
            (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (x (uE e)).1 (x (wE e)).1) *
            (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
          else 0) ∂gaussianMeasureOfCov C hC) =
      (∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
        (∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
          if ∀ w : Fin nV, sqOf M (x w).1 = sqV w then
            (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
            (∏ e : Fin nE, KE e (x (uE e)) (x (wE e))) *
            (∏ w : Fin nV, wickPoly (legDeg vert w) (C (x w) (x w)) (φ (x w)))
          else 0) ∂gaussianMeasureOfCov C hC) := by
    congr 1; funext φ; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · congr 1; exact Finset.prod_congr rfl fun w _ => by rw [hlegDeg w]
    · rfl
  let locF : ObsGraphVert p nObs sqAssign hit P → ℝ := fun v =>
    if hasLoc (eV.symm v) = true then sqLocL4 M Λ₀ (sqV (eV.symm v)) (locW (eV.symm v)) else 1
  have hlocF_nn : ∀ v, 0 ≤ locF v := fun v => by
    dsimp only [locF]; split_ifs <;> [exact sqLocL4_nonneg ..; exact zero_le_one]
  set cAbs : ℝ := |∏ u : ↥V, ∏ Δ : ↥u.1, ∏ v : Fin (P u Δ).nVert,
      ((-lam) * shiftCoeff ((P u Δ).deg v) (b u Δ v))|
  have hloc_bound :
      cAbs * (∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true),
        sqLocL4 M Λ₀ (sqV w) (locW w)) ≤
      lam ^ 2 * ((∏ u : ↥V, (Mf u) ^ (nObs u)) * ∏ u : ↥V, (24 * bulkShiftL4Bound) ^ (d u)) := by
    have hprod_all : (∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true),
        sqLocL4 M Λ₀ (sqV w) (locW w)) =
        ∏ w : Fin nV, if hasLoc w = true then sqLocL4 M Λ₀ (sqV w) (locW w) else 1 := by
      rw [← Finset.prod_filter]
    rw [hprod_all, Fintype.prod_equiv eV _ locF (fun w => by simp [locF]), Fintype.prod_sum_type]
    have hobs_le : (∏ ur : (Σ u : ↥V, Fin (nObs u)), locF (Sum.inl ur)) ≤
        ∏ u : ↥V, (Mf u) ^ (nObs u) := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => hlocF_nn _) fun u _ => ?_
      calc (∏ r : Fin (nObs u), locF (Sum.inl ⟨u, r⟩))
          ≤ ∏ _r : Fin (nObs u), Mf u := Finset.prod_le_prod (fun _ _ => hlocF_nn _) fun r _ => by
            dsimp only [locF]; rw [if_pos (by simp [hasLoc])]
            have hlw : locW (eV.symm (Sum.inl ⟨u, r⟩)) = fs u r := funext fun x => by simp [locW]
            rw [hlw]; exact sqLocL4_le_of_bound hM (hsqV_mem _) (by linarith [hMf1 u]) (hfs_bd u r)
        _ = (Mf u) ^ (nObs u) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hblk_le : cAbs * (∏ udv : (Σ u : ↥V, Σ Δ : ↥u.1, Fin (P u Δ).nVert), locF (Sum.inr udv)) ≤
        lam ^ 2 * ∏ u : ↥V, (24 * bulkShiftL4Bound) ^ (d u) := by
      dsimp only [cAbs]
      rw [Fintype.prod_sigma]; simp_rw [Fintype.prod_sigma]
      exact abs_obs_blk_coeff_le_lam_sq hlam0 hlam1
        (fun u => sum_length_bulkSlotList_le (sqAssign u) (hit u)) P b
        (fun u Δ v => locF (Sum.inr ⟨u, Δ, v⟩))
        (fun u Δ v => hlocF_nn _)
        (fun u Δ v => by
          dsimp only [locF]; split_ifs with h
          · have hhp : shiftHPow ((P u Δ).deg v) (b u Δ v) = 1 := by simpa [hasLoc] using h
            have hlw : locW (eV.symm (Sum.inr ⟨u, Δ, v⟩)) =
                fun x => latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 :=
              funext fun x => by simp [locW, hhp]
            have hsq_eq : sqV (eV.symm (Sum.inr ⟨u, Δ, v⟩)) = Δ.1 := by simp [sqV, obsVertSq]
            rw [hlw, hsq_eq]; exact sqLocL4_wickShift_le hM hm1 hmδ (hV_sub u.1 u.2 Δ.2)
          · exact one_le_bulkShiftL4Bound)
        hlam_cnt
    have hmul := mul_le_mul hobs_le hblk_le (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => hlocF_nn _))
      (Finset.prod_nonneg fun u _ => pow_nonneg (by linarith [hMf1 u]) _)
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hedge_bound : (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ≤
      ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ)) := by
    rw [Fintype.prod_equiv eE _ (fun e => sqPairL4 M Λ₀ (sqV (uE (eE.symm e))) (sqV (wE (eE.symm e))) (KE (eE.symm e)))
      (fun e => by simp)]
    refine Finset.prod_le_prod (fun _ _ => sqPairL4_nonneg ..) fun e _ => ?_
    have hsq1 : sqV (uE (eE.symm e)) = edgeEndSqTrue p sqAssign e := by
      dsimp only [sqV, uE]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
      exact obsVertSq_slotVert p nObs sqAssign hit hhit obsSq P (e, true)
    have hsq2 : sqV (wE (eE.symm e)) = edgeEndSqFalse p sqAssign e := by
      dsimp only [sqV, wE]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
      exact obsVertSq_slotVert p nObs sqAssign hit hhit obsSq P (e, false)
    rw [hsq1, hsq2]
    exact sqPairL4_dirichlet_le hM hm1 hmδ
      (hV_sub _ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).2 (edgeEndSqTrue_mem p sqAssign e))
      (hV_sub _ (Finset.mem_of_mem_erase e.2) (edgeEndSqFalse_mem p sqAssign e))
  let legsIn : ↥V → Finset (Fin nLegs) := fun u => Finset.univ.filter fun a => blkV (vert a) = u
  have hlegs_card_le : ∀ u : ↥V, (legsIn u).card ≤ 3 * d u + nObs u := fun u => by
    have h1 : (legsIn u).card = ∑ w ∈ Finset.univ.filter (fun w : Fin nV => blkV w = u), wdegOf w := by
      have hbi : legsIn u = (Finset.univ.filter fun w : Fin nV => blkV w = u).biUnion
          (fun w => Finset.univ.filter fun a : Fin nLegs => vert a = w) := by
        ext a; simp only [legsIn, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨vert a, h, rfl⟩, fun ⟨w, hw, hwa⟩ => hwa ▸ hw⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun w _ => hlegDeg w
      · intro w₁ _ w₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
        intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, Finset.sum_filter,
      Fintype.sum_equiv eV _ (fun v => if obsVertBlock p nObs sqAssign hit P v = u then
        wdegOf (eV.symm v) else 0) (fun w => by simp [blkV]), Fintype.sum_sum_type]
    have hL : (∑ ur : (Σ u' : ↥V, Fin (nObs u')),
        if obsVertBlock p nObs sqAssign hit P (Sum.inl ur) = u then wdegOf (eV.symm (Sum.inl ur)) else 0) ≤ nObs u := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single u]
      · calc _ ≤ ∑ _r : Fin (nObs u), 1 := Finset.sum_le_sum fun r _ => by
              simp only [obsVertBlock, ite_true, wdegOf, eV.apply_symm_apply]; split_ifs <;> omega
          _ = nObs u := by simp
      · intro u' _ hne; exact Finset.sum_eq_zero fun r _ => if_neg hne
      · intro h; exact absurd (Finset.mem_univ u) h
    have hR : (∑ udv : (Σ u' : ↥V, Σ Δ : ↥u'.1, Fin (P u' Δ).nVert),
        if obsVertBlock p nObs sqAssign hit P (Sum.inr udv) = u then wdegOf (eV.symm (Sum.inr udv)) else 0) ≤ 3 * d u := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single u]
      · rw [Fintype.sum_sigma]
        calc _ ≤ ∑ Δ : ↥u.1, 3 * (bulkSlotList (sqAssign u) (hit u) Δ).length := Finset.sum_le_sum fun Δ _ => by
              calc _ ≤ ∑ _v : Fin (P u Δ).nVert, 3 := Finset.sum_le_sum fun v _ => by
                    simp only [obsVertBlock, ite_true, wdegOf, eV.apply_symm_apply]
                    exact shiftWickDeg_le_three _ _
                _ = 3 * (P u Δ).nVert := by simp [mul_comm]
                _ ≤ 3 * (bulkSlotList (sqAssign u) (hit u) Δ).length := Nat.mul_le_mul_left 3 (P u Δ).nVert_le
          _ = 3 * ∑ Δ : ↥u.1, (bulkSlotList (sqAssign u) (hit u) Δ).length := (Finset.mul_sum ..).symm
          _ ≤ 3 * d u := Nat.mul_le_mul_left 3 (sum_length_bulkSlotList_le (sqAssign u) (hit u))
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg hne
      · intro h; exact absurd (Finset.mem_univ u) h
    omega
  have hnLegs_eq : nLegs = ∑ u : ↥V, (legsIn u).card := by
    have huniv : (Finset.univ : Finset (Fin nLegs)) = Finset.univ.biUnion legsIn := by ext a; simp [legsIn]
    calc nLegs = (Finset.univ : Finset (Fin nLegs)).card := by simp
      _ = (Finset.univ.biUnion legsIn).card := congrArg Finset.card huniv
      _ = ∑ u : ↥V, (legsIn u).card := Finset.card_biUnion fun u₁ _ u₂ _ hne => by
          show Disjoint _ _; rw [Finset.disjoint_left]
          intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hleg_pow : (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs ≤
      ∏ u : ↥V, bulkWickLegBound ^ (3 * d u + nObs u) := by
    have hsqrt_le : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound := by
      unfold bulkWickLegBound
      refine le_trans (Real.sqrt_le_sqrt ?_) (le_max_right _ _)
      have h1 : (1 : ℝ) ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact div_le_self (mul_nonneg (by norm_num) freeGreenSqL4Const_pos.le) h1
    rw [hnLegs_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _) fun u _ =>
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _).trans
        (pow_le_pow_right₀ one_le_bulkWickLegBound (hlegs_card_le u))
  have hlegSq_prod : (∏ a : Fin nLegs,
      ((Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)).card : ℝ)) ≤
      ∏ u : ↥V, ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u) := by
    have huniv : (Finset.univ : Finset (Fin nLegs)) = Finset.univ.biUnion legsIn := by ext a; simp [legsIn]
    have hsplit : (∏ a : Fin nLegs,
          ((Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)).card : ℝ)) =
        ∏ u : ↥V, ∏ a ∈ legsIn u,
          ((Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)).card : ℝ) := by
      symm
      rw [← Finset.prod_biUnion (fun u₁ _ u₂ _ hne => by
        show Disjoint _ _; rw [Finset.disjoint_left]
        intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      exact Finset.prod_congr huniv.symm fun _ _ => rfl
    rw [hsplit]
    refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
    calc (∏ a ∈ legsIn u, ((Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)).card : ℝ))
        ≤ ∏ _a ∈ legsIn u, ((3 * d u + nObs u : ℕ) : ℝ) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun a ha => by
            have hu : blkV (vert a) = u := (Finset.mem_filter.mp ha).2
            have hsub : (Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)) ⊆ legsIn u := by
              intro a' ha'
              have hsq_eq : sqV (vert a') = sqV (vert a) := (Finset.mem_filter.mp ha').2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
              by_contra hne
              have hd := hdisj (blkV (vert a')).1 (blkV (vert a')).2 u.1 u.2 hne
              have hm1' := hsqV_blk (vert a'); have hm2' := hsqV_blk (vert a)
              rw [hsq_eq] at hm1'; rw [hu] at hm2'
              exact Finset.disjoint_left.mp hd hm1' hm2'
            exact_mod_cast (Finset.card_le_card hsub).trans (hlegs_card_le u)
      _ = ((3 * d u + nObs u : ℕ) : ℝ) ^ (legsIn u).card := by rw [Finset.prod_const]
      _ ≤ ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u) := pow_le_pow_self_of_le (hlegs_card_le u)
  dsimp only at hgraph
  set pStab := ∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card
  set pLoc := ∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w)
  set pEdge := ∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)
  set pLeg := ∏ a : Fin nLegs, ((Finset.univ.filter fun a' : Fin nLegs => sqV (vert a') = sqV (vert a)).card : ℝ)
  set pSqrt := (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs
  have hnn_stab : 0 ≤ pStab := Finset.prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hnn_edge : 0 ≤ pEdge := Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..
  have hnn_leg : 0 ≤ pLeg := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hnn_sqrt : 0 ≤ pSqrt := pow_nonneg (Real.sqrt_nonneg _) _
  change cAbs * |∫ φ, blockBulkW M m Λ₀ lam (V.biUnion id) φ *
      (∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
        if ∀ w : Fin nV, sqOf M (x w).1 = sqV w then
          (∏ w : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
          (∏ e : Fin nE, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) (x (uE e)).1 (x (wE e)).1) *
          (∏ w : Fin nV, wickPoly (wdegOf w) (C (x w) (x w)) (φ (x w)))
        else 0) ∂gaussianMeasureOfCov C hC| ≤ _
  rw [hgraph_eq]
  have hstep := mul_le_mul_of_nonneg_left hgraph (abs_nonneg _ : 0 ≤ cAbs)
  rw [hB_eq] at hstep
  have hcomb1 := mul_le_mul hloc_bound hedge_bound hnn_edge
    (mul_nonneg (sq_nonneg lam) (mul_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg (by linarith [hMf1 u]) _)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (by linarith [one_le_bulkShiftL4Bound]) _)))
  have hcomb2 := mul_le_mul hlegSq_prod hleg_pow hnn_sqrt
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  have hcomb3 := mul_le_mul (mul_le_mul_of_nonneg_left hcomb1 hnn_stab) hcomb2 (mul_nonneg hnn_leg hnn_sqrt)
    (mul_nonneg hnn_stab (mul_nonneg (mul_nonneg (sq_nonneg lam)
      (mul_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg (by linarith [hMf1 u]) _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (by linarith [one_le_bulkShiftL4Bound]) _)))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le)))
  refine hstep.trans ((le_of_eq (by dsimp only [pStab, pLoc, pEdge, pLeg, pSqrt]; ring)).trans (hcomb3.trans_eq ?_))
  have hprods :
      (∏ u : ↥V, (Mf u) ^ (nObs u)) * (∏ u : ↥V, (24 * bulkShiftL4Bound) ^ (d u)) *
      ((∏ u : ↥V, ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u)) *
       (∏ u : ↥V, bulkWickLegBound ^ (3 * d u + nObs u))) =
      ∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
        ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => by rw [pow_add, pow_mul, mul_pow, mul_pow]; ring
  rw [← hprods]; ring

/-- Single-assignment observable-block tree-expectation bound retaining the explicit `lam ^ 2`
factor whenever `2 ≤ ∑ u, ∑ Δ, (P u Δ).nVert`. -/
theorem abs_obsTermSum_le_lam_sq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {V : Finset (Finset (ℤ × ℤ))} (hdisj : DisjointBlockFamily V) (hV_sub : ∀ B ∈ V, B ⊆ Λ₀)
    {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (Mf : ↥V → ℝ) (hMf1 : ∀ u, 1 ≤ Mf u) (hfs_bd : ∀ u r x, |fs u r x| ≤ Mf u)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (hit : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → Option (Fin (nObs u)))
    (hhit : ∀ u, HitAssignValid (hit u))
    (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
    (P : ∀ u : ↥V, ∀ Δ : ↥u.1, FaaPart (bulkSlotList (sqAssign u) (hit u) Δ).length)
    (b : ∀ u : ↥V, ∀ Δ : ↥u.1, Fin (P u Δ).nVert → Bool)
    (hlam_cnt : 2 ≤ ∑ u : ↥V, ∑ Δ : ↥u.1, (P u Δ).nVert) :
    let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
    |obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq P b| ≤
      lam ^ 2 * ((∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ))) *
      (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
        ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u))) := by
  classical
  let eV := (Fintype.equivFin (ObsGraphVert p nObs sqAssign hit P)).symm
  let eE := (Fintype.equivFin ↥(V.erase B₀)).symm
  let eL := (Fintype.equivFin (Σ w : Fin (Fintype.card (ObsGraphVert p nObs sqAssign hit P)),
    Fin (match eV w with
      | Sum.inl ⟨u, r⟩ => if ∃ a, hit u a = some r then 0 else 1
      | Sum.inr ⟨u, Δ, v⟩ => shiftWickDeg ((P u Δ).deg v) (b u Δ v)))).symm
  exact abs_obsTermSum_le_lam_sq_aux hM hm8 hmδ Λ₀ hlam0 hlam1 hdisj hV_sub hp
    nObs fs Mf hMf1 hfs_bd C hC hC_le hC_diag hC_entry sqAssign hit hhit obsSq P b hlam_cnt eV eE eL

end

end SymmetryPhysics.QFT2D.Phi42D
