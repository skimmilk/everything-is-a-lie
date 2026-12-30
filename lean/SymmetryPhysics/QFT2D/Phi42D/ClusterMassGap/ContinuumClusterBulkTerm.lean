/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBulkSetup

/-!
# Single-`(P, b)` Bulk Tree-Expectation Bound

Applies `abs_integral_mul_wick_graph_sum_le` to `bulkTermSum_eq_graphIntegral` to prove
`abs_treeExpect_bulk_term_le` uniformly in `(M, Λ₀)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private theorem abs_treeExpect_bulk_term_aux {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ Λ₀) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    (P : ∀ u : ↥(toSingletons γ), FaaPart (treeIncSlots (toSingletons γ) {Δ₀} p u).length)
    (b : ∀ u : ↥(toSingletons γ), Fin (P u).nVert → Bool)
    {nV nE nLegs : ℕ}
    (eV : Fin nV ≃ Σ u : ↥(toSingletons γ), Fin (P u).nVert)
    (eE : Fin nE ≃ ↥((toSingletons γ).erase {Δ₀}))
    (eL : Fin nLegs ≃ Σ w : Fin nV, Fin (shiftWickDeg ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2))) :
    let V := toSingletons γ
    let B₀ : Finset (ℤ × ℤ) := {Δ₀}
    let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
    |bulkTermSum M m Λ₀ lam γ Δ₀ p C hC P b| ≤
      (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
      (∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) *
        ((d u : ℝ)) ^ (3 * d u)) := by
  intro V B₀ d
  have hm1 : 1 ≤ m := by linarith
  let sqV : Fin nV → ℤ × ℤ := fun w => singSq (eV w).1
  have hsqV_mem : ∀ w : Fin nV, sqV w ∈ Λ₀ := fun w => hγ_sub (singSq_mem (eV w).1)
  let slotVert : ↥(V.erase B₀) × Bool → Σ u : ↥V, Fin (P u).nVert := fun s =>
    let ia := (treeSlotEquiv V B₀ p).symm s
    ⟨ia.1, (P ia.1).assign ia.2⟩
  let uE : Fin nE → Fin nV := fun e => eV.symm (slotVert (eE e, true))
  let wE : Fin nE → Fin nV := fun e => eV.symm (slotVert (eE e, false))
  have hE_ne : ∀ e : Fin nE, uE e ≠ wE e := fun e h => by
    have h1 := eV.symm.injective h
    have hfst := congrArg Sigma.fst h1
    dsimp only [slotVert] at hfst
    rw [treeSlotEquiv_symm_fst_true, treeSlotEquiv_symm_fst_false] at hfst
    exact hp.2.1 ⟨(eE e).1, Finset.mem_of_mem_erase (eE e).2⟩ (Finset.mem_erase.mp (eE e).2).1 hfst
  let KE : Fin nE → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ := fun _ x y =>
    latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1
  let hpowOf : Fin nV → ℕ := fun w => shiftHPow ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)
  let wdegOf : Fin nV → ℕ := fun w => shiftWickDeg ((P (eV w).1).deg (eV w).2) (b (eV w).1 (eV w).2)
  let hasLoc : Fin nV → Bool := fun w => decide (hpowOf w = 1)
  let locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ := fun w x =>
    (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1) ^ (hpowOf w)
  have hloc_one : ∀ w, hasLoc w = false → ∀ x, locW w x = 1 := fun w hw x => by
    have h0 : hpowOf w = 0 := by
      have hle : hpowOf w ≤ 1 := shiftHPow_le_one _ _
      have hne : hpowOf w ≠ 1 := by simpa [hasLoc] using hw
      omega
    simp [locW, h0]
  let vert : Fin nLegs → Fin nV := fun a => (eL a).1
  have hlegDeg : ∀ w : Fin nV, legDeg vert w = wdegOf w := fun w => by
    unfold legDeg; symm
    have hbij : (Finset.univ : Finset (Fin (wdegOf w))).card =
        (Finset.univ.filter fun a : Fin nLegs => vert a = w).card :=
      Finset.card_bij (fun j _ => eL.symm ⟨w, j⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vert]⟩)
        (fun j₁ _ j₂ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (eL.symm.injective h)).2)
        (fun a ha => by
          have h := (Finset.mem_filter.mp ha).2
          rcases hL : eL a with ⟨w', j⟩
          have hw' : w' = w := by simpa [vert, hL] using h
          subst hw'
          exact ⟨j, Finset.mem_univ _, by rw [← hL, eL.symm_apply_apply]⟩)
    simpa using hbij
  have hedgeDeg : ∀ w : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card = (P (eV w).1).deg (eV w).2 := fun w => by
    have h1 : (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card =
        (Finset.univ.filter fun s : ↥(V.erase B₀) × Bool => slotVert s = eV w).card := by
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
    have h2 : (Finset.univ.filter fun a : Fin (d (eV w).1) => (P (eV w).1).assign a = (eV w).2).card =
        (Finset.univ.filter fun s : ↥(V.erase B₀) × Bool => slotVert s = eV w).card := by
      refine Finset.card_bij (fun a _ => treeSlotEquiv V B₀ p ⟨(eV w).1, a⟩)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [slotVert]; rw [(treeSlotEquiv V B₀ p).symm_apply_apply]
          exact Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp ha).2)⟩)
        (fun a₁ _ a₂ _ heq => eq_of_heq (Sigma.mk.inj_iff.mp ((treeSlotEquiv V B₀ p).injective heq)).2)
        (fun s hs => by
          have hse := (Finset.mem_filter.mp hs).2
          rcases hia : (treeSlotEquiv V B₀ p).symm s with ⟨u', a'⟩
          have hu' : u' = (eV w).1 := by
            have := congrArg Sigma.fst hse; simpa [slotVert, hia] using this
          subst hu'
          have ha' : (P (eV w).1).assign a' = (eV w).2 := by
            dsimp only [slotVert] at hse; rw [hia] at hse
            exact eq_of_heq (Sigma.mk.inj_iff.mp hse).2
          exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, by
            rw [← hia, (treeSlotEquiv V B₀ p).apply_symm_apply]⟩)
    rw [h1, ← h2]; rfl
  have hdeg : ∀ w : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card +
        legDeg vert w + (if hasLoc w then 1 else 0) ≤ 4 := fun w => by
    rw [hedgeDeg w, hlegDeg w]
    have hif : (if hasLoc w then 1 else 0) = hpowOf w := by
      have hle : hpowOf w ≤ 1 := shiftHPow_le_one _ _
      simp only [hasLoc, decide_eq_true_eq]
      split_ifs with h1 <;> omega
    rw [hif]
    exact shift_total_deg_le_four ((P (eV w).1).deg_pos (eV w).2) ((P (eV w).1).deg_le_four (eV w).2) _
  rw [bulkTermSum_eq_graphIntegral hlam0 p C hC P b eV eE (legDeg vert) hlegDeg, abs_mul]
  let coeff : ℝ := ∏ u : ↥V, ∏ v : Fin (P u).nVert, (-lam) * shiftCoeff ((P u).deg v) (b u v)
  have hB_nn : 0 ≤ (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card := by positivity
  have hmain := abs_integral_mul_wick_graph_sum_le hM hm8 hmδ Λ₀ C hC hC_entry
    (isSmoothPoly_blockBulkW M m Λ₀ hlam0 γ) hB_nn
    (blockBulkW_L2_le hM hm1 hmδ Λ₀ hlam0 hlam1 hγ_sub C hC hC_le hC_diag)
    sqV hsqV_mem uE wE hE_ne KE hasLoc locW hloc_one vert hdeg
  have hcoeff_le : |coeff| ≤ ∏ u : ↥V, (24 : ℝ) ^ (d u) := by
    dsimp only [coeff]; rw [Finset.abs_prod]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun u _ => ?_
    rw [Finset.abs_prod]
    calc (∏ v : Fin (P u).nVert, |(-lam) * shiftCoeff ((P u).deg v) (b u v)|)
        ≤ ∏ _v : Fin (P u).nVert, (24 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun v _ => by
          rw [abs_mul, abs_neg, abs_of_nonneg hlam0]
          calc lam * |shiftCoeff ((P u).deg v) (b u v)| ≤ 1 * 24 :=
                mul_le_mul hlam1 (abs_shiftCoeff_le _ _) (abs_nonneg _) zero_le_one
            _ = 24 := one_mul 24
      _ = (24 : ℝ) ^ (P u).nVert := by simp
      _ ≤ (24 : ℝ) ^ (d u) := pow_le_pow_right₀ (by norm_num) (P u).nVert_le
  have hloc_le : (∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true),
        sqLocL4 M Λ₀ (sqV w) (locW w)) ≤ ∏ u : ↥V, bulkShiftL4Bound ^ (d u) := by
    have h1 : (∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true),
          sqLocL4 M Λ₀ (sqV w) (locW w)) ≤
        ∏ _w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true), bulkShiftL4Bound :=
      Finset.prod_le_prod (fun _ _ => sqLocL4_nonneg ..) fun w hw => by
        have h1' : hpowOf w = 1 := by simpa [hasLoc] using (Finset.mem_filter.mp hw).2
        have hfn : locW w = fun x => latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 :=
          funext fun x => by simp [locW, h1']
        rw [hfn]
        exact sqLocL4_wickShift_le hM hm1 hmδ (hsqV_mem w)
    have hcard_le : (Finset.univ.filter (fun w : Fin nV => hasLoc w = true)).card ≤ nV :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin nV)
    have hcard_nV : nV = ∑ u : ↥V, (P u).nVert := by
      have := Fintype.card_congr eV
      simpa [Fintype.card_sigma] using this
    calc _ ≤ bulkShiftL4Bound ^ (Finset.univ.filter (fun w : Fin nV => hasLoc w = true)).card := by
          simpa using h1
      _ ≤ bulkShiftL4Bound ^ nV := pow_le_pow_right₀ one_le_bulkShiftL4Bound hcard_le
      _ = bulkShiftL4Bound ^ (∑ u : ↥V, (P u).nVert) := by rw [hcard_nV]
      _ = ∏ u : ↥V, bulkShiftL4Bound ^ (P u).nVert := (prod_const_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ u : ↥V, bulkShiftL4Bound ^ (d u) :=
          Finset.prod_le_prod (fun _ _ => by positivity [one_le_bulkShiftL4Bound]) fun u _ =>
            pow_le_pow_right₀ one_le_bulkShiftL4Bound (P u).nVert_le
  have hpair_le : (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ≤
      ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
    rw [Fintype.prod_equiv eE _ (fun e => sqPairL4 M Λ₀ (sqV (uE (eE.symm e)))
      (sqV (wE (eE.symm e))) (KE (eE.symm e))) (fun e => by simp)]
    refine Finset.prod_le_prod (fun _ _ => sqPairL4_nonneg ..) fun e _ => ?_
    have h1 : sqV (uE (eE.symm e)) = singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩) := by
      dsimp only [sqV, uE, slotVert]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
      congr 1; exact treeSlotEquiv_symm_fst_true V B₀ p e
    have h2 : sqV (wE (eE.symm e)) = singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
      dsimp only [sqV, wE, slotVert]; rw [eV.apply_symm_apply, eE.apply_symm_apply]
      congr 1; exact treeSlotEquiv_symm_fst_false V B₀ p e
    rw [h1, h2]
    exact sqPairL4_dirichlet_le hM hm1 hmδ (hγ_sub (singSq_mem _)) (hγ_sub (singSq_mem _))
  let nLegSq : ℤ × ℤ → ℕ := fun Δ => (Finset.univ.filter fun a : Fin nLegs => sqV (vert a) = Δ).card
  have hnLegSq_le : ∀ u : ↥V, nLegSq (singSq u) ≤ 3 * d u := fun u => by
    have hcard : nLegSq (singSq u) = ∑ v : Fin (P u).nVert,
        shiftWickDeg ((P u).deg v) (b u v) := by
      have h1 : nLegSq (singSq u) = ∑ w ∈ Finset.univ.filter (fun w : Fin nV => sqV w = singSq u),
          legDeg vert w := by
        dsimp only [nLegSq, legDeg]
        rw [Finset.card_eq_sum_card_fiberwise (f := vert)
          (t := Finset.univ.filter fun w : Fin nV => sqV w = singSq u)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
        refine Finset.sum_congr rfl fun w hw => congrArg Finset.card ?_
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp hw).2, h⟩⟩
      rw [h1]; symm
      refine Finset.sum_bij (fun v _ => eV.symm ⟨u, v⟩)
        (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sqV]⟩)
        (fun v₁ _ v₂ _ heq => eq_of_heq (Sigma.mk.inj_iff.mp (eV.symm.injective heq)).2)
        (fun w hw => by
          rcases hv : eV w with ⟨u', v⟩
          have hu' : u' = u := singSq_injective (by simpa [sqV, hv] using (Finset.mem_filter.mp hw).2)
          subst hu'
          exact ⟨v, Finset.mem_univ _, by rw [← hv, eV.symm_apply_apply]⟩)
        (fun v _ => by rw [hlegDeg (eV.symm ⟨u, v⟩)]; dsimp only [wdegOf]; rw [eV.apply_symm_apply])
    rw [hcard]
    calc (∑ v : Fin (P u).nVert, shiftWickDeg ((P u).deg v) (b u v))
        ≤ ∑ _v : Fin (P u).nVert, 3 := Finset.sum_le_sum fun v _ => shiftWickDeg_le_three _ _
      _ = 3 * (P u).nVert := by simp [mul_comm]
      _ ≤ 3 * d u := Nat.mul_le_mul_left 3 (P u).nVert_le
  have hlegs_prod_le : (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) ≤
      ∏ u : ↥V, (27 : ℝ) ^ (d u) * (d u : ℝ) ^ (3 * d u) := by
    have hfib : (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) =
        ∏ u : ↥V, (nLegSq (singSq u) : ℝ) ^ (nLegSq (singSq u)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun a : Fin nLegs => (eV (vert a)).1)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hset : (Finset.univ.filter fun a : Fin nLegs => (eV (vert a)).1 = u) =
          Finset.univ.filter fun a : Fin nLegs => sqV (vert a) = singSq u := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sqV]
        exact ⟨fun h => by rw [h], fun h => singSq_injective h⟩
      rw [hset]
      calc (∏ a ∈ Finset.univ.filter (fun a : Fin nLegs => sqV (vert a) = singSq u),
              (nLegSq (sqV (vert a)) : ℝ))
          = ∏ _a ∈ Finset.univ.filter (fun a : Fin nLegs => sqV (vert a) = singSq u),
              (nLegSq (singSq u) : ℝ) :=
            Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = (nLegSq (singSq u) : ℝ) ^ (nLegSq (singSq u)) := by rw [Finset.prod_const]
    rw [hfib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun u _ => ?_
    have h1 : (nLegSq (singSq u) : ℝ) ^ (nLegSq (singSq u)) ≤ (3 * (d u : ℝ)) ^ (3 * d u) := by
      by_cases h0 : nLegSq (singSq u) = 0
      · rw [h0, pow_zero]
        by_cases hd0 : d u = 0
        · simp [hd0]
        · exact one_le_pow₀ (by
            have : (1 : ℝ) ≤ (d u : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
            linarith)
      · have hdu_pos : 1 ≤ 3 * d u := by have := hnLegSq_le u; omega
        have h3d_ge1 : (1 : ℝ) ≤ 3 * (d u : ℝ) := by exact_mod_cast hdu_pos
        calc (nLegSq (singSq u) : ℝ) ^ (nLegSq (singSq u))
            ≤ (3 * (d u : ℝ)) ^ (nLegSq (singSq u)) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnLegSq_le u) _
          _ ≤ (3 * (d u : ℝ)) ^ (3 * d u) := pow_le_pow_right₀ h3d_ge1 (hnLegSq_le u)
    calc (nLegSq (singSq u) : ℝ) ^ (nLegSq (singSq u))
        ≤ (3 * (d u : ℝ)) ^ (3 * d u) := h1
      _ = (27 : ℝ) ^ (d u) * (d u : ℝ) ^ (3 * d u) := by
          rw [mul_pow, pow_mul]; norm_num
  have hwick_pow_le : (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs ≤
      ∏ u : ↥V, (bulkWickLegBound ^ 3) ^ (d u) := by
    have hsum_legs : nLegs = ∑ u : ↥V, nLegSq (singSq u) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun a : Fin nLegs => (eV (vert a)).1)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      rw [h]
      refine Finset.sum_congr rfl fun u _ => congrArg Finset.card ?_
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sqV]
      exact ⟨fun h => by rw [h], fun h => singSq_injective h⟩
    have hbase : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound := by
      calc Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)
          ≤ Real.sqrt (50 * freeGreenSqL4Const) := Real.sqrt_le_sqrt
            (div_le_self (by positivity [freeGreenSqL4Const_pos.le]) (Real.one_le_sqrt.mpr hm1))
        _ ≤ bulkWickLegBound := le_max_right _ _
    calc (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs
        ≤ bulkWickLegBound ^ nLegs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase _
      _ ≤ bulkWickLegBound ^ (∑ u : ↥V, 3 * d u) := pow_le_pow_right₀ one_le_bulkWickLegBound
          (by rw [hsum_legs]; exact Finset.sum_le_sum fun u _ => hnLegSq_le u)
      _ = ∏ u : ↥V, bulkWickLegBound ^ (3 * d u) := (prod_const_pow_eq_pow_sum _ _ _).symm
      _ = ∏ u : ↥V, (bulkWickLegBound ^ 3) ^ (d u) :=
          Finset.prod_congr rfl fun u _ => pow_mul bulkWickLegBound 3 (d u)
  have hprod_comb : (∏ u : ↥V, (24 : ℝ) ^ (d u)) * (∏ u : ↥V, bulkShiftL4Bound ^ (d u)) *
      (∏ u : ↥V, (27 : ℝ) ^ (d u) * (d u : ℝ) ^ (3 * d u)) *
      (∏ u : ↥V, (bulkWickLegBound ^ 3) ^ (d u)) =
      ∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) *
        (d u : ℝ) ^ (3 * d u) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [mul_pow, mul_pow, mul_pow]; ring
  set a1 : ℝ := ∏ w ∈ Finset.univ.filter (fun w : Fin nV => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w)
  set a2 : ℝ := ∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)
  set a3 : ℝ := ∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)
  set a4 : ℝ := (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs
  set b0 : ℝ := (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card
  set b1 : ℝ := ∏ u : ↥V, bulkShiftL4Bound ^ (d u)
  set b2 : ℝ := ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
      Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
  set b3 : ℝ := ∏ u : ↥V, (27 : ℝ) ^ (d u) * (d u : ℝ) ^ (3 * d u)
  set b4 : ℝ := ∏ u : ↥V, (bulkWickLegBound ^ 3) ^ (d u)
  set c0 : ℝ := ∏ u : ↥V, (24 : ℝ) ^ (d u)
  have hnn2 : 0 ≤ a2 := Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..
  have hnn3 : 0 ≤ a3 := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hnn4 : 0 ≤ a4 := by positivity
  have hnn1' : 0 ≤ b1 := Finset.prod_nonneg fun _ _ => by positivity [one_le_bulkShiftL4Bound]
  have hnn2' : 0 ≤ b2 := Finset.prod_nonneg fun _ _ => by positivity [freeGreenSqL4Const_pos.le]
  have hnn3' : 0 ≤ b3 := Finset.prod_nonneg fun _ _ => by positivity
  have hnnc0 : 0 ≤ c0 := Finset.prod_nonneg fun _ _ => by positivity
  have hstep1 : |coeff| * _ ≤ c0 * (b0 * a1 * a2 * a3 * a4) :=
    mul_le_mul hcoeff_le hmain (abs_nonneg _) hnnc0
  have hstep2 : b0 * a1 * a2 * a3 * a4 ≤ b0 * b1 * b2 * b3 * b4 := by
    have h1 : b0 * a1 ≤ b0 * b1 := mul_le_mul_of_nonneg_left hloc_le hB_nn
    have h2 : b0 * a1 * a2 ≤ b0 * b1 * b2 := mul_le_mul h1 hpair_le hnn2 (mul_nonneg hB_nn hnn1')
    have h3 : b0 * a1 * a2 * a3 ≤ b0 * b1 * b2 * b3 :=
      mul_le_mul h2 hlegs_prod_le hnn3 (mul_nonneg (mul_nonneg hB_nn hnn1') hnn2')
    exact mul_le_mul h3 hwick_pow_le hnn4 (mul_nonneg (mul_nonneg (mul_nonneg hB_nn hnn1') hnn2') hnn3')
  calc |coeff| * _ ≤ c0 * (b0 * a1 * a2 * a3 * a4) := hstep1
    _ ≤ c0 * (b0 * b1 * b2 * b3 * b4) := mul_le_mul_of_nonneg_left hstep2 hnnc0
    _ = b0 * b2 * (c0 * b1 * b3 * b4) := by ring
    _ = b0 * b2 * ∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) *
          (d u : ℝ) ^ (3 * d u) := by rw [hprod_comb]

/-- Bounds a single `(P, b)` Faà di Bruno / Wick-shift graph term `bulkTermSum` in `treeExpect`
for a bulk polymer `γ ⊆ Λ₀` via `abs_integral_mul_wick_graph_sum_le`. -/
theorem abs_treeExpect_bulk_term_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ Λ₀) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    (P : ∀ u : ↥(toSingletons γ), FaaPart (treeIncSlots (toSingletons γ) {Δ₀} p u).length)
    (b : ∀ u : ↥(toSingletons γ), Fin (P u).nVert → Bool) :
    let V := toSingletons γ
    let B₀ : Finset (ℤ × ℤ) := {Δ₀}
    let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
    |bulkTermSum M m Λ₀ lam γ Δ₀ p C hC P b| ≤
      (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
      (∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) *
        ((d u : ℝ)) ^ (3 * d u)) :=
  abs_treeExpect_bulk_term_aux hM hm8 hmδ Λ₀ hlam0 hlam1 hγ_sub hΔ₀ hp C hC hC_le hC_diag hC_entry P b
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm

end

end SymmetryPhysics.QFT2D.Phi42D
