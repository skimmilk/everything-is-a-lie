/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsNbrs

/-!
# Degree-Crushed Single-Tree Expectation Bound for Observable Blocks

Combines `treeExpect_obs_eq_sum`, `abs_treeExpect_obs_term_le`, `sum_obsTreeNbrs_le`, and
`crush_block_le` to prove the unified `(M, Λ₀)`-uniform single-tree bound
`abs_treeExpect_obs_le` for arbitrary disjoint block families `V` with smeared-product
observables `obsBlockW`, preserving `bulkDegBase` on singleton bulk blocks and producing
`obsBlockRawConst` on observable blocks.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- **Unified Single-Tree Observable-Block Bound (`abs_treeExpect_obs_le`):**
for `m ≥ 32`, `m * (M : ℝ)⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, any disjoint block family `V` of nonempty
subsets of `Λ₀` with anchor map `anchor : ↥V → ℤ × ℤ`, and smeared-product block weights
`w u = obsBlockW u (fs u)`, bounds `|treeExpect|` uniformly in `(M, Λ₀)` with exact
`bulkDegBase` degree crushing on singleton bulk blocks (`u.1.card = 1 ∧ nObs u = 0`) and
`obsBlockRawConst` on general observable blocks. -/
theorem abs_treeExpect_obs_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm32 : 32 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {V : Finset (Finset (ℤ × ℤ))} (hdisj : DisjointBlockFamily V)
    (hV_sub : ∀ B ∈ V, B ⊆ Λ₀) (hV_ne : ∀ B ∈ V, B.Nonempty)
    {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    (anchor : ↥V → ℤ × ℤ) (hanchor : ∀ u : ↥V, anchor u ∈ u.1)
    (nObs : ↥V → ℕ) (fs : ∀ u : ↥V, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ u r x, sqOf M x.1 ∉ u.1 → fs u r x = 0)
    (Mf : ↥V → ℝ) (hMf1 : ∀ u, 1 ≤ Mf u) (hfs_bd : ∀ u r x, |fs u r x| ≤ Mf u)
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (hw_eq : ∀ u : ↥V, w u.1 = obsBlockW M m Λ₀ lam u.1 (fs u))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) :
    |treeExpect (m := m) (B₀ := B₀) Λ₀ w V p C hC| ≤
      (∏ u : ↥V,
        if u.1.card = 1 ∧ nObs u = 0 then
          degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
        else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (Mf u)) *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-2 * (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by
  classical
  have hm8 : 8 ≤ m := by linarith
  let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
  rw [treeExpect_obs_eq_sum hlam0 hdisj nObs fs hfs_supp w hw_eq C hC hC_diag]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let Target : ℝ :=
    (∏ u : ↥V,
      if u.1.card = 1 ∧ nObs u = 0 then
        degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
      else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (Mf u)) *
    (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
      Real.exp (-2 * (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))
  have hsq_pos : ∀ u : ↥V, (0 : ℝ) < (u.1.card : ℝ) ^ (d u) := fun u =>
    pow_pos (by exact_mod_cast (hV_ne u.1 u.2).card_pos) (d u)
  have hnn_b : 0 ≤ bulkWickLegBound := le_trans zero_le_one one_le_bulkWickLegBound
  have hnn_s : 0 ≤ bulkShiftL4Bound := le_trans zero_le_one one_le_bulkShiftL4Bound
  have hper_sq : ∀ sqAssign : (∀ u : ↥V, Fin (d u) → ↥u.1),
      |∑ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
        if ∀ u, HitAssignValid (hit u) then
          ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
          ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
          ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
            Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
            obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq
              (fun u Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) b
        else 0| ≤ (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) * Target := fun sqAssign => by
    let termBd : ℝ :=
      (∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ))) *
      (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
        ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u))
    have htermBd_nn : 0 ≤ termBd := by
      dsimp only [termBd]
      refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
        (Finset.prod_nonneg fun _ _ => mul_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
        (Finset.prod_nonneg fun u _ => mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by linarith [hMf1 u]) hnn_b) _)
          (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnn_s) (pow_nonneg hnn_b 3)) _))
          (pow_nonneg (Nat.cast_nonneg _) _))
    have hsum_le : |∑ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
          if ∀ u, HitAssignValid (hit u) then
            ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
            ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
            ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
              obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq
                (fun u Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) b
          else 0| ≤
        (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hhit_le : ∀ hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
          |if ∀ u, HitAssignValid (hit u) then
            ∑ obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
            ∑ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
            ∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
              obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq
                (fun u Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) b
          else 0| ≤
          (∏ u : ↥V, (2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd := fun hit => by
        by_cases hhit : ∀ u, HitAssignValid (hit u)
        · rw [if_pos hhit]
          have hcard_obs : (Fintype.card (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1) : ℝ) ≤
              ∏ u : ↥V, (u.1.card : ℝ) ^ (nObs u) := by
            rw [Fintype.card_pi, Nat.cast_prod]
            refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
            rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
            exact pow_le_pow_right₀ (by exact_mod_cast (hV_ne u.1 u.2).card_pos)
              ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
          have hcard_idx : (Fintype.card (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length) : ℝ) ≤
              ∏ u : ↥V, (d u : ℝ) ^ (d u) := by
            rw [Fintype.card_pi, Nat.cast_prod]
            refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
            rw [Fintype.card_pi]
            have hnat : (∏ Δ : ↥u.1, Fintype.card (Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length)) ≤
                (d u) ^ (d u) := calc
              _ = ∏ Δ : ↥u.1, (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length := by simp
              _ ≤ ∏ Δ : ↥u.1, Nat.factorial (bulkSlotList (sqAssign u) (hit u) Δ).length :=
                  Finset.prod_le_prod' fun Δ _ => faaPartList_length_le _
              _ ≤ Nat.factorial (∑ Δ : ↥u.1, (bulkSlotList (sqAssign u) (hit u) Δ).length) :=
                  prod_factorial_le_factorial_sum Finset.univ _
              _ ≤ Nat.factorial (d u) := Nat.factorial_le (sum_length_bulkSlotList_le (sqAssign u) (hit u))
              _ ≤ (d u) ^ (d u) := Nat.factorial_le_pow (d u)
            exact_mod_cast hnat
          have hcard_b : ∀ idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
              Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
              (Fintype.card (∀ u : ↥V, ∀ Δ : ↥u.1,
                Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool) : ℝ) ≤
              ∏ u : ↥V, (2 : ℝ) ^ (d u) := fun idx => by
            rw [Fintype.card_pi, Nat.cast_prod]
            refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
            rw [Fintype.card_pi]
            have hnat : (∏ Δ : ↥u.1, Fintype.card
                (Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool)) ≤
                2 ^ (d u) := by
              simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
              exact Nat.pow_le_pow_right (by omega)
                ((Finset.sum_le_sum fun Δ _ => ((faaPartList _).get (idx u Δ)).nVert_le).trans
                  (sum_length_bulkSlotList_le (sqAssign u) (hit u)))
            exact_mod_cast hnat
          have hinner : ∀ (obsSq : ∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1)
              (idx : ∀ u : ↥V, ∀ Δ : ↥u.1,
                Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
              |∑ b : (∀ u : ↥V, ∀ Δ : ↥u.1,
                  Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool),
                obsTermSum M m Λ₀ lam p nObs fs C hC sqAssign hit obsSq
                  (fun u Δ => (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)) b| ≤
              (∏ u : ↥V, (2 : ℝ) ^ (d u)) * termBd := fun obsSq idx => by
            calc _ ≤ ∑ _b : (∀ u : ↥V, ∀ Δ : ↥u.1,
                    Fin ((faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).get (idx u Δ)).nVert → Bool), termBd :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
                    abs_treeExpect_obs_term_le hM hm8 hmδ Λ₀ hlam0 hlam1 hdisj hV_sub hp
                      nObs fs Mf hMf1 hfs_bd C hC hC_le hC_diag hC_entry sqAssign hit hhit obsSq _ b)
              _ = (Fintype.card _ : ℝ) * termBd := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ ≤ (∏ u : ↥V, (2 : ℝ) ^ (d u)) * termBd := mul_le_mul_of_nonneg_right (hcard_b idx) htermBd_nn
          calc _ ≤ ∑ _obsSq : (∀ u : ↥V, {r : Fin (nObs u) // ¬ ∃ a, hit u a = some r} → ↥u.1),
                  ∑ _idx : (∀ u : ↥V, ∀ Δ : ↥u.1,
                    Fin (faaPartList (bulkSlotList (sqAssign u) (hit u) Δ).length).length),
                    (∏ u : ↥V, (2 : ℝ) ^ (d u)) * termBd :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun obsSq _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ => hinner obsSq idx))
            _ = (Fintype.card _ : ℝ) * ((Fintype.card _ : ℝ) * ((∏ u : ↥V, (2 : ℝ) ^ (d u)) * termBd)) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ (∏ u : ↥V, (u.1.card : ℝ) ^ (nObs u)) *
                  ((∏ u : ↥V, (d u : ℝ) ^ (d u)) * ((∏ u : ↥V, (2 : ℝ) ^ (d u)) * termBd)) :=
                mul_le_mul hcard_obs
                  (mul_le_mul_of_nonneg_right hcard_idx (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) htermBd_nn))
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) htermBd_nn))
                  (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
            _ = (∏ u : ↥V, (2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd := by
                have hp2 : (∏ u : ↥V, (u.1.card : ℝ) ^ (nObs u)) *
                    ((∏ u : ↥V, (d u : ℝ) ^ (d u)) * (∏ u : ↥V, (2 : ℝ) ^ (d u))) =
                    ∏ u : ↥V, (2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u) := by
                  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun u _ => by rw [mul_pow]; ring
                rw [← hp2]; ring
        · rw [if_neg hhit, abs_zero]
          exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity) (by positivity)) htermBd_nn
      calc _ ≤ ∑ _hit : (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))),
              (∏ u : ↥V, (2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd :=
            Finset.sum_le_sum fun hit _ => hhit_le hit
        _ = (Fintype.card (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))) : ℝ) *
              ((∏ u : ↥V, (2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd := by
            have hch : (Fintype.card (∀ u : ↥V, Fin (d u) → Option (Fin (nObs u))) : ℝ) =
                ∏ u : ↥V, ((nObs u + 1 : ℕ) : ℝ) ^ (d u) := by
              rw [Fintype.card_pi, Nat.cast_prod]
              exact Finset.prod_congr rfl fun u _ => by
                simp [Fintype.card_option, Fintype.card_fin]
            rw [hch, ← mul_assoc, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun u _ => by rw [mul_pow, mul_pow]; ring
    have hexp_split :
        (∏ e : ↥(V.erase B₀),
          Real.exp (-(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ))) ≤
        (∏ u : ↥V, Real.exp ((9 / 4 : ℝ) * (blockShift u.1 : ℝ)) ^ (d u) *
          Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ))) *
        (∏ e : ↥(V.erase B₀),
          Real.exp (-2 * (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by
      have h_e1 : ∀ e : ↥(V.erase B₀),
          (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) ≤
          (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ) +
            (blockShift (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 : ℝ) + (blockShift e.1 : ℝ) := fun e => by
        exact_mod_cast gridDist_anchor_both_le_shift
          (hanchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩)) (edgeEndSqTrue_mem p sqAssign e)
          (hanchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) (edgeEndSqFalse_mem p sqAssign e)
      have hsum_nbr := sum_obsTreeNbrs_le hdisj hp anchor hanchor sqAssign
      have hsum_sh := sum_deg_mul_shift (B₀ := B₀) p (fun u => (blockShift u.1 : ℝ))
      rw [← Real.exp_sum, ← Real.exp_sum, Finset.prod_mul_distrib, ← Real.exp_sum]
      have hpow_exp : (∏ u : ↥V, Real.exp ((9 / 4 : ℝ) * (blockShift u.1 : ℝ)) ^ (d u)) =
          Real.exp (∑ u : ↥V, (d u : ℝ) * ((9 / 4 : ℝ) * (blockShift u.1 : ℝ))) := by
        rw [Real.exp_sum]; exact Finset.prod_congr rfl fun u _ => (Real.exp_nat_mul _ (d u)).symm
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsum_e1 : (∑ e : ↥(V.erase B₀), (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) ≤
          (∑ e : ↥(V.erase B₀), (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ)) +
            ∑ u : ↥V, (d u : ℝ) * (blockShift u.1 : ℝ) := by
        rw [hsum_sh, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun e _ => by linarith [h_e1 e]
      have hsum_nn : 0 ≤ ∑ e : ↥(V.erase B₀),
          (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hrew1 : (∑ e : ↥(V.erase B₀), -(m / 8) * (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ)) =
          -(m / 8) * ∑ e : ↥(V.erase B₀), (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ) :=
        (Finset.mul_sum ..).symm
      have hrew2 : (∑ u : ↥V, -(1 / 4 : ℝ) * ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ)) =
          -(1 / 4 : ℝ) * ∑ u : ↥V, ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ) :=
        (Finset.mul_sum ..).symm
      have hrew3 : (∑ e : ↥(V.erase B₀), -2 * (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) =
          -2 * ∑ e : ↥(V.erase B₀), (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) := (Finset.mul_sum ..).symm
      have hrew4 : (∑ u : ↥V, (d u : ℝ) * ((9 / 4 : ℝ) * (blockShift u.1 : ℝ))) =
          (9 / 4 : ℝ) * ∑ u : ↥V, (d u : ℝ) * (blockShift u.1 : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      rw [hrew1, hrew2, hrew3, hrew4]; nlinarith
    have hprod_inv : (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) * (∏ u : ↥V, (u.1.card : ℝ) ^ (d u)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun u _ => inv_mul_cancel₀ (hsq_pos u).ne'
    refine hsum_le.trans ?_
    calc (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) * termBd
        = (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) *
          ((∏ u : ↥V, (u.1.card : ℝ) ^ (d u)) *
            (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
            (∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
            (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
              (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
              ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u)) *
            ((∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m)) *
             (∏ e : ↥(V.erase B₀), Real.exp (-(m / 8) *
               (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ))))) := by
          dsimp only [termBd]
          rw [Finset.prod_mul_distrib (s := Finset.univ (α := ↥(V.erase B₀)))]
          have h1 := congrArg (· *
            ((∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
             (∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
             (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
               (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
               ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u)) *
             ((∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m)) *
              (∏ e : ↥(V.erase B₀), Real.exp (-(m / 8) *
                (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ)))))) hprod_inv
          linarith [h1]
      _ ≤ (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) *
          ((∏ u : ↥V, (u.1.card : ℝ) ^ (d u) *
            ((((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
            ((max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card *
              ((Mf u * bulkWickLegBound) ^ (nObs u) *
                (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
                ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u))) *
            (Real.exp ((9 / 4 : ℝ) * (blockShift u.1 : ℝ)) ^ (d u) *
              Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ)))) *
           (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
              Real.exp (-2 * (gridDist (anchor (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun u _ => inv_nonneg.mpr (hsq_pos u).le)
          have hnn_pre : 0 ≤ (∏ u : ↥V, (u.1.card : ℝ) ^ (d u)) *
              (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
              (∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
              (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
                (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
                ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u)) *
              (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (Finset.prod_nonneg fun u _ => (hsq_pos u).le)
              (Finset.prod_nonneg fun _ _ => by positivity))
              (Finset.prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
              (Finset.prod_nonneg fun u _ => mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by linarith [hMf1 u]) hnn_b) _)
                (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnn_s) (pow_nonneg hnn_b 3)) _))
                (pow_nonneg (Nat.cast_nonneg _) _)))
              (Finset.prod_nonneg fun _ _ => div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _))
          have h1 := mul_le_mul_of_nonneg_left hexp_split hnn_pre
          refine (le_trans (le_of_eq (by ring)) h1).trans_eq ?_
          rw [Finset.prod_mul_distrib (s := Finset.univ (α := ↥(V.erase B₀)))]
          have hmerge :
              (∏ u : ↥V, (u.1.card : ℝ) ^ (d u)) *
              (∏ u : ↥V, (((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
              (∏ u : ↥V, (max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card) *
              (∏ u : ↥V, (Mf u * bulkWickLegBound) ^ (nObs u) *
                (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
                ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u)) *
              (∏ u : ↥V, Real.exp ((9 / 4 : ℝ) * (blockShift u.1 : ℝ)) ^ (d u) *
                Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ))) =
              ∏ u : ↥V, (u.1.card : ℝ) ^ (d u) *
                ((((nObs u + 1 : ℕ) : ℝ) * 2 * (d u : ℝ)) ^ (d u) * (u.1.card : ℝ) ^ (nObs u)) *
                ((max 1 (Real.sqrt sqNeuStabConst)) ^ u.1.card *
                  ((Mf u * bulkWickLegBound) ^ (nObs u) *
                    (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ (d u) *
                    ((3 * d u + nObs u : ℕ) : ℝ) ^ (3 * d u + nObs u))) *
                (Real.exp ((9 / 4 : ℝ) * (blockShift u.1 : ℝ)) ^ (d u) *
                  Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ))) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
              ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun u _ => by ring
          rw [← hmerge]; ring
      _ ≤ (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) * Target := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod (fun u _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hsq_pos u).le (by positivity))
                (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
                  (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by linarith [hMf1 u]) hnn_b) _)
                    (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnn_s) (pow_nonneg hnn_b 3)) _))
                    (pow_nonneg (Nat.cast_nonneg _) _))))
                (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le))
              fun u _ => crush_block_le u.1 (nObs u) (d u) (Mf u) (hMf1 u) (anchor u)
                (obsTreeNbrs p sqAssign u) (card_obsTreeNbrs_eq_len hdisj hp sqAssign u))
            (Finset.prod_nonneg fun _ _ => mul_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
            (Finset.prod_nonneg fun u _ => inv_nonneg.mpr (hsq_pos u).le)
  calc _ ≤ ∑ _sqAssign : (∀ u : ↥V, Fin (d u) → ↥u.1),
          (∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) * Target :=
        Finset.sum_le_sum fun sqAssign _ => hper_sq sqAssign
    _ = (Fintype.card (∀ u : ↥V, Fin (d u) → ↥u.1) : ℝ) *
          ((∏ u : ↥V, ((u.1.card : ℝ) ^ (d u))⁻¹) * Target) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = Target := by
        have hcard_sq : (Fintype.card (∀ u : ↥V, Fin (d u) → ↥u.1) : ℝ) =
            ∏ u : ↥V, (u.1.card : ℝ) ^ (d u) := by
          rw [Fintype.card_pi, Nat.cast_prod]
          exact Finset.prod_congr rfl fun u _ => by simp [Fintype.card_coe, Fintype.card_fin]
        rw [hcard_sq, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun u _ => mul_inv_cancel₀ (hsq_pos u).ne'), one_mul]

end

end SymmetryPhysics.QFT2D.Phi42D
