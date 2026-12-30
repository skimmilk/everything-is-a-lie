/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsTree

/-!
# Block Neighbor-Square Geometry and Per-Block Degree Crushing

Provides the geometric and arithmetic lemmas for `abs_treeExpect_obs_le`:

1. **Block neighbor squares (`oppSqOfSlot`, `mySqOfSlot`, `obsTreeNbrs`):**
   uniqueness of opposite-endpoint squares (`card_obsTreeNbrs_eq_len`) and anchor-distance
   shift inequalities (`gridDist_anchor_le_shift`, `gridDist_anchor_both_le_shift`,
   `sum_deg_mul_shift`, `sum_obsTreeNbrs_le`).
2. **Per-block degree crushing (`crush_block_le`):**
   applies `deg_pow_mul_exp_sum_gridDist_le` to crush combinatorial and leg-count powers at
   any block `u`, preserving `bulkDegBase` on singleton bulk blocks (`s = 1 ∧ q = 0`) and
   yielding `obsBlockRawConst` on general observable blocks.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Neighbor-Square Geometry on Arbitrary Disjoint Block Families -/

/-- Opposite-endpoint square of tree incidence slot `s` under `sqAssign`. -/
def oppSqOfSlot {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (s : ↥(V.erase B₀) × Bool) : ℤ × ℤ :=
  if s.2 then edgeEndSqFalse p sqAssign s.1 else edgeEndSqTrue p sqAssign s.1

/-- Local-endpoint square of tree incidence slot `s` under `sqAssign`. -/
def mySqOfSlot {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1)
    (s : ↥(V.erase B₀) × Bool) : ℤ × ℤ :=
  if s.2 then edgeEndSqTrue p sqAssign s.1 else edgeEndSqFalse p sqAssign s.1

/-- Set of opposite-endpoint neighbor squares of block `u` under `sqAssign`. -/
def obsTreeNbrs {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (p : ↥V → ↥V)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1) (u : ↥V) : Finset (ℤ × ℤ) :=
  ((treeIncSlots V B₀ p u).map (oppSqOfSlot p sqAssign)).toFinset

private theorem eq_of_mem_disjointBlockFamily {V : Finset (Finset (ℤ × ℤ))}
    (hdisj : DisjointBlockFamily V) {u v : ↥V} {Δ : ℤ × ℤ} (hu : Δ ∈ u.1) (hv : Δ ∈ v.1) :
    u = v := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj u.1 u.2 v.1 v.2 (fun h => hne (Subtype.ext h))) hu hv

theorem treeIncSlots_map_oppSq_nodup {V : Finset (Finset (ℤ × ℤ))}
    (hdisj : DisjointBlockFamily V) {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V}
    (hp : IsRootedTree V hB₀ p)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1) (u : ↥V) :
    ((treeIncSlots V B₀ p u).map (oppSqOfSlot p sqAssign)).Nodup := by
  refine List.Nodup.map_on ?_ (treeIncSlots_nodup V B₀ p u)
  intro s₁ hs₁ s₂ hs₂ hfeq
  rw [mem_treeIncSlots_iff] at hs₁ hs₂
  rcases hs₁ with ⟨hf1, hu1⟩ | ⟨ht1, hp1⟩ <;> rcases hs₂ with ⟨hf2, hu2⟩ | ⟨ht2, hp2⟩
  · exact Prod.ext (Subtype.ext (hu1.trans hu2.symm)) (hf1.trans hf2.symm)
  · exfalso
    simp only [oppSqOfSlot, hf1, ht2, Bool.false_eq_true, ↓reduceIte] at hfeq
    have hm1 := edgeEndSqTrue_mem p sqAssign s₁.1
    have hm2 := edgeEndSqFalse_mem p sqAssign s₂.1
    rw [hfeq] at hm1
    have hpe : p ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ = ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ :=
      eq_of_mem_disjointBlockFamily hdisj hm1 hm2
    have hs1u : (⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ : ↥V) = u := Subtype.ext hu1
    rw [hs1u] at hpe
    have hne : u ≠ ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ := fun h =>
      hp.2.1 ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ (Finset.mem_erase.mp s₂.1.2).1 (hp2.trans h)
    exact isRootedTree_no_two_cycle hp hne hpe hp2
  · exfalso
    simp only [oppSqOfSlot, ht1, hf2, Bool.false_eq_true, ↓reduceIte] at hfeq
    have hm1 := edgeEndSqFalse_mem p sqAssign s₁.1
    have hm2 := edgeEndSqTrue_mem p sqAssign s₂.1
    rw [hfeq] at hm1
    have hpe : (⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ : ↥V) = p ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ :=
      eq_of_mem_disjointBlockFamily hdisj hm1 hm2
    have hs2u : (⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ : ↥V) = u := Subtype.ext hu2
    rw [hs2u] at hpe
    have hne : u ≠ ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ := fun h =>
      hp.2.1 ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ (Finset.mem_erase.mp s₁.1.2).1 (hp1.trans h)
    exact isRootedTree_no_two_cycle hp hne hpe.symm hp1
  · simp only [oppSqOfSlot, ht1, ht2, ↓reduceIte] at hfeq
    have hm1 := edgeEndSqFalse_mem p sqAssign s₁.1
    have hm2 := edgeEndSqFalse_mem p sqAssign s₂.1
    rw [hfeq] at hm1
    have hsub : (⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ : ↥V) =
        ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ := eq_of_mem_disjointBlockFamily hdisj hm1 hm2
    exact Prod.ext (Subtype.ext (Subtype.mk.inj hsub)) (ht1.trans ht2.symm)

theorem card_obsTreeNbrs_eq_len {V : Finset (Finset (ℤ × ℤ))}
    (hdisj : DisjointBlockFamily V) {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V}
    (hp : IsRootedTree V hB₀ p)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1) (u : ↥V) :
    (obsTreeNbrs p sqAssign u).card = (treeIncSlots V B₀ p u).length := by
  unfold obsTreeNbrs
  rw [List.toFinset_card_of_nodup (treeIncSlots_map_oppSq_nodup hdisj hp sqAssign u), List.length_map]

theorem gridDist_anchor_le_shift {B : Finset (ℤ × ℤ)} {Δ_a Δ₁ Δ₂ : ℤ × ℤ}
    (ha : Δ_a ∈ B) (h1 : Δ₁ ∈ B) :
    gridDist Δ_a Δ₂ ≤ gridDist Δ₁ Δ₂ + blockShift B := by
  unfold blockShift
  by_cases hcard : B.card = 1
  · rw [if_pos hcard, add_zero]
    obtain ⟨Δ₀, hB⟩ := Finset.card_eq_one.mp hcard
    rw [hB] at ha h1
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp h1]
  · rw [if_neg hcard]
    have htri := gridDist_triangle_add_two Δ_a Δ₁ Δ₂
    have hdiam := gridDist_le_polyDiam ha h1
    omega

theorem gridDist_anchor_both_le_shift {B₁ B₂ : Finset (ℤ × ℤ)} {a₁ a₂ Δ₁ Δ₂ : ℤ × ℤ}
    (ha₁ : a₁ ∈ B₁) (h1 : Δ₁ ∈ B₁) (ha₂ : a₂ ∈ B₂) (h2 : Δ₂ ∈ B₂) :
    gridDist a₁ a₂ ≤ gridDist Δ₁ Δ₂ + blockShift B₁ + blockShift B₂ := by
  calc gridDist a₁ a₂ ≤ gridDist Δ₁ a₂ + blockShift B₁ := gridDist_anchor_le_shift ha₁ h1
    _ = gridDist a₂ Δ₁ + blockShift B₁ := by rw [gridDist_symm]
    _ ≤ (gridDist Δ₂ Δ₁ + blockShift B₂) + blockShift B₁ :=
        Nat.add_le_add_right (gridDist_anchor_le_shift ha₂ h2) _
    _ = gridDist Δ₁ Δ₂ + blockShift B₁ + blockShift B₂ := by rw [gridDist_symm]; omega

theorem sum_deg_mul_shift {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V) (f : ↥V → ℝ) :
    (∑ u : ↥V, ((treeIncSlots V B₀ p u).length : ℝ) * f u) =
      ∑ e : ↥(V.erase B₀), (f (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩) +
        f ⟨e.1, Finset.mem_of_mem_erase e.2⟩) := by
  have h1 : (∑ u : ↥V, ((treeIncSlots V B₀ p u).length : ℝ) * f u) =
      ∑ ia : (Σ u : ↥V, Fin (treeIncSlots V B₀ p u).length), f ia.1 := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun u _ => by simp
  rw [h1, Fintype.sum_equiv (treeSlotEquiv V B₀ p) _
      (fun s => f ((treeSlotEquiv V B₀ p).symm s).1) (fun ia => by simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, treeSlotEquiv_symm_fst_true, treeSlotEquiv_symm_fst_false]

theorem sum_obsTreeNbrs_le {V : Finset (Finset (ℤ × ℤ))} (hdisj : DisjointBlockFamily V)
    {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    (anchor : ↥V → ℤ × ℤ) (hanchor : ∀ u : ↥V, anchor u ∈ u.1)
    (sqAssign : ∀ u : ↥V, Fin (treeIncSlots V B₀ p u).length → ↥u.1) :
    (∑ u : ↥V, ∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ)) ≤
      2 * (∑ e : ↥(V.erase B₀), (gridDist (edgeEndSqTrue p sqAssign e) (edgeEndSqFalse p sqAssign e) : ℝ)) +
      ∑ u : ↥V, ((treeIncSlots V B₀ p u).length : ℝ) * (blockShift u.1 : ℝ) := by
  have hper_u : ∀ u : ↥V,
      (∑ Δ' ∈ obsTreeNbrs p sqAssign u, (gridDist (anchor u) Δ' : ℝ)) =
      ∑ a : Fin (treeIncSlots V B₀ p u).length,
        (gridDist (anchor u) (oppSqOfSlot p sqAssign ((treeIncSlots V B₀ p u).get a)) : ℝ) := fun u => by
    unfold obsTreeNbrs
    rw [List.sum_toFinset _ (treeIncSlots_map_oppSq_nodup hdisj hp sqAssign u), List.map_map]
    conv_lhs => rw [← List.ofFn_get (treeIncSlots V B₀ p u), List.map_ofFn]
    exact List.sum_ofFn
  simp_rw [hper_u]
  have hstep : (∑ u : ↥V, ∑ a : Fin (treeIncSlots V B₀ p u).length,
        (gridDist (anchor u) (oppSqOfSlot p sqAssign ((treeIncSlots V B₀ p u).get a)) : ℝ)) ≤
      ∑ u : ↥V, ∑ a : Fin (treeIncSlots V B₀ p u).length,
        ((gridDist (mySqOfSlot p sqAssign ((treeIncSlots V B₀ p u).get a))
          (oppSqOfSlot p sqAssign ((treeIncSlots V B₀ p u).get a)) : ℝ) + (blockShift u.1 : ℝ)) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ => ?_
    set s := (treeIncSlots V B₀ p u).get a
    have hmy_mem : mySqOfSlot p sqAssign s ∈ u.1 := by
      have hsym : ((treeSlotEquiv V B₀ p).symm s).1 = u :=
        congrArg Sigma.fst ((treeSlotEquiv V B₀ p).symm_apply_apply ⟨u, a⟩)
      unfold mySqOfSlot
      cases hb : s.2 with
      | true =>
        simp only [ite_true]
        have hp_eq : p ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩ = u := by
          rw [← hsym]; exact (treeSlotEquiv_symm_fst_true V B₀ p s.1).symm.trans (by
            have hs_eq : (s.1, true) = s := Prod.ext rfl hb.symm; rw [hs_eq])
        rw [← hp_eq]; exact edgeEndSqTrue_mem p sqAssign s.1
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have he_eq : s.1.1 = u.1 := by
          rw [← hsym]
          have h := congrArg Subtype.val (treeSlotEquiv_symm_fst_false V B₀ p s.1)
          have hs_eq : (s.1, false) = s := Prod.ext rfl hb.symm; rw [hs_eq] at h; exact h.symm
        rw [← he_eq]; exact edgeEndSqFalse_mem p sqAssign s.1
    exact_mod_cast gridDist_anchor_le_shift (hanchor u) hmy_mem
  refine hstep.trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [← Fintype.sum_sigma', Fintype.sum_equiv (treeSlotEquiv V B₀ p)
      (fun x => (gridDist (mySqOfSlot p sqAssign ((treeIncSlots V B₀ p x.1).get x.2))
        (oppSqOfSlot p sqAssign ((treeIncSlots V B₀ p x.1).get x.2)) : ℝ))
      (fun s => (gridDist (mySqOfSlot p sqAssign s) (oppSqOfSlot p sqAssign s) : ℝ))
      (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [mySqOfSlot, oppSqOfSlot, ite_true, Bool.false_eq_true, ite_false]
  rw [gridDist_symm (edgeEndSqFalse p sqAssign e) (edgeEndSqTrue p sqAssign e)]; ring

/-! ### 2. Per-Block Degree-Crushing Inequality -/

/-- Crushes combinatorial and Wick-leg powers at a single block `B` against its neighbor-square
exponential decay `exp (-(1/4) * ∑_{Δ' ∈ S} gridDist Δ_a Δ')`. -/
theorem crush_block_le (B : Finset (ℤ × ℤ)) (q d : ℕ) (M₀ : ℝ) (hM₀ : 1 ≤ M₀)
    (Δ_a : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (hS : S.card = d) :
    (B.card : ℝ) ^ d *
    ((((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d * (B.card : ℝ) ^ q) *
    ((max 1 (Real.sqrt sqNeuStabConst)) ^ B.card *
      ((M₀ * bulkWickLegBound) ^ q *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
        ((3 * d + q : ℕ) : ℝ) ^ (3 * d + q))) *
    (Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d *
      Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) ≤
    if B.card = 1 ∧ q = 0 then
      degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
    else obsBlockRawConst B.card (polyDiam B) q M₀ := by
  by_cases hsing : B.card = 1 ∧ q = 0
  · rw [if_pos hsing]; rcases hsing with ⟨hc1, hq0⟩
    have hsh0 : blockShift B = 0 := by simp [blockShift, hc1]
    have hbase : (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27 : ℝ) ≤ bulkDegBase := le_max_right _ _
    have h1 : (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27 : ℝ) ^ d * (d : ℝ) ^ (4 * d) ≤
        (bulkDegBase * (d : ℝ)) ^ (4 * d) := by
      rw [mul_pow bulkDegBase]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg (α := ℝ) d) _)
      have hnn : 0 ≤ (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one one_le_bulkShiftL4Bound))
          (pow_nonneg (le_trans zero_le_one one_le_bulkWickLegBound) 3)) (by norm_num)
      exact (pow_le_pow_left₀ hnn hbase d).trans (pow_le_pow_right₀ one_le_bulkDegBase (by omega : d ≤ 4 * d))
    have hcrush := deg_pow_mul_exp_sum_gridDist_le one_le_bulkDegBase (by norm_num : (0 : ℝ) < 1 / 4) Δ_a S
    rw [hS] at hcrush
    have hrew : (B.card : ℝ) ^ d * ((((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d * (B.card : ℝ) ^ q) *
        ((max 1 (Real.sqrt sqNeuStabConst)) ^ B.card *
          ((M₀ * bulkWickLegBound) ^ q * (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
            ((3 * d + q : ℕ) : ℝ) ^ (3 * d + q))) *
        (Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d *
          Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) =
        ((48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27 : ℝ) ^ d * (d : ℝ) ^ (4 * d) *
          Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) *
        max 1 (Real.sqrt sqNeuStabConst) := by
      rw [hc1, hq0, hsh0]
      simp only [Nat.cast_one, one_pow, zero_add, Nat.cast_zero, pow_zero, mul_one, one_mul,
        add_zero, pow_one, mul_zero, Real.exp_zero, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_pow (3 : ℝ) (d : ℝ) (3 * d), show (3 : ℝ) ^ (3 * d) = (27 : ℝ) ^ d by rw [pow_mul]; norm_num,
        show 4 * d = d + 3 * d by omega, pow_add (d : ℝ)]
      simp only [mul_pow]
      rw [show (48 : ℝ) ^ d = (2 : ℝ) ^ d * (24 : ℝ) ^ d by rw [← mul_pow]; norm_num]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hcrush)
      (le_trans zero_le_one (le_max_left _ _))
  · rw [if_neg hsing]
    have h3 := three_mul_add_pow_le d q
    have hsh_le : (blockShift B : ℝ) ≤ ((polyDiam B + 2 : ℕ) : ℝ) := by
      unfold blockShift; split_ifs <;> [exact_mod_cast Nat.zero_le _; exact le_rfl]
    have hexp_sh : Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ≤
        Real.exp ((9 / 4 : ℝ) * ((polyDiam B + 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsh_le (by norm_num))
    have hbase : ((B.card : ℝ) * ((q + 1 : ℕ) : ℝ) * 48 * bulkShiftL4Bound *
        bulkWickLegBound ^ 3 * (Real.exp 1 * ((3 + q : ℕ) : ℝ)) ^ 3 *
        Real.exp ((9 / 4 : ℝ) * ((polyDiam B + 2 : ℕ) : ℝ))) ≤
        obsDegBase B.card (polyDiam B) q := le_max_right _ _
    have hcrush := deg_pow_mul_exp_sum_gridDist_le (one_le_obsDegBase B.card (polyDiam B) q)
      (by norm_num : (0 : ℝ) < 1 / 4) Δ_a S
    rw [hS] at hcrush
    have hnn_b : 0 ≤ bulkWickLegBound := le_trans zero_le_one one_le_bulkWickLegBound
    have hnn_s : 0 ≤ bulkShiftL4Bound := le_trans zero_le_one one_le_bulkShiftL4Bound
    have hnn_M : 0 ≤ M₀ := by linarith
    have hpre_le : (B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q *
        (((3 + q) * (q + 1) : ℕ) : ℝ) ^ q ≤
        ((max 1 (B.card : ℝ)) * (max 1 M₀) * bulkWickLegBound *
          (((3 + q) * (q + 1) : ℕ) : ℝ)) ^ q := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ q
      have h12 : (B.card : ℝ) * (M₀ * bulkWickLegBound) ≤
          max 1 (B.card : ℝ) * (max 1 M₀ * bulkWickLegBound) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn_b)
          (mul_nonneg hnn_M hnn_b) (le_trans zero_le_one (le_max_left _ _))
      calc (B.card : ℝ) * (M₀ * bulkWickLegBound) * (((3 + q) * (q + 1) : ℕ) : ℝ)
          ≤ max 1 (B.card : ℝ) * (max 1 M₀ * bulkWickLegBound) * (((3 + q) * (q + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)
        _ = _ := by ring
    have hdeg_le : (B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
        (Real.exp 1 * ((3 + q : ℕ) : ℝ) * (d : ℝ)) ^ (3 * d) *
        Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d ≤
        (obsDegBase B.card (polyDiam B) q * (d : ℝ)) ^ (4 * d) := by
      have hfac : (B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
          (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
          (Real.exp 1 * ((3 + q : ℕ) : ℝ) * (d : ℝ)) ^ (3 * d) *
          Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d =
          ((B.card : ℝ) * ((q + 1 : ℕ) : ℝ) * 48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 *
            (Real.exp 1 * ((3 + q : ℕ) : ℝ)) ^ 3 * Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ))) ^ d *
            (d : ℝ) ^ (4 * d) := by
        rw [mul_pow (Real.exp 1 * ((3 + q : ℕ) : ℝ)) (d : ℝ) (3 * d),
          pow_mul (Real.exp 1 * ((3 + q : ℕ) : ℝ)) 3 d,
          show 4 * d = d + 3 * d by omega, pow_add (d : ℝ)]
        simp only [mul_pow]
        rw [show (48 : ℝ) ^ d = (2 : ℝ) ^ d * (24 : ℝ) ^ d by rw [← mul_pow]; norm_num]; ring
      rw [hfac, mul_pow (obsDegBase B.card (polyDiam B) q)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg (α := ℝ) d) _)
      have hbase' : ((B.card : ℝ) * ((q + 1 : ℕ) : ℝ) * 48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 *
          (Real.exp 1 * ((3 + q : ℕ) : ℝ)) ^ 3 * Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ))) ≤
          obsDegBase B.card (polyDiam B) q :=
        (mul_le_mul_of_nonneg_left hexp_sh (by positivity)).trans hbase
      exact (pow_le_pow_left₀ (by positivity) hbase' d).trans
        (pow_le_pow_right₀ (one_le_obsDegBase _ _ _) (by omega : d ≤ 4 * d))
    have hre : (B.card : ℝ) ^ d * ((((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d * (B.card : ℝ) ^ q) *
        ((max 1 (Real.sqrt sqNeuStabConst)) ^ B.card *
          ((M₀ * bulkWickLegBound) ^ q * (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
            ((3 * d + q : ℕ) : ℝ) ^ (3 * d + q))) *
        (Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d *
          Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) =
        ((B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q) *
        ((B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
          (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
          Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d) *
        ((3 * d + q : ℕ) : ℝ) ^ (3 * d + q) *
        (Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ)) *
          (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card) := by ring
    rw [hre]
    have hnnA : 0 ≤ (B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q := by positivity
    have hnnB : 0 ≤ (B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
        (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
        Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d := by positivity
    have hnnC : 0 ≤ Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ)) *
        (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    have hstep1 :
        ((B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q) *
        ((B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
          (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
          Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d) *
        ((3 * d + q : ℕ) : ℝ) ^ (3 * d + q) *
        (Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ)) *
          (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card) ≤
        ((B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q * (((3 + q) * (q + 1) : ℕ) : ℝ) ^ q) *
        ((obsDegBase B.card (polyDiam B) q * (d : ℝ)) ^ (4 * d) *
          Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) *
        (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card :=
      calc _ ≤ ((B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q) *
              ((B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
                (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
                Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d) *
              ((((3 + q) * (q + 1) : ℕ) : ℝ) ^ q * (Real.exp 1 * ((3 + q : ℕ) : ℝ) * (d : ℝ)) ^ (3 * d)) *
              (Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ)) *
                (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (mul_nonneg hnnA hnnB)) hnnC
        _ = ((B.card : ℝ) ^ q * (M₀ * bulkWickLegBound) ^ q * (((3 + q) * (q + 1) : ℕ) : ℝ) ^ q) *
            (((B.card : ℝ) ^ d * (((q + 1 : ℕ) : ℝ) * 2 * (d : ℝ)) ^ d *
              (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3) ^ d *
              (Real.exp 1 * ((3 + q : ℕ) : ℝ) * (d : ℝ)) ^ (3 * d) *
              Real.exp ((9 / 4 : ℝ) * (blockShift B : ℝ)) ^ d) *
              Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ S, (gridDist Δ_a Δ' : ℝ))) *
            (max 1 (Real.sqrt sqNeuStabConst)) ^ B.card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdeg_le (Real.exp_pos _).le)
              (mul_nonneg hnnA (pow_nonneg (Nat.cast_nonneg _) _)))
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    refine hstep1.trans ?_
    unfold obsBlockRawConst
    have hnn_pre : 0 ≤ ((max 1 (B.card : ℝ)) * (max 1 M₀) * bulkWickLegBound *
        (((3 + q) * (q + 1) : ℕ) : ℝ)) ^ q :=
      pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (le_trans zero_le_one (le_max_left _ _))) hnn_b) (Nat.cast_nonneg _)) q
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hpre_le hcrush
        (mul_nonneg (pow_nonneg (mul_nonneg (le_trans zero_le_one (one_le_obsDegBase _ _ _)) (Nat.cast_nonneg _)) _)
          (Real.exp_pos _).le) hnn_pre)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

end

end SymmetryPhysics.QFT2D.Phi42D
