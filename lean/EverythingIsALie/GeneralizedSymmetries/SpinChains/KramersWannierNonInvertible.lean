/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.KramersWannierAlgebra

/-!
# Concrete Lattice Non-Invertible Kramers–Wannier Symmetry of the Quantum Ising Chain

Builds on the spin-chain operator algebra and Seiberg–Shao duality operator `D` from
`KramersWannierAlgebra.lean` to prove for every periodic chain length `L ≥ 2`:

1. **Exact Ising Duality & Critical Self-Duality:** For `H(g) = -∑ Z_j Z_{j+1} - g ∑ X_j`,
   `D H(g) = g • (H(g⁻¹) D)` for all `g ≠ 0` and `D H(1) = H(1) D`.
2. **Non-Invertible Obstruction to Symmetric Product Ground States:** `D` maps `|+⋯+⟩` to
   `√2 • |GHZ⟩` (not a product state for `L ≥ 2`), no nonzero `ℤ₂`-invariant product state is an
   eigenvector of `D`, and no nonzero product state is an eigenvector of `D` with nonzero
   eigenvalue.
3. **Explicit `L = 2` and `L = 3` Sanity Checks & Master Summary:** Exact simultaneous eigenstates
   of `H(1)` and `D` at `L = 2` and `L = 3`, plus an explicit `L = 3` witness proving
   `D² ≠ 1 + η` on the full Hilbert space (nontriviality of the lattice translation twist `T`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.KramersWannier

open EverythingIsALie.Gauge

/-! ### 1. Critical Transverse-Field Ising Hamiltonian and `g ↔ g⁻¹` Duality -/

theorem kwOp_mul_pauliX {L : ℕ} [NeZero L] (k : ZMod L) :
    kwOp L * pauliX L k = pauliZ L (k - 1) * pauliZ L k * kwOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOp, pauliX, pauliZ, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ s' : Config L, signZ2 (kwPhase s s') * ψ (s' + basisFlip k)) =
        signZ2 (s (k - 1)) * signZ2 (s k) * ∑ u : Config L, signZ2 (kwPhase s u) * ψ u := by
      calc ∑ s' : Config L, signZ2 (kwPhase s s') * ψ (s' + basisFlip k)
          = ∑ u : Config L, signZ2 (kwPhase s (u + basisFlip k)) * ψ u :=
              Fintype.sum_equiv (Equiv.addRight (basisFlip k)) _ _ fun _ => by
                simp [config_add_cancel_right]
        _ = ∑ u : Config L, signZ2 (s (k - 1)) * signZ2 (s k) * (signZ2 (kwPhase s u) * ψ u) :=
              Finset.sum_congr rfl fun u _ => by
                have hph : kwPhase s (u + basisFlip k) = kwPhase s u + (s (k - 1) + s k) := by
                  rw [kwPhase_summation_by_parts, kwPhase_summation_by_parts]
                  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; congr 1
                  rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisFlip, Pi.single_eq_of_ne hj])
                    (by simp)]; simp [basisFlip, add_comm]
                rw [hph, signZ2_add, signZ2_add]; ring
        _ = signZ2 (s (k - 1)) * signZ2 (s k) * ∑ u : Config L, signZ2 (kwPhase s u) * ψ u :=
              (Finset.mul_sum ..).symm
    rw [hsum]; ring

theorem kwOp_mul_pauliZ_pair {L : ℕ} [NeZero L] (k : ZMod L) :
    kwOp L * (pauliZ L k * pauliZ L (k + 1)) = pauliX L k * kwOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOp, pauliZ, pauliX, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; refine Finset.sum_congr rfl fun s' _ => ?_
    have hph : kwPhase (s + basisFlip k) s' = kwPhase s s' + (s' k + s' (k + 1)) := by
      unfold kwPhase; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisFlip, Pi.single_eq_of_ne hj])
        (by simp)]; simp [basisFlip]
    rw [hph, signZ2_add, signZ2_add]; ring

/-- Ferromagnetic Ising interaction `H_ZZ = -∑_j Z_j Z_{j+1}`. -/
def isingZZ (L : ℕ) [NeZero L] : Op L := -∑ j : ZMod L, pauliZ L j * pauliZ L (j + 1)
/-- Paramagnetic transverse field `H_X = -∑_j X_j`. -/
def isingX (L : ℕ) [NeZero L] : Op L := -∑ j : ZMod L, pauliX L j
/-- Transverse-field quantum Ising Hamiltonian `H(g) = -∑_j Z_j Z_{j+1} - g ∑_j X_j`. -/
def isingHam (L : ℕ) [NeZero L] (g : ℝ) : Op L := isingZZ L + (g : ℂ) • isingX L

theorem kwOp_mul_isingX (L : ℕ) [NeZero L] : kwOp L * isingX L = isingZZ L * kwOp L := by
  unfold isingX isingZZ; rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
  calc ∑ j : ZMod L, kwOp L * pauliX L j
      = ∑ j : ZMod L, pauliZ L (j - 1) * pauliZ L j * kwOp L :=
          Finset.sum_congr rfl fun j _ => kwOp_mul_pauliX j
    _ = ∑ k : ZMod L, pauliZ L k * pauliZ L (k + 1) * kwOp L :=
          Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => by simp

theorem kwOp_mul_isingZZ (L : ℕ) [NeZero L] : kwOp L * isingZZ L = isingX L * kwOp L := by
  unfold isingZZ isingX; rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun j _ => kwOp_mul_pauliZ_pair j

/-- **Exact Kramers–Wannier Coupling Duality:** `D H(g) = g • (H(g⁻¹) D)` for all `g ≠ 0`. -/
theorem kwOp_mul_isingHam_duality (L : ℕ) [NeZero L] {g : ℝ} (hg : g ≠ 0) :
    kwOp L * isingHam L g = (g : ℂ) • (isingHam L g⁻¹ * kwOp L) := by
  unfold isingHam
  rw [mul_add, mul_smul_comm, kwOp_mul_isingZZ, kwOp_mul_isingX, add_mul, smul_mul_assoc,
    smul_add, smul_smul, show (g : ℂ) * ((g⁻¹ : ℝ) : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ hg,
    one_smul, add_comm]

/-- **Exact Self-Dual Critical Symmetry:** `D` commutes with `H(1)` for every `L ≥ 1`. -/
theorem kwOp_comm_critical_ising (L : ℕ) [NeZero L] :
    kwOp L * isingHam L 1 = isingHam L 1 * kwOp L := by
  simpa using kwOp_mul_isingHam_duality L (g := 1) one_ne_zero

theorem etaOp_comm_isingHam (L : ℕ) [NeZero L] (g : ℝ) :
    etaOp L * isingHam L g = isingHam L g * etaOp L := by
  unfold isingHam isingZZ isingX
  have hZZ : etaOp L * (-∑ j : ZMod L, pauliZ L j * pauliZ L (j + 1)) =
      (-∑ j : ZMod L, pauliZ L j * pauliZ L (j + 1)) * etaOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, etaOp_mul_pauliZ, op_neg_mul, mul_assoc, etaOp_mul_pauliZ, op_mul_neg,
        neg_neg, mul_assoc]
  have hX : etaOp L * (-∑ j : ZMod L, pauliX L j) = (-∑ j : ZMod L, pauliX L j) * etaOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ => etaOp_mul_pauliX L j
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZZ, hX]

theorem shiftOp_comm_isingHam (L : ℕ) [NeZero L] (g : ℝ) :
    shiftOp L * isingHam L g = isingHam L g * shiftOp L := by
  unfold isingHam isingZZ isingX
  have hZZ : shiftOp L * (-∑ j : ZMod L, pauliZ L j * pauliZ L (j + 1)) =
      (-∑ j : ZMod L, pauliZ L j * pauliZ L (j + 1)) * shiftOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    calc ∑ j : ZMod L, shiftOp L * (pauliZ L j * pauliZ L (j + 1))
        = ∑ j : ZMod L, pauliZ L (j - 1) * pauliZ L (j + 1 - 1) * shiftOp L :=
            Finset.sum_congr rfl fun j _ => by
              rw [← mul_assoc, shiftOp_mul_pauliZ, mul_assoc, shiftOp_mul_pauliZ, ← mul_assoc]
      _ = ∑ k : ZMod L, pauliZ L k * pauliZ L (k + 1) * shiftOp L :=
            Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => by simp
  have hX : shiftOp L * (-∑ j : ZMod L, pauliX L j) = (-∑ j : ZMod L, pauliX L j) * shiftOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    calc ∑ j : ZMod L, shiftOp L * pauliX L j
        = ∑ j : ZMod L, pauliX L (j - 1) * shiftOp L :=
            Finset.sum_congr rfl fun j _ => shiftOp_mul_pauliX L j
      _ = ∑ k : ZMod L, pauliX L k * shiftOp L :=
            Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZZ, hX]

/-! ### 2. Non-Invertible Symmetry Obstruction to Symmetric Product Ground States -/

/-- Factorized product state `⊗_j (α_j |0⟩ + β_j |1⟩)` on `Hilb L`. -/
def productState {L : ℕ} [NeZero L] (α β : ZMod L → ℂ) : Hilb L :=
  fun s => ∏ j : ZMod L, if s j = 0 then α j else β j
/-- Normalized paramagnetic product ground state `|+⋯+⟩` of `H_X`. -/
noncomputable def plusState (L : ℕ) : Hilb L := fun _ => kwNorm L
/-- Normalized ferromagnetic GHZ / cat state `(|0⋯0⟩ + |1⋯1⟩) / √2`. -/
noncomputable def ghzState (L : ℕ) [NeZero L] : Hilb L :=
  (Real.sqrt 2 : ℂ)⁻¹ • (basisVec 0 + basisVec (allOnes L))

theorem plusState_eq_productState (L : ℕ) [NeZero L] :
    plusState L = productState (fun _ => (Real.sqrt 2 : ℂ)⁻¹) (fun _ => (Real.sqrt 2 : ℂ)⁻¹) :=
  funext fun _ => by simp [plusState, productState, kwNorm, ZMod.card]
theorem etaOp_plusState (L : ℕ) : etaOp L (plusState L) = plusState L := rfl
theorem shiftOp_plusState (L : ℕ) : shiftOp L (plusState L) = plusState L := rfl
theorem isingX_plusState (L : ℕ) [NeZero L] : isingX L (plusState L) = -(L : ℂ) • plusState L :=
  funext fun _ => by simp [isingX, pauliX, plusState, ZMod.card]

/-- `D` maps the paramagnetic product state `|+⋯+⟩` onto `√2 • |GHZ⟩`. -/
theorem kwOp_plusState (L : ℕ) [NeZero L] :
    kwOp L (plusState L) = (Real.sqrt 2 : ℂ) • ghzState L := by
  have h2L : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  funext s
  simp only [kwOp, LinearMap.coe_mk, AddHom.coe_mk, plusState, ghzState, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ sqrt2_ne_zero_C, one_mul]
  rw [← Finset.sum_mul, ← mul_assoc, mul_comm (kwNorm L) _, mul_assoc, kwNorm_sq]
  have hsum : (∑ s' : Config L, signZ2 (kwPhase s s')) =
      if s = 0 ∨ s = allOnes L then (2 : ℂ) ^ L else 0 := by
    simp_rw [kwPhase_summation_by_parts]; rw [sum_signZ2_dot (fun j => s j + s (j - 1))]
    have hiff : (fun j : ZMod L => s j + s (j - 1)) = 0 ↔ s = 0 ∨ s = allOnes L :=
      (⟨fun h j => by simpa [add_comm] using congrFun h (j + 1),
        fun h => funext fun j => by simpa [add_comm] using h (j - 1)⟩ :
        _ ↔ ∀ j, s j + s (j + 1) = 0).trans (constant_of_adjacent_sum_zero s)
    rw [if_congr hiff rfl rfl]
  rw [hsum]; split_ifs with hs
  · rw [mul_inv_cancel₀ h2L]
    rcases hs with rfl | rfl
    · simp [basisVec, Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := L)))]
    · simp [basisVec, Pi.single_eq_of_ne (allOnes_ne_zero (L := L))]
  · push Not at hs; simp [basisVec, Pi.single_eq_of_ne hs.1, Pi.single_eq_of_ne hs.2]

/-- Conversely, `D` maps `|GHZ⟩` back onto `√2 • |+⋯+⟩`. -/
theorem kwOp_ghzState (L : ℕ) [NeZero L] :
    kwOp L (ghzState L) = (Real.sqrt 2 : ℂ) • plusState L := by
  have hDD : kwOp L (kwOp L (plusState L)) = (2 : ℂ) • plusState L := by
    rw [kwOp_sq_on_translation_invariant (shiftOp_plusState L), etaOp_plusState, two_smul]
  rw [kwOp_plusState, map_smul] at hDD
  exact smul_right_injective (Hilb L) sqrt2_ne_zero_C (by dsimp only; rw [smul_smul, sqrt2_sq_C]; exact hDD)

private lemma one_ne_zero_zmod {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 :=
  have : Fact (1 < L) := ⟨by omega⟩; one_ne_zero

/-- For every `L ≥ 2`, the GHZ state `|GHZ⟩` is entangled (not a product state). -/
theorem ghzState_not_productState {L : ℕ} (hL : 2 ≤ L) [NeZero L] :
    ¬ ∃ α β : ZMod L → ℂ, ghzState L = productState α β := by
  rintro ⟨α, β, h⟩
  have h0 : ∏ j : ZMod L, α j ≠ 0 := by
    have hv := congrFun h 0
    simp only [ghzState, productState, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basisVec,
      Pi.zero_apply, ite_true, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := L))), add_zero, mul_one] at hv
    rw [← hv]; exact inv_ne_zero sqrt2_ne_zero_C
  have h1 : ∏ j : ZMod L, β j ≠ 0 := by
    have hv := congrFun h (allOnes L)
    simp only [ghzState, productState, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basisVec,
      allOnes, one_ne_zero, ite_false, Pi.single_eq_same,
      Pi.single_eq_of_ne (allOnes_ne_zero (L := L)), zero_add, mul_one] at hv
    rw [← hv]; exact inv_ne_zero sqrt2_ne_zero_C
  have hf0 : basisFlip (0 : ZMod L) ≠ 0 := fun heq => by
    have := congrFun heq 0; simp [basisFlip] at this
  have hf1 : basisFlip (0 : ZMod L) ≠ allOnes L := fun heq => by
    have := congrFun heq 1; simp [basisFlip, allOnes, Pi.single_eq_of_ne (one_ne_zero_zmod hL)] at this
  have hrhs : productState α β (basisFlip (0 : ZMod L)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs
      · exact fun hj => h0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      · exact fun hj => h1 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  exact hrhs ((congrFun h (basisFlip 0)).symm.trans
    (by simp [ghzState, basisVec, Pi.single_eq_of_ne hf0, Pi.single_eq_of_ne hf1]))

/-- **Non-Invertible Symmetry Obstruction to Symmetric Product States:**
For every `L ≥ 2`, no nonzero `ℤ₂`-invariant product state can be an eigenvector of `D`. -/
theorem no_z2_symmetric_product_state_kw_eigenstate {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    (α β : ZMod L → ℂ) (c : ℂ) (hne : productState α β ≠ 0)
    (hη : etaOp L (productState α β) = productState α β)
    (heig : kwOp L (productState α β) = c • productState α β) : False := by
  set ψ := productState α β
  have hex : ∃ s₀ : Config L, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  have hαβ : ∀ j : ZMod L, α j ≠ 0 ∧ β j ≠ 0 := fun j => by
    have hηs : ψ (s₀ + allOnes L) ≠ 0 := by
      have h' : ψ (s₀ + allOnes L) = ψ s₀ := congrFun hη s₀
      rw [h']; exact hs₀
    have h1 : (if s₀ j = 0 then α j else β j) ≠ 0 := fun hz =>
      hs₀ (Finset.prod_eq_zero (Finset.mem_univ j) hz)
    have h2 : (if (s₀ + allOnes L) j = 0 then α j else β j) ≠ 0 := fun hz =>
      hηs (Finset.prod_eq_zero (Finset.mem_univ j) hz)
    rcases zmod2_eq_zero_or_one (s₀ j) with hj | hj
    · exact ⟨by simpa [hj] using h1, by simpa [Pi.add_apply, allOnes, hj] using h2⟩
    · exact ⟨by simpa [Pi.add_apply, allOnes, hj, zmod2_add_self] using h2, by simpa [hj] using h1⟩
  have hψ_ne : ∀ s : Config L, ψ s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun j _ => by split_ifs <;> [exact (hαβ j).1; exact (hαβ j).2]
  set Pα : ℂ := ∏ j : ZMod L, α j
  have hPα_eq : Pα = ∏ j : ZMod L, β j := by
    simpa [ψ, productState, etaOp, allOnes] using (congrFun hη 0).symm
  have hPα_ne : Pα ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hαβ j).1
  have hsq : ∀ j : ZMod L, β j = α j ∨ β j = -α j := fun j => by
    have hlhs : ψ (basisFlip j) * α j = β j * Pα := by
      simp only [ψ, productState, Pα]
      have he : (∏ k ∈ Finset.univ.erase j, if basisFlip j k = 0 then α k else β k) =
          ∏ k ∈ Finset.univ.erase j, α k :=
        Finset.prod_congr rfl fun k hk => by
          simp [basisFlip, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ j),
          show (if basisFlip j j = 0 then α j else β j) = β j by simp [basisFlip], he]; ring
    have hrhs : ψ (basisFlip j + allOnes L) * β j = α j * Pα := by
      rw [hPα_eq]; simp only [ψ, productState]
      have he : (∏ k ∈ Finset.univ.erase j,
            if (basisFlip j + allOnes L) k = 0 then α k else β k) =
          ∏ k ∈ Finset.univ.erase j, β k :=
        Finset.prod_congr rfl fun k hk => by
          simp [Pi.add_apply, basisFlip, allOnes, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ β (Finset.mem_univ j),
          show (if (basisFlip j + allOnes L) j = 0 then α j else β j) = α j by
            simp [Pi.add_apply, basisFlip, allOnes, zmod2_add_self], he]; ring
    have hmul : β j * β j * Pα = α j * α j * Pα := by
      have h1 : (ψ (basisFlip j) * α j) * β j = (ψ (basisFlip j + allOnes L) * β j) * α j := by
        rw [show ψ (basisFlip j + allOnes L) = ψ (basisFlip j) from congrFun hη (basisFlip j)]; ring
      rw [hlhs, hrhs] at h1; linear_combination h1
    rcases mul_eq_zero.mp (by linear_combination mul_right_cancel₀ hPα_ne hmul :
        (β j - α j) * (β j + α j) = 0) with hsub | hadd
    · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  classical
  let τ : Config L := fun j => if β j = α j then 0 else 1
  have hψ_form : ∀ s' : Config L, ψ s' = Pα * signZ2 (∑ j : ZMod L, s' j * τ j) := fun s' => by
    rw [signZ2_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (s' j) with hs | hs
    · simp [hs, signZ2_zero]
    · rcases hsq j with hpos | hneg
      · simp [hs, τ, hpos, signZ2_zero]
      · have hne' : β j ≠ α j := fun heq => (hαβ j).1
          ((mul_eq_zero.mp (by linear_combination hneg - heq : (2 : ℂ) * α j = 0)).resolve_left
            (by norm_num))
        simp only [hs, one_ne_zero, ite_false, one_mul, τ, if_neg hne', signZ2_one, hneg]; ring
  have hDψ : ∀ s : Config L, kwOp L ψ s =
      if (fun j : ZMod L => s j + s (j - 1) + τ j) = 0 then kwNorm L * Pα * (2 : ℂ) ^ L else 0 :=
    fun s => by
      simp only [kwOp, LinearMap.coe_mk, AddHom.coe_mk]
      calc kwNorm L * ∑ s' : Config L, signZ2 (kwPhase s s') * ψ s'
          = kwNorm L * (Pα * ∑ s' : Config L,
              signZ2 (∑ j : ZMod L, s' j * (s j + s (j - 1) + τ j))) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
              rw [hψ_form s', kwPhase_summation_by_parts, ← mul_assoc, mul_comm _ Pα, mul_assoc,
                ← signZ2_add, ← Finset.sum_add_distrib]
              congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = if (fun j : ZMod L => s j + s (j - 1) + τ j) = 0 then kwNorm L * Pα * (2 : ℂ) ^ L else 0 := by
              rw [sum_signZ2_dot, mul_assoc]; split_ifs <;> ring
  have hzero : ∃ s_bad : Config L, kwOp L ψ s_bad = 0 := by
    by_cases hτ0 : τ 0 = 0
    · refine ⟨basisFlip (0 : ZMod L), ?_⟩
      rw [hDψ, if_neg]; intro hfun; have h0 := congrFun hfun 0
      simp [basisFlip, Pi.single_eq_of_ne (neg_ne_zero.mpr (one_ne_zero_zmod hL)), hτ0] at h0
    · refine ⟨0, ?_⟩
      rw [hDψ, if_neg]; intro hfun; have h0 := congrFun hfun 0; simp [hτ0] at h0
  rcases hzero with ⟨s_bad, hs_bad⟩
  have hc0 : c = 0 := by
    have h1 := congrFun heig s_bad; rw [hs_bad] at h1
    exact (mul_eq_zero.mp (by simpa [Pi.smul_apply] using h1.symm)).resolve_right (hψ_ne s_bad)
  have h2ψ : (2 : ℂ) • ψ = 0 := by
    calc (2 : ℂ) • ψ = (1 + etaOp L) ψ := by change _ = ψ + etaOp L ψ; rw [hη, two_smul]
      _ = (adjoint (kwOp L) * kwOp L) ψ := by rw [adjoint_kwOp_mul_kwOp]
      _ = 0 := by change adjoint (kwOp L) (kwOp L ψ) = _; rw [heig, hc0, zero_smul, map_zero]
  exact hne ((smul_eq_zero.mp h2ψ).resolve_left (by norm_num))

/-- No nonzero product state at all can be an eigenvector of `D` with nonzero eigenvalue (`L ≥ 2`). -/
theorem no_product_state_kw_nonzero_eigenstate {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    (α β : ZMod L → ℂ) {c : ℂ} (hc : c ≠ 0) (hne : productState α β ≠ 0)
    (heig : kwOp L (productState α β) = c • productState α β) : False := by
  have hη : etaOp L (productState α β) = productState α β :=
    smul_right_injective (Hilb L) hc (by
      calc c • etaOp L (productState α β)
          = etaOp L (c • productState α β) := (map_smul _ _ _).symm
        _ = (etaOp L * kwOp L) (productState α β) := by rw [← heig]; rfl
        _ = c • productState α β := by rw [etaOp_mul_kwOp, heig])
  exact no_z2_symmetric_product_state_kw_eigenstate hL α β c hne hη heig

/-! ### 3. Explicit Sanity Checks at `L = 2` and `L = 3`, and Master Summary -/

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ j : ZMod 3, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

private def catVec (L : ℕ) [NeZero L] : Hilb L := basisVec 0 + basisVec (allOnes L)

private lemma kwOp_cat_and_plus (L : ℕ) [NeZero L] :
    kwOp L (catVec L) = (2 : ℂ) • plusState L ∧ kwOp L (plusState L) = catVec L := by
  have hghz : catVec L = (Real.sqrt 2 : ℂ) • ghzState L := by
    unfold catVec ghzState; rw [smul_smul, mul_inv_cancel₀ sqrt2_ne_zero_C, one_smul]
  exact ⟨by rw [hghz, map_smul, kwOp_ghzState, smul_smul, sqrt2_sq_C], by rw [kwOp_plusState, ← hghz]⟩

private lemma isingZZ_apply {L : ℕ} [NeZero L] (ψ : Hilb L) (s : Config L) :
    isingZZ L ψ s = -(∑ j : ZMod L, signZ2 (s j) * signZ2 (s (j + 1))) * ψ s := by
  simp only [isingZZ, LinearMap.neg_apply, LinearMap.sum_apply, Pi.neg_apply, Finset.sum_apply,
    Module.End.mul_apply, pauliZ, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Finset.sum_mul,
    neg_mul]

private lemma isingZZ_cat (L : ℕ) [NeZero L] :
    isingZZ L (catVec L) = -(L : ℂ) • catVec L := by
  funext s; rw [isingZZ_apply]
  simp only [catVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec]
  by_cases h0 : s = 0
  · subst h0; simp [signZ2_zero, ZMod.card]
  · by_cases h1 : s = allOnes L
    · subst h1; simp [allOnes, signZ2_one, ZMod.card]
    · simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]

/-- Exact critical Ising ground state at `L = 2`: `|ψ₂⟩ = √2 (|00⟩ + |11⟩) + 2 |++⟩`. -/
noncomputable def isingGS2 : Hilb 2 := (Real.sqrt 2 : ℂ) • catVec 2 + (2 : ℂ) • plusState 2

/-- At `L = 2`, `isingGS2` is nonzero and simultaneously an eigenstate of `H(1)` (eigenvalue `-2√2`)
and of `D` (eigenvalue `+√2`). -/
theorem sanity_L2_critical_eigenstate :
    isingGS2 ≠ 0 ∧ isingHam 2 1 isingGS2 = (-(2 * (Real.sqrt 2 : ℂ))) • isingGS2 ∧
    kwOp 2 isingGS2 = (Real.sqrt 2 : ℂ) • isingGS2 := by
  have hnorm2 : (2 : ℂ) * kwNorm 2 = 1 := by
    unfold kwNorm; rw [sq, sqrt2_sq_C]; exact mul_inv_cancel₀ (by norm_num)
  have hne : isingGS2 ≠ 0 := fun h => by
    have hb : isingGS2 (basisFlip (0 : ZMod 2)) = 1 := by
      have hf0 : basisFlip (0 : ZMod 2) ≠ 0 := by decide
      have hf1 : basisFlip (0 : ZMod 2) ≠ allOnes 2 := by decide
      simp [isingGS2, catVec, basisVec, plusState, Pi.single_eq_of_ne hf0, Pi.single_eq_of_ne hf1,
        hnorm2]
    rw [h] at hb; norm_num at hb
  have hD : kwOp 2 isingGS2 = (Real.sqrt 2 : ℂ) • isingGS2 := by
    simp only [isingGS2, map_add, map_smul, (kwOp_cat_and_plus 2).1, (kwOp_cat_and_plus 2).2]
    funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(catVec 2 s) * sqrt2_sq_C
  have hZZ_p : isingZZ 2 (plusState 2) = (2 : ℂ) • plusState 2 - (2 : ℂ) • catVec 2 := funext fun s => by
    rw [isingZZ_apply, sum_zmod2]
    simp only [plusState, catVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    have hdiag : ∀ a b : ZMod 2, -(signZ2 a * signZ2 b + signZ2 b * signZ2 a) =
        if a = b then -2 else 2 := fun a b => by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [signZ2] <;> norm_num
    rw [show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl, hdiag (s 0) (s 1)]
    rcases zmod2_eq_zero_or_one (s 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (s 1) with h1 | h1
    · have hs : s = 0 := funext fun j => by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> assumption
      subst hs; simp [Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := 2)))]; linear_combination -2 * hnorm2
    · have hf0 : s ≠ 0 := fun h => by simp [h] at h1
      have hf1 : s ≠ allOnes 2 := fun h => by simp [h, allOnes] at h0
      simp [h0, h1, Pi.single_eq_of_ne hf0, Pi.single_eq_of_ne hf1]
    · have hf0 : s ≠ 0 := fun h => by simp [h] at h0
      have hf1 : s ≠ allOnes 2 := fun h => by simp [h, allOnes] at h1
      simp [h0, h1, Pi.single_eq_of_ne hf0, Pi.single_eq_of_ne hf1]
    · have hs : s = allOnes 2 := funext fun j => by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> assumption
      subst hs; simp [allOnes, Pi.single_eq_of_ne (allOnes_ne_zero (L := 2))]; linear_combination -2 * hnorm2
  have hX_cat : isingX 2 (catVec 2) = (2 : ℂ) • catVec 2 - (4 : ℂ) • plusState 2 := by
    calc isingX 2 (catVec 2)
        = (isingX 2 * kwOp 2) (plusState 2) := by rw [Module.End.mul_apply, (kwOp_cat_and_plus 2).2]
      _ = kwOp 2 (isingZZ 2 (plusState 2)) := by rw [← kwOp_mul_isingZZ]; rfl
      _ = (2 : ℂ) • catVec 2 - (4 : ℂ) • plusState 2 := by
          rw [hZZ_p, map_sub, map_smul, map_smul, (kwOp_cat_and_plus 2).1, (kwOp_cat_and_plus 2).2,
            smul_smul]; norm_num
  have hH : isingHam 2 1 isingGS2 = (-(2 * (Real.sqrt 2 : ℂ))) • isingGS2 := by
    rw [isingHam, LinearMap.add_apply, isingGS2, map_add, map_smul, map_smul, isingZZ_cat 2, hZZ_p,
      Complex.ofReal_one, one_smul, map_add, map_smul, map_smul, hX_cat, isingX_plusState 2]
    funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    linear_combination 2 * (catVec 2 s) * sqrt2_sq_C
  exact ⟨hne, hH, hD⟩

/-- Exact critical Ising ground state (`H = -4`, `D = +√2`) and zero-energy eigenstate
(`H = 0`, `D = -√2`) at `L = 3`. -/
noncomputable def isingGS3 : Hilb 3 := (2 : ℂ) • catVec 3 + (2 * (Real.sqrt 2 : ℂ)) • plusState 3
noncomputable def isingZero3 : Hilb 3 := (2 : ℂ) • catVec 3 - (2 * (Real.sqrt 2 : ℂ)) • plusState 3

/-- At `L = 3`, `isingGS3` and `isingZero3` are explicit simultaneous eigenstates of `H(1)` and
`D`, and `D² ≠ 1 + η` on the full Hilbert space (proving the translation twist `T` in
`D² = (1 + η) T` is genuinely nontrivial). -/
theorem sanity_L3_eigenstates_and_translation_twist :
    isingGS3 ≠ 0 ∧ isingHam 3 1 isingGS3 = (-4 : ℂ) • isingGS3 ∧
    kwOp 3 isingGS3 = (Real.sqrt 2 : ℂ) • isingGS3 ∧
    isingZero3 ≠ 0 ∧ isingHam 3 1 isingZero3 = 0 ∧
    kwOp 3 isingZero3 = (-(Real.sqrt 2 : ℂ)) • isingZero3 ∧
    kwOp 3 * kwOp 3 ≠ 1 + etaOp 3 := by
  have hnorm3 : (2 * (Real.sqrt 2 : ℂ)) * kwNorm 3 = 1 := by
    unfold kwNorm
    rw [show (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) by
      calc (Real.sqrt 2 : ℂ) ^ 3 = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) := by ring
        _ = 2 * (Real.sqrt 2 : ℂ) := by rw [sqrt2_sq_C]]
    exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) sqrt2_ne_zero_C)
  have hD_GS : kwOp 3 isingGS3 = (Real.sqrt 2 : ℂ) • isingGS3 := by
    simp only [isingGS3, map_add, map_smul, (kwOp_cat_and_plus 3).1, (kwOp_cat_and_plus 3).2]
    funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(2 * plusState 3 s) * sqrt2_sq_C
  have hD_Z : kwOp 3 isingZero3 = (-(Real.sqrt 2 : ℂ)) • isingZero3 := by
    simp only [isingZero3, map_sub, map_smul, (kwOp_cat_and_plus 3).1, (kwOp_cat_and_plus 3).2]
    funext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(2 * plusState 3 s) * sqrt2_sq_C
  have hZZ_all : isingZZ 3 ((2 * (Real.sqrt 2 : ℂ)) • plusState 3) =
      (2 * (Real.sqrt 2 : ℂ)) • plusState 3 - (4 : ℂ) • catVec 3 := funext fun s => by
    rw [isingZZ_apply, sum_zmod3]
    simp only [plusState, catVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hnorm3,
      mul_one, basisVec]
    have hsum : -(signZ2 (s 0) * signZ2 (s 1) + signZ2 (s 1) * signZ2 (s 2) +
        signZ2 (s 2) * signZ2 (s 0)) = if s = 0 ∨ s = allOnes 3 then -3 else 1 := by
      have hz3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      have hiff : (s = 0 ∨ s = allOnes 3) ↔ (s 0 = s 1 ∧ s 1 = s 2) := by
        constructor
        · rintro (rfl | rfl) <;> simp [allOnes]
        · rintro ⟨h01, h12⟩
          rcases zmod2_eq_zero_or_one (s 0) with h0 | h0
          · left; funext j; rcases hz3 j with rfl | rfl | rfl <;> simp_all
          · right; funext j; rcases hz3 j with rfl | rfl | rfl <;> simp_all [allOnes]
      rw [if_congr hiff rfl rfl]
      rcases zmod2_eq_zero_or_one (s 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (s 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (s 2) with h2 | h2 <;>
        simp [h0, h1, h2, signZ2] <;> norm_num
    rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (1 : ZMod 3) + 1 = 2 from rfl,
      show (2 : ZMod 3) + 1 = 0 from rfl, hsum]
    by_cases h0 : s = 0
    · subst h0; simp [Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := 3)))]; norm_num
    · by_cases h1 : s = allOnes 3
      · subst h1; simp [Pi.single_eq_of_ne (allOnes_ne_zero (L := 3))]; norm_num
      · simp [h0, h1]
  have hX_cat : isingX 3 (catVec 3) = catVec 3 - (2 * (Real.sqrt 2 : ℂ)) • plusState 3 := by
    have h1 : (2 * (Real.sqrt 2 : ℂ)) • isingX 3 (catVec 3) =
        (2 * (Real.sqrt 2 : ℂ)) • (catVec 3 - (2 * (Real.sqrt 2 : ℂ)) • plusState 3) := by
      calc (2 * (Real.sqrt 2 : ℂ)) • isingX 3 (catVec 3)
          = (isingX 3 * kwOp 3) ((2 * (Real.sqrt 2 : ℂ)) • plusState 3) := by
              rw [Module.End.mul_apply, map_smul, (kwOp_cat_and_plus 3).2, map_smul]
        _ = kwOp 3 (isingZZ 3 ((2 * (Real.sqrt 2 : ℂ)) • plusState 3)) := by rw [← kwOp_mul_isingZZ]; rfl
        _ = (2 * (Real.sqrt 2 : ℂ)) • catVec 3 - (8 : ℂ) • plusState 3 := by
              rw [hZZ_all, map_sub, map_smul, map_smul, (kwOp_cat_and_plus 3).1,
                (kwOp_cat_and_plus 3).2, smul_smul]; norm_num
        _ = (2 * (Real.sqrt 2 : ℂ)) • (catVec 3 - (2 * (Real.sqrt 2 : ℂ)) • plusState 3) := by
              funext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              linear_combination 4 * (plusState 3 s) * sqrt2_sq_C
    exact smul_right_injective (Hilb 3) (mul_ne_zero (by norm_num) sqrt2_ne_zero_C) h1
  have hH_GS : isingHam 3 1 isingGS3 = (-4 : ℂ) • isingGS3 := by
    rw [isingHam, LinearMap.add_apply, isingGS3, map_add, map_smul, isingZZ_cat 3, hZZ_all,
      Complex.ofReal_one, one_smul, map_add, map_smul, hX_cat, map_smul, isingX_plusState 3]
    funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]; ring
  have hH_Z : isingHam 3 1 isingZero3 = 0 := by
    rw [isingHam, LinearMap.add_apply, isingZero3, map_sub, map_smul, isingZZ_cat 3, hZZ_all,
      Complex.ofReal_one, one_smul, map_sub, map_smul, hX_cat, map_smul, isingX_plusState 3]
    funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Nat.cast_ofNat]; ring
  have htwist : kwOp 3 * kwOp 3 ≠ 1 + etaOp 3 := fun heq => by
    rw [kwOp_sq] at heq
    let w : Hilb 3 := basisVec (basisFlip 0) + basisVec (basisFlip 0 + allOnes 3)
    have hw := congrFun (congrArg (fun A : Op 3 => A w) heq) (basisFlip 0)
    have h1 : ((1 + etaOp 3) * shiftOp 3) w (basisFlip 0) = 0 := by
      simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
        etaOp, shiftOp, LinearMap.coe_mk, AddHom.coe_mk, w, basisVec]
      have hne1 : (fun j : ZMod 3 => basisFlip (0 : ZMod 3) (j - 1)) ≠ basisFlip 0 := by decide
      have hne2 : (fun j : ZMod 3 => basisFlip (0 : ZMod 3) (j - 1)) ≠ basisFlip 0 + allOnes 3 := by decide
      have hne3 : (fun j : ZMod 3 => basisFlip (0 : ZMod 3) (j - 1) + allOnes 3 (j - 1)) ≠ basisFlip 0 := by decide
      have hne4 : (fun j : ZMod 3 => basisFlip (0 : ZMod 3) (j - 1) + allOnes 3 (j - 1)) ≠ basisFlip 0 + allOnes 3 := by decide
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3,
        Pi.single_eq_of_ne hne4]
    have h2 : (1 + etaOp 3) w (basisFlip 0) = 2 := by
      simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, etaOp, LinearMap.coe_mk,
        AddHom.coe_mk, w, basisVec]
      have hne : basisFlip (0 : ZMod 3) ≠ basisFlip 0 + allOnes 3 := by decide
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm hne)]; norm_num
    rw [h1, h2] at hw; norm_num at hw
  have hGS_ne : isingGS3 ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [isingGS3, catVec, basisVec, plusState, Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := 3))),
      hnorm3] at h0; norm_num at h0
  have hZ_ne : isingZero3 ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [isingZero3, catVec, basisVec, plusState, Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := 3))),
      hnorm3] at h0; norm_num at h0
  exact ⟨hGS_ne, hH_GS, hD_GS, hZ_ne, hH_Z, hD_Z, htwist⟩

/-- **Master Theorem (Concrete Lattice Non-Invertible Kramers–Wannier Symmetry):**
For every periodic chain length `L ≥ 2`, the concrete Fourier–domain-wall operator `kwOp L` on
`Hilb L = (ℂ²)^⊗L` satisfies the exact Seiberg–Shao non-invertible algebra, realizes the `TY(ℤ₂)`
fusion ring on translation-invariant states, implements exact `g ↔ g⁻¹` duality and critical
Ising self-duality, and obstructs any nonzero `ℤ₂`-symmetric product eigenstate. -/
theorem kramers_wannier_noninvertible_master :
    (∀ (L : ℕ) (_ : 2 ≤ L) [NeZero L],
      kwOp L * etaOp L = kwOp L ∧ etaOp L * kwOp L = kwOp L ∧
      adjoint (kwOp L) * kwOp L = 1 + etaOp L ∧ kwOp L * adjoint (kwOp L) = 1 + etaOp L ∧
      kwOp L * kwOp L = (1 + etaOp L) * shiftOp L ∧ kwOp L * shiftOp L = shiftOp L * kwOp L ∧
      LinearMap.ker (kwOp L) ≠ ⊥ ∧ ¬ IsUnit (kwOp L) ∧
      (∀ (x y : TYObj (ZMod 2)) {ψ : Hilb L}, shiftOp L ψ = ψ →
        (tyZ2Rep L x * tyZ2Rep L y) ψ =
          ∑ z : TYObj (ZMod 2), (tyFusionCoeff x y z : ℂ) • tyZ2Rep L z ψ) ∧
      (∀ {g : ℝ}, g ≠ 0 → kwOp L * isingHam L g = (g : ℂ) • (isingHam L g⁻¹ * kwOp L)) ∧
      kwOp L * isingHam L 1 = isingHam L 1 * kwOp L ∧
      kwOp L (plusState L) = (Real.sqrt 2 : ℂ) • ghzState L ∧
      (¬ ∃ α β : ZMod L → ℂ, ghzState L = productState α β) ∧
      (∀ (α β : ZMod L → ℂ) (c : ℂ), productState α β ≠ 0 →
        etaOp L (productState α β) = productState α β →
        kwOp L (productState α β) ≠ c • productState α β)) ∧
    kwOp 3 * kwOp 3 ≠ 1 + etaOp 3 :=
  ⟨fun L hL _ =>
    ⟨kwOp_mul_etaOp L, etaOp_mul_kwOp L, adjoint_kwOp_mul_kwOp L, kwOp_mul_adjoint_kwOp L,
     kwOp_sq L, kwOp_mul_shiftOp L, (kwOp_noninvertible L).1, (kwOp_noninvertible L).2,
     fun x y _ hT => tyZ2Rep_fusion_on_translation_invariant x y hT,
     fun hg => kwOp_mul_isingHam_duality L hg, kwOp_comm_critical_ising L, kwOp_plusState L,
     ghzState_not_productState hL,
     fun α β c hne hη heig => no_z2_symmetric_product_state_kw_eigenstate hL α β c hne hη heig⟩,
   sanity_L3_eigenstates_and_translation_twist.2.2.2.2.2.2⟩

end EverythingIsALie.GeneralizedSymmetries.KramersWannier
