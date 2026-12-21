/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.ClockChainKramersWannierAlgebraZN

/-!
# Concrete Lattice Non-Invertible `ℤ_N` Kramers–Wannier Symmetry of the Quantum Clock / Potts Chain

Builds on the `ℤ_N` clock-chain operator algebra and duality operator `D_N` from
`ClockChainKramersWannierAlgebraZN.lean` to prove for every `N ≥ 2` and chain length `L ≥ 2`:

1. **Exact Clock / Potts Duality & Critical Self-Duality:** For
   `H(g) = -∑_j (Z_j Z_{j+1}† + Z_{j+1} Z_j†) - g ∑_j (X_j + X_j†)` (at `N = 3`, the exact
   3-state quantum Potts Hamiltonian), `D_N H(g) = g • (H(g⁻¹) D_N)` for all `g ≠ 0` and
   `D_N H(1) = H(1) D_N`.
2. **Universal Product-State Obstruction:** `D_N |+⋯+⟩ = √N • |GHZ_N⟩`, `|GHZ_N⟩` is entangled
   (not a product state) for all `N ≥ 2, L ≥ 2`, no nonzero `ℤ_N`-symmetric product state is an
   eigenvector of `D_N`, and no nonzero product state is an eigenvector of `D_N` with nonzero
   eigenvalue.
3. **3-State Quantum Potts (`N = 3, L = 2`) Sanity Check & Master Summary:** Verifies
   `D_3† D_3 = 1 + η + η²`, critical commutation `D_3 H(1) = H(1) D_3`, nontriviality of the
   translation twist `D_3² ≠ 1 + η + η²`, and an explicit nonzero simultaneous critical eigenstate
   `pottsGS32` of `H(1)` (eigenvalue `-(2 + 2√3)`) and `D_3` (eigenvalue `√3`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.ClockChainKW

open EverythingIsALie.Gauge

/-! ### 1. Exact Self-Duality & Critical Commutation of the `ℤ_N` Quantum Clock / Potts Hamiltonian -/

theorem kwOpN_mul_siteX {N L : ℕ} [NeZero N] [NeZero L] (k : ZMod L) :
    kwOpN N L * siteX N L k = adjoint (siteZ N L (k - 1)) * siteZ N L k * kwOpN N L :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, adjoint_siteZ_apply]
    simp only [kwOpN, siteX_apply, siteZ, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (s' + basisStep k)) =
        zmodPhase N (-(s (k - 1))) * zmodPhase N (s k) *
          ∑ u : Config N L, zmodPhase N (kwPhaseN s u) * ψ u := by
      calc ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (s' + basisStep k)
          = ∑ u : Config N L, zmodPhase N (kwPhaseN s (u - basisStep k)) * ψ u :=
              Fintype.sum_equiv (Equiv.addRight (basisStep k)) _ _ fun _ => by simp
        _ = ∑ u : Config N L, zmodPhase N (-(s (k - 1))) * zmodPhase N (s k) *
              (zmodPhase N (kwPhaseN s u) * ψ u) :=
              Finset.sum_congr rfl fun u _ => by
                have hph : kwPhaseN s (u - basisStep k) = kwPhaseN s u + (-(s (k - 1)) + s k) := by
                  rw [kwPhaseN_summation_by_parts, kwPhaseN_summation_by_parts]
                  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
                  have hsing : (∑ j : ZMod L, basisStep (N := N) k j * (s (j - 1) - s j)) =
                      s (k - 1) - s k := by
                    rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisStep, Pi.single_eq_of_ne hj])
                      (by simp)]; simp [basisStep]
                  rw [hsing]; ring
                rw [hph, phaseN_add, phaseN_add]; ring
        _ = _ := (Finset.mul_sum ..).symm
    rw [hsum]; ring

theorem kwOpN_mul_adjoint_siteX {N L : ℕ} [NeZero N] [NeZero L] (k : ZMod L) :
    kwOpN N L * adjoint (siteX N L k) = siteZ N L (k - 1) * adjoint (siteZ N L k) * kwOpN N L :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply]
    change kwOpN N L (adjoint (siteX N L k) ψ) s =
      zmodPhase N (s (k - 1)) * adjoint (siteZ N L k) (kwOpN N L ψ) s
    rw [adjoint_siteZ_apply]; simp only [kwOpN, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * adjoint (siteX N L k) ψ s') =
        zmodPhase N (s (k - 1)) * zmodPhase N (-(s k)) *
          ∑ u : Config N L, zmodPhase N (kwPhaseN s u) * ψ u := by
      simp_rw [adjoint_siteX_apply]
      calc ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (s' - basisStep k)
          = ∑ u : Config N L, zmodPhase N (kwPhaseN s (u + basisStep k)) * ψ u :=
              Fintype.sum_equiv (Equiv.subRight (basisStep k)) _ _ fun _ => by simp
        _ = ∑ u : Config N L, zmodPhase N (s (k - 1)) * zmodPhase N (-(s k)) *
              (zmodPhase N (kwPhaseN s u) * ψ u) :=
              Finset.sum_congr rfl fun u _ => by
                have hph : kwPhaseN s (u + basisStep k) = kwPhaseN s u + (s (k - 1) + -(s k)) := by
                  rw [kwPhaseN_summation_by_parts, kwPhaseN_summation_by_parts]
                  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
                  have hsing : (∑ j : ZMod L, basisStep (N := N) k j * (s (j - 1) - s j)) =
                      s (k - 1) - s k := by
                    rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisStep, Pi.single_eq_of_ne hj])
                      (by simp)]; simp [basisStep]
                  rw [hsing]; ring
                rw [hph, phaseN_add, phaseN_add]; ring
        _ = _ := (Finset.mul_sum ..).symm
    rw [hsum]; ring

theorem kwOpN_mul_siteZ_pair {N L : ℕ} [NeZero N] [NeZero L] (k : ZMod L) :
    kwOpN N L * (siteZ N L k * adjoint (siteZ N L (k + 1))) = adjoint (siteX N L k) * kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply]; rw [adjoint_siteX_apply]
    simp only [kwOpN, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    change zmodPhase N (kwPhaseN s s') * (zmodPhase N (s' k) * adjoint (siteZ N L (k + 1)) ψ s') = _
    rw [adjoint_siteZ_apply]
    have hph : kwPhaseN (s - basisStep k) s' = kwPhaseN s s' + (s' k + -(s' (k + 1))) := by
      unfold kwPhaseN; simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hsing : (∑ j : ZMod L, basisStep (N := N) k j * (s' (j + 1) - s' j)) =
          s' (k + 1) - s' k := by
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisStep, Pi.single_eq_of_ne hj])
          (by simp)]; simp [basisStep]
      rw [hsing]; ring
    rw [hph, phaseN_add, phaseN_add]; ring

theorem kwOpN_mul_siteZ_pair_rev {N L : ℕ} [NeZero N] [NeZero L] (k : ZMod L) :
    kwOpN N L * (siteZ N L (k + 1) * adjoint (siteZ N L k)) = siteX N L k * kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, siteX_apply, kwOpN, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    change zmodPhase N (kwPhaseN s s') * (zmodPhase N (s' (k + 1)) * adjoint (siteZ N L k) ψ s') = _
    rw [adjoint_siteZ_apply]
    have hph : kwPhaseN (s + basisStep k) s' = kwPhaseN s s' + (s' (k + 1) + -(s' k)) := by
      unfold kwPhaseN; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hsing : (∑ j : ZMod L, basisStep (N := N) k j * (s' (j + 1) - s' j)) =
          s' (k + 1) - s' k := by
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [basisStep, Pi.single_eq_of_ne hj])
          (by simp)]; simp [basisStep]
      rw [hsing]; ring
    rw [hph, phaseN_add, phaseN_add]; ring

/-- Ferromagnetic `ℤ_N` clock / Potts interaction `H_ZZ = -∑_j (Z_j Z_{j+1}† + Z_{j+1} Z_j†)`. -/
noncomputable def clockZZ (N L : ℕ) [NeZero N] [NeZero L] : Op N L :=
  -∑ j : ZMod L, (siteZ N L j * adjoint (siteZ N L (j + 1)) +
    siteZ N L (j + 1) * adjoint (siteZ N L j))
/-- Paramagnetic `ℤ_N` transverse shift `H_X = -∑_j (X_j + X_j†)`. -/
noncomputable def clockX (N L : ℕ) [NeZero N] [NeZero L] : Op N L :=
  -∑ j : ZMod L, (siteX N L j + adjoint (siteX N L j))
/-- `ℤ_N` quantum clock / Potts Hamiltonian `H(g) = H_ZZ + g • H_X` (at `N = 3`, 3-state Potts). -/
noncomputable def clockHam (N L : ℕ) [NeZero N] [NeZero L] (g : ℝ) : Op N L :=
  clockZZ N L + (g : ℂ) • clockX N L

theorem kwOpN_mul_clockX (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * clockX N L = clockZZ N L * kwOpN N L := by
  unfold clockX clockZZ; rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
  calc ∑ j : ZMod L, kwOpN N L * (siteX N L j + adjoint (siteX N L j))
      = ∑ j : ZMod L, (siteZ N L (j - 1) * adjoint (siteZ N L j) +
          siteZ N L j * adjoint (siteZ N L (j - 1))) * kwOpN N L :=
          Finset.sum_congr rfl fun j _ => by
            have hcomm : adjoint (siteZ N L (j - 1)) * siteZ N L j =
                siteZ N L j * adjoint (siteZ N L (j - 1)) :=
              op_ext fun ψ s => by
                rw [Module.End.mul_apply, Module.End.mul_apply, adjoint_siteZ_apply]
                change zmodPhase N (-(s (j - 1))) * (zmodPhase N (s j) * ψ s) =
                  zmodPhase N (s j) * adjoint (siteZ N L (j - 1)) ψ s
                rw [adjoint_siteZ_apply]; ring
            rw [mul_add, kwOpN_mul_siteX, kwOpN_mul_adjoint_siteX, hcomm, ← add_mul, add_comm]
    _ = ∑ k : ZMod L, (siteZ N L k * adjoint (siteZ N L (k + 1)) +
          siteZ N L (k + 1) * adjoint (siteZ N L k)) * kwOpN N L :=
          Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => by simp

theorem kwOpN_mul_clockZZ (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * clockZZ N L = clockX N L * kwOpN N L := by
  unfold clockZZ clockX; rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_add, kwOpN_mul_siteZ_pair, kwOpN_mul_siteZ_pair_rev, ← add_mul, add_comm]

/-- **Exact `ℤ_N` Kramers–Wannier Coupling Duality:** `D_N H(g) = g • (H(g⁻¹) D_N)` for `g ≠ 0`. -/
theorem kwOpN_mul_clockHam_duality (N L : ℕ) [NeZero N] [NeZero L] {g : ℝ} (hg : g ≠ 0) :
    kwOpN N L * clockHam N L g = (g : ℂ) • (clockHam N L g⁻¹ * kwOpN N L) := by
  unfold clockHam
  rw [mul_add, mul_smul_comm, kwOpN_mul_clockZZ, kwOpN_mul_clockX, add_mul, smul_mul_assoc,
    smul_add, smul_smul, show (g : ℂ) * ((g⁻¹ : ℝ) : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ hg,
    one_smul, add_comm]

/-- **Exact Self-Dual Critical Commutation:** `D_N H(1) = H(1) D_N` for all `N, L ≥ 1`. -/
theorem kwOpN_comm_critical_clock (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * clockHam N L 1 = clockHam N L 1 * kwOpN N L := by
  simpa using kwOpN_mul_clockHam_duality N L (g := 1) one_ne_zero

/-! ### 2. Universal Product-State Obstruction for All `N ≥ 2, L ≥ 2` -/

/-- Factorized product state `⊗_j (∑_a v_j(a) |a⟩)` on `Hilb N L`. -/
def productStateN {N L : ℕ} [NeZero N] [NeZero L] (v : ZMod L → ZMod N → ℂ) : Hilb N L :=
  fun s => ∏ j : ZMod L, v j (s j)
/-- Normalized paramagnetic product ground state `|+⋯+⟩` of `H_X`. -/
noncomputable def plusStateN (N L : ℕ) : Hilb N L := fun _ => kwNormN N L
/-- Unnormalized `N`-state ferromagnetic cat vector `∑_{a : ZMod N} |a, …, a⟩`. -/
def catVecN (N L : ℕ) [NeZero N] [NeZero L] : Hilb N L :=
  ∑ a : ZMod N, basisVec (constCfg a)
/-- Normalized `N`-state GHZ state `N^{-1/2} ∑_{a : ZMod N} |a, …, a⟩`. -/
noncomputable def ghzStateN (N L : ℕ) [NeZero N] [NeZero L] : Hilb N L :=
  (Real.sqrt N : ℂ)⁻¹ • catVecN N L

theorem plusStateN_eq_productStateN (N L : ℕ) [NeZero N] [NeZero L] :
    plusStateN N L = productStateN (fun _ _ => (Real.sqrt N : ℂ)⁻¹) :=
  funext fun _ => by simp [plusStateN, productStateN, kwNormN, ZMod.card]
theorem etaOp_plusStateN (N L : ℕ) : etaOp N L (plusStateN N L) = plusStateN N L := rfl
theorem shiftOp_plusStateN (N L : ℕ) : shiftOp N L (plusStateN N L) = plusStateN N L := rfl

private lemma catVecN_apply {N L : ℕ} [NeZero N] [NeZero L] (s : Config N L) :
    catVecN N L s = if ∃ a : ZMod N, s = constCfg a then 1 else 0 := by
  simp only [catVecN, Finset.sum_apply, basisVec]
  split_ifs with h
  · rcases h with ⟨a, rfl⟩
    rw [Finset.sum_eq_single a (fun b _ hb => Pi.single_eq_of_ne (fun heq => hb (constCfg_injective heq).symm) _)
      (by simp)]; simp
  · exact Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne (fun heq => h ⟨b, heq⟩) _

/-- `D_N` maps the paramagnetic product state `|+⋯+⟩` onto `√N • |GHZ_N⟩`. -/
theorem kwOpN_plusStateN (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L (plusStateN N L) = (Real.sqrt N : ℂ) • ghzStateN N L := by
  have hNL : ((N : ℂ) ^ L) ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (NeZero.ne N))
  funext s
  simp only [kwOpN, LinearMap.coe_mk, AddHom.coe_mk, plusStateN, ghzStateN, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ sqrt_nat_ne_zero_C, one_mul, catVecN_apply]
  rw [← Finset.sum_mul, ← mul_assoc, mul_comm (kwNormN N L) _, mul_assoc, kwNormN_sq]
  have hsum : (∑ s' : Config N L, zmodPhase N (kwPhaseN s s')) =
      if ∃ a : ZMod N, s = constCfg a then (N : ℂ) ^ L else 0 := by
    simp_rw [kwPhaseN_summation_by_parts]; rw [sum_phaseN_dot (fun j => s (j - 1) - s j)]
    have hiff : (fun j : ZMod L => s (j - 1) - s j) = 0 ↔ ∃ a : ZMod N, s = constCfg a :=
      (⟨fun h j => by
          have hj := congrFun h (j + 1)
          simp only [Pi.zero_apply, add_sub_cancel_right] at hj
          exact sub_eq_zero.mpr (sub_eq_zero.mp hj).symm,
        fun h => funext fun j => by
          have hj := h (j - 1)
          simp only [sub_add_cancel] at hj
          exact sub_eq_zero.mpr (sub_eq_zero.mp hj).symm⟩ :
        _ ↔ ∀ j, s (j + 1) - s j = 0).trans (constant_of_adjacent_sub_zero s)
    rw [if_congr hiff rfl rfl]
  rw [hsum]; split_ifs
  · exact mul_inv_cancel₀ hNL
  · simp

/-- Conversely, `D_N` maps `|GHZ_N⟩` back onto `√N • |+⋯+⟩`. -/
theorem kwOpN_ghzStateN (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L (ghzStateN N L) = (Real.sqrt N : ℂ) • plusStateN N L := by
  have hDD : kwOpN N L (kwOpN N L (plusStateN N L)) = (N : ℂ) • plusStateN N L := by
    rw [kwOpN_sq_on_translation_invariant (shiftOp_plusStateN N L)]
    funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfix : ∀ a : ZMod N, (etaOp N L ^ a.val) (plusStateN N L) s = plusStateN N L s :=
      fun a => by rw [etaOp_pow_apply]; rfl
    simp_rw [hfix]; simp [ZMod.card]
  rw [kwOpN_plusStateN, map_smul] at hDD
  exact smul_right_injective (Hilb N L) sqrt_nat_ne_zero_C
    (by dsimp only; rw [smul_smul, sqrt_nat_sq_C]; exact hDD)

/-- For every `N ≥ 2` and `L ≥ 2`, `|GHZ_N⟩` is entangled (not a product state). -/
theorem ghzStateN_not_productStateN {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L) [NeZero N] [NeZero L] :
    ¬ ∃ v : ZMod L → ZMod N → ℂ, ghzStateN N L = productStateN v := by
  rintro ⟨v, h⟩
  have h0 : ∏ j : ZMod L, v j 0 ≠ 0 := by
    have hv := congrFun h (constCfg 0)
    have hex0 : ∃ a : ZMod N, constCfg (N := N) (L := L) 0 = constCfg a := ⟨0, rfl⟩
    simp only [ghzStateN, productStateN, Pi.smul_apply, smul_eq_mul, catVecN_apply, if_pos hex0,
      mul_one] at hv
    simpa [constCfg] using (hv ▸ inv_ne_zero sqrt_nat_ne_zero_C)
  have h1 : ∏ j : ZMod L, v j 1 ≠ 0 := by
    have hv := congrFun h (constCfg 1)
    have hex1 : ∃ a : ZMod N, constCfg (N := N) (L := L) 1 = constCfg a := ⟨1, rfl⟩
    simp only [ghzStateN, productStateN, Pi.smul_apply, smul_eq_mul, catVecN_apply, if_pos hex1,
      mul_one] at hv
    simpa [constCfg] using (hv ▸ inv_ne_zero sqrt_nat_ne_zero_C)
  have hnc : ¬ ∃ a : ZMod N, basisStep (N := N) (0 : ZMod L) = constCfg a := by
    rintro ⟨a, ha⟩
    have e0 := congrFun ha 0; have e1 := congrFun ha 1
    simp [basisStep, constCfg, Pi.single_eq_of_ne (one_ne_zero_zmod hL)] at e0 e1
    exact one_ne_zero_zmod hN (e0.trans e1.symm)
  have hrhs : productStateN v (basisStep (0 : ZMod L)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      by_cases hj : j = 0
      · subst hj; simp only [basisStep, Pi.single_eq_same]
        exact fun hz => h1 (Finset.prod_eq_zero (Finset.mem_univ 0) hz)
      · simp only [basisStep, Pi.single_eq_of_ne hj]
        exact fun hz => h0 (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  exact hrhs ((congrFun h (basisStep 0)).symm.trans (by simp [ghzStateN, catVecN_apply, hnc]))

/-- **Universal Non-Invertible Symmetry Obstruction to Symmetric Product States:**
For every `N ≥ 2` and `L ≥ 2`, no nonzero `ℤ_N`-invariant product state is an eigenvector of `D_N`. -/
theorem no_zn_symmetric_product_state_kw_eigenstate {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    [NeZero N] [NeZero L] (v : ZMod L → ZMod N → ℂ) (c : ℂ) (hne : productStateN v ≠ 0)
    (hη : etaOp N L (productStateN v) = productStateN v)
    (heig : kwOpN N L (productStateN v) = c • productStateN v) : False := by
  set ψ := productStateN v
  have hηpow : ∀ a : ZMod N, ∀ s : Config N L, ψ (s + constCfg a) = ψ s := fun a => by
    have hpow : ∀ n : ℕ, (etaOp N L ^ n) ψ = ψ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hη]
    intro s; simpa [etaOp_pow_apply, ZMod.natCast_zmod_val] using congrFun (hpow a.val) s
  rcases (by by_contra hall; push Not at hall; exact hne (funext hall) :
      ∃ s₀ : Config N L, ψ s₀ ≠ 0) with ⟨s₀, hs₀⟩
  have hv_ne : ∀ (j : ZMod L) (b : ZMod N), v j b ≠ 0 := fun j b hz => by
    have h1 : ψ (s₀ + constCfg (b - s₀ j)) ≠ 0 := by rw [hηpow]; exact hs₀
    apply h1; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [Pi.add_apply, constCfg, hz]
  have hψ_ne : ∀ s : Config N L, ψ s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hv_ne j (s j)
  set P₀ : ℂ := ψ (constCfg 0)
  have hP₀_ne : P₀ ≠ 0 := hψ_ne (constCfg 0)
  let r : ZMod L → ℂ := fun j => v j 1 / v j 0
  have hstep : ∀ (j : ZMod L) (b : ZMod N), v j (b + 1) = r j * v j b := fun j b => by
    have hprod : ∀ a : ZMod N, ψ (constCfg a + basisStep j) * v j a = v j (a + 1) * P₀ := fun a => by
      have haP : ψ (constCfg a) = P₀ := by
        have h0a : (constCfg (0 : ZMod N) : Config N L) + constCfg a = constCfg a :=
          funext fun _ => zero_add _
        rw [← h0a]; exact hηpow a (constCfg 0)
      rw [← haP]; simp only [ψ, productStateN]
      have he : (∏ k ∈ Finset.univ.erase j, v k ((constCfg a + basisStep j : Config N L) k)) =
          ∏ k ∈ Finset.univ.erase j, v k (constCfg a k) :=
        Finset.prod_congr rfl fun k hk => by
          simp [Pi.add_apply, basisStep, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), he]
      simp only [Pi.add_apply, constCfg, basisStep, Pi.single_eq_same]; ring
    have heq_b : ψ (constCfg b + basisStep j) = ψ (constCfg 0 + basisStep j) := by
      have hsum : (constCfg (0 : ZMod N) + basisStep j : Config N L) + constCfg b =
          constCfg b + basisStep j := funext fun k => by simp [constCfg]; ring
      rw [← hsum]; exact hηpow b (constCfg 0 + basisStep j)
    have hmul : v j (b + 1) * v j 0 * P₀ = v j 1 * v j b * P₀ := by
      have h0 := hprod 0; have hb := hprod b; rw [zero_add] at h0
      calc v j (b + 1) * v j 0 * P₀ = (v j (b + 1) * P₀) * v j 0 := by ring
        _ = (ψ (constCfg b + basisStep j) * v j b) * v j 0 := by rw [hb]
        _ = (ψ (constCfg 0 + basisStep j) * v j 0) * v j b := by rw [heq_b]; ring
        _ = (v j 1 * P₀) * v j b := by rw [h0]
        _ = v j 1 * v j b * P₀ := by ring
    have hcancel := mul_right_cancel₀ hP₀_ne hmul
    simp only [r]; rw [div_mul_eq_mul_div, ← hcancel, mul_div_cancel_right₀ _ (hv_ne j 0)]
  have hpow_v : ∀ (j : ZMod L) (n : ℕ), v j (n : ZMod N) = r j ^ n * v j 0 := fun j n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih, pow_succ']; ring
  have hrN : ∀ j : ZMod L, r j ^ N = 1 := fun j => by
    have h := hpow_v j N; rw [ZMod.natCast_self] at h
    exact mul_right_cancel₀ (hv_ne j 0) (by simpa using h.symm)
  choose τ hτ using fun j => exists_phaseN_of_pow_eq_one (hrN j)
  have hψ_form : ∀ s' : Config N L, ψ s' = P₀ * zmodPhase N (∑ j : ZMod L, s' j * τ j) := fun s' => by
    rw [phaseN_sum]; simp only [ψ, productStateN, P₀, constCfg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hvj := hpow_v j (s' j).val
    rw [ZMod.natCast_zmod_val, hτ j, ← phaseN_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] at hvj
    rw [hvj, mul_comm]
  have hDψ : ∀ s : Config N L, kwOpN N L ψ s =
      if (fun j : ZMod L => s (j - 1) - s j + τ j) = 0 then kwNormN N L * P₀ * (N : ℂ) ^ L else 0 :=
    fun s => by
      simp only [kwOpN, LinearMap.coe_mk, AddHom.coe_mk]
      calc kwNormN N L * ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ s'
          = kwNormN N L * (P₀ * ∑ s' : Config N L,
              zmodPhase N (∑ j : ZMod L, s' j * (s (j - 1) - s j + τ j))) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
              rw [hψ_form s', kwPhaseN_summation_by_parts, ← mul_assoc, mul_comm _ P₀, mul_assoc,
                ← phaseN_add, ← Finset.sum_add_distrib]
              congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = if (fun j : ZMod L => s (j - 1) - s j + τ j) = 0 then kwNormN N L * P₀ * (N : ℂ) ^ L else 0 := by
              rw [sum_phaseN_dot, mul_assoc]; split_ifs <;> ring
  have hzero : ∃ s_bad : Config N L, kwOpN N L ψ s_bad = 0 := by
    by_cases hτ0 : τ 0 = 0
    · refine ⟨basisStep (0 : ZMod L), ?_⟩
      rw [hDψ, if_neg]; intro hfun; have h0 := congrFun hfun 0
      simp only [basisStep, Pi.zero_apply, zero_sub, Pi.single_eq_same, hτ0, add_zero,
        Pi.single_eq_of_ne (neg_ne_zero.mpr (one_ne_zero_zmod hL))] at h0
      exact one_ne_zero_zmod hN (neg_eq_zero.mp h0)
    · refine ⟨0, ?_⟩
      rw [hDψ, if_neg]; intro hfun; have h0 := congrFun hfun 0; simp [hτ0] at h0
  rcases hzero with ⟨s_bad, hs_bad⟩
  have hc0 : c = 0 := by
    have h1 := congrFun heig s_bad; rw [hs_bad] at h1
    exact (mul_eq_zero.mp (by simpa [Pi.smul_apply] using h1.symm)).resolve_right (hψ_ne s_bad)
  have hNψ : (N : ℂ) • ψ = 0 := by
    calc (N : ℂ) • ψ = (∑ k : ZMod N, etaOp N L ^ k.val) ψ := by
            funext s; simp only [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : ∀ k : ZMod N, (etaOp N L ^ k.val) ψ s = ψ s := fun k => by
              rw [etaOp_pow_apply, ZMod.natCast_zmod_val]; exact hηpow k s
            simp_rw [h1]; simp [ZMod.card]
      _ = (adjoint (kwOpN N L) * kwOpN N L) ψ := by rw [adjoint_kwOpN_mul_kwOpN]
      _ = 0 := by change adjoint (kwOpN N L) (kwOpN N L ψ) = _; rw [heig, hc0, zero_smul, map_zero]
  exact hne ((smul_eq_zero.mp hNψ).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N)))

/-- No nonzero product state at all can be an eigenvector of `D_N` with nonzero eigenvalue. -/
theorem no_product_state_kw_nonzero_eigenstate {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    [NeZero N] [NeZero L] (v : ZMod L → ZMod N → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hne : productStateN v ≠ 0) (heig : kwOpN N L (productStateN v) = c • productStateN v) : False := by
  have hη : etaOp N L (productStateN v) = productStateN v :=
    smul_right_injective (Hilb N L) hc (by
      calc c • etaOp N L (productStateN v)
          = etaOp N L (c • productStateN v) := (map_smul _ _ _).symm
        _ = (etaOp N L * kwOpN N L) (productStateN v) := by rw [← heig]; rfl
        _ = c • productStateN v := by rw [etaOp_mul_kwOpN, heig])
  exact no_zn_symmetric_product_state_kw_eigenstate hN hL v c hne hη heig

/-! ### 3. Concrete 3-State Quantum Potts (`N = 3, L = 2`) Sanity Check & Master Summary -/

/-- Exact simultaneous critical eigenstate of the 3-state quantum Potts chain at `L = 2`:
`|ψ_Potts⟩ = √3 (|00⟩ + |11⟩ + |22⟩) + 3 |++⟩`. -/
noncomputable def pottsGS32 : Hilb 3 2 :=
  (Real.sqrt 3 : ℂ) • catVecN 3 2 + (3 : ℂ) • plusStateN 3 2

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ j : ZMod 3, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ j : ZMod 2, f j = f 0 + f 1 := Fin.sum_univ_two f

/-- **3-State Quantum Potts (`N = 3, L = 2`) Sanity Check:** verifies `D_3` non-invertibility,
`D_3† D_3 = 1 + η + η²`, critical commutation `D_3 H(1) = H(1) D_3`, nontriviality of the
translation twist `D_3² ≠ 1 + η + η²`, and that `pottsGS32` is a nonzero simultaneous eigenstate
of `H(1)` (eigenvalue `-(2 + 2√3)`) and `D_3` (eigenvalue `√3`). -/
theorem sanity_potts_N3_L2 :
    LinearMap.ker (kwOpN 3 2) ≠ ⊥ ∧ ¬ IsUnit (kwOpN 3 2) ∧
    adjoint (kwOpN 3 2) * kwOpN 3 2 = 1 + etaOp 3 2 + etaOp 3 2 ^ 2 ∧
    kwOpN 3 2 * clockHam 3 2 1 = clockHam 3 2 1 * kwOpN 3 2 ∧
    kwOpN 3 2 * kwOpN 3 2 ≠ 1 + etaOp 3 2 + etaOp 3 2 ^ 2 ∧
    pottsGS32 ≠ 0 ∧
    clockHam 3 2 1 pottsGS32 = (-(2 + 2 * (Real.sqrt 3 : ℂ))) • pottsGS32 ∧
    kwOpN 3 2 pottsGS32 = (Real.sqrt 3 : ℂ) • pottsGS32 := by
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    simpa using sqrt_nat_sq_C 3
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    simp
  have hsum3 : (∑ k : ZMod 3, etaOp 3 2 ^ k.val) = 1 + etaOp 3 2 + etaOp 3 2 ^ 2 := by
    rw [sum_zmod3]
    simp [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl]
  have hDD : adjoint (kwOpN 3 2) * kwOpN 3 2 = 1 + etaOp 3 2 + etaOp 3 2 ^ 2 := by
    rw [adjoint_kwOpN_mul_kwOpN, hsum3]
  have hnorm32 : (3 : ℂ) * kwNormN 3 2 = 1 := by
    unfold kwNormN; rw [Nat.cast_ofNat, sq, hsqrt3_sq]; exact mul_inv_cancel₀ (by norm_num)
  have hcat_plus : kwOpN 3 2 (catVecN 3 2) = (3 : ℂ) • plusStateN 3 2 ∧
      kwOpN 3 2 (plusStateN 3 2) = catVecN 3 2 := by
    have hg : catVecN 3 2 = (Real.sqrt 3 : ℂ) • ghzStateN 3 2 := by
      unfold ghzStateN; rw [Nat.cast_ofNat, smul_smul, mul_inv_cancel₀ hsqrt3_ne, one_smul]
    exact ⟨by rw [hg, map_smul, kwOpN_ghzStateN, Nat.cast_ofNat, smul_smul, hsqrt3_sq],
      by rw [kwOpN_plusStateN, Nat.cast_ofNat, ← hg]⟩
  have hD_GS : kwOpN 3 2 pottsGS32 = (Real.sqrt 3 : ℂ) • pottsGS32 := by
    simp only [pottsGS32, map_add, map_smul, hcat_plus.1, hcat_plus.2]
    funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(catVecN 3 2 s) * hsqrt3_sq
  have hZZ_apply : ∀ (ψ : Hilb 3 2) (s : Config 3 2),
      clockZZ 3 2 ψ s = -(2 * (zmodPhase 3 (s 0 - s 1) + zmodPhase 3 (s 1 - s 0))) * ψ s := fun ψ s => by
    simp only [clockZZ, LinearMap.neg_apply, LinearMap.add_apply, Pi.neg_apply, Pi.add_apply,
      Module.End.mul_apply, sum_zmod2]
    change -((zmodPhase 3 (s 0) * adjoint (siteZ 3 2 ((0 : ZMod 2) + 1)) ψ s +
        zmodPhase 3 (s ((0 : ZMod 2) + 1)) * adjoint (siteZ 3 2 0) ψ s) +
      (zmodPhase 3 (s 1) * adjoint (siteZ 3 2 ((1 : ZMod 2) + 1)) ψ s +
        zmodPhase 3 (s ((1 : ZMod 2) + 1)) * adjoint (siteZ 3 2 1) ψ s)) = _
    simp_rw [adjoint_siteZ_apply, show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl,
      ← mul_assoc, ← phaseN_sub]; ring
  have hph3_sum : zmodPhase 3 1 + zmodPhase 3 2 = -1 := by
    have h0 := sum_phaseN_dot (N := 3) (L := 1) (fun _ => (1 : ZMod 3))
    have hne : (fun _ : ZMod 1 => (1 : ZMod 3)) ≠ 0 := fun h => by
      have := congrFun h 0; exact (by decide : (1 : ZMod 3) ≠ 0) this
    rw [if_neg hne] at h0
    let e : Config 3 1 ≃ ZMod 3 :=
      ⟨fun s => s 0, fun a _ => a,
       fun s => funext fun j => by rw [Subsingleton.elim j 0], fun _ => rfl⟩
    have heq : (∑ s : Config 3 1, zmodPhase 3 (∑ j : ZMod 1, s j * 1)) =
        zmodPhase 3 0 + zmodPhase 3 1 + zmodPhase 3 2 := by
      rw [Fintype.sum_equiv e _ (fun a => zmodPhase 3 a) (fun s => by simp [e]; rfl), sum_zmod3]
    rw [heq, phaseN_zero] at h0; linear_combination h0
  have hdiag3 : ∀ a b : ZMod 3,
      -(2 * (zmodPhase 3 (a - b) + zmodPhase 3 (b - a))) = if a = b then -4 else 2 := fun a b => by
    by_cases hab : a = b
    · subst hab; simp [phaseN_zero]; norm_num
    · rw [if_neg hab]
      have hpair : zmodPhase 3 (a - b) + zmodPhase 3 (b - a) = -1 := by
        fin_cases a <;> fin_cases b <;> try contradiction
        all_goals
          first
          | (change zmodPhase 3 2 + zmodPhase 3 1 = -1; linear_combination hph3_sum)
          | (change zmodPhase 3 1 + zmodPhase 3 2 = -1; exact hph3_sum)
      linear_combination -2 * hpair
  have hconst2 : ∀ s : Config 3 2, (∃ a : ZMod 3, s = constCfg a) ↔ s 0 = s 1 := fun s =>
    ⟨fun ⟨a, ha⟩ => by simp [ha, constCfg], fun h01 => ⟨s 0, funext fun j => by
      fin_cases j; exacts [rfl, h01.symm]⟩⟩
  have hZZ_cat : clockZZ 3 2 (catVecN 3 2) = (-4 : ℂ) • catVecN 3 2 := funext fun s => by
    rw [hZZ_apply, hdiag3, catVecN_apply, Pi.smul_apply, smul_eq_mul, catVecN_apply]
    simp only [hconst2]; split_ifs <;> ring
  have hZZ_plus : clockZZ 3 2 (plusStateN 3 2) = (2 : ℂ) • plusStateN 3 2 - (2 : ℂ) • catVecN 3 2 :=
    funext fun s => by
      rw [hZZ_apply, hdiag3]; simp only [plusStateN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        catVecN_apply, hconst2]
      split_ifs
      · linear_combination -2 * hnorm32
      · ring
  have hX_plus : clockX 3 2 (plusStateN 3 2) = (-4 : ℂ) • plusStateN 3 2 := funext fun s => by
    simp only [clockX, LinearMap.neg_apply, LinearMap.add_apply, Pi.neg_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sum_zmod2]
    simp_rw [adjoint_siteX_apply, siteX_apply]; simp only [plusStateN]
    ring
  have hX_cat : clockX 3 2 (catVecN 3 2) = (2 : ℂ) • catVecN 3 2 - (6 : ℂ) • plusStateN 3 2 := by
    calc clockX 3 2 (catVecN 3 2)
        = (clockX 3 2 * kwOpN 3 2) (plusStateN 3 2) := by rw [Module.End.mul_apply, hcat_plus.2]
      _ = kwOpN 3 2 (clockZZ 3 2 (plusStateN 3 2)) := by rw [← kwOpN_mul_clockZZ]; rfl
      _ = (2 : ℂ) • catVecN 3 2 - (6 : ℂ) • plusStateN 3 2 := by
          rw [hZZ_plus, map_sub, map_smul, map_smul, hcat_plus.1, hcat_plus.2, smul_smul]; norm_num
  have hH_GS : clockHam 3 2 1 pottsGS32 = (-(2 + 2 * (Real.sqrt 3 : ℂ))) • pottsGS32 := by
    rw [clockHam, LinearMap.add_apply, pottsGS32, map_add, map_smul, map_smul, hZZ_cat, hZZ_plus,
      Complex.ofReal_one, one_smul, map_add, map_smul, map_smul, hX_cat, hX_plus]
    funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination 2 * (catVecN 3 2 s) * hsqrt3_sq
  have hGS_ne : pottsGS32 ≠ 0 := fun h => by
    have hb := congrFun h (basisStep (0 : ZMod 2))
    have hnc : ¬ ∃ a : ZMod 3, basisStep (N := 3) (0 : ZMod 2) = constCfg a := by
      rw [hconst2]; decide
    simp [pottsGS32, catVecN_apply, hnc, plusStateN, hnorm32] at hb
  have htwist : kwOpN 3 2 * kwOpN 3 2 ≠ 1 + etaOp 3 2 + etaOp 3 2 ^ 2 := fun heq => by
    rw [kwOpN_sq, hsum3] at heq
    let s₀ : Config 3 2 := basisStep (0 : ZMod 2)
    have hw := congrFun (congrArg (fun A : Op 3 2 => A (basisVec s₀)) heq) s₀
    have h1 : (((1 + etaOp 3 2 + etaOp 3 2 ^ 2 : Op 3 2) * shiftOp 3 2)) (basisVec s₀) s₀ = 0 := by
      have hne0 : (fun j : ZMod 2 => s₀ (j - 1)) ≠ s₀ := by decide
      have hne1 : (fun j : ZMod 2 => (s₀ + allOnes 3 2 : Config 3 2) (j - 1)) ≠ s₀ := by decide
      have hne2 : (fun j : ZMod 2 => (s₀ + constCfg (2 : ZMod 3) : Config 3 2) (j - 1)) ≠ s₀ := by decide
      simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
      rw [etaOp_pow_apply]
      simp only [etaOp_apply, shiftOp_apply, basisVec, Nat.cast_ofNat]
      rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; norm_num
    have h2 : (1 + etaOp 3 2 + etaOp 3 2 ^ 2 : Op 3 2) (basisVec s₀) s₀ = 1 := by
      have hne1 : s₀ + allOnes 3 2 ≠ s₀ := by decide
      have hne2 : s₀ + constCfg (2 : ZMod 3) ≠ s₀ := by decide
      simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
      rw [etaOp_pow_apply]
      simp only [etaOp_apply, basisVec, Nat.cast_ofNat]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; norm_num
    rw [h1, h2] at hw; norm_num at hw
  exact ⟨(kwOpN_noninvertible (N := 3) (L := 2) (by omega)).1,
    (kwOpN_noninvertible (N := 3) (L := 2) (by omega)).2,
    hDD, kwOpN_comm_critical_clock 3 2, htwist, hGS_ne, hH_GS, hD_GS⟩

/-- **Master Theorem (Concrete Lattice Non-Invertible `ℤ_N` Kramers–Wannier Duality):**
For every `N ≥ 2` and chain length `L ≥ 2`, the concrete Fourier–domain-wall operator `kwOpN N L`
on `Hilb N L = (ℂ^N)^⊗L` satisfies the exact non-invertible `ℤ_N` lattice fusion algebra, realizes
the `TY(ℤ_N)` fusion ring on translation-invariant states, implements exact `g ↔ g⁻¹` duality and
critical self-duality of the `ℤ_N` quantum clock / Potts Hamiltonian, obstructs every nonzero
`ℤ_N`-symmetric product eigenstate, and passes the concrete 3-state Potts (`N = 3, L = 2`) check. -/
theorem clock_chain_kw_zn_master :
    (∀ (N L : ℕ) (_ : 2 ≤ N) (_ : 2 ≤ L) [NeZero N] [NeZero L],
      (∀ j : ZMod L, siteZ N L j ^ N = 1 ∧ siteX N L j ^ N = 1 ∧
        adjoint (siteZ N L j) * siteZ N L j = 1 ∧ adjoint (siteX N L j) * siteX N L j = 1 ∧
        siteX N L j * siteZ N L j = omegaN N • (siteZ N L j * siteX N L j)) ∧
      etaOp N L ^ N = 1 ∧ chargeConjOp N L * chargeConjOp N L = 1 ∧ shiftOp N L ^ L = 1 ∧
      kwOpN N L * etaOp N L = kwOpN N L ∧ etaOp N L * kwOpN N L = kwOpN N L ∧
      adjoint (kwOpN N L) * kwOpN N L = ∑ k : ZMod N, etaOp N L ^ k.val ∧
      kwOpN N L * adjoint (kwOpN N L) = ∑ k : ZMod N, etaOp N L ^ k.val ∧
      kwOpN N L * kwOpN N L = (∑ k : ZMod N, etaOp N L ^ k.val) * shiftOp N L ∧
      LinearMap.ker (kwOpN N L) ≠ ⊥ ∧ ¬ IsUnit (kwOpN N L) ∧
      (∀ (x y : TYObj (ZMod N)) {ψ : Hilb N L}, shiftOp N L ψ = ψ →
        (tyZNRep N L x * tyZNRep N L y) ψ =
          ∑ z : TYObj (ZMod N), (tyFusionCoeff x y z : ℂ) • tyZNRep N L z ψ) ∧
      (∀ {g : ℝ}, g ≠ 0 → kwOpN N L * clockHam N L g = (g : ℂ) • (clockHam N L g⁻¹ * kwOpN N L)) ∧
      kwOpN N L * clockHam N L 1 = clockHam N L 1 * kwOpN N L ∧
      kwOpN N L (plusStateN N L) = (Real.sqrt N : ℂ) • ghzStateN N L ∧
      (¬ ∃ v : ZMod L → ZMod N → ℂ, ghzStateN N L = productStateN v) ∧
      (∀ (v : ZMod L → ZMod N → ℂ) (c : ℂ), productStateN v ≠ 0 →
        etaOp N L (productStateN v) = productStateN v →
        kwOpN N L (productStateN v) ≠ c • productStateN v)) ∧
    (adjoint (kwOpN 3 2) * kwOpN 3 2 = 1 + etaOp 3 2 + etaOp 3 2 ^ 2 ∧
      kwOpN 3 2 * kwOpN 3 2 ≠ 1 + etaOp 3 2 + etaOp 3 2 ^ 2 ∧
      pottsGS32 ≠ 0 ∧
      clockHam 3 2 1 pottsGS32 = (-(2 + 2 * (Real.sqrt 3 : ℂ))) • pottsGS32 ∧
      kwOpN 3 2 pottsGS32 = (Real.sqrt 3 : ℂ) • pottsGS32) :=
  ⟨fun N L hN hL _ _ =>
    ⟨fun j => ⟨siteZ_pow_N N L j, siteX_pow_N N L j, adjoint_siteZ_mul_siteZ j,
        adjoint_siteX_mul_siteX j, siteX_mul_siteZ j⟩,
     etaOp_pow_N N L, chargeConjOp_sq N L, shiftOp_pow_L N L,
     kwOpN_mul_etaOp N L, etaOp_mul_kwOpN N L, adjoint_kwOpN_mul_kwOpN N L,
     kwOpN_mul_adjoint_kwOpN N L, kwOpN_sq N L,
     (kwOpN_noninvertible hN).1, (kwOpN_noninvertible hN).2,
     fun x y _ hT => tyZNRep_fusion_on_translation_invariant x y hT,
     fun hg => kwOpN_mul_clockHam_duality N L hg, kwOpN_comm_critical_clock N L,
     kwOpN_plusStateN N L, ghzStateN_not_productStateN hN hL,
     fun v c hne hη heig => no_zn_symmetric_product_state_kw_eigenstate hN hL v c hne hη heig⟩,
   ⟨sanity_potts_N3_L2.2.2.1, sanity_potts_N3_L2.2.2.2.2.1,
    sanity_potts_N3_L2.2.2.2.2.2.1, sanity_potts_N3_L2.2.2.2.2.2.2.1,
    sanity_potts_N3_L2.2.2.2.2.2.2.2⟩⟩

end EverythingIsALie.GeneralizedSymmetries.ClockChainKW
