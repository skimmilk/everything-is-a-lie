/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.SpinChainAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact 1+1D Lieb–Schultz–Mattis (1961) Theorem for All Half-Odd-Integer Spins

Proves the exact 1+1D LSM theorem for all half-odd-integer spins `S = d / 2` (`Odd d`) on the
periodic `L`-site chain (`SpinChainAlgebra.lean`): unitary LSM twist `lsmTwist`, exact mixed
translation–`U(1)` anomaly `T (U_s ψ) = (-1)^(s d) • U_s (T ψ)` on `SzTot = 0` (anticommuting
for `Odd d`, commuting for `Even d`), odd-`d` orthogonality, exact bond twist rotation law and
symmetric `s = ±1` average on `H_XXZ`, quadratic-form bound `|Re ⟨ψ, xyBond ψ⟩| ≤ S(S + 1) ‖ψ‖²`,
variational bound `Δ_L ≤ 2 π² S (S + 1) / L`, Néel cat witness, and `lsm_no_uniform_gap_half_integer`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.LiebSchultzMattis

/-! ### 1. LSM Twist Operator and Exact Mixed Translation–`U(1)` Anomaly -/

/-- Phase angle `(2 π s / L) ∑_j j * szVal(c_j)` of the LSM twist operator. -/
noncomputable def lsmPhaseArg (d L : ℕ) [NeZero L] (s : ℤ) (c : SpinCfg d L) : ℝ :=
  (s : ℝ) * (2 * Real.pi / (L : ℝ)) * ∑ j : ZMod L, (j.val : ℝ) * szVal d (c j)

/-- LSM twist operator `U_s = exp(i s (2 π / L) ∑_{j=0}^{L-1} j S^z_j)`. -/
noncomputable def lsmTwist (d L : ℕ) [NeZero L] (s : ℤ) : SpinOp d L where
  toFun ψ c := Complex.exp (Complex.I * (lsmPhaseArg d L s c : ℂ)) * ψ c
  map_add' ψ φ := funext fun c => by simp [mul_add]
  map_smul' a ψ := funext fun c => by simp; ring

lemma lsmTwist_mul_neg (d L : ℕ) [NeZero L] (s : ℤ) : lsmTwist d L (-s) * lsmTwist d L s = 1 :=
  spinOp_ext fun ψ c => by
    simp only [Module.End.mul_apply, Module.End.one_apply, lsmTwist, LinearMap.coe_mk,
      AddHom.coe_mk, ← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    rw [show lsmPhaseArg d L (-s) c + lsmPhaseArg d L s c = 0 by unfold lsmPhaseArg; push_cast; ring,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- Unitarity of the LSM twist operator: `⟨U_s ψ, U_s φ⟩ = ⟨ψ, φ⟩`. -/
theorem innerProd_lsmTwist (d L : ℕ) [NeZero L] (s : ℤ) (ψ φ : SpinHilb d L) :
    innerProd (lsmTwist d L s ψ) (lsmTwist d L s φ) = innerProd ψ φ := by
  unfold innerProd lsmTwist
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul', Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h1 : Complex.exp (-Complex.I * (lsmPhaseArg d L s c : ℂ)) *
      Complex.exp (Complex.I * (lsmPhaseArg d L s c : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination ((starRingEnd ℂ) (ψ c) * φ c) * h1

lemma normSq_lsmTwist (d L : ℕ) [NeZero L] (s : ℤ) (ψ : SpinHilb d L) :
    normSq (lsmTwist d L s ψ) = normSq ψ := by
  have h := innerProd_lsmTwist d L s ψ ψ
  rw [innerProd_self_eq_normSq, innerProd_self_eq_normSq] at h
  exact Complex.ofReal_injective h

lemma innerProd_lsmTwist_adj (d L : ℕ) [NeZero L] (s : ℤ) (ψ φ : SpinHilb d L) :
    innerProd (lsmTwist d L s ψ) φ = innerProd ψ (lsmTwist d L (-s) φ) := by
  have h := innerProd_lsmTwist d L (-s) (lsmTwist d L s ψ) φ
  have h1 : lsmTwist d L (-s) (lsmTwist d L s ψ) = ψ := by
    simpa [Module.End.mul_apply] using congrArg (fun T : SpinOp d L => T ψ) (lsmTwist_mul_neg d L s)
  rw [h1] at h; exact h.symm

private lemma shift_weighted_sum {d L : ℕ} [NeZero L] (c : SpinCfg d L) :
    (∑ j : ZMod L, (j.val : ℝ) * szVal d (c (j + 1))) -
      (∑ j : ZMod L, (j.val : ℝ) * szVal d (c j)) =
      -(∑ j : ZMod L, szVal d (c j)) + (L : ℝ) * szVal d (c 0) := by
  have hre : (∑ j : ZMod L, (j.val : ℝ) * szVal d (c (j + 1))) =
      ∑ k : ZMod L, ((k - 1).val : ℝ) * szVal d (c k) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod L)).symm]
    exact Finset.sum_congr rfl fun k _ => by simp [sub_eq_add_neg]
  rw [hre, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ZMod L,
      ((k - 1).val : ℝ) * szVal d (c k) - (k.val : ℝ) * szVal d (c k) =
        -szVal d (c k) + if k = 0 then (L : ℝ) * szVal d (c 0) else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk
      have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      have hneg : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), ZMod.natCast_self, Nat.cast_one, zero_sub]
      have hneg1 : ((-1 : ZMod L).val : ℝ) = (L : ℝ) - 1 := by
        rw [hneg, ZMod.val_natCast_of_lt (by omega : L - 1 < L),
          Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      simp only [zero_sub, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero, ↓reduceIte, hneg1]; ring
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
      have hklt : k.val < L := ZMod.val_lt k
      have hEq : k - 1 = ((k.val - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one, ZMod.natCast_zmod_val]
      have hpred : ((k - 1).val : ℝ) = (k.val : ℝ) - 1 := by
        rw [hEq, ZMod.val_natCast_of_lt (by omega : k.val - 1 < L),
          Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
      simp only [hk, ↓reduceIte, add_zero, hpred]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Exact LSM mixed translation–`U(1)` anomaly on zero-magnetization configurations:
`T (U_s |c⟩) = (-1)^(s d) • U_s (T |c⟩)` for every `c` with `∑_j szVal d (c j) = 0`. -/
theorem lsm_twist_translation_comm {d L : ℕ} [NeZero L] (s : ℤ) (c : SpinCfg d L)
    (hsz : ∑ j : ZMod L, szVal d (c j) = 0) :
    transOp d L (lsmTwist d L s (basisVec c)) =
      ((-1 : ℂ) ^ (s * (d : ℤ))) • lsmTwist d L s (transOp d L (basisVec c)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  funext c'
  simp only [transOp, lsmTwist, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    basisVec]
  by_cases hc : (fun j => c' (j + 1)) = c
  · have hsz' : ∑ j : ZMod L, szVal d (c' j) = 0 := by
      have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun j => szVal d (c' j))
      exact h.symm.trans (by simpa using (congrArg (fun f : SpinCfg d L => ∑ j, szVal d (f j)) hc).trans hsz)
    have hdiff := shift_weighted_sum c'
    rw [hsz', neg_zero, zero_add] at hdiff
    have hreal : lsmPhaseArg d L s (fun j => c' (j + 1)) =
        lsmPhaseArg d L s c' + ((s * ((c' 0).val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) +
          ((-(s * (d : ℤ)) : ℤ) : ℝ) * Real.pi := by
      unfold lsmPhaseArg
      have h1 : (s : ℝ) * (2 * Real.pi / (L : ℝ)) *
          ((∑ j : ZMod L, (j.val : ℝ) * szVal d (c' (j + 1))) -
           (∑ j : ZMod L, (j.val : ℝ) * szVal d (c' j))) =
          (s : ℝ) * (2 * Real.pi / (L : ℝ)) * ((L : ℝ) * szVal d (c' 0)) := by rw [hdiff]
      have h2 : (s : ℝ) * (2 * Real.pi / (L : ℝ)) * ((L : ℝ) * szVal d (c' 0)) =
          ((s * ((c' 0).val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) +
          ((-(s * (d : ℤ)) : ℤ) : ℝ) * Real.pi := by
        simp only [szVal]; push_cast; field_simp [hL0]; ring
      linarith
    have hratio : Complex.exp (Complex.I * (lsmPhaseArg d L s (fun j => c' (j + 1)) : ℂ)) =
        ((-1 : ℂ) ^ (s * (d : ℤ))) * Complex.exp (Complex.I * (lsmPhaseArg d L s c' : ℂ)) := by
      rw [hreal, show Complex.I * ((lsmPhaseArg d L s c' +
            ((s * ((c' 0).val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) +
            ((-(s * (d : ℤ)) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) =
          Complex.I * (lsmPhaseArg d L s c' : ℂ) +
            ((s * ((c' 0).val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            ((-(s * (d : ℤ)) : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one, mul_comm]
    rw [hratio, mul_assoc]
  · simp [Pi.single_eq_of_ne hc]

/-- Operator-on-state form of the LSM mixed anomaly on the `SzTot = 0` subspace. -/
theorem lsm_twist_translation_state {d L : ℕ} [NeZero L] (s : ℤ) {ψ : SpinHilb d L}
    (hsz : SzTot d L ψ = 0) :
    transOp d L (lsmTwist d L s ψ) =
      ((-1 : ℂ) ^ (s * (d : ℤ))) • lsmTwist d L s (transOp d L ψ) := by
  have hexp : ψ = ∑ c : SpinCfg d L, ψ c • basisVec c := funext fun c' => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single c' (fun b _ hb => by simp [Pi.single_eq_of_ne (Ne.symm hb)]) (by simp)]
    simp
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hψc : ψ c = 0
  · simp [hψc]
  · have hszc : ∑ j : ZMod L, szVal d (c j) = 0 := by
      have h0 := congrFun hsz c
      rw [SzTot_apply, Pi.zero_apply] at h0
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hψc)
    rw [lsm_twist_translation_comm s c hszc, smul_comm]

/-- For integer spins (`Even d`), `transOp` commutes with `lsmTwist` on `SzTot = 0`. -/
theorem lsm_twist_commutes_of_even {d L : ℕ} [NeZero L] (hd : Even d) (s : ℤ) {ψ : SpinHilb d L}
    (hsz : SzTot d L ψ = 0) :
    transOp d L (lsmTwist d L s ψ) = lsmTwist d L s (transOp d L ψ) := by
  rcases hd with ⟨k, rfl⟩
  rw [lsm_twist_translation_state s hsz]
  have h1 : (-1 : ℂ) ^ (s * ((k + k : ℕ) : ℤ)) = 1 := by
    rw [show s * ((k + k : ℕ) : ℤ) = 2 * (s * (k : ℤ)) by push_cast; ring, zpow_mul]; norm_num
  rw [h1, one_smul]

/-- For ALL half-odd-integer spins (`Odd d`), `U_±1 ψ` is orthogonal to any `SzTot = 0`
momentum eigenstate `ψ`. -/
theorem lsm_twist_orthogonal_of_odd {d L : ℕ} [NeZero L] (hd : Odd d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {ψ : SpinHilb d L} {μ : ℂ}
    (hsz : SzTot d L ψ = 0) (hmom : transOp d L ψ = μ • ψ) :
    innerProd ψ (lsmTwist d L s ψ) = 0 := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [innerProd]
  · have hμ : star μ * μ = 1 := by
      have hnorm := innerProd_transOp d L ψ ψ
      rw [hmom, innerProd_smul_left, innerProd_smul_right, ← mul_assoc] at hnorm
      have hne : innerProd ψ ψ ≠ 0 := by
        rw [innerProd_self_eq_normSq]
        exact Complex.ofReal_ne_zero.mpr (mt (normSq_eq_zero_iff ψ).mp hψ)
      exact mul_right_cancel₀ hne (by simpa using hnorm)
    have hsign : (-1 : ℂ) ^ (s * (d : ℤ)) = -1 := by
      rcases hd with ⟨k, rfl⟩; rcases hs with rfl | rfl
      · rw [one_mul, zpow_natCast, pow_add, pow_mul]; norm_num
      · rw [neg_one_mul, zpow_neg, zpow_natCast, pow_add, pow_mul]; norm_num
    have heq : innerProd ψ (lsmTwist d L s ψ) = -innerProd ψ (lsmTwist d L s ψ) := by
      calc innerProd ψ (lsmTwist d L s ψ)
          = innerProd (transOp d L ψ) (transOp d L (lsmTwist d L s ψ)) := (innerProd_transOp d L _ _).symm
        _ = innerProd (μ • ψ) (((-1 : ℂ) ^ (s * (d : ℤ))) • lsmTwist d L s (μ • ψ)) := by
            rw [hmom, lsm_twist_translation_state s hsz, hmom]
        _ = (star μ * μ) * (-1 : ℂ) * innerProd ψ (lsmTwist d L s ψ) := by
            rw [map_smul, hsign, innerProd_smul_left, innerProd_smul_right, innerProd_smul_right]; ring
        _ = -innerProd ψ (lsmTwist d L s ψ) := by rw [hμ]; ring
    exact (mul_eq_zero.mp (by linear_combination heq :
      (2 : ℂ) * innerProd ψ (lsmTwist d L s ψ) = 0)).resolve_left (by norm_num)

/-! ### 2. XXZ Hamiltonian, Exact Twist Rotation, and Variational LSM Bound -/

/-- Transverse exchange operator `S^x_j S^x_{j+1} + S^y_j S^y_{j+1}` on bond `(j, j + 1)`. -/
noncomputable def xyBond (d L : ℕ) (j : ZMod L) : SpinOp d L :=
  SxSite d L j * SxSite d L (j + 1) + SySite d L j * SySite d L (j + 1)

/-- Spin-`d / 2` periodic XXZ / Heisenberg Hamiltonian
`H_XXZ = ∑_j (S^x_j S^x_{j+1} + S^y_j S^y_{j+1} + Δ S^z_j S^z_{j+1})`. -/
noncomputable def H_XXZ (d L : ℕ) [NeZero L] (Δ : ℝ) : SpinOp d L :=
  ∑ j : ZMod L, (xyBond d L j + (Δ : ℂ) • (SzSite d L j * SzSite d L (j + 1)))

lemma xyBond_eq_SpSm (d L : ℕ) (j : ZMod L) :
    xyBond d L j = (1 / 2 : ℂ) • (SpSite d L j * SmSite d L (j + 1) +
      SmSite d L j * SpSite d L (j + 1)) := by
  unfold xyBond SxSite SySite SxOp SyOp SpSite SmSite
  apply spinOp_ext; intro ψ c
  simp only [liftSite_smul, liftSite_add, liftSite_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Module.End.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, map_smul, map_add, map_sub]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma lsmTwist_conj_SpSm {d L : ℕ} (hL : 2 ≤ L) [NeZero L] (s : ℤ) (j : ZMod L) :
    lsmTwist d L (-s) * (SpSite d L j * SmSite d L (j + 1)) * lsmTwist d L s =
      Complex.exp (Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ))) •
        (SpSite d L j * SmSite d L (j + 1)) := by
  have hjne : j ≠ j + 1 := fun h => by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero (by linear_combination -h : (1 : ZMod L) = 0)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hstep : ∃ q : ℤ, ((j + 1).val : ℝ) - (j.val : ℝ) = 1 - (q : ℝ) * (L : ℝ) := by
    by_cases hlt : j.val + 1 < L
    · refine ⟨0, ?_⟩
      rw [show (j + 1).val = j.val + 1 by
        rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt hlt]]
      push_cast; ring
    · refine ⟨1, ?_⟩
      have hjeq : j.val + 1 = L := by have := ZMod.val_lt j; omega
      have hv0 : (j + 1).val = 0 := by
        rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod L) by simp, hjeq, ZMod.natCast_self, ZMod.val_zero]
      have hjv : (j.val : ℝ) = (L : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ L)]
        exact_mod_cast (by omega : j.val = L - 1)
      rw [hv0, hjv]; push_cast; ring
  rcases hstep with ⟨q, hq⟩
  apply spinOp_ext; intro ψ c
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    lsmTwist, SpSite, SmSite, liftSite, SpOp, SmOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2
  · have hupd : Function.update c j ⟨(c j).val - 1, by omega⟩ (j + 1) = c (j + 1) :=
      Function.update_of_ne hjne.symm _ _
    set c1 := Function.update c j ⟨(c j).val - 1, by omega⟩
    set c2 := Function.update c1 (j + 1) ⟨(c1 (j + 1)).val + 1, by omega⟩
    have hsum_diff : (∑ k : ZMod L, (k.val : ℝ) * szVal d (c2 k)) -
        (∑ k : ZMod L, (k.val : ℝ) * szVal d (c k)) = ((j + 1).val : ℝ) - (j.val : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : ZMod L, (k.val : ℝ) * szVal d (c2 k) - (k.val : ℝ) * szVal d (c k) =
            (if k = j then -(j.val : ℝ) else 0) +
            (if k = j + 1 then ((j + 1).val : ℝ) else 0) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, hjne, add_zero, c2, c1, Function.update_of_ne hjne,
            Function.update_self, szVal]
          rw [Nat.cast_sub (by omega : 1 ≤ (c k).val)]; push_cast; ring
        · by_cases hkj1 : k = j + 1
          · subst hkj1; simp only [hkj, ↓reduceIte, zero_add, c2, Function.update_self, hupd, szVal]
            push_cast; ring
          · simp only [hkj, hkj1, ↓reduceIte, add_zero, c2, c1, Function.update_of_ne hkj1,
              Function.update_of_ne hkj, sub_self]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hreal : lsmPhaseArg d L (-s) c + lsmPhaseArg d L s c2 =
        (s : ℝ) * (2 * Real.pi / (L : ℝ)) + ((-(s * q) : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold lsmPhaseArg
      have h1 : (s : ℝ) * (2 * Real.pi / (L : ℝ)) *
          ((∑ k : ZMod L, (k.val : ℝ) * szVal d (c2 k)) -
           (∑ k : ZMod L, (k.val : ℝ) * szVal d (c k))) =
          (s : ℝ) * (2 * Real.pi / (L : ℝ)) * (1 - (q : ℝ) * (L : ℝ)) := by rw [hsum_diff.trans hq]
      have h2 : (s : ℝ) * (2 * Real.pi / (L : ℝ)) * (1 - (q : ℝ) * (L : ℝ)) =
          (s : ℝ) * (2 * Real.pi / (L : ℝ)) + ((-(s * q) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hL0]; ring
      push_cast at h2 ⊢; linarith
    have hexp : Complex.exp (Complex.I * (lsmPhaseArg d L (-s) c : ℂ)) *
        Complex.exp (Complex.I * (lsmPhaseArg d L s c2 : ℂ)) =
        Complex.exp (Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ))) := by
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hreal]
      rw [show Complex.I * (((s : ℝ) * (2 * Real.pi / (L : ℝ)) +
            ((-(s * q) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)) +
            ((-(s * q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    calc _ = (Complex.exp (Complex.I * (lsmPhaseArg d L (-s) c : ℂ)) *
            Complex.exp (Complex.I * (lsmPhaseArg d L s c2 : ℂ))) *
          ((Real.sqrt (((c j).val : ℝ) * ((d + 1 - (c j).val : ℕ) : ℝ)) : ℂ) *
            ((Real.sqrt (((c1 (j + 1)).val + 1 : ℕ) * ((d - (c1 (j + 1)).val : ℕ) : ℝ)) : ℂ) *
              ψ c2)) := by ring
      _ = _ := by rw [hexp]
  · simp
  · simp

private lemma lsmTwist_conj_SmSp {d L : ℕ} (hL : 2 ≤ L) [NeZero L] (s : ℤ) (j : ZMod L) :
    lsmTwist d L (-s) * (SmSite d L j * SpSite d L (j + 1)) * lsmTwist d L s =
      Complex.exp (-(Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)))) •
        (SmSite d L j * SpSite d L (j + 1)) := by
  have hjne : j ≠ j + 1 := fun h => by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero (by linear_combination -h : (1 : ZMod L) = 0)
  have h1 := lsmTwist_conj_SpSm (d := d) hL s j
  have hcomm : SmSite d L (j + 1) * SpSite d L j = SpSite d L j * SmSite d L (j + 1) :=
    liftSite_comm_of_ne (SmOp d) (SpOp d) hjne.symm
  apply spinOp_ext; intro ψ c
  have hc : innerProd (basisVec c) (lsmTwist d L (-s) (SmSite d L j (SpSite d L (j + 1) (lsmTwist d L s ψ)))) =
      innerProd (basisVec c) (Complex.exp (-(Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)))) •
        (SmSite d L j (SpSite d L (j + 1) ψ))) := by
    have hL1 : innerProd (basisVec c) (lsmTwist d L (-s) (SmSite d L j (SpSite d L (j + 1) (lsmTwist d L s ψ)))) =
        innerProd (lsmTwist d L (-s) (SpSite d L j (SmSite d L (j + 1) (lsmTwist d L s (basisVec c))))) ψ := by
      unfold SpSite SmSite
      rw [← innerProd_lsmTwist_adj d L s,
        ← innerProd_liftSite_adjoint (SpOp d) (SmOp d) (localInner_Sp_Sm d) j,
        ← innerProd_liftSite_adjoint (SmOp d) (SpOp d) (localInner_Sm_Sp d) (j + 1)]
      rw [show liftSite (SmOp d) (j + 1) (liftSite (SpOp d) j (lsmTwist d L s (basisVec c))) =
            liftSite (SpOp d) j (liftSite (SmOp d) (j + 1) (lsmTwist d L s (basisVec c))) by
          simpa [Module.End.mul_apply, SpSite, SmSite] using
            congrArg (fun T : SpinOp d L => T (lsmTwist d L s (basisVec c))) hcomm]
      rw [innerProd_lsmTwist_adj d L (-s), neg_neg]
    have hR1 : lsmTwist d L (-s) (SpSite d L j (SmSite d L (j + 1) (lsmTwist d L s (basisVec c)))) =
        Complex.exp (Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ))) •
          (SpSite d L j (SmSite d L (j + 1) (basisVec c))) := by
      simpa [Module.End.mul_apply] using congrArg (fun T : SpinOp d L => T (basisVec c)) h1
    rw [hL1, hR1, innerProd_smul_left, innerProd_smul_right]
    have hstar : star (Complex.exp (Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)))) =
        Complex.exp (-(Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, map_div₀, Complex.conj_I, map_intCast, map_ofNat, Complex.conj_ofReal,
        map_natCast]; ring
    rw [hstar]; congr 1
    unfold SpSite SmSite
    rw [← show liftSite (SmOp d) (j + 1) (liftSite (SpOp d) j (basisVec c)) =
            liftSite (SpOp d) j (liftSite (SmOp d) (j + 1) (basisVec c)) by
          simpa [Module.End.mul_apply, SpSite, SmSite] using congrArg (fun T : SpinOp d L => T (basisVec c)) hcomm]
    rw [innerProd_liftSite_adjoint (SmOp d) (SpOp d) (localInner_Sm_Sp d) (j + 1),
      innerProd_liftSite_adjoint (SpOp d) (SmOp d) (localInner_Sp_Sm d) j]
  unfold innerProd basisVec at hc
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Finset.sum_eq_single c (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at hc
  simpa [Module.End.mul_apply] using hc

/-- Exact bond-twist rotation law:
`U_s† (S^x_j S^x_{j+1} + S^y_j S^y_{j+1}) U_s = cos θ (S^x S^x + S^y S^y) + sin θ (S^x S^y - S^y S^x)`
with `θ = 2 π s / L`. -/
theorem lsmTwist_conj_xyBond {d L : ℕ} (hL : 2 ≤ L) [NeZero L] (s : ℤ) (j : ZMod L) :
    lsmTwist d L (-s) * xyBond d L j * lsmTwist d L s =
      (Real.cos ((s : ℝ) * (2 * Real.pi / (L : ℝ))) : ℂ) • xyBond d L j +
      (Real.sin ((s : ℝ) * (2 * Real.pi / (L : ℝ))) : ℂ) •
        (SxSite d L j * SySite d L (j + 1) - SySite d L j * SxSite d L (j + 1)) := by
  have hanti : SxSite d L j * SySite d L (j + 1) - SySite d L j * SxSite d L (j + 1) =
      (Complex.I / 2) • (SpSite d L j * SmSite d L (j + 1) - SmSite d L j * SpSite d L (j + 1)) := by
    unfold SxSite SySite SxOp SyOp SpSite SmSite
    apply spinOp_ext; intro ψ c
    simp only [liftSite_smul, liftSite_add, liftSite_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, map_smul, map_add, map_sub]; ring
  set θ : ℝ := (s : ℝ) * (2 * Real.pi / (L : ℝ))
  have hexpP : Complex.exp (Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ))) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [show Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)) = (θ : ℂ) * Complex.I by
      simp only [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hexpM : Complex.exp (-(Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ)))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -(Complex.I * (s : ℂ) * (2 * Real.pi / (L : ℂ))) = ((-θ : ℝ) : ℂ) * Complex.I by
      simp only [θ]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 := lsmTwist_conj_SpSm (d := d) hL s j
  have h2 := lsmTwist_conj_SmSp (d := d) hL s j
  apply spinOp_ext; intro ψ c
  rw [xyBond_eq_SpSm, hanti]
  have h1' := congrFun (congrArg (fun T : SpinOp d L => T ψ) h1) c
  have h2' := congrFun (congrArg (fun T : SpinOp d L => T ψ) h2) c
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, map_smul, map_add] at h1' h2' ⊢
  rw [h1', h2', hexpP, hexpM]; ring_nf

/-- Exact symmetric twist average of `H_XXZ` cancels all `sin(2 π / L)` terms identically. -/
theorem lsm_xxz_symmetric_avg {d L : ℕ} (hL : 2 ≤ L) [NeZero L] (Δ : ℝ) (ψ : SpinHilb d L) :
    ((innerProd (lsmTwist d L 1 ψ) (H_XXZ d L Δ (lsmTwist d L 1 ψ)) +
      innerProd (lsmTwist d L (-1) ψ) (H_XXZ d L Δ (lsmTwist d L (-1) ψ))) / 2) -
      innerProd ψ (H_XXZ d L Δ ψ) =
      ((Real.cos (2 * Real.pi / (L : ℝ)) - 1 : ℝ) : ℂ) *
        ∑ j : ZMod L, innerProd ψ (xyBond d L j ψ) := by
  have hev : ∀ (j : ZMod L) (s : ℤ),
      innerProd (lsmTwist d L s ψ) (xyBond d L j (lsmTwist d L s ψ)) =
        (Real.cos ((s : ℝ) * (2 * Real.pi / (L : ℝ))) : ℂ) * innerProd ψ (xyBond d L j ψ) +
        (Real.sin ((s : ℝ) * (2 * Real.pi / (L : ℝ))) : ℂ) *
          innerProd ψ ((SxSite d L j * SySite d L (j + 1) - SySite d L j * SxSite d L (j + 1)) ψ) := fun j s => by
    rw [innerProd_lsmTwist_adj]
    have h := congrArg (fun T : SpinOp d L => T ψ) (lsmTwist_conj_xyBond (d := d) hL s j)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h ⊢
    rw [h, innerProd_add_right, innerProd_smul_right, innerProd_smul_right]
  have hzz : ∀ (s : ℤ) (j : ZMod L),
      innerProd (lsmTwist d L s ψ) ((SzSite d L j * SzSite d L (j + 1)) (lsmTwist d L s ψ)) =
        innerProd ψ ((SzSite d L j * SzSite d L (j + 1)) ψ) := fun s j => by
    rw [innerProd_lsmTwist_adj]; congr 1; funext c
    have h1 := congrFun (congrArg (fun T : SpinOp d L => T ψ) (lsmTwist_mul_neg d L s)) c
    simp only [Module.End.mul_apply, Module.End.one_apply, SzSite_apply, lsmTwist,
      LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    linear_combination (szVal d (c j) : ℂ) * (szVal d (c (j + 1)) : ℂ) * h1
  unfold H_XXZ
  simp only [LinearMap.sum_apply, innerProd_sum_right, LinearMap.add_apply,
    LinearMap.smul_apply, innerProd_add_right, innerProd_smul_right, hzz]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hev j 1, hev j (-1)]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- Quadratic-form bound `|Re ⟨ψ, (S^x_j S^x_{j+1} + S^y_j S^y_{j+1}) ψ⟩| ≤ S (S + 1) ‖ψ‖²`. -/
theorem abs_re_xyBond_le (d L : ℕ) [NeZero L] (j : ZMod L) (ψ : SpinHilb d L) :
    |(innerProd ψ (xyBond d L j ψ)).re| ≤
      ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) * normSq ψ := by
  have hcas : ∀ k : ZMod L,
      normSq (SpSite d L k ψ) + normSq (SmSite d L k ψ) ≤
        2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) * normSq ψ := fun k => by
    have h1 : innerProd (SpSite d L k ψ) (SpSite d L k ψ) +
        innerProd (SmSite d L k ψ) (SmSite d L k ψ) +
        2 * innerProd (SzSite d L k ψ) (SzSite d L k ψ) =
        ((2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) : ℝ) : ℂ) * innerProd ψ ψ := by
      unfold SpSite SmSite SzSite
      rw [innerProd_liftSite_adjoint (SpOp d) (SmOp d) (localInner_Sp_Sm d) k,
        innerProd_liftSite_adjoint (SmOp d) (SpOp d) (localInner_Sm_Sp d) k,
        innerProd_liftSite_adjoint (SzOp d) (SzOp d) (localInner_Sz_herm d) k]
      have hl : liftSite (SpOp d * SmOp d + SmOp d * SpOp d + (2 : ℂ) • (SzOp d * SzOp d)) k =
          ((2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : SpinOp d L) := by
        rw [Sp_Sm_anticomm_plus_Sz_sq d, liftSite_smul, liftSite_one]
      have hψ := congrArg (fun T : SpinOp d L => innerProd ψ (T ψ)) hl
      simp only [liftSite_add, liftSite_smul, liftSite_mul, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, innerProd_add_right,
        innerProd_smul_right] at hψ
      simpa [add_comm, add_left_comm] using hψ
    have hre := congrArg Complex.re h1
    simp only [innerProd_self_eq_normSq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at hre
    linarith [normSq_nonneg (SzSite d L k ψ)]
  have hxy : innerProd ψ (xyBond d L j ψ) =
      (1 / 2 : ℂ) * (innerProd (SmSite d L j ψ) (SmSite d L (j + 1) ψ) +
        innerProd (SpSite d L j ψ) (SpSite d L (j + 1) ψ)) := by
    rw [xyBond_eq_SpSm]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      innerProd_smul_right, innerProd_add_right]
    unfold SpSite SmSite
    rw [← innerProd_liftSite_adjoint (SmOp d) (SpOp d) (localInner_Sm_Sp d) j,
      ← innerProd_liftSite_adjoint (SpOp d) (SmOp d) (localInner_Sp_Sm d) j]
  have hre : (innerProd ψ (xyBond d L j ψ)).re =
      ((innerProd (SmSite d L j ψ) (SmSite d L (j + 1) ψ)).re +
       (innerProd (SpSite d L j ψ) (SpSite d L (j + 1) ψ)).re) / 2 := by
    rw [hxy]; simp [Complex.add_re]; ring
  rw [hre, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_re_innerProd_le (SmSite d L j ψ) (SmSite d L (j + 1) ψ),
    abs_re_innerProd_le (SpSite d L j ψ) (SpSite d L (j + 1) ψ),
    hcas j, hcas (j + 1),
    abs_add_le (innerProd (SmSite d L j ψ) (SmSite d L (j + 1) ψ)).re
      (innerProd (SpSite d L j ψ) (SpSite d L (j + 1) ψ)).re]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [Real.abs_sin_le_abs (x := x / 2), sq_abs (Real.sin (x / 2)), sq_abs (x / 2),
      abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

/-- **Exact 1+1D Lieb–Schultz–Mattis Variational Gap Bound** for ALL half-odd-integer spins
`S = d / 2` (`Odd d`), ALL periodic chain lengths `L ≥ 2`, and ALL XXZ anisotropies `Δ : ℝ`. -/
theorem lsm_variational_gap_bound {d L : ℕ} (hd : Odd d) (hL : 2 ≤ L) [NeZero L]
    (Δ : ℝ) {ψ : SpinHilb d L} {μ : ℂ}
    (hnorm : normSq ψ = 1) (hsz : SzTot d L ψ = 0) (hmom : transOp d L ψ = μ • ψ) :
    ∃ φ : SpinHilb d L,
      normSq φ = 1 ∧
      innerProd ψ φ = 0 ∧
      (innerProd φ (H_XXZ d L Δ φ) - innerProd ψ (H_XXZ d L Δ ψ)).re ≤
        (2 * Real.pi ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) / (L : ℝ) := by
  have havg := congrArg Complex.re (lsm_xxz_symmetric_avg hL Δ ψ)
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at havg
  have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / (L : ℝ)) := by
    linarith [Real.cos_le_one (2 * Real.pi / (L : ℝ))]
  have hsum_bound : -(∑ j : ZMod L, (innerProd ψ (xyBond d L j ψ)).re) ≤
      (L : ℝ) * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) := by
    calc -(∑ j : ZMod L, (innerProd ψ (xyBond d L j ψ)).re)
        ≤ ∑ j : ZMod L, |(innerProd ψ (xyBond d L j ψ)).re| := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ => neg_le_abs _
      _ ≤ ∑ _j : ZMod L, ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) :=
          Finset.sum_le_sum fun j _ => by simpa [hnorm] using abs_re_xyBond_le d L j ψ
      _ = (L : ℝ) * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) := by simp [ZMod.card]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSnn : 0 ≤ ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) := by positivity
  have havg_le : ((innerProd (lsmTwist d L 1 ψ) (H_XXZ d L Δ (lsmTwist d L 1 ψ)) -
      innerProd ψ (H_XXZ d L Δ ψ)).re +
      (innerProd (lsmTwist d L (-1) ψ) (H_XXZ d L Δ (lsmTwist d L (-1) ψ)) -
      innerProd ψ (H_XXZ d L Δ ψ)).re) / 2 ≤
      (2 * Real.pi ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) / (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bound hcos_nn
    have h2 := mul_le_mul_of_nonneg_right (one_sub_cos_le_half_sq (2 * Real.pi / (L : ℝ)))
      (mul_nonneg hLpos.le hSnn)
    have h3 : ((2 * Real.pi / (L : ℝ)) ^ 2 / 2) * ((L : ℝ) * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1))) =
        (2 * Real.pi ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) / (L : ℝ) := by field_simp [hLpos.ne']
    have h4 : (Real.cos (2 * Real.pi / (L : ℝ)) - 1) * ∑ j : ZMod L, (innerProd ψ (xyBond d L j ψ)).re =
        (1 - Real.cos (2 * Real.pi / (L : ℝ))) * (-(∑ j : ZMod L, (innerProd ψ (xyBond d L j ψ)).re)) := by ring
    simp only [Complex.sub_re]; linarith
  by_cases hle : (innerProd (lsmTwist d L 1 ψ) (H_XXZ d L Δ (lsmTwist d L 1 ψ)) -
      innerProd ψ (H_XXZ d L Δ ψ)).re ≤ (2 * Real.pi ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) / (L : ℝ)
  · exact ⟨lsmTwist d L 1 ψ, by rw [normSq_lsmTwist, hnorm], lsm_twist_orthogonal_of_odd hd (Or.inl rfl) hsz hmom, hle⟩
  · exact ⟨lsmTwist d L (-1) ψ, by rw [normSq_lsmTwist, hnorm], lsm_twist_orthogonal_of_odd hd (Or.inr rfl) hsz hmom, by linarith⟩

/-- Explicit non-vacuous unit-norm `SzTot = 0`, `T ψ = ψ` Néel cat state on every even chain. -/
noncomputable def neelCatState (d L : ℕ) [NeZero L] : SpinHilb d L :=
  let c₀ : SpinCfg d L := fun j => if j.val % 2 = 0 then ⟨0, Nat.succ_pos d⟩ else ⟨d, Nat.lt_succ_self d⟩
  let c₁ : SpinCfg d L := fun j => if j.val % 2 = 0 then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.succ_pos d⟩
  (1 / (Real.sqrt 2 : ℂ)) • (basisVec c₀ + basisVec c₁)

theorem neelCatState_witness {d L : ℕ} (hd : 1 ≤ d) (heven : Even L) [NeZero L] :
    normSq (neelCatState d L) = 1 ∧
    SzTot d L (neelCatState d L) = 0 ∧
    transOp d L (neelCatState d L) = (1 : ℂ) • neelCatState d L := by
  rcases heven with ⟨m, rfl⟩
  set c₀ : SpinCfg d (m + m) := fun j => if j.val % 2 = 0 then ⟨0, Nat.succ_pos d⟩ else ⟨d, Nat.lt_succ_self d⟩
  set c₁ : SpinCfg d (m + m) := fun j => if j.val % 2 = 0 then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.succ_pos d⟩
  have hne : c₀ ≠ c₁ := fun h => by
    have h0 := congrFun h 0; simp only [c₀, c₁, ZMod.val_zero, Nat.zero_mod, ↓reduceIte, Fin.mk.injEq] at h0; omega
  have hpar : ∀ j : ZMod (m + m), (j + 1).val % 2 = (j.val + 1) % 2 := fun j => by
    by_cases hlt : j.val + 1 < m + m
    · rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod (m + m)) by simp, ZMod.val_natCast_of_lt hlt]
    · have hjeq : j.val + 1 = m + m := by have := ZMod.val_lt j; omega
      rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod (m + m)) by simp, hjeq, ZMod.natCast_self, ZMod.val_zero]; omega
  have htc₀ : (fun j => c₀ (j + 1)) = c₁ := funext fun j => by simp only [c₀, c₁, hpar j]; split_ifs <;> omega
  have htc₁ : (fun j => c₁ (j + 1)) = c₀ := funext fun j => by simp only [c₀, c₁, hpar j]; split_ifs <;> omega
  have hsz_sum : ∀ c : SpinCfg d (m + m),
      (∀ j, szVal d (c (j + 1)) = -szVal d (c j)) → ∑ j : ZMod (m + m), szVal d (c j) = 0 := fun c hflip => by
    have h1 : (∑ j : ZMod (m + m), szVal d (c (j + 1))) = ∑ j : ZMod (m + m), szVal d (c j) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (m + m))) (fun j => szVal d (c j))
    simp_rw [hflip, Finset.sum_neg_distrib] at h1; linarith
  have hsz₀ : ∑ j : ZMod (m + m), szVal d (c₀ j) = 0 := hsz_sum c₀ fun j => by
    simp only [c₀, szVal, hpar j]; split_ifs <;> (try omega) <;> push_cast <;> ring
  have hsz₁ : ∑ j : ZMod (m + m), szVal d (c₁ j) = 0 := hsz_sum c₁ fun j => by
    simp only [c₁, szVal, hpar j]; split_ifs <;> (try omega) <;> push_cast <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have hnorm2 : normSq (neelCatState d (m + m)) =
        Complex.normSq (1 / (Real.sqrt 2 : ℂ)) + Complex.normSq (1 / (Real.sqrt 2 : ℂ)) := by
      change ∑ x : SpinCfg d (m + m), Complex.normSq ((1 / (Real.sqrt 2 : ℂ)) *
        (basisVec c₀ x + basisVec c₁ x)) = _
      rw [Finset.sum_eq_add c₀ c₁ hne
        (fun x _ hx => by simp [basisVec, Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx.2])
        (by simp) (by simp)]
      simp [basisVec, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    rw [hnorm2, map_div₀, map_one, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · funext c; rw [SzTot_apply, Pi.zero_apply]
    by_cases h0 : c = c₀
    · subst h0; rw [hsz₀]; simp
    · by_cases h1 : c = c₁
      · subst h1; rw [hsz₁]; simp
      · change _ * ((1 / (Real.sqrt 2 : ℂ)) * (basisVec c₀ c + basisVec c₁ c)) = 0
        simp [basisVec, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  · rw [one_smul]; funext c
    change (1 / (Real.sqrt 2 : ℂ)) * (basisVec c₀ (fun j => c (j + 1)) + basisVec c₁ (fun j => c (j + 1))) =
      (1 / (Real.sqrt 2 : ℂ)) * (basisVec c₀ c + basisVec c₁ c)
    have hiff0 : (fun j => c (j + 1)) = c₀ ↔ c = c₁ :=
      ⟨fun h => funext fun j => by simpa [← htc₁] using congrFun h (j - 1), fun h => by rw [h, htc₁]⟩
    have hiff1 : (fun j => c (j + 1)) = c₁ ↔ c = c₀ :=
      ⟨fun h => funext fun j => by simpa [← htc₀] using congrFun h (j - 1), fun h => by rw [h, htc₀]⟩
    simp only [basisVec, Pi.single_apply, hiff0, hiff1]; ring

/-- **No Uniform Spectral Gap for Half-Odd-Integer Spin Chains:**
for any odd `d` (`S = d / 2`) and any XXZ anisotropy `Δ : ℝ`, there is no uniform positive gap
`γ > 0` across all even lengths `L ≥ 2` above unit-norm `SzTot = 0` momentum eigenstates. -/
theorem lsm_no_uniform_gap_half_integer {d : ℕ} (hd : Odd d) (Δ : ℝ) :
    ¬ ∃ γ : ℝ, 0 < γ ∧
      ∀ (L : ℕ) (_hL : 2 ≤ L) (_heven : Even L) [NeZero L]
        (ψ : SpinHilb d L) (μ : ℂ),
        normSq ψ = 1 → SzTot d L ψ = 0 → transOp d L ψ = μ • ψ →
        ∀ φ : SpinHilb d L, normSq φ = 1 → innerProd ψ φ = 0 →
          γ ≤ (innerProd φ (H_XXZ d L Δ φ) - innerProd ψ (H_XXZ d L Δ ψ)).re := by
  rintro ⟨γ, hγ, hgap⟩
  have hd1 : 1 ≤ d := by rcases hd with ⟨k, rfl⟩; omega
  set C : ℝ := 2 * Real.pi ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / γ)
  let L : ℕ := 2 * (N + 1)
  have hL2 : 2 ≤ L := by omega
  have hLeven : Even L := ⟨N + 1, by omega⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hnorm, hsz, hmom⟩ := neelCatState_witness (d := d) hd1 hLeven
  obtain ⟨φ, hφnorm, hφorth, hφen⟩ := lsm_variational_gap_bound hd hL2 Δ hnorm hsz hmom
  have hge := hgap L hL2 hLeven (neelCatState d L) 1 hnorm hsz hmom φ hφnorm hφorth
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLgt : C / γ < (L : ℝ) := by linarith [(by exact_mod_cast (by omega : N < L) : (N : ℝ) < (L : ℝ))]
  have hlt : C / (L : ℝ) < γ := by rw [div_lt_iff₀ hLpos]; linarith [(div_lt_iff₀ hγ).mp hLgt]
  linarith

end EverythingIsALie.GeneralizedSymmetries.LiebSchultzMattis
