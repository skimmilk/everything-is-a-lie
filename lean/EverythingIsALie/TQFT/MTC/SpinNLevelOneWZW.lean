/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import EverythingIsALie.TQFT.MTC.SpinNLevelOneRoots
import EverythingIsALie.CompactLie.Classical.SpinGroupClifford

/-!
# All-Rank `Spin(N)_1` (`N ≥ 3`) WZW Fusion Rules, `Z(Spin(2r))` Match & Unified MTC Data

Builds directly on `SpinNLevelOneRoots.lean` to construct the complete `Spin(N)_1` (`N ≥ 3`)
Kac–Moody WZW / Chern–Simons modular data:

1. **Weight-Modulo-Root Fusion `P(D_r) / Q(D_r)` & Center of `Spin(2r)`:** Proves directly in `ℚ^r`
   that level-1 `D_r` fusion equals coset addition in `P(D_r)/Q(D_r)`, yielding `ℤ₂ × ℤ₂` when
   `Even r` (`4 ∣ N`) and `ℤ₄` when `Odd r` (`N ≡ 2 mod 4`), matching `Z(Spin(2r))` from
   `CompactSpinGroupClifford.lean`.
2. **Unified All-`N ≥ 3` `Spin(N)_1` WZW Data (`spinN_level1_unified`):** Unifies the Sugawara
   central charge `c = N / 2`, vector conformal weight `h_v = 1/2` (`θ_v = -1`), spinor conformal
   weight `h_spinor = N / 16` (`θ_spinor = exp(2πi N / 16)`), quantum dimensions, fusion rules,
   and ribbon modular matrices `(S, T)` for all `N ≥ 3`.
-/

namespace EverythingIsALie.TQFT.SpinNLevelOne
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open EverythingIsALie.Lie

/-! ### 1. Weight-Modulo-Root Fusion `P(D_r) / Q(D_r)` & Center of `Spin(2r)` -/

inductive DPrimary where | vac | vec | spinorS | spinorC deriving DecidableEq, Repr
inductive BPrimary where | vac | vec | spinor deriving DecidableEq, Repr

instance : Fintype DPrimary where elems := {.vac, .vec, .spinorS, .spinorC}; complete := fun x => by cases x <;> decide
instance : Fintype BPrimary where elems := {.vac, .vec, .spinor}; complete := fun x => by cases x <;> decide

/-- Root lattice `Q(D_r) = { z ∈ ℤ^r | 2 ∣ ∑_k z_k } ⊂ ℚ^r`. -/
def InDRootLattice (r : ℕ) (w : Fin r → ℚ) : Prop :=
  ∃ z : Fin r → ℤ, (∀ k : Fin r, w k = (z k : ℚ)) ∧ Even (∑ k : Fin r, z k)

private lemma inDRootLattice_zero (r : ℕ) : InDRootLattice r 0 := ⟨0, fun _ => by simp, by simp⟩
private lemma inDRootLattice_neg {r : ℕ} {w : Fin r → ℚ} (h : InDRootLattice r w) : InDRootLattice r (-w) := by
  rcases h with ⟨z, hz, he⟩; exact ⟨-z, fun k => by simp [hz k], by simp [Finset.sum_neg_distrib, he]⟩
private lemma inDRootLattice_add {r : ℕ} {u v : Fin r → ℚ} (hu : InDRootLattice r u) (hv : InDRootLattice r v) :
    InDRootLattice r (u + v) := by
  rcases hu with ⟨zu, hzu, heu⟩; rcases hv with ⟨zv, hzv, hev⟩
  exact ⟨zu + zv, fun k => by simp [hzu k, hzv k], by simp only [Pi.add_apply, Finset.sum_add_distrib]; exact heu.add hev⟩
private lemma inDRootLattice_sub {r : ℕ} {u v : Fin r → ℚ} (hu : InDRootLattice r u) (hv : InDRootLattice r v) :
    InDRootLattice r (u - v) := by rw [sub_eq_add_neg]; exact inDRootLattice_add hu (inDRootLattice_neg hv)

/-- Every simple root of `D_r` lies in `Q(D_r)`. -/
theorem dSimpleRoot_mem_rootLattice (r : ℕ) (hr : 2 ≤ r) (i : Fin r) :
    InDRootLattice r (dSimpleRoot r hr i) := by
  unfold dSimpleRoot; split_ifs with hi
  · exact ⟨fun k => (if k = i then 1 else 0) - (if k = ⟨i.val + 1, hi⟩ then 1 else 0),
      fun k => by simp [eVec, Pi.single_apply], by simp [Finset.sum_sub_distrib]⟩
  · exact ⟨fun k => (if k = ⟨r - 2, by omega⟩ then 1 else 0) + (if k = ⟨r - 1, by omega⟩ then 1 else 0),
      fun k => by simp [eVec, Pi.single_apply], by simp [Finset.sum_add_distrib]⟩

def dPrimaryDynkin (r : ℕ) (hr : 2 ≤ r) : DPrimary → (Fin r → ℕ)
  | .vac => 0 | .vec => dVecDynkin r hr
  | .spinorS => Pi.single ⟨r - 1, by omega⟩ 1 | .spinorC => Pi.single ⟨r - 2, by omega⟩ 1

def dPrimaryWeight (r : ℕ) (hr : 2 ≤ r) (a : DPrimary) : Fin r → ℚ := dWeightVec r (dPrimaryDynkin r hr a)

def dFusionMul (evenR : Bool) : DPrimary → DPrimary → DPrimary
  | .vac, b => b | a, .vac => a | .vec, .vec => .vac
  | .vec, .spinorS => .spinorC | .spinorS, .vec => .spinorC
  | .vec, .spinorC => .spinorS | .spinorC, .vec => .spinorS
  | .spinorS, .spinorS => if evenR then .vac else .vec
  | .spinorC, .spinorC => if evenR then .vac else .vec
  | .spinorS, .spinorC => if evenR then .vec else .vac
  | .spinorC, .spinorS => if evenR then .vec else .vac

def dFusionDual (evenR : Bool) : DPrimary → DPrimary
  | .vac => .vac | .vec => .vec
  | .spinorS => if evenR then .spinorS else .spinorC
  | .spinorC => if evenR then .spinorC else .spinorS

/-- **First-Principles `D_r` Level-1 Fusion from `P(D_r) / Q(D_r)`:**
For every `r ≥ 2`, `w_a + w_b - w_{a ⊗ b} ∈ Q(D_r)` and the four primary cosets are distinct. -/
theorem dFusionMul_eq_weight_mod_root (r : ℕ) (hr : 2 ≤ r) :
    (∀ a b : DPrimary, InDRootLattice r (dPrimaryWeight r hr a + dPrimaryWeight r hr b -
        dPrimaryWeight r hr (dFusionMul (decide (r % 2 = 0)) a b))) ∧
    (∀ a b : DPrimary, InDRootLattice r (dPrimaryWeight r hr a - dPrimaryWeight r hr b) ↔ a = b) := by
  have hvac : dPrimaryWeight r hr .vac = 0 := by unfold dPrimaryWeight dPrimaryDynkin dWeightVec; simp
  have hvec : dPrimaryWeight r hr .vec = eVec r ⟨0, by omega⟩ := dWeightVec_dVecDynkin r hr
  have hS : dPrimaryWeight r hr .spinorS = fun _ => (1 / 2 : ℚ) := by
    rw [dPrimaryWeight, dPrimaryDynkin, dWeightVec_single]
    ext k; unfold dFundWeight; simp [show ¬ (r - 1 + 2 < r) by omega, show ¬ (r - 1 + 2 = r) by omega]
  have hC : dPrimaryWeight r hr .spinorC = fun k => if k.val + 1 = r then -(1 / 2 : ℚ) else 1 / 2 := by
    rw [dPrimaryWeight, dPrimaryDynkin, dWeightVec_single]
    ext k; unfold dFundWeight; simp [show r - 2 + 2 = r by omega]
  have h2V : InDRootLattice r (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .vec) :=
    ⟨fun k => if k = ⟨0, by omega⟩ then 2 else 0,
     fun k => by rw [hvec]; simp [eVec, Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hVSC : InDRootLattice r (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .spinorC) :=
    ⟨fun k => (if k.val = 0 then 1 else 0) + (if k.val = r - 1 then 1 else 0), fun k => by
      have hkLt := k.isLt; rw [hvec, hS, hC]; simp only [Pi.add_apply, Pi.sub_apply, eVec, Pi.single_apply]
      by_cases h0 : k.val = 0
      · simp [show k = ⟨0, by omega⟩ from Fin.ext h0, show ¬ (0 : ℕ) + 1 = r by omega, show ¬ (0 : ℕ) = r - 1 by omega]
      · by_cases hl : k.val + 1 = r
        · rw [if_pos hl]; simp [show k ≠ ⟨0, by omega⟩ from fun h => h0 (congrArg Fin.val h), show k.val = r - 1 by omega, show r - 1 ≠ 0 by omega]; norm_num
        · rw [if_neg hl]; simp [show k ≠ ⟨0, by omega⟩ from fun h => h0 (congrArg Fin.val h), show k.val ≠ r - 1 by omega, h0]
    , by rw [Finset.sum_add_distrib, sum_fin_val_eq r 0 (by omega), sum_fin_val_eq r (r - 1) (by omega)]; decide⟩
  have hVCS : InDRootLattice r (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorC - dPrimaryWeight r hr .spinorS) := by
    rw [show dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorC - dPrimaryWeight r hr .spinorS =
      (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .vec) -
      (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .spinorC) by ext k; simp; ring]
    exact inDRootLattice_sub h2V hVSC
  have hSS : InDRootLattice r (dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorS -
      if r % 2 = 0 then 0 else dPrimaryWeight r hr .vec) := by
    by_cases he : r % 2 = 0
    · rw [if_pos he, sub_zero]
      exact ⟨fun _ => 1, fun _ => by rw [hS]; norm_num, by simp; exact ⟨(r / 2 : ℕ), by omega⟩⟩
    · rw [if_neg he]
      refine ⟨fun k => 1 - if k = ⟨0, by omega⟩ then 1 else 0,
        fun k => by rw [hS, hvec]; simp [eVec, Pi.single_apply]; norm_num, ?_⟩
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]; exact ⟨((r - 1) / 2 : ℕ), by omega⟩
  have hSC : InDRootLattice r (dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorC -
      if r % 2 = 0 then dPrimaryWeight r hr .vec else 0) := by
    by_cases he : r % 2 = 0
    · rw [if_pos he]; rw [if_pos he, sub_zero] at hSS
      rw [show dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorC - dPrimaryWeight r hr .vec =
        (dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorS) -
        (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .spinorC) by ext k; simp; ring]
      exact inDRootLattice_sub hSS hVSC
    · rw [if_neg he, sub_zero]; rw [if_neg he] at hSS
      rw [show dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorC =
        (dPrimaryWeight r hr .spinorS + dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .vec) +
        (dPrimaryWeight r hr .vec + dPrimaryWeight r hr .spinorC - dPrimaryWeight r hr .spinorS) by ext k; simp; ring]
      exact inDRootLattice_add hSS hVCS
  have hCC : InDRootLattice r (dPrimaryWeight r hr .spinorC + dPrimaryWeight r hr .spinorC -
      if r % 2 = 0 then 0 else dPrimaryWeight r hr .vec) := by
    have h1 := inDRootLattice_add (inDRootLattice_sub hSS (inDRootLattice_add hVSC hVSC)) h2V
    convert h1 using 1; split_ifs <;> ext k <;> simp <;> ring
  have hnot_half : ∀ w : Fin r → ℚ, w ⟨0, by omega⟩ = 1 / 2 ∨ w ⟨0, by omega⟩ = -(1 / 2) → ¬ InDRootLattice r w := by
    rintro w hw ⟨z, hz, _⟩; have h0 := hz ⟨0, by omega⟩
    have h2 : (2 : ℤ) * z ⟨0, by omega⟩ = 1 ∨ (2 : ℤ) * z ⟨0, by omega⟩ = -1 := by
      rcases hw with h | h <;> rw [h] at h0
      · left; exact_mod_cast (show ((2 * z ⟨0, by omega⟩ : ℤ) : ℚ) = 1 by push_cast; linarith)
      · right; exact_mod_cast (show ((2 * z ⟨0, by omega⟩ : ℤ) : ℚ) = -1 by push_cast; linarith)
    omega
  have hnot_e : ∀ j : Fin r, ¬ InDRootLattice r (eVec r j) := by
    rintro j ⟨z, hz, hev⟩
    have hz' : ∀ k : Fin r, z k = if k = j then 1 else 0 := fun k => by
      have := hz k; simp only [eVec, Pi.single_apply] at this; split_ifs at this ⊢ <;> exact_mod_cast this.symm
    rcases hev with ⟨m, hm⟩; simp [hz'] at hm; omega
  have hnot_SC : ¬ InDRootLattice r (dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .spinorC) := by
    have heq : dPrimaryWeight r hr .spinorS - dPrimaryWeight r hr .spinorC = eVec r ⟨r - 1, by omega⟩ := by
      ext k; have hkLt := k.isLt; rw [hS, hC]; simp only [Pi.sub_apply, eVec, Pi.single_apply]
      by_cases hl : k = ⟨r - 1, by omega⟩
      · rw [hl]; simp [show r - 1 + 1 = r by omega]; norm_num
      · simp [hl, show ¬ k.val + 1 = r from fun h => hl (Fin.ext (by dsimp; omega))]
    rw [heq]; exact hnot_e _
  have hwV0 : dPrimaryWeight r hr .vec ⟨0, by omega⟩ = 1 := by rw [hvec]; simp [eVec]
  have hwS0 : dPrimaryWeight r hr .spinorS ⟨0, by omega⟩ = 1 / 2 := by rw [hS]
  have hwC0 : dPrimaryWeight r hr .spinorC ⟨0, by omega⟩ = 1 / 2 := by rw [hC]; simp [show ¬ (0 : ℕ) + 1 = r by omega]
  refine ⟨fun a b => ?_, fun a b => ⟨fun hmem => ?_, fun h => by subst h; simpa using inDRootLattice_zero r⟩⟩
  · cases a <;> cases b <;> simp only [dFusionMul, hvac]
    · simpa using inDRootLattice_zero r
    · simpa using inDRootLattice_zero r
    · simpa using inDRootLattice_zero r
    · simpa using inDRootLattice_zero r
    · simpa using inDRootLattice_zero r
    · simpa using h2V
    · exact hVSC
    · exact hVCS
    · simpa using inDRootLattice_zero r
    · rw [add_comm]; exact hVSC
    · by_cases he : r % 2 = 0 <;> simpa [he, hvac] using hSS
    · by_cases he : r % 2 = 0 <;> simpa [he, hvac] using hSC
    · simpa using inDRootLattice_zero r
    · rw [add_comm]; exact hVCS
    · by_cases he : r % 2 = 0 <;> (rw [add_comm]; simpa [he, hvac] using hSC)
    · by_cases he : r % 2 = 0 <;> simpa [he, hvac] using hCC
  · cases a <;> cases b
    all_goals try rfl
    all_goals exfalso
    · exact hnot_e ⟨0, by omega⟩ (by simpa [hvac, hvec] using inDRootLattice_neg hmem)
    · exact hnot_half _ (Or.inr (by simp [hvac, hwS0])) hmem
    · exact hnot_half _ (Or.inr (by simp [hvac, hwC0])) hmem
    · exact hnot_e ⟨0, by omega⟩ (by simpa [hvac, hvec] using hmem)
    · exact hnot_half _ (Or.inl (by simp [hwV0, hwS0]; norm_num)) hmem
    · exact hnot_half _ (Or.inl (by simp [hwV0, hwC0]; norm_num)) hmem
    · exact hnot_half _ (Or.inl (by simp [hvac, hwS0])) hmem
    · exact hnot_half _ (Or.inr (by simp [hwV0, hwS0]; norm_num)) hmem
    · exact hnot_SC hmem
    · exact hnot_half _ (Or.inl (by simp [hvac, hwC0])) hmem
    · exact hnot_half _ (Or.inr (by simp [hwV0, hwC0]; norm_num)) hmem
    · exact hnot_SC (by simpa [neg_sub] using inDRootLattice_neg hmem)

def dPrimaryToZ2xZ2 : DPrimary ≃ ZMod 2 × ZMod 2 where
  toFun | .vac => (0, 0) | .vec => (1, 1) | .spinorS => (1, 0) | .spinorC => (0, 1)
  invFun | (0, 0) => .vac | (1, 1) => .vec | (1, 0) => .spinorS | (0, 1) => .spinorC
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

def dPrimaryToZ4 : DPrimary ≃ ZMod 4 where
  toFun | .vac => 0 | .vec => 2 | .spinorS => 1 | .spinorC => 3
  invFun | 0 => .vac | 2 => .vec | 1 => .spinorS | 3 => .spinorC
  left_inv x := by cases x <;> rfl
  right_inv y := by fin_cases y <;> rfl

/-- `D_r` level-1 fusion group matches the exact center `Z(Spin(2r))` (`ℤ₂ × ℤ₂` vs `ℤ₄`). -/
theorem dFusionMul_matches_spin_center (r : ℕ) (hr : 2 ≤ r) :
    (∀ a b : DPrimary, dPrimaryToZ2xZ2 (dFusionMul true a b) = dPrimaryToZ2xZ2 a + dPrimaryToZ2xZ2 b) ∧
    (∀ a b : DPrimary, dPrimaryToZ4 (dFusionMul false a b) = dPrimaryToZ4 a + dPrimaryToZ4 b) ∧
    (Even r → Nonempty (Subgroup.center (EverythingIsALie.CompactLie.Spin.CompactSpin (2 * r)) ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (Odd r → Nonempty (Subgroup.center (EverythingIsALie.CompactLie.Spin.CompactSpin (2 * r)) ≃* Multiplicative (ZMod 4))) :=
  ⟨fun a b => by revert a b; decide, fun a b => by revert a b; decide,
    fun he => ⟨EverythingIsALie.CompactLie.Spin.centerEquivKlein4 hr he⟩, fun ho => ⟨EverythingIsALie.CompactLie.Spin.centerEquivZMod4 hr ho⟩⟩

/-! ### 2. Unified All-`N ≥ 3` `Spin(N)_1` WZW / Chern–Simons MTC Data -/

abbrev SpinNParityPrimary : Bool → Type | true => DPrimary | false => BPrimary
instance : ∀ p : Bool, DecidableEq (SpinNParityPrimary p)
  | true => inferInstanceAs (DecidableEq DPrimary) | false => inferInstanceAs (DecidableEq BPrimary)
instance : ∀ p : Bool, Fintype (SpinNParityPrimary p)
  | true => inferInstanceAs (Fintype DPrimary) | false => inferInstanceAs (Fintype BPrimary)

abbrev SpinNLevel1Primary (N : ℕ) : Type := SpinNParityPrimary (decide (N % 2 = 0))

def spinNVacAux : (p : Bool) → SpinNParityPrimary p | true => .vac | false => .vac
def spinNVecAux : (p : Bool) → SpinNParityPrimary p | true => .vec | false => .vec
abbrev spinNVac (N : ℕ) : SpinNLevel1Primary N := spinNVacAux (decide (N % 2 = 0))
abbrev spinNVec (N : ℕ) : SpinNLevel1Primary N := spinNVecAux (decide (N % 2 = 0))

lemma spinN_parity_cases {P : (p : Bool) → ℕ → Prop} (N : ℕ)
    (he : N % 2 = 0 → P true N) (ho : N % 2 ≠ 0 → P false N) : P (decide (N % 2 = 0)) N := by
  by_cases h : N % 2 = 0
  · rw [decide_eq_true h]; exact he h
  · rw [decide_eq_false h]; exact ho h

def spinNCentralCharge (N : ℕ) : ℚ :=
  if N % 2 = 0 then dCentralCharge (N / 2) 1 else if N = 3 then a1Level2CentralCharge else bCentralCharge (N / 2) 1

def spinNConformalWeightAux : (p : Bool) → (N : ℕ) → 3 ≤ N → SpinNParityPrimary p → ℚ
  | true, N, _, a => if h : 2 ≤ N / 2 then dConformalWeight (N / 2) 1 (dPrimaryDynkin (N / 2) h a) else 0
  | false, N, _, a =>
      if N = 3 then match a with | .vac => a1Level2ConformalWeight 0 | .vec => a1Level2ConformalWeight 2 | .spinor => a1Level2ConformalWeight 1
      else if h : 2 ≤ N / 2 then match a with
        | .vac => bConformalWeight (N / 2) 1 0
        | .vec => bConformalWeight (N / 2) 1 (Pi.single ⟨0, by omega⟩ 1)
        | .spinor => bConformalWeight (N / 2) 1 (Pi.single ⟨N / 2 - 1, by omega⟩ 1)
      else 0

abbrev spinNConformalWeight (N : ℕ) (hN : 3 ≤ N) := spinNConformalWeightAux (decide (N % 2 = 0)) N hN

noncomputable def spinNTwistAux (p : Bool) (N : ℕ) (hN : 3 ≤ N) (a : SpinNParityPrimary p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (spinNConformalWeightAux p N hN a : ℂ))
noncomputable abbrev spinNTwist (N : ℕ) (hN : 3 ≤ N) := spinNTwistAux (decide (N % 2 = 0)) N hN

noncomputable def spinNDimAux : (p : Bool) → SpinNParityPrimary p → ℝ
  | true, _ => 1 | false, .vac => 1 | false, .vec => 1 | false, .spinor => Real.sqrt 2
noncomputable abbrev spinNDim (N : ℕ) := spinNDimAux (decide (N % 2 = 0))

def bFusionN : BPrimary → BPrimary → BPrimary → ℕ
  | .vac, b, c => if b = c then 1 else 0 | a, .vac, c => if a = c then 1 else 0
  | .vec, .vec, .vac => 1 | .vec, .spinor, .spinor => 1 | .spinor, .vec, .spinor => 1
  | .spinor, .spinor, .vac => 1 | .spinor, .spinor, .vec => 1 | _, _, _ => 0

def spinNFusionAux : (p : Bool) → (N : ℕ) → SpinNParityPrimary p → SpinNParityPrimary p → SpinNParityPrimary p → ℕ
  | true, N, a, b, c => if dFusionMul (decide ((N / 2) % 2 = 0)) a b = c then 1 else 0
  | false, _, a, b, c => bFusionN a b c
abbrev spinNFusion (N : ℕ) := spinNFusionAux (decide (N % 2 = 0)) N

def spinNDualAux : (p : Bool) → (N : ℕ) → SpinNParityPrimary p → SpinNParityPrimary p
  | true, N => dFusionDual (decide ((N / 2) % 2 = 0)) | false, _ => id
abbrev spinNDual (N : ℕ) := spinNDualAux (decide (N % 2 = 0)) N

noncomputable def spinNSAux (p : Bool) (N : ℕ) (hN : 3 ≤ N) :
    Matrix (SpinNParityPrimary p) (SpinNParityPrimary p) ℂ :=
  Matrix.of fun a b => (1 / 2 : ℂ) * ∑ c : SpinNParityPrimary p,
    (spinNFusionAux p N a (spinNDualAux p N b) c : ℂ) * (spinNDimAux p c : ℂ) *
      (spinNTwistAux p N hN c / (spinNTwistAux p N hN a * spinNTwistAux p N hN b))
noncomputable abbrev spinNS (N : ℕ) (hN : 3 ≤ N) := spinNSAux (decide (N % 2 = 0)) N hN
noncomputable abbrev spinNT (N : ℕ) (hN : 3 ≤ N) := Matrix.diagonal (spinNTwist N hN)
noncomputable def spinNChiralPhase (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (spinNCentralCharge N : ℂ) / 8)

private lemma exp_pi_I_neg_one : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ)) = -1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- **Unified All-`N ≥ 3` `Spin(N)_1` Theorem:** For every `N ≥ 3`, `c = N / 2`, `h_v = 1/2`
(`θ_v = -1`), every spinor has `h = N / 16` (`θ = exp(2πi N / 16)`), and chiral phase `exp(2πi N / 16)`. -/
theorem spinN_level1_unified (N : ℕ) (hN : 3 ≤ N) :
    spinNCentralCharge N = (N : ℚ) / 2 ∧
    spinNConformalWeight N hN (spinNVac N) = 0 ∧ spinNTwist N hN (spinNVac N) = 1 ∧
    spinNConformalWeight N hN (spinNVec N) = 1 / 2 ∧ spinNTwist N hN (spinNVec N) = -1 ∧
    (∀ a : SpinNLevel1Primary N, a ≠ spinNVac N → a ≠ spinNVec N →
      spinNConformalWeight N hN a = (N : ℚ) / 16 ∧
      spinNTwist N hN a = Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / 16)) ∧
    spinNChiralPhase N = Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / 16) := by
  have hc : spinNCentralCharge N = (N : ℚ) / 2 := by
    unfold spinNCentralCharge
    by_cases he : N % 2 = 0
    · rw [if_pos he, (dType_level1_central_charge (N / 2) (by omega)).1]
      have h2Q : 2 * ((N / 2 : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast (show 2 * (N / 2) = N by omega)
      linarith
    · rw [if_neg he]
      by_cases h3 : N = 3
      · subst h3; norm_num [a1Level2CentralCharge]
      · rw [if_neg h3, (bType_level1_central_charge (N / 2) (by omega)).1]
        have h21Q : 2 * ((N / 2 : ℕ) : ℚ) + 1 = (N : ℚ) := by exact_mod_cast (show 2 * (N / 2) + 1 = N by omega)
        linarith
  have hmain : spinNConformalWeight N hN (spinNVac N) = 0 ∧ spinNConformalWeight N hN (spinNVec N) = 1 / 2 ∧
      (∀ a : SpinNLevel1Primary N, a ≠ spinNVac N → a ≠ spinNVec N → spinNConformalWeight N hN a = (N : ℚ) / 16) := by
    refine spinN_parity_cases (P := fun p M => (hM : 3 ≤ M) →
      spinNConformalWeightAux p M hM (spinNVacAux p) = 0 ∧ spinNConformalWeightAux p M hM (spinNVecAux p) = 1 / 2 ∧
      (∀ a : SpinNParityPrimary p, a ≠ spinNVacAux p → a ≠ spinNVecAux p → spinNConformalWeightAux p M hM a = (M : ℚ) / 16))
      N (fun he hM => ?_) (fun ho hM => ?_) hN
    · have hr : 2 ≤ N / 2 := by omega
      have hd := dType_level1_conformal_weights (N / 2) hr
      have h2Q : 2 * ((N / 2 : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast (show 2 * (N / 2) = N by omega)
      refine ⟨by simp [spinNConformalWeightAux, spinNVacAux, dPrimaryDynkin, hr, hd.1],
        by simp [spinNConformalWeightAux, spinNVecAux, dPrimaryDynkin, hr, hd.2.1], fun a h1 h2 => ?_⟩
      cases a with
      | vac => exact absurd rfl h1 | vec => exact absurd rfl h2
      | spinorS => simp [spinNConformalWeightAux, dPrimaryDynkin, hr, hd.2.2.2, h2Q]
      | spinorC => simp [spinNConformalWeightAux, dPrimaryDynkin, hr, hd.2.2.1, h2Q]
    · by_cases h3 : N = 3
      · subst h3
        refine ⟨by simp [spinNConformalWeightAux, spinNVacAux, spin3_level1_su2_level2_data.2.1],
          by simp [spinNConformalWeightAux, spinNVecAux, spin3_level1_su2_level2_data.2.2.1], fun a h1 h2 => ?_⟩
        cases a with
        | vac => exact absurd rfl h1 | vec => exact absurd rfl h2
        | spinor => simp [spinNConformalWeightAux, spin3_level1_su2_level2_data.2.2.2.1]
      · have hr : 2 ≤ N / 2 := by omega
        have hb := bType_level1_conformal_weights (N / 2) hr
        have h21Q : 2 * ((N / 2 : ℕ) : ℚ) + 1 = (N : ℚ) := by exact_mod_cast (show 2 * (N / 2) + 1 = N by omega)
        refine ⟨by simp [spinNConformalWeightAux, spinNVacAux, h3, hr, hb.1],
          by simp [spinNConformalWeightAux, spinNVecAux, h3, hr, hb.2.1], fun a h1 h2 => ?_⟩
        cases a with
        | vac => exact absurd rfl h1 | vec => exact absurd rfl h2
        | spinor => simp [spinNConformalWeightAux, h3, hr, hb.2.2, h21Q]
  refine ⟨hc, hmain.1, ?_, hmain.2.1, ?_, fun a h1 h2 => ⟨hmain.2.2 a h1 h2, ?_⟩, ?_⟩
  · change Complex.exp (2 * Real.pi * Complex.I * (spinNConformalWeight N hN (spinNVac N) : ℂ)) = 1; rw [hmain.1]; simp
  · change Complex.exp (2 * Real.pi * Complex.I * (spinNConformalWeight N hN (spinNVec N) : ℂ)) = -1; rw [hmain.2.1]; exact exp_pi_I_neg_one
  · change Complex.exp (2 * Real.pi * Complex.I * (spinNConformalWeight N hN a : ℂ)) = _; rw [hmain.2.2 a h1 h2]; congr 1; push_cast; ring
  · unfold spinNChiralPhase; rw [hc]; congr 1; push_cast; ring

end EverythingIsALie.TQFT.SpinNLevelOne
