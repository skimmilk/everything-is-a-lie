/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.KramersWannierNonInvertible

/-!
# Jordan–Wigner Fermions and Majorana Operators on the Spin-1/2 Chain

Constructs the exact Jordan–Wigner transformation on the `2^L`-dimensional spin-chain Hilbert space
`Hilb L = (ZMod L → ZMod 2) → ℂ` from `KramersWannierAlgebra.lean`:

1. **Majorana Operators `γA_j, γB_j` (`j : Fin L`):** Hermitian operators satisfying the exact
   Clifford algebra `{γA_i, γA_j} = 2 δ_{ij}`, `{γB_i, γB_j} = 2 δ_{ij}`, `{γA_i, γB_j} = 0`,
   and anticommuting with the global `ℤ₂` fermion parity `P = η = ∏_j X_j`.
2. **Complex Fermions `c_j, c_j†`:** Exact canonical anticommutation relations (CAR)
   `{c_i, c_j†} = δ_{ij}`, `{c_i, c_j} = 0`, `{c_i†, c_j†} = 0`, with vacuum `|+⋯+⟩`.
3. **Exact Spin-to-Fermion Dictionary:**
   - `X_j = -i γA_j γB_j = 1 - 2 c_j† c_j`;
   - `Z_j Z_{j+1} = -i γB_j γA_{j+1} = (c_j† - c_j)(c_{j+1} + c_{j+1}†)` for `j < L - 1`;
   - `Z_{L-1} Z_0 = +i P γB_{L-1} γA_0 = -P (c_{L-1}† - c_{L-1})(c_0 + c_0†)`.
4. **Exact Sector & Open-Chain Rewritings:** Periodic `isingHam L g` agrees identically with the
   anti-periodic (`NS`, `σ = -1`) quadratic fermion Hamiltonian on `P = +1` and with the periodic
   (`R`, `σ = +1`) quadratic fermion Hamiltonian on `P = -1`; open-chain `openIsingHam L g` is
   rewritten explicitly in Majorana bilinears.
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Operator Algebra, Adjoint, and Inner-Product Identities -/

/-- Operator anticommutator `{A, B} = A B + B A`. -/
def anticomm {L : ℕ} (A B : Op L) : Op L := A * B + B * A
/-- Operator commutator `[A, B] = A B - B A`. -/
def comm {L : ℕ} (A B : Op L) : Op L := A * B - B * A

theorem innerProd_add_left {L : ℕ} [NeZero L] (ψ₁ ψ₂ φ : Hilb L) :
    innerProd (ψ₁ + ψ₂) φ = innerProd ψ₁ φ + innerProd ψ₂ φ := by
  unfold innerProd; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
theorem innerProd_add_right {L : ℕ} [NeZero L] (ψ φ₁ φ₂ : Hilb L) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  unfold innerProd; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_add]
theorem innerProd_sub_left {L : ℕ} [NeZero L] (ψ₁ ψ₂ φ : Hilb L) :
    innerProd (ψ₁ - ψ₂) φ = innerProd ψ₁ φ - innerProd ψ₂ φ := by
  unfold innerProd; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [sub_mul]
theorem innerProd_sub_right {L : ℕ} [NeZero L] (ψ φ₁ φ₂ : Hilb L) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  unfold innerProd; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_sub]
theorem innerProd_smul_left {L : ℕ} [NeZero L] (c : ℂ) (ψ φ : Hilb L) :
    innerProd (c • ψ) φ = star c * innerProd ψ φ := by
  unfold innerProd; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [star_mul', mul_assoc]
theorem innerProd_smul_right {L : ℕ} [NeZero L] (c : ℂ) (ψ φ : Hilb L) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  unfold innerProd; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp; ring
theorem innerProd_zero_left {L : ℕ} [NeZero L] (φ : Hilb L) : innerProd 0 φ = 0 := by
  simp [innerProd]
theorem innerProd_zero_right {L : ℕ} [NeZero L] (ψ : Hilb L) : innerProd ψ 0 = 0 := by
  simp [innerProd]
theorem innerProd_sum_left {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι) (f : ι → Hilb L)
    (φ : Hilb L) : innerProd (∑ i ∈ s, f i) φ = ∑ i ∈ s, innerProd (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, innerProd_add_left, ih, Finset.sum_insert ha]
theorem innerProd_sum_right {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι) (ψ : Hilb L)
    (f : ι → Hilb L) : innerProd ψ (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, innerProd_add_right, ih, Finset.sum_insert ha]
theorem innerProd_conj_symm {L : ℕ} [NeZero L] (ψ φ : Hilb L) :
    star (innerProd ψ φ) = innerProd φ ψ := by
  unfold innerProd; rw [star_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
theorem innerProd_self_eq_sum_normSq {L : ℕ} [NeZero L] (ψ : Hilb L) :
    innerProd ψ ψ = ((∑ s : Config L, Complex.normSq (ψ s) : ℝ) : ℂ) := by
  unfold innerProd; push_cast
  exact Finset.sum_congr rfl fun s _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
theorem innerProd_self_re_nonneg {L : ℕ} [NeZero L] (ψ : Hilb L) : 0 ≤ (innerProd ψ ψ).re := by
  rw [innerProd_self_eq_sum_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun s _ => Complex.normSq_nonneg (ψ s)
theorem innerProd_self_eq_zero_iff {L : ℕ} [NeZero L] (ψ : Hilb L) :
    innerProd ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h; rw [innerProd_self_eq_sum_normSq, Complex.ofReal_eq_zero] at h
    exact funext fun s => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => Complex.normSq_nonneg (ψ t)).mp h s
        (Finset.mem_univ s))
  · rintro rfl; exact innerProd_zero_left 0
theorem innerProd_plusState_self (L : ℕ) [NeZero L] :
    innerProd (plusState L) (plusState L) = 1 := by
  unfold innerProd plusState
  have hstar : star (kwNorm L) = kwNorm L := by unfold kwNorm; simp
  simp only [hstar, kwNorm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Config,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero L (by norm_num : (2 : ℂ) ≠ 0))

theorem adjoint_one {L : ℕ} [NeZero L] : adjoint (1 : Op L) = 1 :=
  adjoint_eq_of_innerProd fun _ _ => rfl
theorem adjoint_zero {L : ℕ} [NeZero L] : adjoint (0 : Op L) = 0 :=
  adjoint_eq_of_innerProd fun _ _ => by simp [innerProd_zero_left, innerProd_zero_right]
theorem adjoint_add {L : ℕ} [NeZero L] (A B : Op L) : adjoint (A + B) = adjoint A + adjoint B :=
  adjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.add_apply, innerProd_add_left, innerProd_add_right, innerProd_adjoint]
theorem adjoint_sub {L : ℕ} [NeZero L] (A B : Op L) : adjoint (A - B) = adjoint A - adjoint B :=
  adjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.sub_apply, innerProd_sub_left, innerProd_sub_right, innerProd_adjoint]
theorem adjoint_neg {L : ℕ} [NeZero L] (A : Op L) : adjoint (-A) = -adjoint A := by
  simpa [adjoint_zero] using adjoint_sub (0 : Op L) A
theorem adjoint_smul {L : ℕ} [NeZero L] (c : ℂ) (A : Op L) :
    adjoint (c • A) = star c • adjoint A :=
  adjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.smul_apply, innerProd_smul_left, innerProd_smul_right, innerProd_adjoint]
theorem adjoint_mul {L : ℕ} [NeZero L] (A B : Op L) : adjoint (A * B) = adjoint B * adjoint A :=
  adjoint_eq_of_innerProd fun _ _ => by simp only [Module.End.mul_apply, innerProd_adjoint]
theorem adjoint_involutive {L : ℕ} [NeZero L] (A : Op L) : adjoint (adjoint A) = A :=
  adjoint_eq_of_innerProd fun _ _ => by
    rw [← innerProd_conj_symm, ← innerProd_adjoint, innerProd_conj_symm]
theorem adjoint_sum {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι) (f : ι → Op L) :
    adjoint (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjoint_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, adjoint_add, ih, Finset.sum_insert ha]
theorem innerProd_adjoint_right {L : ℕ} [NeZero L] (A : Op L) (ψ φ : Hilb L) :
    innerProd ψ (A φ) = innerProd (adjoint A ψ) φ := by
  rw [innerProd_adjoint, adjoint_involutive]

/-! ### 2. Site Indexing Bridge and Jordan–Wigner Majorana Operators -/

/-- Canonical embedding `Fin L → ZMod L` sending `j ↦ (j.val : ZMod L)`. -/
def finToZMod {L : ℕ} (j : Fin L) : ZMod L := (j.val : ZMod L)
/-- Equivalence `Fin L ≃ ZMod L` for `[NeZero L]`. -/
def finZModEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun j := finToZMod j
  invFun k := ⟨k.val, ZMod.val_lt k⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv k := ZMod.natCast_zmod_val k
lemma finToZMod_val {L : ℕ} [NeZero L] (j : Fin L) : (finToZMod j).val = j.val :=
  ZMod.val_natCast_of_lt j.isLt
lemma finToZMod_injective {L : ℕ} [NeZero L] : Function.Injective (finToZMod (L := L)) :=
  (finZModEquiv L).injective
lemma finToZMod_succ {L : ℕ} {j : Fin L} (hj : j.val + 1 < L) :
    finToZMod ⟨j.val + 1, hj⟩ = finToZMod j + 1 := by simp [finToZMod, Nat.cast_add]
lemma finToZMod_last_add_one {L : ℕ} [NeZero L] (hL : 1 ≤ L) :
    finToZMod (⟨L - 1, by omega⟩ : Fin L) + 1 = finToZMod (⟨0, by omega⟩ : Fin L) := by
  simp only [finToZMod, Nat.cast_zero]
  have h1 : ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) = ((L - 1 + 1 : ℕ) : ZMod L) :=
    (Nat.cast_add (L - 1) 1).symm
  rw [Nat.cast_one] at h1; rw [h1, show L - 1 + 1 = L by omega, ZMod.natCast_self]
/-- Strict prefix bitmask configuration (`1` on sites `< j`, `0` on sites `≥ j`). -/
def prefixConfig (L : ℕ) (j : Fin L) : Config L := fun k => if k.val < j.val then 1 else 0
/-- Inclusive prefix bitmask configuration (`1` on sites `≤ j`, `0` on sites `> j`). -/
def prefixInc (L : ℕ) (j : Fin L) : Config L := fun k => if k.val ≤ j.val then 1 else 0
/-- Jordan–Wigner string operator `S_j = ∏_{m < j} X_m`. -/
def jwString (L : ℕ) (j : Fin L) : Op L where
  toFun ψ s := ψ (s + prefixConfig L j); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- First Jordan–Wigner Majorana operator `γA_j = γ_{2j} = (∏_{m < j} X_m) Z_j`. -/
def gammaA (L : ℕ) (j : Fin L) : Op L := jwString L j * pauliZ L (finToZMod j)
/-- Second Jordan–Wigner Majorana operator `γB_j = γ_{2j+1} = i (∏_{m < j} X_m) Z_j X_j`. -/
def gammaB (L : ℕ) (j : Fin L) : Op L :=
  Complex.I • (jwString L j * pauliZ L (finToZMod j) * pauliX L (finToZMod j))

private lemma prefixConfig_add_basisFlip {L : ℕ} [NeZero L] (j : Fin L) :
    prefixConfig L j + basisFlip (finToZMod j) = prefixInc L j := by
  funext k; simp only [Pi.add_apply, prefixConfig, prefixInc, basisFlip]
  by_cases hk : k = finToZMod j
  · subst hk; simp [finToZMod_val]
  · have hv : k.val ≠ j.val := fun h => hk (by
      rw [← ZMod.natCast_zmod_val k, h]; rfl)
    have hiff : k.val < j.val ↔ k.val ≤ j.val := by omega
    simp [Pi.single_eq_of_ne hk, hiff]

private lemma prefixInc_eq_prefixConfig_succ {L : ℕ} {j : Fin L} (hj : j.val + 1 < L) :
    prefixInc L j = prefixConfig L ⟨j.val + 1, hj⟩ :=
  funext fun _ => by simp only [prefixInc, prefixConfig]; congr 1; exact propext Nat.lt_succ_iff.symm
private lemma prefixInc_last {L : ℕ} [NeZero L] (hL : 1 ≤ L) :
    prefixInc L ⟨L - 1, by omega⟩ = allOnes L :=
  funext fun k => by have := ZMod.val_lt k; simp [prefixInc, allOnes, show k.val ≤ L - 1 by omega]
private lemma prefixConfig_zero {L : ℕ} (h0 : 0 < L) : prefixConfig L ⟨0, h0⟩ = 0 :=
  funext fun _ => by simp [prefixConfig]
lemma gammaA_apply {L : ℕ} [NeZero L] (j : Fin L) (ψ : Hilb L) (s : Config L) :
    gammaA L j ψ s = signZ2 (s (finToZMod j)) * ψ (s + prefixConfig L j) := by
  simp [gammaA, Module.End.mul_apply, jwString, pauliZ, prefixConfig, finToZMod_val]
lemma gammaB_apply {L : ℕ} [NeZero L] (j : Fin L) (ψ : Hilb L) (s : Config L) :
    gammaB L j ψ s = Complex.I * signZ2 (s (finToZMod j)) * ψ (s + prefixInc L j) := by
  simp only [gammaB, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply,
    jwString, pauliZ, pauliX, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, prefixConfig,
    finToZMod_val, lt_irrefl, ite_false, add_zero, add_assoc]
  rw [← prefixConfig_add_basisFlip j]; simp only [mul_assoc]
private lemma signZ2_mul_self' (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
private lemma star_signZ2' (a : ZMod 2) : star (signZ2 a) = signZ2 a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]

theorem adjoint_gammaA {L : ℕ} [NeZero L] (j : Fin L) : adjoint (gammaA L j) = gammaA L j :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ s : Config L, star (gammaA L j ψ s) * φ s
        = ∑ s : Config L, star (gammaA L j ψ (s + prefixConfig L j)) * φ (s + prefixConfig L j) :=
            (Fintype.sum_equiv (Equiv.addRight (prefixConfig L j)) _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, star (ψ s) * gammaA L j φ s :=
            Finset.sum_congr rfl fun s _ => by
              simp only [gammaA_apply, Pi.add_apply, prefixConfig, finToZMod_val, lt_irrefl,
                ite_false, add_zero, config_add_cancel_right, star_mul', star_signZ2']; ring

theorem adjoint_gammaB {L : ℕ} [NeZero L] (j : Fin L) : adjoint (gammaB L j) = gammaB L j :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ s : Config L, star (gammaB L j ψ s) * φ s
        = ∑ s : Config L, star (gammaB L j ψ (s + prefixInc L j)) * φ (s + prefixInc L j) :=
            (Fintype.sum_equiv (Equiv.addRight (prefixInc L j)) _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, star (ψ s) * gammaB L j φ s :=
            Finset.sum_congr rfl fun s _ => by
              simp only [gammaB_apply, Pi.add_apply, prefixInc, finToZMod_val, le_refl, ite_true,
                config_add_cancel_right, signZ2_add, signZ2_one, star_mul', star_signZ2',
                Complex.star_def, Complex.conj_I, map_neg, map_one]; ring

theorem gammaA_sq {L : ℕ} [NeZero L] (j : Fin L) : gammaA L j * gammaA L j = 1 :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, gammaA_apply, Pi.add_apply, prefixConfig, finToZMod_val,
      lt_irrefl, ite_false, add_zero, config_add_cancel_right, Module.End.one_apply, ← mul_assoc,
      signZ2_mul_self', one_mul]

theorem gammaB_sq {L : ℕ} [NeZero L] (j : Fin L) : gammaB L j * gammaB L j = 1 :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, gammaB_apply, Pi.add_apply, prefixInc, finToZMod_val,
      le_refl, ite_true, config_add_cancel_right, signZ2_add, signZ2_one, Module.End.one_apply]
    have h1 : Complex.I * signZ2 (s (finToZMod j)) *
        (Complex.I * (signZ2 (s (finToZMod j)) * -1) * ψ s) =
        -(Complex.I * Complex.I) * (signZ2 (s (finToZMod j)) * signZ2 (s (finToZMod j))) * ψ s := by
      ring
    rw [h1, Complex.I_mul_I, signZ2_mul_self']; ring

theorem gammaA_anticomm {L : ℕ} [NeZero L] (i j : Fin L) :
    anticomm (gammaA L i) (gammaA L j) = if i = j then (2 : ℂ) • 1 else 0 := by
  unfold anticomm
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, gammaA_sq, two_smul]
  · rw [if_neg hij]; refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, gammaA_apply,
      LinearMap.zero_apply, Pi.zero_apply, add_right_comm s (prefixConfig L i) (prefixConfig L j),
      signZ2_add]
    have hcases : (prefixConfig L i (finToZMod j) = 1 ∧ prefixConfig L j (finToZMod i) = 0) ∨
        (prefixConfig L i (finToZMod j) = 0 ∧ prefixConfig L j (finToZMod i) = 1) := by
      simp only [prefixConfig, finToZMod_val]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · right; exact ⟨if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt⟩
      · left; exact ⟨if_pos hgt, if_neg (not_lt.mpr (le_of_lt hgt))⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, signZ2_one, signZ2_zero] <;> ring

theorem gammaB_anticomm {L : ℕ} [NeZero L] (i j : Fin L) :
    anticomm (gammaB L i) (gammaB L j) = if i = j then (2 : ℂ) • 1 else 0 := by
  unfold anticomm
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, gammaB_sq, two_smul]
  · rw [if_neg hij]; refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, gammaB_apply,
      LinearMap.zero_apply, Pi.zero_apply, add_right_comm s (prefixInc L i) (prefixInc L j),
      signZ2_add]
    have hcases : (prefixInc L i (finToZMod j) = 1 ∧ prefixInc L j (finToZMod i) = 0) ∨
        (prefixInc L i (finToZMod j) = 0 ∧ prefixInc L j (finToZMod i) = 1) := by
      simp only [prefixInc, finToZMod_val]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · right; exact ⟨if_neg (not_le.mpr hlt), if_pos (le_of_lt hlt)⟩
      · left; exact ⟨if_pos (le_of_lt hgt), if_neg (not_le.mpr hgt)⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, signZ2_one, signZ2_zero] <;> ring

theorem gammaA_gammaB_anticomm {L : ℕ} [NeZero L] (i j : Fin L) :
    anticomm (gammaA L i) (gammaB L j) = 0 := by
  unfold anticomm; refine op_ext fun ψ s => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, gammaA_apply, gammaB_apply,
    LinearMap.zero_apply, Pi.zero_apply, add_right_comm s (prefixConfig L i) (prefixInc L j),
    signZ2_add]
  have hcases : (prefixConfig L i (finToZMod j) = 1 ∧ prefixInc L j (finToZMod i) = 0) ∨
      (prefixConfig L i (finToZMod j) = 0 ∧ prefixInc L j (finToZMod i) = 1) := by
    simp only [prefixConfig, prefixInc, finToZMod_val]
    by_cases hlt : j.val < i.val
    · left; exact ⟨if_pos hlt, if_neg (not_le.mpr hlt)⟩
    · right; exact ⟨if_neg hlt, if_pos (not_lt.mp hlt)⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, signZ2_one, signZ2_zero] <;> ring

theorem etaOp_mul_gammaA {L : ℕ} [NeZero L] (j : Fin L) :
    etaOp L * gammaA L j = -(gammaA L j * etaOp L) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, etaOp, gammaA_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, allOnes, signZ2_add, signZ2_one,
      add_right_comm s (allOnes L) (prefixConfig L j)]; ring

theorem etaOp_mul_gammaB {L : ℕ} [NeZero L] (j : Fin L) :
    etaOp L * gammaB L j = -(gammaB L j * etaOp L) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, etaOp, gammaB_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, allOnes, signZ2_add, signZ2_one,
      add_right_comm s (allOnes L) (prefixInc L j)]; ring

/-! ### 3. Complex Fermions `c_j, c_j†` and Exact CAR -/

/-- Complex Jordan–Wigner annihilation operator `c_j = (γA_j + i γB_j) / 2`. -/
noncomputable def cOp (L : ℕ) (j : Fin L) : Op L :=
  (2 : ℂ)⁻¹ • (gammaA L j + Complex.I • gammaB L j)
/-- Complex Jordan–Wigner creation operator `c_j† = (γA_j - i γB_j) / 2`. -/
noncomputable def cDag (L : ℕ) (j : Fin L) : Op L :=
  (2 : ℂ)⁻¹ • (gammaA L j - Complex.I • gammaB L j)
theorem adjoint_cOp {L : ℕ} [NeZero L] (j : Fin L) : adjoint (cOp L j) = cDag L j := by
  unfold cOp cDag
  rw [adjoint_smul, adjoint_add, adjoint_smul, adjoint_gammaA, adjoint_gammaB]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [h2, Complex.star_def, Complex.conj_I, sub_eq_add_neg]; congr 1; congr 1
  exact op_ext fun ψ s => by simp
theorem adjoint_cDag {L : ℕ} [NeZero L] (j : Fin L) : adjoint (cDag L j) = cOp L j := by
  rw [← adjoint_cOp, adjoint_involutive]
theorem gammaA_eq_cOp_add_cDag (L : ℕ) (j : Fin L) : gammaA L j = cOp L j + cDag L j := by
  unfold cOp cDag
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
theorem gammaB_eq_I_mul_cDag_sub_cOp (L : ℕ) (j : Fin L) :
    gammaB L j = Complex.I • (cDag L j - cOp L j) :=
  op_ext fun ψ s => by
    simp only [cDag, cOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (gammaB L j ψ s) * Complex.I_mul_I

theorem cOp_cDag_anticomm {L : ℕ} [NeZero L] (i j : Fin L) :
    anticomm (cOp L i) (cDag L j) = if i = j then 1 else 0 := by
  have hAA := gammaA_anticomm i j; have hBB := gammaB_anticomm i j
  have hAB := gammaA_gammaB_anticomm i j; have hBA := gammaA_gammaB_anticomm j i
  unfold anticomm at hAA hBB hAB hBA ⊢; unfold cOp cDag
  have hexp : (2 : ℂ)⁻¹ • (gammaA L i + Complex.I • gammaB L i) *
        ((2 : ℂ)⁻¹ • (gammaA L j - Complex.I • gammaB L j)) +
      (2 : ℂ)⁻¹ • (gammaA L j - Complex.I • gammaB L j) *
        ((2 : ℂ)⁻¹ • (gammaA L i + Complex.I • gammaB L i)) =
      ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((gammaA L i * gammaA L j + gammaA L j * gammaA L i) +
        (gammaB L i * gammaB L j + gammaB L j * gammaB L i) +
        Complex.I • (gammaB L i * gammaA L j + gammaA L j * gammaB L i) -
        Complex.I • (gammaA L i * gammaB L j + gammaB L j * gammaA L i)) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((gammaB L i * gammaB L j) ψ s + (gammaB L j * gammaB L i) ψ s) *
      (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * Complex.I_mul_I
  rw [hexp, hAA, hBB, hAB, add_comm (gammaB L i * gammaA L j), hBA, smul_zero, add_zero, sub_zero]
  split_ifs
  · rw [← add_smul, smul_smul]; norm_num
  · simp

theorem cOp_anticomm {L : ℕ} [NeZero L] (i j : Fin L) : anticomm (cOp L i) (cOp L j) = 0 := by
  have hAA := gammaA_anticomm i j; have hBB := gammaB_anticomm i j
  have hAB := gammaA_gammaB_anticomm i j; have hBA := gammaA_gammaB_anticomm j i
  unfold anticomm at hAA hBB hAB hBA ⊢; unfold cOp
  have hexp : (2 : ℂ)⁻¹ • (gammaA L i + Complex.I • gammaB L i) *
        ((2 : ℂ)⁻¹ • (gammaA L j + Complex.I • gammaB L j)) +
      (2 : ℂ)⁻¹ • (gammaA L j + Complex.I • gammaB L j) *
        ((2 : ℂ)⁻¹ • (gammaA L i + Complex.I • gammaB L i)) =
      ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((gammaA L i * gammaA L j + gammaA L j * gammaA L i) -
        (gammaB L i * gammaB L j + gammaB L j * gammaB L i) +
        Complex.I • (gammaA L i * gammaB L j + gammaB L j * gammaA L i) +
        Complex.I • (gammaB L i * gammaA L j + gammaA L j * gammaB L i)) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((gammaB L i * gammaB L j) ψ s + (gammaB L j * gammaB L i) ψ s) *
      (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * Complex.I_mul_I
  rw [hexp, hAA, hBB, sub_self, hAB, add_comm (gammaB L i * gammaA L j), hBA]; simp

theorem cDag_anticomm {L : ℕ} [NeZero L] (i j : Fin L) : anticomm (cDag L i) (cDag L j) = 0 := by
  have h := congrArg adjoint (cOp_anticomm i j)
  unfold anticomm at h ⊢
  rw [adjoint_add, adjoint_mul, adjoint_mul, adjoint_cOp, adjoint_cOp, adjoint_zero, add_comm] at h
  exact h

theorem etaOp_mul_cOp {L : ℕ} [NeZero L] (j : Fin L) :
    etaOp L * cOp L j = -(cOp L j * etaOp L) := by
  unfold cOp
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    etaOp_mul_gammaA, etaOp_mul_gammaB, smul_neg, ← neg_add, smul_neg]

theorem etaOp_mul_cDag {L : ℕ} [NeZero L] (j : Fin L) :
    etaOp L * cDag L j = -(cDag L j * etaOp L) := by
  unfold cDag
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    etaOp_mul_gammaA, etaOp_mul_gammaB, smul_neg, sub_neg_eq_add]
  exact op_ext fun ψ s => by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- The paramagnetic state `|+⋯+⟩` is the exact Jordan–Wigner fermion vacuum: `c_j |+⋯+⟩ = 0`. -/
theorem cOp_plusState {L : ℕ} [NeZero L] (j : Fin L) : cOp L j (plusState L) = 0 := funext fun s => by
  simp only [cOp, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, smul_eq_mul, gammaA_apply, gammaB_apply, plusState]
  linear_combination (2 : ℂ)⁻¹ * signZ2 (s (finToZMod j)) * kwNorm L * Complex.I_mul_I

/-! ### 4. Exact Spin-to-Fermion Dictionary and Sector / Open-Chain Hamiltonians -/

theorem pauliX_eq_gamma {L : ℕ} [NeZero L] (j : Fin L) :
    pauliX L (finToZMod j) = (-Complex.I) • (gammaA L j * gammaB L j) :=
  op_ext fun ψ s => by
    simp only [pauliX, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, Module.End.mul_apply, gammaA_apply, gammaB_apply, Pi.add_apply, prefixConfig,
      finToZMod_val, lt_irrefl, ite_false, add_zero]
    rw [← prefixConfig_add_basisFlip j, ← add_assoc (s + prefixConfig L j),
      config_add_cancel_right]
    have hc : -Complex.I * (signZ2 (s (finToZMod j)) *
        (Complex.I * signZ2 (s (finToZMod j)) * ψ (s + basisFlip (finToZMod j)))) =
        -(Complex.I * Complex.I) * (signZ2 (s (finToZMod j)) * signZ2 (s (finToZMod j))) *
          ψ (s + basisFlip (finToZMod j)) := by ring
    rw [hc, Complex.I_mul_I, signZ2_mul_self']; ring

theorem pauliX_eq_fermion {L : ℕ} [NeZero L] (j : Fin L) :
    pauliX L (finToZMod j) = 1 - (2 : ℂ) • (cDag L j * cOp L j) := by
  rw [pauliX_eq_gamma]
  have hBA : gammaB L j * gammaA L j = -(gammaA L j * gammaB L j) :=
    eq_neg_of_add_eq_zero_right (gammaA_gammaB_anticomm j j)
  have hprod : (gammaA L j - Complex.I • gammaB L j) * (gammaA L j + Complex.I • gammaB L j) =
      (2 : ℂ) • 1 + (2 * Complex.I) • (gammaA L j * gammaB L j) := by
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, gammaA_sq, gammaB_sq, hBA]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(ψ s) * Complex.I_mul_I
  unfold cDag cOp
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, hprod, smul_add, smul_smul, smul_smul]
  have hc1 : (2 : ℂ) * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := by norm_num
  have hc2 : (2 : ℂ) * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 * Complex.I) = Complex.I := by ring
  rw [hc1, hc2, one_smul, sub_add_cancel_left, ← neg_smul]

theorem pauliZ_pair_bulk_eq_gamma {L : ℕ} [NeZero L] {j : Fin L} (hj : j.val + 1 < L) :
    pauliZ L (finToZMod j) * pauliZ L (finToZMod ⟨j.val + 1, hj⟩) =
      (-Complex.I) • (gammaB L j * gammaA L ⟨j.val + 1, hj⟩) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, pauliZ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, gammaB_apply, gammaA_apply, Pi.add_apply,
      prefixInc, finToZMod_val, show ¬(j.val + 1 ≤ j.val) by omega, ite_false, add_zero]
    rw [prefixInc_eq_prefixConfig_succ hj, config_add_cancel_right]
    have hc : -Complex.I * (Complex.I * signZ2 (s (finToZMod j)) *
        (signZ2 (s (finToZMod ⟨j.val + 1, hj⟩)) * ψ s)) =
        -(Complex.I * Complex.I) * (signZ2 (s (finToZMod j)) *
          (signZ2 (s (finToZMod ⟨j.val + 1, hj⟩)) * ψ s)) := by ring
    rw [hc, Complex.I_mul_I]; ring

theorem pauliZ_pair_bulk_eq_fermion {L : ℕ} [NeZero L] {j : Fin L} (hj : j.val + 1 < L) :
    pauliZ L (finToZMod j) * pauliZ L (finToZMod ⟨j.val + 1, hj⟩) =
      (cDag L j - cOp L j) * (cOp L ⟨j.val + 1, hj⟩ + cDag L ⟨j.val + 1, hj⟩) := by
  rw [pauliZ_pair_bulk_eq_gamma hj, gammaB_eq_I_mul_cDag_sub_cOp, gammaA_eq_cOp_add_cDag,
    smul_mul_assoc, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem pauliZ_pair_boundary_eq_gamma {L : ℕ} [NeZero L] (hL : 1 ≤ L) :
    pauliZ L (finToZMod ⟨L - 1, by omega⟩) * pauliZ L (finToZMod ⟨0, by omega⟩) =
      Complex.I • (etaOp L * gammaB L ⟨L - 1, by omega⟩ * gammaA L ⟨0, by omega⟩) :=
  op_ext fun ψ s => by
    have h0 : 0 < L := by omega
    simp only [Module.End.mul_apply, pauliZ, etaOp, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, gammaB_apply, gammaA_apply,
      prefixInc_last hL, config_add_cancel_right, Pi.add_apply, allOnes, signZ2_add, signZ2_one]
    rw [prefixConfig_zero h0, add_zero]
    have hc : Complex.I * (Complex.I * (signZ2 (s (finToZMod ⟨L - 1, by omega⟩)) * -1) *
        (signZ2 (s (finToZMod ⟨0, h0⟩)) * ψ s)) =
        -(Complex.I * Complex.I) * (signZ2 (s (finToZMod ⟨L - 1, by omega⟩)) *
          (signZ2 (s (finToZMod ⟨0, h0⟩)) * ψ s)) := by ring
    rw [hc, Complex.I_mul_I]; ring

theorem pauliZ_pair_boundary_eq_fermion {L : ℕ} [NeZero L] (hL : 1 ≤ L) :
    pauliZ L (finToZMod ⟨L - 1, by omega⟩) * pauliZ L (finToZMod ⟨0, by omega⟩) =
      -(etaOp L * ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
        (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩))) := by
  rw [pauliZ_pair_boundary_eq_gamma hL, gammaB_eq_I_mul_cDag_sub_cOp, gammaA_eq_cOp_add_cDag,
    mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul, mul_assoc]

/-- Quadratic fermion Hamiltonian with boundary sign `σ` (`σ = -1` for NS / `P = +1`,
`σ = +1` for R / `P = -1`). -/
noncomputable def sectorHam (L : ℕ) [NeZero L] (hL : 2 ≤ L) (σ : ℂ) (g : ℝ) : Op L :=
  -(∑ j : Fin (L - 1),
      (cDag L ⟨j.val, by omega⟩ - cOp L ⟨j.val, by omega⟩) *
      (cOp L ⟨j.val + 1, by omega⟩ + cDag L ⟨j.val + 1, by omega⟩)) -
    σ • ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
      (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩)) -
    (g : ℂ) • (∑ j : Fin L, (1 - (2 : ℂ) • (cDag L j * cOp L j)))

private lemma sum_zmod_eq_sum_fin {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) : ∑ k : ZMod L, f k = ∑ j : Fin L, f (finToZMod j) :=
  (Fintype.sum_equiv (finZModEquiv L) _ _ (fun _ => rfl)).symm
private lemma sum_fin_split_last {L : ℕ} (hL : 1 ≤ L) {M : Type*} [AddCommMonoid M]
    (f : Fin L → M) :
    ∑ j : Fin L, f j = (∑ j : Fin (L - 1), f ⟨j.val, by omega⟩) + f ⟨L - 1, by omega⟩ := by
  have h1 : ∑ j : Fin L, f j = ∑ j : Fin ((L - 1) + 1), f ⟨j.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
  rw [h1, Fin.sum_univ_castSucc]; rfl
private lemma isingZZ_eq_fermion_with_eta {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    isingZZ L =
      -(∑ j : Fin (L - 1),
          (cDag L ⟨j.val, by omega⟩ - cOp L ⟨j.val, by omega⟩) *
          (cOp L ⟨j.val + 1, by omega⟩ + cDag L ⟨j.val + 1, by omega⟩)) +
        etaOp L * ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
          (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩)) := by
  unfold isingZZ; rw [sum_zmod_eq_sum_fin, sum_fin_split_last (by omega)]
  have hbulk : (∑ j : Fin (L - 1),
        pauliZ L (finToZMod ⟨j.val, by omega⟩) * pauliZ L (finToZMod ⟨j.val, by omega⟩ + 1)) =
      ∑ j : Fin (L - 1),
        (cDag L ⟨j.val, by omega⟩ - cOp L ⟨j.val, by omega⟩) *
        (cOp L ⟨j.val + 1, by omega⟩ + cDag L ⟨j.val + 1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ => by
      rw [← finToZMod_succ (by omega : j.val + 1 < L), pauliZ_pair_bulk_eq_fermion]
  have hbdry : pauliZ L (finToZMod ⟨L - 1, by omega⟩) *
      pauliZ L (finToZMod ⟨L - 1, by omega⟩ + 1) =
      -(etaOp L * ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
        (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩))) := by
    rw [finToZMod_last_add_one (by omega), pauliZ_pair_boundary_eq_fermion (by omega)]
  rw [hbulk, hbdry, neg_add, neg_neg]
private lemma isingX_eq_fermion {L : ℕ} [NeZero L] :
    isingX L = -∑ j : Fin L, (1 - (2 : ℂ) • (cDag L j * cOp L j)) := by
  unfold isingX; rw [sum_zmod_eq_sum_fin]; congr 1
  exact Finset.sum_congr rfl fun j _ => pauliX_eq_fermion j
private lemma etaOp_comm_boundary_pair {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    etaOp L * ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
        (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩)) =
      ((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) *
        (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩)) * etaOp L := by
  have h1 : etaOp L * (cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) =
      -((cDag L ⟨L - 1, by omega⟩ - cOp L ⟨L - 1, by omega⟩) * etaOp L) := by
    rw [mul_sub, sub_mul, etaOp_mul_cDag, etaOp_mul_cOp, neg_sub_neg, neg_sub]
  have h2 : etaOp L * (cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩) =
      -((cOp L ⟨0, by omega⟩ + cDag L ⟨0, by omega⟩) * etaOp L) := by
    rw [mul_add, add_mul, etaOp_mul_cOp, etaOp_mul_cDag, neg_add]
  rw [← mul_assoc, h1, op_neg_mul, mul_assoc, h2, op_mul_neg, neg_neg, mul_assoc]

/-- Exact spin-to-fermion rewriting of `isingHam L g` on the `P = +1` (Neveu–Schwarz) subspace. -/
theorem isingHam_eq_sectorHam_NS {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) {ψ : Hilb L}
    (hψ : etaOp L ψ = ψ) : isingHam L g ψ = sectorHam L hL (-1) g ψ := by
  unfold isingHam sectorHam
  rw [isingZZ_eq_fermion_with_eta hL, isingX_eq_fermion, smul_neg, ← sub_eq_add_neg,
    etaOp_comm_boundary_pair hL]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, hψ, neg_one_smul, sub_neg_eq_add]

/-- Exact spin-to-fermion rewriting of `isingHam L g` on the `P = -1` (Ramond) subspace. -/
theorem isingHam_eq_sectorHam_R {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) {ψ : Hilb L}
    (hψ : etaOp L ψ = -ψ) : isingHam L g ψ = sectorHam L hL 1 g ψ := by
  unfold isingHam sectorHam
  rw [isingZZ_eq_fermion_with_eta hL, isingX_eq_fermion, smul_neg, ← sub_eq_add_neg,
    etaOp_comm_boundary_pair hL]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_smul]
  rw [Module.End.mul_apply, hψ, map_neg]; abel

/-- Open-boundary Ising interaction `-∑_{j=0}^{L-2} Z_j Z_{j+1}`. -/
def openIsingZZ (L : ℕ) [NeZero L] : Op L :=
  -∑ j : Fin (L - 1),
    pauliZ L (finToZMod ⟨j.val, by omega⟩) * pauliZ L (finToZMod ⟨j.val + 1, by omega⟩)

/-- Open-boundary transverse-field Ising / Kitaev Majorana chain Hamiltonian
`H_open(g) = -∑_{j=0}^{L-2} Z_j Z_{j+1} - g ∑_{j=0}^{L-1} X_j`. -/
def openIsingHam (L : ℕ) [NeZero L] (g : ℝ) : Op L :=
  openIsingZZ L + (g : ℂ) • isingX L

/-- Exact Majorana bilinear form of the open-boundary Kitaev chain Hamiltonian. -/
theorem openIsingHam_eq_majorana (L : ℕ) [NeZero L] (g : ℝ) :
    openIsingHam L g =
      (∑ j : Fin (L - 1), Complex.I • (gammaB L ⟨j.val, by omega⟩ * gammaA L ⟨j.val + 1, by omega⟩)) +
        (g : ℂ) • (∑ j : Fin L, Complex.I • (gammaA L j * gammaB L j)) := by
  unfold openIsingHam openIsingZZ isingX; rw [sum_zmod_eq_sum_fin]
  have h1 : -(∑ j : Fin (L - 1),
        pauliZ L (finToZMod ⟨j.val, by omega⟩) * pauliZ L (finToZMod ⟨j.val + 1, by omega⟩)) =
      ∑ j : Fin (L - 1), Complex.I • (gammaB L ⟨j.val, by omega⟩ * gammaA L ⟨j.val + 1, by omega⟩) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have hj : j.val + 1 < L := by have := j.isLt; omega
      rw [pauliZ_pair_bulk_eq_gamma hj]; exact op_ext fun ψ s => by simp
  have h2 : -(∑ j : Fin L, pauliX L (finToZMod j)) =
      ∑ j : Fin L, Complex.I • (gammaA L j * gammaB L j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [pauliX_eq_gamma j]; exact op_ext fun ψ s => by simp
  rw [h1, h2]

theorem etaOp_comm_openIsingHam (L : ℕ) [NeZero L] (g : ℝ) :
    etaOp L * openIsingHam L g = openIsingHam L g * etaOp L := by
  unfold openIsingHam openIsingZZ isingX
  have hZZ : etaOp L * (-∑ j : Fin (L - 1),
        pauliZ L (finToZMod ⟨j.val, by omega⟩) * pauliZ L (finToZMod ⟨j.val + 1, by omega⟩)) =
      (-∑ j : Fin (L - 1),
        pauliZ L (finToZMod ⟨j.val, by omega⟩) * pauliZ L (finToZMod ⟨j.val + 1, by omega⟩)) *
        etaOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, etaOp_mul_pauliZ, op_neg_mul, mul_assoc, etaOp_mul_pauliZ, op_mul_neg,
        neg_neg, mul_assoc]
  have hX : etaOp L * (-∑ j : ZMod L, pauliX L j) = (-∑ j : ZMod L, pauliX L j) * etaOp L := by
    rw [op_mul_neg, op_neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ => etaOp_mul_pauliX L j
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZZ, hX]

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
