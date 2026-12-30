/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainModel
import SymmetryPhysics.LatticeGauge.U1Deconfinement.GinibreBase

/-!
# 4D `ℤ_N` (`N ≥ 2`) Villain Lattice Gauge Theory: Single-Plaquette Self-Duality & Dual Expansions

Constructs the 4D `ℤ_N` Villain lattice gauge theory on arbitrary finite free-boundary 4D cubical
boxes `Λ_L` for every `N ≥ 1` (`[NeZero N]`, in particular all `N ≥ 2`) and every coupling `β > 0`:

1. **Embedding `ZMod N →+ U1`, `ℤ_N` Characters, and Dual Coupling:**
   - `znToU1 N : ZMod N →+ U1`, `a ↦ (2π a / N mod 2π)`,
   - `znChar N r a := exp(2π i r a / N)` with exact orthogonality `∑_a znChar N r a = N · δ_{r,0}`,
   - `znDualBeta N β := N² / (4π² β)` and self-dual coupling `znSelfDualBeta N := N / (2π)`.
2. **Exact Single-Plaquette Villain Fourier Self-Duality:**
   `znVillainWeight N β a = √(1 / (2π β)) * ∑_{r : ZMod N} znVillainWeight N (znDualBeta N β) r * znChar N r a`,
   with positivity, reflection symmetry `W_N(β, -a) = W_N(β, a)`, and peak bound `W_N(β, a) ≤ W_N(β, 0)`.
3. **Free-Boundary 4D `ℤ_N` Villain Model on `Λ_L`:**
   - Partition function `znFreeZ L N β`, Wilson loop `znWilsonLoop L N J A`, and expectation
     `znFreeWilsonExpect L N β J` with exact local `ℤ_N` gauge invariance.
   - Exact dual `ZMod N` coclosed-surface expansion (`znFreeZ_eq_dual_zmod`,
     `znFreeWilsonExpect_eq_dual_zmod`) at dual coupling `znDualBeta N β`.
   - Exact dual integer `m ∈ ℤ^{C²}` Gaussian expansion (`znFreeWilsonExpectRe_eq_dual_int`) with
     mod-`N` Gauss law `d₁* m ≡ -J (mod N)`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Embedding `ZMod N →+ U1`, Characters, and Exact Dual Coupling `β*_N` -/

section SinglePlaquette

/-- Canonical real angle `2π a.val / N` representing `a ∈ ZMod N`. -/
def znAngle (N : ℕ) (a : ZMod N) : ℝ :=
  2 * Real.pi * (a.val : ℝ) / (N : ℝ)

/-- Group homomorphism `ZMod N →+ U1`, sending `a ↦ (2π a.val / N mod 2π)`. -/
def znToU1 (N : ℕ) [NeZero N] : ZMod N →+ U1 where
  toFun a := (znAngle N a : U1)
  map_zero' := by simp [znAngle]
  map_add' a b := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    change ((znAngle N (a + b) : ℝ) : U1) = ((znAngle N a + znAngle N b : ℝ) : U1)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨-(((a.val + b.val) / N : ℕ) : ℤ), ?_⟩
    change (-(((a.val + b.val) / N : ℕ) : ℤ)) • (2 * Real.pi : ℝ) =
      znAngle N (a + b) - (znAngle N a + znAngle N b)
    have hMod : (a + b).val + N * ((a.val + b.val) / N) = a.val + b.val := by
      rw [ZMod.val_add, add_comm, Nat.div_add_mod]
    have hModR : ((a + b).val : ℝ) + (N : ℝ) * (((a.val + b.val) / N : ℕ) : ℝ) =
        (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hMod
    rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast]; unfold znAngle
    field_simp [hNne]; linarith

lemma znToU1_intCast (N : ℕ) [NeZero N] (k : ℤ) :
    znToU1 N (k : ZMod N) = ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : U1) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change ((znAngle N (k : ZMod N) : ℝ) : U1) = ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : U1)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨-(k / (N : ℤ)), ?_⟩
  change (-(k / (N : ℤ))) • (2 * Real.pi : ℝ) = znAngle N (k : ZMod N) - 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hVal : ((k : ZMod N).val : ℤ) = k % (N : ℤ) := ZMod.val_intCast k
  have hSub : (k : ℝ) - ((k : ZMod N).val : ℝ) = (N : ℝ) * ((k / (N : ℤ) : ℤ) : ℝ) := by
    have hZ : k - ((k : ZMod N).val : ℤ) = (N : ℤ) * (k / (N : ℤ)) := by
      rw [hVal]; linarith [Int.mul_ediv_add_emod k (N : ℤ)]
    exact_mod_cast hZ
  rw [zsmul_eq_mul]; unfold znAngle; field_simp [hNne]; push_cast; linarith

lemma nsmul_znToU1 (N : ℕ) [NeZero N] (a : ZMod N) : N • znToU1 N a = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- Character `χ_r(a) = exp(2π i r a / N)` on `ZMod N`. -/
def znChar (N : ℕ) [NeZero N] (r a : ZMod N) : ℂ :=
  u1Char (r.val : ℤ) (znToU1 N a)

lemma u1Char_znToU1 (N : ℕ) [NeZero N] (m : ℤ) (a : ZMod N) :
    u1Char m (znToU1 N a) = znChar N (m : ZMod N) a := by
  unfold znChar
  have hVal : ((m : ZMod N).val : ℤ) = m % (N : ℤ) := ZMod.val_intCast m
  have hDiv : m = (N : ℤ) * (m / (N : ℤ)) + ((m : ZMod N).val : ℤ) := by
    rw [hVal]; exact (Int.mul_ediv_add_emod m (N : ℤ)).symm
  conv_lhs => rw [hDiv]
  rw [u1Char_add_charge, mul_comm (N : ℤ), ← u1Char_zsmul, natCast_zsmul, nsmul_znToU1,
    show u1Char (m / (N : ℤ)) 0 = 1 by rw [← QuotientAddGroup.mk_zero, u1Char_coe]; simp, one_mul]

lemma znChar_coe (N : ℕ) [NeZero N] (r a : ZMod N) :
    znChar N r a = Complex.exp (Complex.I * (r.val : ℂ) * (2 * Real.pi * (a.val : ℂ) / (N : ℂ))) := by
  change u1Char (r.val : ℤ) ((znAngle N a : ℝ) : U1) = _
  rw [u1Char_coe]; unfold znAngle; push_cast; rfl

lemma znChar_comm (N : ℕ) [NeZero N] (r a : ZMod N) : znChar N r a = znChar N a r := by
  rw [znChar_coe, znChar_coe]; congr 1; ring

lemma znChar_add_right (N : ℕ) [NeZero N] (r a b : ZMod N) :
    znChar N r (a + b) = znChar N r a * znChar N r b := by
  unfold znChar; rw [map_add, u1Char_add]

lemma znChar_add_left (N : ℕ) [NeZero N] (r s a : ZMod N) :
    znChar N (r + s) a = znChar N r a * znChar N s a := by
  rw [znChar_comm N (r + s) a, znChar_add_right, znChar_comm N a r, znChar_comm N a s]

lemma znChar_zero_left (N : ℕ) [NeZero N] (a : ZMod N) : znChar N 0 a = 1 := by
  unfold znChar; simp

lemma znChar_zero_right (N : ℕ) [NeZero N] (r : ZMod N) : znChar N r 0 = 1 := by
  rw [znChar_comm, znChar_zero_left]

lemma znChar_neg_right (N : ℕ) [NeZero N] (r a : ZMod N) :
    znChar N r (-a) = star (znChar N r a) := by
  unfold znChar; rw [map_neg, u1Char_neg, star_u1Char]

lemma znChar_mul_left (N : ℕ) [NeZero N] (r s a : ZMod N) :
    znChar N (r * s) a = znChar N r (s * a) := by
  have h1 : znChar N (r * s) a = u1Char ((r.val : ℤ) * (s.val : ℤ)) (znToU1 N a) := by
    rw [u1Char_znToU1]; simp
  have h2 : znChar N r (s * a) = u1Char ((r.val : ℤ) * (s.val : ℤ)) (znToU1 N a) := by
    unfold znChar
    have hsa : znToU1 N (s * a) = (s.val : ℤ) • znToU1 N a := by
      rw [natCast_zsmul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hsa, u1Char_zsmul]
  rw [h1, h2]

lemma norm_znChar (N : ℕ) [NeZero N] (r a : ZMod N) : ‖znChar N r a‖ = 1 :=
  norm_u1Char _ _

lemma znChar_one_ne_one (N : ℕ) [NeZero N] {r : ZMod N} (hr : r ≠ 0) :
    znChar N r 1 ≠ 1 := by
  intro hEq
  rw [znChar_coe] at hEq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hrpos : 0 < r.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hr)
  have hrlt : r.val < N := r.val_lt
  have hNne1 : N ≠ 1 := by omega
  have h1val : (1 : ZMod N).val = 1 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact ZMod.val_one N
  rw [h1val, Nat.cast_one, mul_one] at hEq
  have hArg : Complex.I * (r.val : ℂ) * (2 * Real.pi / (N : ℂ)) =
      (((2 * Real.pi * (r.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hArg, Complex.exp_eq_one_iff] at hEq
  rcases hEq with ⟨k, hk⟩
  have hk' : (2 * Real.pi * (r.val : ℝ) / (N : ℝ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have hk2 : (((2 * Real.pi * (r.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk2
  have hkEq : (r.val : ℝ) / (N : ℝ) = (k : ℝ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hNpos.ne'] at hk' ⊢; linarith
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rw [← hkEq]; positivity)
  have hk1 : k < 1 := by
    exact_mod_cast (show (k : ℝ) < 1 by rw [← hkEq, div_lt_one hNpos]; exact_mod_cast hrlt)
  omega

/-- Exact character orthogonality on `ZMod N`: `∑_a χ_r(a) = N` if `r = 0`, else `0`. -/
theorem sum_znChar (N : ℕ) [NeZero N] (r : ZMod N) :
    ∑ a : ZMod N, znChar N r a = if r = 0 then (N : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [znChar_zero_left]
  · rw [if_neg hr]
    have hShift : znChar N r 1 * ∑ a : ZMod N, znChar N r a = ∑ a : ZMod N, znChar N r a := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod N)) _ _ fun a => ?_
      change znChar N r 1 * znChar N r a = znChar N r (1 + a)
      rw [znChar_add_right]
    have hSub : (znChar N r 1 - 1) * ∑ a : ZMod N, znChar N r a = 0 := by
      linear_combination hShift
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (znChar_one_ne_one N hr))

/-- Exact dual coupling `β*_N := N² / (4π² β)` and self-dual coupling `β_sd(N) := N / (2π)`. -/
def znDualBeta (N : ℕ) (β : ℝ) : ℝ := (N : ℝ) ^ 2 / (4 * Real.pi ^ 2 * β)
def znSelfDualBeta (N : ℕ) : ℝ := (N : ℝ) / (2 * Real.pi)
lemma znDualBeta_pos {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) : 0 < znDualBeta N β := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold znDualBeta; positivity
lemma znSelfDualBeta_pos {N : ℕ} [NeZero N] : 0 < znSelfDualBeta N := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold znSelfDualBeta; positivity
lemma znDualBeta_involutive {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) : znDualBeta N (znDualBeta N β) = β := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold znDualBeta; field_simp [hN, Real.pi_ne_zero, hβ.ne']
lemma znDualBeta_selfDual (N : ℕ) [NeZero N] : znDualBeta N (znSelfDualBeta N) = znSelfDualBeta N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold znDualBeta znSelfDualBeta; field_simp [hN, Real.pi_ne_zero]; ring
lemma znDualBeta_antitone {N : ℕ} [NeZero N] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znDualBeta N β₂ ≤ znDualBeta N β₁ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold znDualBeta; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hLe (by positivity))
lemma znDualBeta_strictAnti {N : ℕ} [NeZero N] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLt : β₁ < β₂) :
    znDualBeta N β₂ < znDualBeta N β₁ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold znDualBeta; exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left hLt (by positivity))

/-- 4D `ℤ_N` Villain plaquette Boltzmann weight `W_N(β, a) = ∑_{n ∈ ℤ} exp(-(β/2)(2π a/N - 2π n)²)`. -/
def znVillainWeight (N : ℕ) [NeZero N] (β : ℝ) (a : ZMod N) : ℝ :=
  villainWeightU1 β (znToU1 N a)

lemma znVillainWeight_pos {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) (a : ZMod N) :
    0 < znVillainWeight N β a :=
  villainWeightU1_pos hβ (znToU1 N a)

lemma znVillainWeight_neg {N : ℕ} [NeZero N] (β : ℝ) (a : ZMod N) :
    znVillainWeight N β (-a) = znVillainWeight N β a := by
  unfold znVillainWeight; rw [map_neg]
  change villainWeightU1 β ((-(znAngle N a) : ℝ) : U1) = villainWeightU1 β (znAngle N a : U1)
  rw [villainWeightU1_coe, villainWeightU1_coe, villainWeight_neg]

private lemma znDualWeight_exp_eq {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) (r : ZMod N) (q : ℤ) :
    -((((r.val : ℤ) - (N : ℤ) * q : ℤ) : ℝ) ^ 2 / (2 * β)) =
      -(znDualBeta N β / 2) * (znAngle N r - 2 * Real.pi * (q : ℝ)) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold znDualBeta znAngle; push_cast
  field_simp [hNne, Real.pi_ne_zero, hβ.ne']; ring

/-- **Exact Single-Plaquette `ℤ_N` Villain Fourier Self-Duality (`∀ N ≥ 1`, `∀ β > 0`):**
`W_N(β, a) = √(1 / (2π β)) * ∑_{r : ZMod N} W_N(β*_N, r) * χ_r(a)` where `β*_N = N² / (4π² β)`. -/
theorem znVillainWeight_fourier_self_duality {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) (a : ZMod N) :
    (znVillainWeight N β a : ℂ) =
      (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) *
        ∑ r : ZMod N, (znVillainWeight N (znDualBeta N β) r : ℂ) * znChar N r a := by
  unfold znVillainWeight
  rw [villainWeightU1_poisson_expansion hβ (znToU1 N a)]
  congr 1
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let eqv : ZMod N × ℤ ≃ ℤ :=
    { toFun := fun rq => (rq.1.val : ℤ) - (N : ℤ) * rq.2
      invFun := fun m => ((m : ZMod N), -(m / (N : ℤ)))
      left_inv := fun ⟨r, q⟩ => Prod.ext (by simp) (by
        change -(((r.val : ℤ) - (N : ℤ) * q) / (N : ℤ)) = q
        rw [show (r.val : ℤ) - (N : ℤ) * q = (r.val : ℤ) + (-q) * (N : ℤ) by ring,
          Int.add_mul_ediv_right _ _ (ne_of_gt hNpos),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.val_lt)]
        ring)
      right_inv := fun m => by
        change ((m : ZMod N).val : ℤ) - (N : ℤ) * -(m / (N : ℤ)) = m
        rw [ZMod.val_intCast]; linarith [Int.mul_ediv_add_emod m (N : ℤ)] }
  have hSumM : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (znToU1 N a)) :=
    Summable.of_norm_bounded (summable_exp_neg_sq_div hβ) fun m => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
  rw [← eqv.tsum_eq]
  have hSumProd : Summable (fun rq : ZMod N × ℤ =>
      (Real.exp (-(((eqv rq : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char (eqv rq) (znToU1 N a)) :=
    hSumM.comp_injective eqv.injective
  rw [hSumProd.tsum_prod' (fun r => hSumProd.comp_injective (Prod.mk_right_injective r)), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hCharEq : ∀ q : ℤ, u1Char (eqv (r, q)) (znToU1 N a) = znChar N r a := fun q => by
    rw [u1Char_znToU1]; dsimp only [eqv]; simp
  simp_rw [hCharEq, tsum_mul_right]
  congr 1
  change (∑' q : ℤ, (Real.exp (-((((r.val : ℤ) - (N : ℤ) * q : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ)) =
    (villainWeightU1 (znDualBeta N β) (znToU1 N r) : ℂ)
  rw [show villainWeightU1 (znDualBeta N β) (znToU1 N r) =
      villainWeight (znDualBeta N β) (znAngle N r) from villainWeightU1_coe _ _,
    villainWeight, Complex.ofReal_tsum]
  exact tsum_congr fun q => by rw [znDualWeight_exp_eq hβ r q]

/-- Peak inequality `W_N(β, a) ≤ W_N(β, 0)` for every `N ≥ 1`, `β > 0`, and `a : ZMod N`. -/
theorem znVillainWeight_le_zero {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) (a : ZMod N) :
    znVillainWeight N β a ≤ znVillainWeight N β 0 := by
  have hNpos : 0 < Real.sqrt (1 / (2 * Real.pi * β)) := Real.sqrt_pos.mpr (by positivity)
  have h1 := congrArg Complex.re (znVillainWeight_fourier_self_duality (N := N) hβ a)
  have h0 := congrArg Complex.re (znVillainWeight_fourier_self_duality (N := N) hβ 0)
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, znChar_zero_right, mul_one] at h1 h0
  rw [h1, h0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hNpos.le
  have hReLe : (znChar N r a).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm_znChar N r a)
  have hWpos : 0 ≤ znVillainWeight N (znDualBeta N β) r := (znVillainWeight_pos (znDualBeta_pos hβ) r).le
  nlinarith

end SinglePlaquette

/-! ### 2. Free-Boundary 4D `ℤ_N` Villain Gauge Theory on `Λ_L` & Exact Dual Expansions -/

section FreeBoxModel

/-- Free-boundary `ℤ_N` gauge link configuration on `Λ_L`. -/
abbrev ZNBoxConfig (L : Fin 4 → ℕ) (N : ℕ) := BCochain (ZMod N) L 1

/-- Local `ℤ_N` gauge transformation `A ↦ A + d₀ χ` on `Λ_L`. -/
def znGaugeAct (L : Fin 4 → ℕ) (N : ℕ) (χ : BCochain (ZMod N) L 0) (A : ZNBoxConfig L N) :
    ZNBoxConfig L N :=
  A + bd (ZMod N) L 0 χ

/-- Free-boundary `ℤ_N` Villain Boltzmann weight on `Λ_L`. -/
def znFreeWeight (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) (A : ZNBoxConfig L N) : ℝ :=
  ∏ p : BoxCell L 2, znVillainWeight N β (bd (ZMod N) L 1 A p)

lemma znFreeWeight_pos (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (A : ZNBoxConfig L N) : 0 < znFreeWeight L N β A :=
  Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _

theorem znFreeWeight_gaugeAct (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (χ : BCochain (ZMod N) L 0) (A : ZNBoxConfig L N) :
    znFreeWeight L N β (znGaugeAct L N χ A) = znFreeWeight L N β A := by
  unfold znFreeWeight znGaugeAct; rw [map_add, bd_comp_bd, add_zero]

/-- Normalized free-boundary `ℤ_N` Villain partition function on `Λ_L`. -/
def znFreeZ (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) * ∑ A : ZNBoxConfig L N, znFreeWeight L N β A

lemma znFreeZ_pos (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    0 < znFreeZ L N β := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact mul_pos (by positivity) (Finset.sum_pos (fun A _ => znFreeWeight_pos L N hβ A) ⟨0, Finset.mem_univ _⟩)

/-- `ℤ_N` Wilson-loop observable `W_J(A) = ∏_e χ_{J(e)}(A(e))` for a `ZMod N` 1-current `J`. -/
def znWilsonLoop (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (J : BCochain (ZMod N) L 1)
    (A : ZNBoxConfig L N) : ℂ :=
  ∏ e : BoxCell L 1, znChar N (J e) (A e)

lemma znChar_bDot_pairing (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {k : ℕ}
    (α β : BCochain (ZMod N) L k) :
    ∏ c : BoxCell L k, znChar N (α c) (β c) = znChar N 1 (bDot (ZMod N) α β) := by
  unfold bDot
  have h1 : ∀ c : BoxCell L k, znChar N (α c) (β c) = znChar N 1 (α c * β c) := fun c => by
    rw [← znChar_mul_left, one_mul]
  simp_rw [h1]
  induction (Finset.univ : Finset (BoxCell L k)) using Finset.induction_on with
  | empty => simp [znChar_zero_right]
  | @insert c s hc ih => rw [Finset.prod_insert hc, Finset.sum_insert hc, znChar_add_right, ih]

/-- Exact `ℤ_N` character-pairing duality on `Λ_L`:
`∏_p χ_{r_p}((d₁ A)_p) = ∏_e χ_{(d₁* r)_e}(A_e)`. -/
theorem znPlaq_char_pairing (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (r : BCochain (ZMod N) L 2) (A : ZNBoxConfig L N) :
    ∏ p : BoxCell L 2, znChar N (r p) (bd (ZMod N) L 1 A p) =
      ∏ e : BoxCell L 1, znChar N (bdAdj (ZMod N) L 1 r e) (A e) := by
  rw [znChar_bDot_pairing, znChar_bDot_pairing, bDot_comm (ZMod N) r (bd (ZMod N) L 1 A),
    bDot_bd_eq_bdAdj, bDot_comm (ZMod N) A (bdAdj (ZMod N) L 1 r)]

/-- Exact local `ℤ_N` gauge invariance of `znWilsonLoop` for every conserved current `d₀* J = 0`. -/
theorem znWilsonLoop_gaugeAct (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {J : BCochain (ZMod N) L 1} (hJ : bdAdj (ZMod N) L 0 J = 0)
    (χ : BCochain (ZMod N) L 0) (A : ZNBoxConfig L N) :
    znWilsonLoop L N J (znGaugeAct L N χ A) = znWilsonLoop L N J A := by
  unfold znWilsonLoop znGaugeAct
  rw [znChar_bDot_pairing, znChar_bDot_pairing, bDot_add_right,
    bDot_comm (ZMod N) J (bd (ZMod N) L 0 χ), bDot_bd_eq_bdAdj, hJ]
  have h0 : bDot (ZMod N) χ (0 : BCochain (ZMod N) L 0) = 0 := by unfold bDot; simp
  rw [h0, add_zero]

/-- Free-boundary `ℤ_N` Wilson-loop expectation `⟨W_J⟩_{Λ_L, free, β}` (complex-valued). -/
def znFreeWilsonExpect (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (J : BCochain (ZMod N) L 1) : ℂ :=
  ((((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) : ℝ) : ℂ) *
    (∑ A : ZNBoxConfig L N, znWilsonLoop L N J A * (znFreeWeight L N β A : ℂ)) /
    (znFreeZ L N β : ℂ)

/-- Real part of the free-boundary `ℤ_N` Wilson-loop expectation. -/
def znFreeWilsonExpectRe (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (J : BCochain (ZMod N) L 1) : ℝ :=
  (znFreeWilsonExpect L N β J).re

/-- Exact Gauss-law projection on `ZNBoxConfig L N`. -/
lemma sum_znWilson_mul_plaqChar (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (J : BCochain (ZMod N) L 1) (r : BCochain (ZMod N) L 2) :
    (((N : ℂ)⁻¹) ^ Fintype.card (BoxCell L 1)) *
      ∑ A : ZNBoxConfig L N, znWilsonLoop L N J A * ∏ p : BoxCell L 2, znChar N (r p) (bd (ZMod N) L 1 A p) =
      if bdAdj (ZMod N) L 1 r = -J then 1 else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hComb : ∀ A : ZNBoxConfig L N,
      znWilsonLoop L N J A * ∏ p : BoxCell L 2, znChar N (r p) (bd (ZMod N) L 1 A p) =
        ∏ e : BoxCell L 1, znChar N (J e + bdAdj (ZMod N) L 1 r e) (A e) := fun A => by
    rw [znPlaq_char_pairing, znWilsonLoop, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => (znChar_add_left N (J e) (bdAdj (ZMod N) L 1 r e) (A e)).symm
  simp_rw [hComb]
  rw [← Fintype.prod_sum (fun (e : BoxCell L 1) (a : ZMod N) => znChar N (J e + bdAdj (ZMod N) L 1 r e) a)]
  simp_rw [sum_znChar]
  by_cases h : bdAdj (ZMod N) L 1 r = -J
  · rw [if_pos h]
    have hProd : (∏ e : BoxCell L 1, if J e + bdAdj (ZMod N) L 1 r e = 0 then (N : ℂ) else 0) =
        (N : ℂ) ^ Fintype.card (BoxCell L 1) := by
      have hEach : ∀ e : BoxCell L 1, (if J e + bdAdj (ZMod N) L 1 r e = 0 then (N : ℂ) else 0) = (N : ℂ) := fun e => by
        rw [congrFun h e, Pi.neg_apply, add_neg_cancel, if_pos rfl]
      simp [hEach]
    rw [hProd, ← mul_pow, inv_mul_cancel₀ hNne, one_pow]
  · rw [if_neg h]
    obtain ⟨e, he⟩ : ∃ e : BoxCell L 1, J e + bdAdj (ZMod N) L 1 r e ≠ 0 := by
      by_contra h0; push Not at h0
      exact h (funext fun e => eq_neg_of_add_eq_zero_right (h0 e))
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he), mul_zero]

/-- Exact dual `ZMod N` numerator expansion for `znFreeWilsonExpect` at dual coupling `znDualBeta N β`. -/
theorem znFreeWilsonNum_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : BCochain (ZMod N) L 1) :
    ((((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) : ℝ) : ℂ) *
      ∑ A : ZNBoxConfig L N, znWilsonLoop L N J A * (znFreeWeight L N β A : ℂ) =
      (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = -J),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p) : ℝ) : ℂ) := by
  have hPt : ∀ A : ZNBoxConfig L N,
      (znFreeWeight L N β A : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (BoxCell L 2) *
          ∑ r : BCochain (ZMod N) L 2,
            ((∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p) : ℝ) : ℂ) *
              ∏ p : BoxCell L 2, znChar N (r p) (bd (ZMod N) L 1 A p) := fun A => by
    unfold znFreeWeight; rw [Complex.ofReal_prod]
    simp_rw [znVillainWeight_fourier_self_duality hβ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  simp_rw [hPt, mul_left_comm (znWilsonLoop L N J _), ← Finset.mul_sum]
  rw [mul_left_comm]; push_cast; congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hInner : ∀ r : BCochain (ZMod N) L 2,
      ∑ A : ZNBoxConfig L N, ((N : ℂ)⁻¹) ^ Fintype.card (BoxCell L 1) *
        (znWilsonLoop L N J A *
          ((∏ p : BoxCell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) *
            ∏ p : BoxCell L 2, znChar N (r p) (bd (ZMod N) L 1 A p))) =
      (∏ p : BoxCell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) *
        if bdAdj (ZMod N) L 1 r = -J then 1 else 0 := fun r => by
    rw [← sum_znWilson_mul_plaqChar L N J r, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  simp_rw [hInner, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- **Exact Dual `ZMod N` Coclosed-Surface Partition Function (`∀ N ≥ 1`, `∀ β > 0`):**
`znFreeZ L N β = √(1 / (2π β))^{|C²|} * ∑_{d₁* r = 0} ∏_p W_N(β*_N, r_p)`. -/
theorem znFreeZ_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    znFreeZ L N β =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        ∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p) := by
  have h := znFreeWilsonNum_eq_dual_zmod L N hβ 0
  have hW : ∀ A : ZNBoxConfig L N, znWilsonLoop L N 0 A = 1 := fun A => by
    unfold znWilsonLoop; simp [znChar_zero_left]
  simp only [hW, one_mul, neg_zero] at h
  have hL : (znFreeZ L N β : ℂ) = ((((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) : ℝ) : ℂ) *
      ∑ A : ZNBoxConfig L N, (znFreeWeight L N β A : ℂ) := by
    unfold znFreeZ; push_cast; rfl
  rw [← hL] at h; exact Complex.ofReal_injective h

/-- **Exact Dual `ZMod N` Wilson-Loop Ratio (`∀ N ≥ 1`, `∀ β > 0`):**
`znFreeWilsonExpect L N β J` is real, nonnegative, and equals the ratio of dual `ZMod N` sums
over `d₁* r = -J` and `d₁* r = 0` at `β*_N = N² / (4π² β)`. -/
theorem znFreeWilsonExpect_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpect L N β J =
      (((∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = -J),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) /
        (∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) : ℝ) : ℂ) := by
  unfold znFreeWilsonExpect
  rw [znFreeWilsonNum_eq_dual_zmod L N hβ J, znFreeZ_eq_dual_zmod L N hβ,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div]
  have hPre : (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne')
  exact mul_div_mul_left _ _ hPre

theorem znFreeWilsonExpectRe_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpectRe L N β J =
      (∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = -J),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) /
        (∑ r ∈ (Finset.univ : Finset (BCochain (ZMod N) L 2)).filter (fun r => bdAdj (ZMod N) L 1 r = 0),
          ∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) := by
  unfold znFreeWilsonExpectRe; rw [znFreeWilsonExpect_eq_dual_zmod L N hβ J, Complex.ofReal_re]

lemma znFreeWilsonExpectRe_le_one (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpectRe L N β J ≤ 1 := by
  have hZpos : 0 < znFreeZ L N β := znFreeZ_pos L N hβ
  have hRe : znFreeWilsonExpectRe L N β J =
      (((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
        ∑ A : ZNBoxConfig L N, (znWilsonLoop L N J A).re * znFreeWeight L N β A) / znFreeZ L N β := by
    unfold znFreeWilsonExpectRe znFreeWilsonExpect
    rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun A _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hRe, div_le_one hZpos]; unfold znFreeZ
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
  have hNorm : ‖znWilsonLoop L N J A‖ = 1 := by
    unfold znWilsonLoop; rw [norm_prod]; exact Finset.prod_eq_one fun _ _ => norm_znChar N _ _
  have hLe1 : (znWilsonLoop L N J A).re ≤ 1 := (Complex.re_le_norm _).trans_eq hNorm
  nlinarith [znFreeWeight_pos L N hβ A]

/-- Reduce an integer `k`-cochain modulo `N`. -/
def intToZModCochain (N : ℕ) {L : Fin 4 → ℕ} {k : ℕ} (m : BCochain ℤ L k) : BCochain (ZMod N) L k :=
  fun c => (m c : ZMod N)

lemma bdAdj_intToZModCochain (N : ℕ) (L : Fin 4 → ℕ) (k : ℕ) (m : BCochain ℤ L (k + 1)) :
    bdAdj (ZMod N) L k (intToZModCochain N m) = intToZModCochain N (bdAdj ℤ L k m) := by
  ext c; simp only [bdAdj, intToZModCochain, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring

private lemma tsum_subtype_filter_finset {α β : Type*} [DecidableEq β]
    (w : α → ℝ) (g : α → β) (S : Finset β) (hSum : Summable w) (hw0 : ∀ a, 0 ≤ w a) :
    (∑ b ∈ S, ∑' a : { a : α // g a = b }, w a.1) = ∑' a : { a : α // g a ∈ S }, w a.1 := by
  have hInd : ∀ (P : α → Prop) [DecidablePred P],
      (∑' a : { a : α // P a }, w a.1) = ∑' a : α, if P a then w a else 0 := fun P _ => by
    change ∑' a : ↑{ x : α | P x }, w a.1 = _
    rw [tsum_subtype { x : α | P x } w]; exact tsum_congr fun a => by simp [Set.indicator]
  rw [hInd (fun a => g a ∈ S)]
  have hF : ∀ b : β, (∑' a : { a : α // g a = b }, w a.1) = ∑' a : α, if g a = b then w a else 0 :=
    fun b => hInd (fun a => g a = b)
  simp_rw [hF]
  rw [← Summable.tsum_finsetSum (s := S) (f := fun b a => if g a = b then w a else 0) fun b _ =>
    hSum.of_norm_bounded (f := fun a => if g a = b then w a else 0) fun a => by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hw0 a), hw0 a]]
  refine tsum_congr fun a => ?_
  by_cases ha : g a ∈ S
  · rw [if_pos ha, Finset.sum_eq_single (g a) (fun b _ hne => if_neg hne.symm) (fun h => absurd ha h), if_pos rfl]
  · rw [if_neg ha]; exact Finset.sum_eq_zero fun b hb => if_neg fun h : g a = b => ha (by rwa [h])

/-- **Exact Dual Integer Gaussian Expansion (`∀ N ≥ 1`, `∀ β > 0`):**
rewrites `znFreeWilsonExpectRe L N β J` as a ratio of `exp(-‖m‖₂² / (2β))` sums over integer
2-cochains `m ∈ ℤ^{C²}` obeying the mod-`N` Gauss law `d₁* m ≡ -J (mod N)` over `d₁* m ≡ 0 (mod N)`. -/
theorem znFreeWilsonExpectRe_eq_dual_int (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpectRe L N β J =
      (∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) /
        (∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) := by
  rw [znFreeWilsonExpectRe_eq_dual_zmod L N hβ J]
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hSumW := summable_dual_m_weight L hβ
  have hFiber : ∀ r : BCochain (ZMod N) L 2,
      (∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) =
        ∑' m : { m : BCochain ℤ L 2 // intToZModCochain N m = r },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) := fun r => by
    have hSingle : ∀ p : BoxCell L 2,
        znVillainWeight N (znDualBeta N β) (r p) =
          ∑' q : ℤ, Real.exp (-(((((r p).val : ℤ) - (N : ℤ) * q : ℤ) : ℝ) ^ 2 / (2 * β))) := fun p => by
      unfold znVillainWeight
      rw [show villainWeightU1 (znDualBeta N β) (znToU1 N (r p)) =
          villainWeight (znDualBeta N β) (znAngle N (r p)) from villainWeightU1_coe _ _, villainWeight]
      exact tsum_congr fun q => by rw [← znDualWeight_exp_eq (N := N) hβ (r p) q]
    have hSumSingle : ∀ p : BoxCell L 2,
        Summable (fun q : ℤ => ‖(Real.exp (-(((((r p).val : ℤ) - (N : ℤ) * q : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ)‖) := fun p => by
      refine (summable_villainWeight (znDualBeta_pos (N := N) hβ) (znAngle N (r p))).congr fun q => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← znDualWeight_exp_eq (N := N) hβ (r p) q]
    have hProdC := (prod_tsum_eq_tsum_pi_int (fun (p : BoxCell L 2) (q : ℤ) =>
      (Real.exp (-(((((r p).val : ℤ) - (N : ℤ) * q : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ)) hSumSingle).2
    have hProdR : (∏ p : BoxCell L 2, znVillainWeight N (znDualBeta N β) (r p)) =
        ∑' q : BoxCell L 2 → ℤ,
          ∏ p : BoxCell L 2, Real.exp (-(((((r p).val : ℤ) - (N : ℤ) * q p : ℤ) : ℝ) ^ 2 / (2 * β))) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_prod, Complex.ofReal_tsum]
      simp_rw [hSingle, Complex.ofReal_tsum]
      rw [hProdC]; exact tsum_congr fun q => (Complex.ofReal_prod _ _).symm
    let eqv : (BoxCell L 2 → ℤ) ≃ { m : BCochain ℤ L 2 // intToZModCochain N m = r } :=
      { toFun := fun q => ⟨fun p => ((r p).val : ℤ) - (N : ℤ) * q p, by ext p; simp [intToZModCochain]⟩
        invFun := fun m p => -(m.1 p / (N : ℤ))
        left_inv := fun q => funext fun p => by
          change -((((r p).val : ℤ) - (N : ℤ) * q p) / (N : ℤ)) = q p
          rw [show ((r p).val : ℤ) - (N : ℤ) * q p = ((r p).val : ℤ) + (-q p) * (N : ℤ) by ring,
            Int.add_mul_ediv_right _ _ (ne_of_gt hNpos),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r p).val_lt)]
          ring
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (funext fun p => by
          change ((r p).val : ℤ) - (N : ℤ) * -(m p / (N : ℤ)) = m p
          have hp : (m p : ZMod N) = r p := congrFun hm p
          rw [← hp, ZMod.val_intCast]; linarith [Int.mul_ediv_add_emod (m p) (N : ℤ)]) }
    rw [hProdR, ← eqv.tsum_eq]
    refine tsum_congr fun q => ?_
    rw [← Real.exp_sum]; congr 1; unfold bDot
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      change -(((((r p).val : ℤ) - (N : ℤ) * q p : ℤ) : ℝ) ^ 2 / (2 * β)) =
        -((((((r p).val : ℤ) - (N : ℤ) * q p) * (((r p).val : ℤ) - (N : ℤ) * q p) : ℤ) : ℝ) / (2 * β))
      push_cast; ring
  simp_rw [hFiber]
  rw [tsum_subtype_filter_finset _ (intToZModCochain N) _ hSumW (fun _ => (Real.exp_pos _).le),
    tsum_subtype_filter_finset _ (intToZModCochain N) _ hSumW (fun _ => (Real.exp_pos _).le)]
  congr 1
  · exact (Equiv.subtypeEquivRight fun m => by simp).tsum_eq
      (fun m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J } =>
        Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))))
  · exact (Equiv.subtypeEquivRight fun m => by simp).tsum_eq
      (fun m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 } =>
        Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))))

end FreeBoxModel

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
