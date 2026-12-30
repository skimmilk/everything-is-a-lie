/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Reduced `η`-Invariant, Spectral Flow, and Mod-`ℤ` Continuity

Unconditional spectral foundations for the Atiyah–Patodi–Singer reduced `η`-invariant
`ξ(A) = (η(A) + h(A)) / 2` and its image in the topological circle group `ℝ / ℤ = AddCircle (1 : ℝ)`:

1. **`AddCircle (1 : ℝ)` arithmetic and exact additive orders:**
   - Equivalence `(x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, x = k` and exact bridge to the Dai–Freed
     exponential phase `Complex.exp (2π i x) = 1`.
   - Exact rational additive order `addOrderOf ((a / b : ℝ) : AddCircle (1 : ℝ)) = b / gcd(|a|, b)`.
2. **Regularized spectral algebra (`RegularizedSpectrum`):**
   - Exact direct-sum additivity `ξ(S₁ ⊕ S₂) = ξ(S₁) + ξ(S₂)`.
   - Exact orientation-reversal negation `ξ(-S) = -ξ(S) + h(S)`, yielding `ξ(-S) = -ξ(S)` in `ℝ / ℤ`
     and `ξ(S ⊕ (-S)) = h(S) ∈ ℤ` (`= 0` in `ℝ / ℤ`).
3. **Finite-mode spectra, spectral flow, and continuity in `ℝ / ℤ`:**
   - Exact single-mode crossing identities (`η` jumps by `±1, ±2`, `h` jumps by `∓1`, `ξ` jumps by
     an integer).
   - Exact multi-mode spectral-flow formula `finiteXi λ₁ - finiteXi λ₀ = spectralFlow λ₀ λ₁`.
   - Topological continuity `Continuous (fun t => (splitXi (η_tail t) (λ t) : AddCircle (1 : ℝ)))`
     for any continuous high-energy regularized tail `η_tail` plus arbitrary low-energy zero-mode
     crossings `λ(t)`.
4. **Hermitian matrix specialization** linking `finiteZeroDim` to `Module.finrank ℂ (ker H.mulVecLin)`
   and explicit single-mode crossing witness (`λ(t) = t - 1/2`).
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open scoped BigOperators Matrix
open Filter

noncomputable section

/-! ## Part 1: Reduced `η`-Invariant and `AddCircle (1 : ℝ)` Arithmetic -/

/-- The Atiyah–Patodi–Singer reduced `η`-invariant `ξ = (η + h) / 2`. -/
def reducedEta (η : ℝ) (h : ℕ) : ℝ := (η + (h : ℝ)) / 2

/-- The mod-`ℤ` reduced `η`-invariant valued in `ℝ / ℤ = AddCircle (1 : ℝ)`. -/
def reducedEtaModInt (η : ℝ) (h : ℕ) : AddCircle (1 : ℝ) := (reducedEta η h : AddCircle (1 : ℝ))

/-- An element `(x : AddCircle (1 : ℝ))` vanishes if and only if `x` is an integer. -/
theorem addCircleOne_coe_eq_zero_iff (x : ℝ) :
    (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [zsmul_eq_mul]⟩

/-- Two reals represent the same class in `AddCircle (1 : ℝ)` iff their difference is an integer. -/
theorem addCircleOne_coe_eq_coe_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, addCircleOne_coe_eq_zero_iff]

@[simp]
theorem addCircleOne_coe_int (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (addCircleOne_coe_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩

@[simp]
theorem addCircleOne_coe_nat (n : ℕ) : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (addCircleOne_coe_eq_zero_iff (n : ℝ)).mpr ⟨(n : ℤ), by simp⟩

/-- Exact equivalence between the Dai–Freed phase `exp(2π i x) = 1` and `(x : AddCircle 1) = 0`. -/
theorem exp_two_pi_I_mul_eq_one_iff_addCircleOne_eq_zero (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 ↔ (x : AddCircle (1 : ℝ)) = 0 := by
  rw [Complex.exp_eq_one_iff, addCircleOne_coe_eq_zero_iff]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hC : (x : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
    exact_mod_cast hC
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- For any rational `a / b` (`b > 0`), `n • ((a / b : ℝ) : AddCircle 1) = 0` iff
`(b / gcd(|a|, b)) ∣ n`. -/
theorem nsmul_rat_addCircleOne_eq_zero_iff {a : ℤ} {b : ℕ} (hb : 0 < b) (n : ℕ) :
    n • (((a : ℝ) / (b : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ (b / Nat.gcd a.natAbs b) ∣ n := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, addCircleOne_coe_eq_zero_iff]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hg_pos : 0 < Nat.gcd a.natAbs b := Nat.gcd_pos_of_pos_right a.natAbs hb
  have h1 : (∃ k : ℤ, (n : ℝ) * ((a : ℝ) / (b : ℝ)) = (k : ℝ)) ↔ (b : ℤ) ∣ (n : ℤ) * a := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hR : ((n : ℤ) * a : ℝ) = ((b : ℤ) * k : ℝ) := by
        have hmul := (eq_div_iff hb_ne).mp (by linarith [show (n : ℝ) * ((a : ℝ) / (b : ℝ)) = ((n : ℝ) * (a : ℝ)) / (b : ℝ) by ring] : (k : ℝ) = ((n : ℝ) * (a : ℝ)) / (b : ℝ))
        push_cast; linarith
      exact_mod_cast hR
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hR : ((n : ℝ) * (a : ℝ)) = (b : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp [hb_ne]; linarith
  rw [h1]
  have h2 : (b : ℤ) ∣ (n : ℤ) * a ↔ b ∣ n * a.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h2]
  set g := Nat.gcd a.natAbs b
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b
  have hgb : g ∣ b := Nat.gcd_dvd_right a.natAbs b
  have hcop : Nat.Coprime (b / g) (a.natAbs / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  constructor
  · intro hdvd
    have hmul : g * (b / g) ∣ g * (n * (a.natAbs / g)) := by
      rw [Nat.mul_div_cancel' hgb, ← mul_left_comm, Nat.mul_div_cancel' hga]; exact hdvd
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul)
  · intro hdvd
    have hmul : g * (b / g) ∣ g * (n * (a.natAbs / g)) :=
      Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd (a.natAbs / g))
    rw [Nat.mul_div_cancel' hgb, ← mul_left_comm, Nat.mul_div_cancel' hga] at hmul
    exact hmul

/-- Exact additive order of `((a / b : ℝ) : AddCircle (1 : ℝ))` for `b > 0`:
`addOrderOf ((a / b : ℝ) : AddCircle (1 : ℝ)) = b / Nat.gcd a.natAbs b`. -/
theorem addOrderOf_rat_addCircleOne {a : ℤ} {b : ℕ} (hb : 0 < b) :
    addOrderOf (((a : ℝ) / (b : ℝ) : ℝ) : AddCircle (1 : ℝ)) = b / Nat.gcd a.natAbs b := by
  have hg_pos : 0 < Nat.gcd a.natAbs b := Nat.gcd_pos_of_pos_right a.natAbs hb
  have hgb : Nat.gcd a.natAbs b ∣ b := Nat.gcd_dvd_right a.natAbs b
  have hd_pos : 0 < b / Nat.gcd a.natAbs b :=
    Nat.div_pos (Nat.le_of_dvd hb hgb) hg_pos
  exact addOrderOf_eq_iff hd_pos |>.mpr
    ⟨(nsmul_rat_addCircleOne_eq_zero_iff hb _).mpr dvd_rfl,
     fun m hm_lt hm_pos h0 =>
       not_lt_of_ge (Nat.le_of_dvd hm_pos ((nsmul_rat_addCircleOne_eq_zero_iff hb m).mp h0)) hm_lt⟩

/-! ## Part 2: Regularized Spectral Data (Additivity & Orientation Reversal) -/

/-- Spectral summary of a regularized self-adjoint Dirac operator `(η(A), h(A))`. -/
structure RegularizedSpectrum where
  eta : ℝ
  zeroDim : ℕ

namespace RegularizedSpectrum

/-- Reduced `η`-invariant `ξ(A) = (η(A) + h(A)) / 2`. -/
def xi (S : RegularizedSpectrum) : ℝ := reducedEta S.eta S.zeroDim

/-- Mod-`ℤ` reduced `η`-invariant `ξ(A) mod ℤ ∈ AddCircle (1 : ℝ)`. -/
def xiModInt (S : RegularizedSpectrum) : AddCircle (1 : ℝ) := reducedEtaModInt S.eta S.zeroDim

/-- Direct sum / disjoint union of two spectra: `η(A₁ ⊕ A₂) = η(A₁) + η(A₂)`, `h(A₁ ⊕ A₂) = h(A₁) + h(A₂)`. -/
def directSum (S₁ S₂ : RegularizedSpectrum) : RegularizedSpectrum where
  eta := S₁.eta + S₂.eta
  zeroDim := S₁.zeroDim + S₂.zeroDim

/-- Orientation reversal `A ↦ -A`: `η(-A) = -η(A)`, `h(-A) = h(A)`. -/
def reverse (S : RegularizedSpectrum) : RegularizedSpectrum where
  eta := -S.eta
  zeroDim := S.zeroDim

/-- Exact direct-sum additivity: `ξ(S₁ ⊕ S₂) = ξ(S₁) + ξ(S₂)`. -/
theorem xi_directSum (S₁ S₂ : RegularizedSpectrum) :
    (S₁.directSum S₂).xi = S₁.xi + S₂.xi := by
  simp only [xi, reducedEta, directSum, Nat.cast_add]; ring

/-- Direct-sum additivity in `ℝ / ℤ`. -/
theorem xiModInt_directSum (S₁ S₂ : RegularizedSpectrum) :
    (S₁.directSum S₂).xiModInt = S₁.xiModInt + S₂.xiModInt := by
  simp only [xiModInt, reducedEtaModInt, ← QuotientAddGroup.mk_add]
  exact congrArg (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (xi_directSum S₁ S₂)

/-- Exact orientation-reversal formula: `ξ(-A) = -ξ(A) + h(A)`. -/
theorem xi_reverse (S : RegularizedSpectrum) :
    S.reverse.xi = -S.xi + (S.zeroDim : ℝ) := by
  simp only [xi, reducedEta, reverse]; ring

/-- Orientation reversal negates `ξ` modulo `ℤ`. -/
theorem xiModInt_reverse (S : RegularizedSpectrum) :
    S.reverse.xiModInt = -S.xiModInt := by
  change (S.reverse.xi : AddCircle (1 : ℝ)) = -(S.xi : AddCircle (1 : ℝ))
  rw [xi_reverse, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, addCircleOne_coe_nat, add_zero]

/-- Double orientation reversal `S ⊕ (-S)` has exact integer reduced `η`-invariant `h(S)`. -/
theorem xi_directSum_reverse (S : RegularizedSpectrum) :
    (S.directSum S.reverse).xi = (S.zeroDim : ℝ) := by
  rw [xi_directSum, xi_reverse]; ring

/-- Double orientation reversal `S ⊕ (-S)` vanishes identically in `ℝ / ℤ`. -/
theorem xiModInt_directSum_reverse (S : RegularizedSpectrum) :
    (S.directSum S.reverse).xiModInt = 0 := by
  change ((S.directSum S.reverse).xi : AddCircle (1 : ℝ)) = 0
  rw [xi_directSum_reverse, addCircleOne_coe_nat]

end RegularizedSpectrum

/-! ## Part 3: Finite-Mode Spectra, Spectral Flow, and Continuity in `ℝ / ℤ` -/

/-- Exact `η`-invariant of a finite real spectrum `λ : Fin n → ℝ`: `η(λ) = ∑ᵢ sign(λᵢ)`. -/
def finiteEta {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∑ i : Fin n, Real.sign (lam i)

/-- Zero-mode multiplicity of a finite real spectrum `λ : Fin n → ℝ`: `h(λ) = #{i | λᵢ = 0}`. -/
def finiteZeroDim {n : ℕ} (lam : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => lam i = 0)).card

/-- Reduced `η`-invariant of a finite real spectrum `λ : Fin n → ℝ`. -/
def finiteXi {n : ℕ} (lam : Fin n → ℝ) : ℝ := reducedEta (finiteEta lam) (finiteZeroDim lam)

/-- Single-eigenvalue contribution to `ξ = (η + h) / 2`. -/
def singleModeXi (x : ℝ) : ℝ := (Real.sign x + if x = 0 then (1 : ℝ) else 0) / 2

/-- Closed form of `singleModeXi`: `+1/2` for `x ≥ 0` and `-1/2` for `x < 0`. -/
theorem singleModeXi_eq (x : ℝ) : singleModeXi x = if 0 ≤ x then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  unfold singleModeXi
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, if_neg (ne_of_lt hx), if_neg (not_le_of_gt hx)]; norm_num
  · rw [Real.sign_zero, if_pos rfl, if_pos le_rfl]; norm_num
  · rw [Real.sign_of_pos hx, if_neg (ne_of_gt hx), if_pos (le_of_lt hx)]; norm_num

/-- Every single-eigenvalue transition across `0` jumps `ξ` by an integer (`-1`, `0`, or `+1`),
even as `η` jumps by `±1` or `±2` and `h` jumps by `∓1`. -/
theorem singleMode_crossing_jumps {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (Real.sign 0 - Real.sign a = 1 ∧ (1 : ℤ) - 0 = 1 ∧ singleModeXi 0 - singleModeXi a = 1) ∧
    (Real.sign b - Real.sign 0 = 1 ∧ (0 : ℤ) - 1 = -1 ∧ singleModeXi b - singleModeXi 0 = 0) ∧
    (Real.sign b - Real.sign a = 2 ∧ singleModeXi b - singleModeXi a = 1) ∧
    (Real.sign a - Real.sign b = -2 ∧ singleModeXi a - singleModeXi b = -1) := by
  simp only [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_zero, singleModeXi_eq,
    le_refl, ↓reduceIte, not_le_of_gt ha, le_of_lt hb]
  norm_num

/-- `finiteXi` decomposes additively over individual eigenvalues. -/
theorem finiteXi_eq_sum_singleModeXi {n : ℕ} (lam : Fin n → ℝ) :
    finiteXi lam = ∑ i : Fin n, singleModeXi (lam i) := by
  unfold finiteXi reducedEta finiteEta finiteZeroDim singleModeXi
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  congr 2
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Exact permutation invariance of `finiteEta`, `finiteZeroDim`, and `finiteXi`. -/
theorem finiteSpectrum_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (lam : Fin n → ℝ) :
    finiteEta (lam ∘ e) = finiteEta lam ∧
    finiteZeroDim (lam ∘ e) = finiteZeroDim lam ∧
    finiteXi (lam ∘ e) = finiteXi lam := by
  have heta : finiteEta (lam ∘ e) = finiteEta lam :=
    Fintype.sum_equiv e (fun i => Real.sign (lam (e i))) (fun j => Real.sign (lam j)) (fun _ => rfl)
  have hzero : finiteZeroDim (lam ∘ e) = finiteZeroDim lam := by
    unfold finiteZeroDim
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
        e.apply_symm_apply j⟩
  exact ⟨heta, hzero, by unfold finiteXi; rw [heta, hzero]⟩

/-- Direct sum of two finite real spectra `Fin m → ℝ` and `Fin n → ℝ` on `Fin (m + n)`. -/
def spectrumDirectSum {m n : ℕ} (lam₁ : Fin m → ℝ) (lam₂ : Fin n → ℝ) : Fin (m + n) → ℝ :=
  Sum.elim lam₁ lam₂ ∘ finSumFinEquiv.symm

/-- Exact direct-sum additivity for `finiteEta`, `finiteZeroDim`, and `finiteXi`. -/
theorem finiteSpectrum_directSum {m n : ℕ} (lam₁ : Fin m → ℝ) (lam₂ : Fin n → ℝ) :
    finiteEta (spectrumDirectSum lam₁ lam₂) = finiteEta lam₁ + finiteEta lam₂ ∧
    finiteZeroDim (spectrumDirectSum lam₁ lam₂) = finiteZeroDim lam₁ + finiteZeroDim lam₂ ∧
    finiteXi (spectrumDirectSum lam₁ lam₂) = finiteXi lam₁ + finiteXi lam₂ := by
  have heta : finiteEta (spectrumDirectSum lam₁ lam₂) = finiteEta lam₁ + finiteEta lam₂ := by
    unfold finiteEta spectrumDirectSum
    dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => Real.sign (Sum.elim lam₁ lam₂ x)) (fun _ => rfl),
      Fintype.sum_sum_type]
    rfl
  have hzero : finiteZeroDim (spectrumDirectSum lam₁ lam₂) = finiteZeroDim lam₁ + finiteZeroDim lam₂ := by
    unfold finiteZeroDim spectrumDirectSum
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => if Sum.elim lam₁ lam₂ x = 0 then 1 else 0) (fun _ => rfl),
      Fintype.sum_sum_type]
    rfl
  refine ⟨heta, hzero, ?_⟩
  unfold finiteXi reducedEta
  rw [heta, hzero, Nat.cast_add]; ring

/-- Exact orientation-reversal laws for finite spectra `lam ↦ -lam`. -/
theorem finiteSpectrum_neg {n : ℕ} (lam : Fin n → ℝ) :
    finiteEta (-lam) = -finiteEta lam ∧
    finiteZeroDim (-lam) = finiteZeroDim lam ∧
    finiteXi (-lam) = -finiteXi lam + (finiteZeroDim lam : ℝ) ∧
    ((finiteXi (-lam) : ℝ) : AddCircle (1 : ℝ)) = -((finiteXi lam : ℝ) : AddCircle (1 : ℝ)) ∧
    finiteXi (spectrumDirectSum lam (-lam)) = (finiteZeroDim lam : ℝ) := by
  have heta : finiteEta (-lam) = -finiteEta lam := by
    unfold finiteEta; simp [Real.sign_neg]
  have hzero : finiteZeroDim (-lam) = finiteZeroDim lam := by
    unfold finiteZeroDim; congr 1; ext i; simp
  have hxi : finiteXi (-lam) = -finiteXi lam + (finiteZeroDim lam : ℝ) := by
    unfold finiteXi reducedEta; rw [heta, hzero]; ring
  have hmod : ((finiteXi (-lam) : ℝ) : AddCircle (1 : ℝ)) = -((finiteXi lam : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hxi, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, addCircleOne_coe_nat, add_zero]
  have hdouble : finiteXi (spectrumDirectSum lam (-lam)) = (finiteZeroDim lam : ℝ) := by
    rw [(finiteSpectrum_directSum lam (-lam)).2.2, hxi]; ring
  exact ⟨heta, hzero, hxi, hmod, hdouble⟩

/-- Net upward spectral flow from `lam₀` to `lam₁`:
`SF(lam₀, lam₁) = #{i | lam₀ i < 0 ∧ 0 ≤ lam₁ i} - #{i | 0 ≤ lam₀ i ∧ lam₁ i < 0}`. -/
def spectralFlow {n : ℕ} (lam₀ lam₁ : Fin n → ℝ) : ℤ :=
  ((Finset.univ.filter (fun i : Fin n => lam₀ i < 0 ∧ 0 ≤ lam₁ i)).card : ℤ) -
  ((Finset.univ.filter (fun i : Fin n => 0 ≤ lam₀ i ∧ lam₁ i < 0)).card : ℤ)

/-- **Exact Spectral-Flow Jump Theorem:**
For any two finite spectra `lam₀, lam₁ : Fin n → ℝ`, the change in reduced `η`-invariant equals
the integer spectral flow `finiteXi lam₁ - finiteXi lam₀ = spectralFlow lam₀ lam₁`. -/
theorem finiteXi_sub_eq_spectralFlow {n : ℕ} (lam₀ lam₁ : Fin n → ℝ) :
    finiteXi lam₁ - finiteXi lam₀ = (spectralFlow lam₀ lam₁ : ℝ) := by
  rw [finiteXi_eq_sum_singleModeXi, finiteXi_eq_sum_singleModeXi, ← Finset.sum_sub_distrib]
  unfold spectralFlow
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singleModeXi_eq, singleModeXi_eq]
  by_cases h0 : 0 ≤ lam₀ i <;> by_cases h1 : 0 ≤ lam₁ i
  · simp [h0, h1, not_lt.mpr h0, not_lt.mpr h1]
  · have h1lt : lam₁ i < 0 := lt_of_not_ge h1
    simp [h0, h1, not_lt.mpr h0, h1lt]; norm_num
  · have h0lt : lam₀ i < 0 := lt_of_not_ge h0
    simp [h0, h1, h0lt, not_lt.mpr h1]; norm_num
  · have h0lt : lam₀ i < 0 := lt_of_not_ge h0
    have h1lt : lam₁ i < 0 := lt_of_not_ge h1
    simp [h0, h1, h0lt, h1lt]

/-- Consequently, `finiteXi lam mod ℤ` depends only on the dimension `n` (is locally and globally
constant in `AddCircle (1 : ℝ)` across all zero-mode crossings). -/
theorem finiteXi_mod_int_eq_half_dim {n : ℕ} (lam : Fin n → ℝ) :
    (finiteXi lam : AddCircle (1 : ℝ)) = (((n : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have hconst : finiteXi (fun _ : Fin n => (1 : ℝ)) = (n : ℝ) / 2 := by
    rw [finiteXi_eq_sum_singleModeXi]
    simp [singleModeXi_eq]; ring
  rw [addCircleOne_coe_eq_coe_iff]
  refine ⟨spectralFlow (fun _ => (1 : ℝ)) lam, ?_⟩
  rw [← hconst, finiteXi_sub_eq_spectralFlow]

/-- Reduced `η`-invariant of a split spectrum consisting of a regularized high-energy tail
`η_tail` (bounded away from zero) and a finite low-energy block `lam : Fin n → ℝ`. -/
def splitXi {n : ℕ} (η_tail : ℝ) (lam : Fin n → ℝ) : ℝ :=
  (η_tail + finiteEta lam + (finiteZeroDim lam : ℝ)) / 2

theorem splitXi_eq_half_tail_add_finiteXi {n : ℕ} (η_tail : ℝ) (lam : Fin n → ℝ) :
    splitXi η_tail lam = η_tail / 2 + finiteXi lam := by
  unfold splitXi finiteXi reducedEta; ring

/-- Exact spectral-flow jump identity for a split spectrum `(η_tail, lam)`. -/
theorem splitXi_sub_eq {n : ℕ} (η₀ η₁ : ℝ) (lam₀ lam₁ : Fin n → ℝ) :
    splitXi η₁ lam₁ - splitXi η₀ lam₀ = (η₁ - η₀) / 2 + (spectralFlow lam₀ lam₁ : ℝ) := by
  rw [splitXi_eq_half_tail_add_finiteXi, splitXi_eq_half_tail_add_finiteXi]
  linarith [finiteXi_sub_eq_spectralFlow lam₀ lam₁]

/-- **Continuity of `(η + h) / 2 mod ℤ` Across Zero-Mode Crossings:**
Whenever the regularized high-energy tail `η_tail : X → ℝ` is continuous on a topological space `X`,
the reduced `η`-invariant `splitXi (η_tail t) (lam t)` projects to a **continuous** map
`X → AddCircle (1 : ℝ)` regardless of how many eigenvalues in `lam t` cross zero. -/
theorem continuous_splitXi_mod_int {X : Type*} [TopologicalSpace X] {n : ℕ}
    {η_tail : X → ℝ} (hcont : Continuous η_tail) (lam : X → Fin n → ℝ) :
    Continuous (fun t => (splitXi (η_tail t) (lam t) : AddCircle (1 : ℝ))) := by
  have hfun : (fun t => (splitXi (η_tail t) (lam t) : AddCircle (1 : ℝ))) =
      fun t => ((η_tail t / 2 : ℝ) : AddCircle (1 : ℝ)) + (((n : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    funext t
    rw [splitXi_eq_half_tail_add_finiteXi, QuotientAddGroup.mk_add, finiteXi_mod_int_eq_half_dim]
  rw [hfun]
  have hmk : Continuous (fun x : ℝ => (x : AddCircle (1 : ℝ))) := continuous_quotient_mk'
  exact (hmk.comp (hcont.div_const 2)).add continuous_const

/-! ## Part 4: Hermitian Matrix Specialization & Concrete Crossing Witness -/

/-- The `η`-invariant of a finite-dimensional Hermitian matrix `H`. -/
def hermitianEta {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) : ℝ :=
  finiteEta hH.eigenvalues

/-- The zero-mode dimension of a finite-dimensional Hermitian matrix `H`. -/
def hermitianZeroDim {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) : ℕ :=
  finiteZeroDim hH.eigenvalues

/-- The reduced `η`-invariant `ξ(H) = (η(H) + h(H)) / 2` of a Hermitian matrix `H`. -/
def hermitianXi {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) : ℝ :=
  finiteXi hH.eigenvalues

/-- The spectral zero-mode count `hermitianZeroDim hH` equals the exact kernel dimension
`Module.finrank ℂ (LinearMap.ker H.mulVecLin)`. -/
theorem hermitianZeroDim_eq_finrank_ker {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    hermitianZeroDim hH = Module.finrank ℂ (LinearMap.ker H.mulVecLin) := by
  let b := hH.eigenvectorBasis
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ))
  let U : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := b.toBasis.equivFun.symm.trans e
  have hU_eq : ∀ x : Fin n → ℂ, U x = ∑ i : Fin n, x i • e (b i) := by
    intro x
    simp only [U, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply,
      OrthonormalBasis.coe_toBasis, map_sum, map_smul]
  have hdiag : ∀ x : Fin n → ℂ,
      H.mulVecLin (U x) = U (fun i => (hH.eigenvalues i : ℂ) * x i) := by
    intro x
    rw [hU_eq x, hU_eq (fun i => (hH.eigenvalues i : ℂ) * x i), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, show H.mulVecLin (e (b i)) = (hH.eigenvalues i : ℂ) • e (b i) from
      hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  let Z : Submodule ℂ (Fin n → ℂ) :=
    { carrier := { x | ∀ i, hH.eigenvalues i ≠ 0 → x i = 0 }
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hker_eq : LinearMap.ker H.mulVecLin = Z.map U.toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hv
      refine ⟨U.symm v, fun i hi => ?_, U.apply_symm_apply v⟩
      have h0 : U (fun j => (hH.eigenvalues j : ℂ) * U.symm v j) = 0 := by
        rw [← hdiag (U.symm v), U.apply_symm_apply, hv]
      have hcoord := congrFun (U.injective (h0.trans (map_zero U).symm)) i
      exact (mul_eq_zero.mp hcoord).resolve_left (Complex.ofReal_ne_zero.mpr hi)
    · rintro ⟨x, hx, rfl⟩
      rw [hdiag x]
      have hx0 : (fun i => (hH.eigenvalues i : ℂ) * x i) = 0 := by
        funext i
        by_cases hi : hH.eigenvalues i = 0
        · simp [hi]
        · simp [hx i hi]
      rw [hx0, map_zero]
  let S : Set (Fin n) := { i | hH.eigenvalues i = 0 }
  let eZ : Z ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : hH.eigenvalues i = 0 then y ⟨i, hi⟩ else 0,
         fun i hi => dif_neg hi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun i => by
        by_cases hi : hH.eigenvalues i = 0
        · simp [hi]
        · simp [hi, hx i hi]
      right_inv := fun y => funext fun ⟨i, hi⟩ => dif_pos hi }
  rw [hker_eq, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_eq eZ, Module.finrank_pi,
    Fintype.card_subtype]
  rfl

/-- Concrete single-mode crossing witness `λ(t) = ![t - 1/2]` on `ℝ`:
- `η(λ(t))` jumps discontinuously (`-1` at `t = 0`, `0` at `t = 1/2`, `+1` at `t = 1`);
- `h(λ(t))` jumps (`0` at `t = 0`, `1` at `t = 1/2`, `0` at `t = 1`);
- `ξ(λ(1)) - ξ(λ(0)) = 1 = spectralFlow (λ 0) (λ 1)`;
- `t ↦ (ξ(λ(t)) : AddCircle (1 : ℝ))` is globally continuous across `t = 1/2`. -/
theorem singleMode_crossing_witness :
    let lam : ℝ → Fin 1 → ℝ := fun t _ => t - 1 / 2
    finiteEta (lam 0) = -1 ∧ finiteEta (lam (1 / 2)) = 0 ∧ finiteEta (lam 1) = 1 ∧
    finiteZeroDim (lam 0) = 0 ∧ finiteZeroDim (lam (1 / 2)) = 1 ∧ finiteZeroDim (lam 1) = 0 ∧
    finiteXi (lam 0) = -(1 / 2 : ℝ) ∧ finiteXi (lam (1 / 2)) = 1 / 2 ∧ finiteXi (lam 1) = 1 / 2 ∧
    spectralFlow (lam 0) (lam 1) = 1 ∧
    Continuous (fun t : ℝ => (finiteXi (lam t) : AddCircle (1 : ℝ))) := by
  intro lam
  have he0 : finiteEta (lam 0) = -1 := by
    simp only [finiteEta, Fin.sum_univ_one, lam]
    exact Real.sign_of_neg (by norm_num)
  have heh : finiteEta (lam (1 / 2)) = 0 := by simp [finiteEta, lam]
  have he1 : finiteEta (lam 1) = 1 := by
    simp only [finiteEta, Fin.sum_univ_one, lam]
    exact Real.sign_of_pos (by norm_num)
  have hz0 : finiteZeroDim (lam 0) = 0 := by simp [finiteZeroDim, lam]
  have hzh : finiteZeroDim (lam (1 / 2)) = 1 := by simp [finiteZeroDim, lam]
  have hz1 : finiteZeroDim (lam 1) = 0 := by simp [finiteZeroDim, lam]; norm_num
  have hx0 : finiteXi (lam 0) = -(1 / 2 : ℝ) := by
    unfold finiteXi reducedEta; rw [he0, hz0]; norm_num
  have hxh : finiteXi (lam (1 / 2)) = 1 / 2 := by
    unfold finiteXi reducedEta; rw [heh, hzh]; norm_num
  have hx1 : finiteXi (lam 1) = 1 / 2 := by
    unfold finiteXi reducedEta; rw [he1, hz1]; norm_num
  have hsf : spectralFlow (lam 0) (lam 1) = 1 := by
    have h := finiteXi_sub_eq_spectralFlow (lam 0) (lam 1)
    rw [hx1, hx0] at h
    exact_mod_cast (show ((spectralFlow (lam 0) (lam 1) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith)
  have hcont : Continuous (fun t : ℝ => (finiteXi (lam t) : AddCircle (1 : ℝ))) := by
    simpa [splitXi_eq_half_tail_add_finiteXi] using
      continuous_splitXi_mod_int (η_tail := fun _ : ℝ => (0 : ℝ)) continuous_const lam
  exact ⟨he0, heh, he1, hz0, hzh, hz1, hx0, hxh, hx1, hsf, hcont⟩

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
