/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SU2LevelKVerlinde
import EverythingIsALie.TQFT.MTC.SU2LevelKGaussSum
import EverythingIsALie.TQFT.MTC.EvenOrderAbelianTQFT
import EverythingIsALie.TQFT.MTC.FibonacciMTCAndSymTFT
import EverythingIsALie.TQFT.MTC.IsingMTC

/-!
# `SU(2)_k` Modular Tensor Categories: `(S T)³`, Universal Chiral Obstruction, & Low-Level Matches

Completes the infinite family of `SU(2)_k` Chern–Simons / WZW modular tensor categories for every
level `k ≥ 1`, building on `SU2LevelKVerlinde.lean` and `SU2LevelKGaussSum.lean`:
1. **Topological Spins, Exact Modular `(S T)³`, & Universal Chiral Obstruction:**
   `su2kTwist k a = exp(2π i a(a+2) / (4(k+2)))`, `c_-(k) = 3k / (k + 2)`,
   `(S T)³ = exp(2π i c_-(k) / 8) · S²` for every `k ≥ 1`, and non-existence of any bosonic
   modular-invariant Lagrangian boundary vector for all `k ≥ 1`.
2. **Concrete Low-Level Matches (`k = 1, 2, 3`) & Master Theorem (`su2_level_k_mtc_master`):**
   `k = 1` (Semion `𝒜^{2,1}`), `k = 2` (Ising `S` and fusion with `c_- = 3/2`), and
   `k = 3` (exact braided equivalence `SU(2)_3 ≃ Fib ⊠ Semion̄`, `c_- = 9/5 = 14/5 - 1`).
-/

namespace EverythingIsALie.TQFT.SU2LevelK
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix BigOperators
open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT EverythingIsALie.TQFT.NonGroupMTC

/-! ### 1. Topological Spins, Exact Modular `(S T)³`, & Universal Chiral Obstruction -/

/-- Topological twist `θ_a = exp(2π i · a(a + 2) / (4(k + 2)))` of spin `j = a / 2` in `SU(2)_k`. -/
noncomputable def su2kTwist (k : ℕ) (a : Fin (k + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2))))

/-- Modular `T`-matrix `T^{(k)} = diag(θ_0, …, θ_k)`, central charge `c_-(k) = 3k/(k+2)`, and phase. -/
noncomputable def su2kT (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.diagonal (su2kTwist k)
noncomputable def su2kCentralCharge (k : ℕ) : ℝ := (3 * (k : ℝ)) / ((k : ℝ) + 2)
noncomputable def su2kChiralPhase (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((su2kCentralCharge k : ℂ) / 8))

theorem su2kTwist_zero (k : ℕ) : su2kTwist k 0 = 1 := by simp [su2kTwist]

theorem su2kTwist_star (k : ℕ) (a : Fin (k + 1)) :
    star (su2kTwist k a) =
      Complex.exp (-2 * Real.pi * Complex.I * (((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)))) := by
  unfold su2kTwist; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem su2kTwist_mul_star (k : ℕ) (a : Fin (k + 1)) : su2kTwist k a * star (su2kTwist k a) = 1 := by
  rw [su2kTwist_star, su2kTwist, ← Complex.exp_add]
  rw [show 2 * Real.pi * Complex.I * (((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2))) +
      -2 * Real.pi * Complex.I * (((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2))) = 0 by ring,
    Complex.exp_zero]

theorem su2kT_unitary (k : ℕ) : (su2kT k)ᴴ * su2kT k = 1 ∧ su2kT k * (su2kT k)ᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · ext a b; simp only [su2kT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; rw [mul_comm]; exact su2kTwist_mul_star k a
    · simp [hab, Ne.symm hab]
  · ext a b; simp only [su2kT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact su2kTwist_mul_star k a
    · simp [hab, Ne.symm hab]

/-- **Key Modular Identity `S T S = exp(2πi c_-(k)/8) · Tᴴ S Tᴴ`** for every level `k ≥ 1`. -/
theorem su2k_STS_eq {k : ℕ} (hk : 1 ≤ k) :
    su2kS k * su2kT k * su2kS k = su2kChiralPhase k • ((su2kT k)ᴴ * su2kS k * (su2kT k)ᴴ) := by
  let K : ℕ := k + 2
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK0C : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2K0C : ((2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a b
  have hLHS_mul : (su2kS k * su2kT k * su2kS k) a b =
      ∑ m : Fin (k + 1), su2kS k a m * su2kTwist k m * su2kS k m b := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single m (fun x _ hx => by simp [su2kT, hx]) (by simp)]
    simp [su2kT]
  have hRHS_mul : (su2kChiralPhase k • ((su2kT k)ᴴ * su2kS k * (su2kT k)ᴴ)) a b =
      su2kChiralPhase k * star (su2kTwist k a) * su2kS k a b * star (su2kTwist k b) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, su2kT, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp),
      Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp only [↓reduceIte]; ring
  rw [hLHS_mul, hRHS_mul]
  let p : ℕ := a.1 + 1; let q : ℕ := b.1 + 1
  let g : ℕ → ℂ := fun m =>
    ((Real.sin (Real.pi * (p : ℝ) * (m : ℝ) / (K : ℝ)) * Real.sin (Real.pi * (q : ℝ) * (m : ℝ) / (K : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ))
  have hsq : (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) * (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) = 2 / (K : ℂ) := by
    have hr : Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2)) = 2 / (K : ℝ) := by
      rw [Real.mul_self_sqrt (by positivity)]; simp [K]
    simpa [Complex.ofReal_div] using congrArg ((↑) : ℝ → ℂ) hr
  have hterm : ∀ m : Fin (k + 1), su2kS k a m * su2kTwist k m * su2kS k m b =
      (2 / (K : ℂ)) * Complex.exp (-Real.pi * Complex.I / ((2 * K : ℕ) : ℂ)) * g (m.1 + 1) := fun m => by
    simp only [su2kS, Matrix.of_apply, su2kTwist, g, p, q, K]
    have htw : Complex.exp (2 * Real.pi * Complex.I * (((m.1 * (m.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)))) =
        Complex.exp (-Real.pi * Complex.I / ((2 * (k + 2) : ℕ) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (((m.1 + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (k + 2) : ℕ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hK0C]; ring
    have hs1 : Real.pi * (((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((a.1 + 1 : ℕ) : ℝ) * ((m.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have hs2 : Real.pi * (((m.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((b.1 + 1 : ℕ) : ℝ) * ((m.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [htw, hs1, hs2, Complex.ofReal_mul]
    calc _ = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) * (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ)) *
          (Complex.exp (-Real.pi * Complex.I / ((2 * (k + 2) : ℕ) : ℂ)) *
          (((Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) * ((m.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
           ((Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) * ((m.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
           Complex.exp (Real.pi * Complex.I * (((m.1 + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (k + 2) : ℕ) : ℂ)))) := by ring
      _ = _ := by rw [hsq]; simp only [K]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_Ico : ∑ m : Fin (k + 1), g (m.1 + 1) = ∑ m ∈ Finset.Ico 1 K, g m := by
    refine Finset.sum_bij (fun m _ => m.1 + 1) (fun m _ => by simp only [Finset.mem_Ico, K]; omega)
      (fun m₁ _ m₂ _ h => Fin.ext (by omega)) (fun n hn => by
        simp only [Finset.mem_Ico, K] at hn; exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ => rfl)
  have hsum_2K : ∑ m ∈ Finset.range (2 * K), g m = 2 * ∑ m ∈ Finset.Ico 1 K, g m := by
    refine sum_range_two_mul_eq_two_mul_Ico (by omega) g (by simp [g]) ?_ ?_
    · simp only [g]; rw [show Real.pi * (p : ℝ) * (K : ℝ) / (K : ℝ) = (p : ℝ) * Real.pi by field_simp [hKpos.ne'],
        Real.sin_nat_mul_pi, zero_mul, Complex.ofReal_zero, zero_mul]
    · intro m hm; simp only [g]
      have hcast : ((2 * K - m : ℕ) : ℝ) = 2 * (K : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsin : ∀ u : ℕ, Real.sin (Real.pi * (u : ℝ) * ((2 * K - m : ℕ) : ℝ) / (K : ℝ)) =
          -Real.sin (Real.pi * (u : ℝ) * (m : ℝ) / (K : ℝ)) := fun u => by
        rw [hcast, show Real.pi * (u : ℝ) * (2 * (K : ℝ) - (m : ℝ)) / (K : ℝ) =
            -(Real.pi * (u : ℝ) * (m : ℝ) / (K : ℝ)) + (u : ℕ) * (2 * Real.pi) by field_simp [hKpos.ne']; ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      have hexp : Complex.exp (Real.pi * Complex.I * ((2 * K - m : ℕ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) =
          Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) := by
        have hcastC : ((2 * K - m : ℕ) : ℂ) = 2 * (K : ℂ) - (m : ℂ) := by exact_mod_cast hcast
        have h1 : Complex.exp ((((K : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I _
        rw [← mul_one (Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ))), ← h1, ← Complex.exp_add]
        congr 1; rw [hcastC]; push_cast; field_simp [hK0C]; ring
      rw [hsin p, hsin q, neg_mul_neg, hexp]
  have hg_eval : ∑ m ∈ Finset.range (2 * K), g m =
      Complex.I * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
        Complex.exp (-Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ)) *
        ((Real.sin (Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by
    have hgt : ∀ m : ℕ, g m =
        (Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ)) +
         Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * (((q : ℤ) - (p : ℤ) : ℤ) : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ)) -
         Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * (((p : ℤ) + (q : ℤ) : ℤ) : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ)) -
         Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * ((-((p : ℤ) + (q : ℤ)) : ℤ) : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ))) / 4 := by
      intro m; dsimp only [g]; rw [sin_mul_sin_eq_exp, div_mul_eq_mul_div, sub_mul, sub_mul, add_mul,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1; congr 1
      · congr 1 <;> (congr 1; push_cast; field_simp [h2K0C]; ring)
      · congr 1; push_cast; field_simp [h2K0C]; ring
      · congr 1; push_cast; field_simp [h2K0C]; ring
    simp_rw [hgt]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      shifted_even_gauss_sum (by omega : 1 ≤ K), shifted_even_gauss_sum (by omega : 1 ≤ K),
      shifted_even_gauss_sum (by omega : 1 ≤ K), shifted_even_gauss_sum (by omega : 1 ≤ K)]
    have hsq1 : (((q : ℤ) - (p : ℤ) : ℤ) : ℂ) ^ 2 = (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) ^ 2 := by push_cast; ring
    have hsq2 : ((-((p : ℤ) + (q : ℤ)) : ℤ) : ℂ) ^ 2 = (((p : ℤ) + (q : ℤ) : ℤ) : ℂ) ^ 2 := by push_cast; ring
    rw [hsq1, hsq2]
    have hdiff_exp :
        Complex.exp (-Real.pi * Complex.I * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) -
        Complex.exp (-Real.pi * Complex.I * (((p : ℤ) + (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ)) *
          (2 * Complex.I * ((Real.sin (Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ)) : ℝ) : ℂ)) := by
      have harg1 : -Real.pi * Complex.I * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ) =
          -Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ) +
          ((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [h2K0C]; ring
      have harg2 : -Real.pi * Complex.I * (((p : ℤ) + (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ) =
          -Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ) +
          (-((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; field_simp [h2K0C]; ring
      have hsinC : 2 * Complex.I * ((Real.sin (Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ)) : ℝ) : ℂ) =
          Complex.exp (((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have hneg : -((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I =
            -(((Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by ring
        rw [hneg]; ring_nf; rw [Complex.I_sq]; ring
      rw [harg1, harg2, Complex.exp_add, Complex.exp_add, hsinC]; ring
    calc _ = (Complex.exp (-Real.pi * Complex.I * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) -
              Complex.exp (-Real.pi * Complex.I * (((p : ℤ) + (q : ℤ) : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ))) / 2 *
              ((Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) := by ring
      _ = _ := by rw [hdiff_exp]; ring
  rw [hsum_Ico, show ∑ m ∈ Finset.Ico 1 K, g m = (∑ m ∈ Finset.range (2 * K), g m) / 2 by rw [hsum_2K]; ring, hg_eval]
  have hmag : (2 / (K : ℂ)) * ((Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) / 2) = (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) := by
    have hr : (2 / (K : ℝ)) * (Real.sqrt ((2 * K : ℕ) : ℝ) / 2) = Real.sqrt (2 / ((k : ℝ) + 2)) := by
      rw [show ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) by push_cast; ring, show 2 / ((k : ℝ) + 2) = 2 / (K : ℝ) by simp [K],
        Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
      field_simp [hKpos.ne', (Real.sqrt_pos.mpr hKpos).ne']; nlinarith [hsqK]
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hr
  have hphase : Complex.exp (-Real.pi * Complex.I / ((2 * K : ℕ) : ℂ)) * Complex.I *
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp (-Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ)) =
      su2kChiralPhase k * star (su2kTwist k a) * star (su2kTwist k b) := by
    have hIexp : Complex.I = Complex.exp (Real.pi / 2 * Complex.I) := Complex.exp_pi_div_two_mul_I.symm
    calc _ = Complex.exp (-Real.pi * Complex.I / ((2 * K : ℕ) : ℂ)) * Complex.exp (Real.pi / 2 * Complex.I) *
            Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
            Complex.exp (-Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ)) := by rw [← hIexp]
      _ = _ := by
          rw [su2kTwist_star, su2kTwist_star, su2kChiralPhase, su2kCentralCharge,
            ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
          congr 1; simp only [p, q, K]; push_cast; field_simp [hk2]; ring
  have hsin_eq : ((Real.sin (Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ)) : ℝ) : ℂ) =
      ((Real.sin (Real.pi * (((a.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
    congr 2; simp only [p, q, K]; push_cast; ring
  simp only [su2kS, Matrix.of_apply]
  calc _ = ((2 / (K : ℂ)) * ((Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) / 2)) *
        (Complex.exp (-Real.pi * Complex.I / ((2 * K : ℕ) : ℂ)) * Complex.I *
          Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
          Complex.exp (-Real.pi * Complex.I * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / ((2 * K : ℕ) : ℂ))) *
        ((Real.sin (Real.pi * (p : ℝ) * (q : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hmag, hphase, hsin_eq]; ring

/-- **Exact All-`k` Modular Relation `(S T)³ = exp(2π i · c_-(k) / 8) · S²`** for every `k ≥ 1`. -/
theorem su2k_modular_ST_cube {k : ℕ} (hk : 1 ≤ k) :
    (su2kS k * su2kT k) ^ 3 = su2kChiralPhase k • (su2kS k * su2kS k) := by
  have ⟨hT1, _⟩ := su2kT_unitary k; rw [su2kS_sq hk, pow_succ, pow_two]
  calc su2kS k * su2kT k * (su2kS k * su2kT k) * (su2kS k * su2kT k)
      = (su2kS k * su2kT k * su2kS k) * (su2kT k * su2kS k * su2kT k) := by simp [Matrix.mul_assoc]
    _ = (su2kChiralPhase k • ((su2kT k)ᴴ * su2kS k * (su2kT k)ᴴ)) * (su2kT k * su2kS k * su2kT k) := by rw [su2k_STS_eq hk]
    _ = su2kChiralPhase k • ((su2kT k)ᴴ * su2kS k * ((su2kT k)ᴴ * su2kT k) * su2kS k * su2kT k) := by
          rw [Matrix.smul_mul]; congr 1; simp [Matrix.mul_assoc]
    _ = su2kChiralPhase k • ((su2kT k)ᴴ * (su2kS k * su2kS k) * su2kT k) := by
          rw [hT1, Matrix.mul_one]; congr 1; simp [Matrix.mul_assoc]
    _ = su2kChiralPhase k • 1 := by rw [su2kS_sq hk, Matrix.mul_one, hT1]

/-- For every `k ≥ 1`, `0 < c_-(k) < 3 < 8`, so `exp(2π i · c_-(k) / 8) ≠ 1`. -/
theorem su2k_chiral_phase_ne_one {k : ℕ} (hk : 1 ≤ k) : su2kChiralPhase k ≠ 1 := by
  intro h1; unfold su2kChiralPhase at h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hR : su2kCentralCharge k / 8 = (n : ℝ) := by
    exact_mod_cast (mul_left_cancel₀ h2piI (by push_cast; linear_combination hn :
      (2 * Real.pi * Complex.I : ℂ) * ((su2kCentralCharge k / 8 : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ) * ((n : ℝ) : ℂ)))
  have hkpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < su2kCentralCharge k / 8 := by unfold su2kCentralCharge; positivity
  have hlt1 : su2kCentralCharge k / 8 < 1 := by
    unfold su2kCentralCharge; rw [div_lt_one (by norm_num), div_lt_iff₀ (by positivity)]; linarith
  have hn0 : (0 : ℤ) < n := by
    by_contra hle; push Not at hle
    have hleR : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  linarith

/-- A bosonic modular-invariant Lagrangian boundary vector of `SU(2)_k`. -/
def IsLagrangianVectorSU2K (k : ℕ) (v : Fin (k + 1) → ℕ) : Prop :=
  v 0 = 1 ∧ (∀ a : Fin (k + 1), 0 < v a → su2kTwist k a = 1) ∧
  (∀ a : Fin (k + 1), ∑ b : Fin (k + 1), su2kS k a b * (v b : ℂ) = (v a : ℂ))

/-- **Universal Chiral No-Boundary Obstruction:** `SU(2)_k` admits NO bosonic Lagrangian boundary for any `k ≥ 1`. -/
theorem su2k_no_lagrangian {k : ℕ} (hk : 1 ≤ k) : ¬ ∃ v : Fin (k + 1) → ℕ, IsLagrangianVectorSU2K k v := by
  rintro ⟨v, hv0, hbos, hSinv⟩
  let vc : Fin (k + 1) → ℂ := fun a => (v a : ℂ)
  have hSv : su2kS k *ᵥ vc = vc := funext fun a => by simpa [Matrix.mulVec, dotProduct, vc] using hSinv a
  have hTv : su2kT k *ᵥ vc = vc := funext fun a => by
    simp only [su2kT, Matrix.mulVec_diagonal, vc]
    by_cases h0 : v a = 0
    · simp [h0]
    · rw [hbos a (Nat.pos_of_ne_zero h0), one_mul]
  have hSTv : (su2kS k * su2kT k) *ᵥ vc = vc := by rw [← Matrix.mulVec_mulVec, hTv, hSv]
  have hST3v : ((su2kS k * su2kT k) ^ 3) *ᵥ vc = vc := by
    rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, hSTv, ← Matrix.mulVec_mulVec, hSTv, hSTv]
  have hphase_v : ((su2kS k * su2kT k) ^ 3) *ᵥ vc = su2kChiralPhase k • vc := by
    rw [su2k_modular_ST_cube hk, su2kS_sq hk, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h0 := congrFun (hST3v.symm.trans hphase_v) 0
  simp only [Pi.smul_apply, smul_eq_mul, vc, hv0, Nat.cast_one, mul_one] at h0
  exact su2k_chiral_phase_ne_one hk h0.symm

/-! ### 2. Concrete Low-Level Benchmarks (`k = 1, 2, 3`) & Master Theorem -/

/-- Bijection `Fin 2 ≃ ZMod 2` identifying `SU(2)_1` with Semion `𝒜^{2, 1}`. -/
def su2Level1EquivSemion : Fin 2 ≃ ZMod 2 where
  toFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  invFun x := if x = 0 then 0 else 1
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma sMatrix_zmod2_eval (p : ℤ) (hp : (p : ZMod 2) = 1) (x y : ZMod 2) :
    sMatrix 2 p x y = (Real.sqrt 2 : ℂ)⁻¹ * if x * y = 0 then 1 else -1 := by
  simp only [sMatrix, Matrix.of_apply, tqftBraiding, zmodPhase, hp, one_mul, Nat.cast_ofNat]
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) x with rfl | rfl <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) y with rfl | rfl
  · simp
  · simp
  · simp
  · simp only [mul_one, ZMod.val_one, Nat.cast_one, one_ne_zero, ↓reduceIte]
    rw [show 2 * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

/-- **Exact `k = 1` Semion Match:** `SU(2)_1` matches `𝒜^{2, 1}` in `c_- = 1`, `S`, and `T`. -/
theorem su2_level1_semion_match :
    su2kCentralCharge 1 = 1 ∧
    (∀ a b : Fin 2, su2kS 1 a b = sMatrix 2 1 (su2Level1EquivSemion a) (su2Level1EquivSemion b)) ∧
    (∀ a : Fin 2, su2kTwist 1 a = evenTheta 2 1 (su2Level1EquivSemion a)) := by
  have hsqrt3 : Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = (Real.sqrt 2)⁻¹ := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [Real.sqrt_div (by norm_num), div_mul_div_comm, mul_comm (Real.sqrt 2) (Real.sqrt 3),
      mul_div_mul_left _ _ h3.ne']
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2.ne']; linarith [hsq2]
  have hsin2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin4 : Real.sin (Real.pi * 4 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 4 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  refine ⟨by unfold su2kCentralCharge; norm_num, ?_, ?_⟩
  · intro a b; rw [sMatrix_zmod2_eval 1 (by decide)]
    fin_cases a <;> fin_cases b <;>
      simp only [su2kS, Matrix.of_apply, su2Level1EquivSemion, Equiv.coe_fn_mk,
        Nat.cast_zero, Nat.cast_one, zero_add, one_mul, mul_one, mul_zero, ↓reduceIte, one_ne_zero]
    · rw [show (1 : ℝ) + 2 = 3 by norm_num, Real.sin_pi_div_three]; exact_mod_cast hsqrt3
    · rw [show (1 : ℝ) + 2 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, hsin2]; exact_mod_cast hsqrt3
    · rw [show (1 : ℝ) + 2 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, hsin2]; exact_mod_cast hsqrt3
    · rw [show (1 : ℝ) + 2 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
        show Real.pi * (2 * 2) / 3 = Real.pi * 4 / 3 by ring, hsin4]
      simpa [mul_neg] using congrArg ((↑) : ℝ → ℂ) (by linarith [hsqrt3] : Real.sqrt (2 / 3) * -(Real.sqrt 3 / 2) = -(Real.sqrt 2)⁻¹)
  · intro a; fin_cases a
    · simp [su2kTwist, su2Level1EquivSemion, evenTheta_zero]
    · simp only [su2kTwist, su2Level1EquivSemion, Equiv.coe_fn_mk, evenTheta,
        ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, one_pow, mul_one]; congr 1; norm_num; ring

/-- Bijection `Fin 3 ≃ IsingObj` (`0 ↦ 1`, `1 ↦ σ`, `2 ↦ ψ`). -/
def su2Level2EquivIsing : Fin 3 ≃ IsingObj where
  toFun | ⟨0, _⟩ => .one | ⟨1, _⟩ => .sigma | ⟨2, _⟩ => .psi
  invFun | .one => 0 | .sigma => 1 | .psi => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by cases x <;> rfl

/-- **Exact `k = 2` Ising Fusion & `S`-Matrix Match (`c_- = 3/2`).** -/
theorem su2_level2_ising_match :
    su2kCentralCharge 2 = 3 / 2 ∧
    su2kDim 2 0 = 1 ∧ su2kDim 2 1 = Real.sqrt 2 ∧ su2kDim 2 2 = 1 ∧
    su2kTwist 2 0 = 1 ∧ su2kTwist 2 1 = Complex.exp (3 * Real.pi * Complex.I / 8) ∧ su2kTwist 2 2 = -1 ∧
    (∀ a b c : Fin 3, su2kFusion 2 a b c = isingN (su2Level2EquivIsing a) (su2Level2EquivIsing b) (su2Level2EquivIsing c)) ∧
    (∀ a b : Fin 3, su2kS 2 a b = isingS (su2Level2EquivIsing a) (su2Level2EquivIsing b)) := by
  have hsqrt_half : Real.sqrt (2 / 4) = Real.sqrt 2 / 2 := by
    rw [show (2 / 4 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sin (Real.pi * 2 / 4) = 1 := by rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs3 : Real.sin (Real.pi * 3 / 4) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs4 : Real.sin (Real.pi * 4 / 4) = 0 := by rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.sin_pi]
  have hs6 : Real.sin (Real.pi * 6 / 4) = -1 := by
    rw [show Real.pi * 6 / 4 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs9 : Real.sin (Real.pi * 9 / 4) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * 9 / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_div_four]
  refine ⟨by unfold su2kCentralCharge; norm_num, su2kDim_zero (by omega), ?_, ?_,
    su2kTwist_zero 2, ?_, ?_, fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide, ?_⟩
  · unfold su2kDim; simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℝ) + 2 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, hs2, Real.sin_pi_div_four]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [hsq2]
  · unfold su2kDim; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [show (2 : ℝ) + 2 = 4 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, hs3, Real.sin_pi_div_four]
    exact div_self (div_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (by norm_num))
  · unfold su2kTwist; simp only [Fin.val_one]; congr 1; norm_num; ring
  · unfold su2kTwist; simp only [Fin.val_two]
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  · intro a b; rw [isingS_eval]
    have hcalc1 : Real.sqrt (2 / 4) * (Real.sqrt 2 / 2) = 1 / 2 := by rw [hsqrt_half]; nlinarith [hsq2]
    fin_cases a <;> fin_cases b <;>
      simp only [su2kS, Matrix.of_apply, su2Level2EquivIsing, Equiv.coe_fn_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((0 + 1) * (0 + 1)) / 4 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      simpa using congrArg ((↑) : ℝ → ℂ) hcalc1
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((0 + 1) * (1 + 1)) / 4 = Real.pi * 2 / 4 by ring, hs2, hsqrt_half]; push_cast; ring
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((0 + 1) * (2 + 1)) / 4 = Real.pi * 3 / 4 by ring, hs3]
      simpa using congrArg ((↑) : ℝ → ℂ) hcalc1
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((1 + 1) * (0 + 1)) / 4 = Real.pi * 2 / 4 by ring, hs2, hsqrt_half]; push_cast; ring
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((1 + 1) * (1 + 1)) / 4 = Real.pi * 4 / 4 by ring, hs4]; simp
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((1 + 1) * (2 + 1)) / 4 = Real.pi * 6 / 4 by ring, hs6, hsqrt_half]; push_cast; ring
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((2 + 1) * (0 + 1)) / 4 = Real.pi * 3 / 4 by ring, hs3]
      simpa using congrArg ((↑) : ℝ → ℂ) hcalc1
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((2 + 1) * (1 + 1)) / 4 = Real.pi * 6 / 4 by ring, hs6, hsqrt_half]; push_cast; ring
    · rw [show (2 : ℝ) + 2 = 4 by norm_num, show Real.pi * ((2 + 1) * (2 + 1)) / 4 = Real.pi * 9 / 4 by ring, hs9]
      simpa using congrArg ((↑) : ℝ → ℂ) hcalc1

/-- Bijection `Fin 4 ≃ FibObj × ZMod 2` exhibiting `SU(2)_3 ≃ Fib ⊠ Semion̄`. -/
def su2Level3EquivFibSemionBar : Fin 4 ≃ FibObj × ZMod 2 where
  toFun | ⟨0, _⟩ => (.one, 0) | ⟨1, _⟩ => (.tau, 1) | ⟨2, _⟩ => (.tau, 0) | ⟨3, _⟩ => (.one, 1)
  invFun | (.one, 0) => 0 | (.tau, 1) => 1 | (.tau, 0) => 2 | (.one, 1) => 3
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; cases a <;> fin_cases b <;> rfl

/-- **Exact `k = 3` Braided Equivalence `SU(2)_3 ≃ Fib ⊠ Semion̄`:** Matches `c_- = 9/5 = 14/5 - 1`,
all `16` entries of `S`, all `4` twists `T`, and all `64` fusion coefficients identically. -/
theorem su2_level3_fib_semionBar_equiv :
    su2kCentralCharge 3 = 9 / 5 ∧ su2kCentralCharge 3 = (14 : ℝ) / 5 - 1 ∧
    (∀ a b : Fin 4, su2kS 3 a b =
      fibS (su2Level3EquivFibSemionBar a).1 (su2Level3EquivFibSemionBar b).1 *
      sMatrix 2 (-1) (su2Level3EquivFibSemionBar a).2 (su2Level3EquivFibSemionBar b).2) ∧
    (∀ a : Fin 4, su2kTwist 3 a =
      fibTwist (su2Level3EquivFibSemionBar a).1 * evenTheta 2 (-1) (su2Level3EquivFibSemionBar a).2) ∧
    (∀ a b c : Fin 4, su2kFusion 3 a b c =
      fibN (su2Level3EquivFibSemionBar a).1 (su2Level3EquivFibSemionBar b).1 (su2Level3EquivFibSemionBar c).1 *
      (if (su2Level3EquivFibSemionBar a).2 + (su2Level3EquivFibSemionBar b).2 =
          (su2Level3EquivFibSemionBar c).2 then 1 else 0)) := by
  have hcos5 : 2 * Real.cos (Real.pi / 5) = phi := by rw [Real.cos_pi_div_five]; unfold phi; ring
  have hsin1_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin1_sq : (2 * Real.sin (Real.pi / 5)) ^ 2 = 3 - phi := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5); nlinarith [phi_sq, hcos5, h1]
  have hpref : Real.sqrt (2 / 5) * Real.sin (Real.pi / 5) = (fibTotalDim * Real.sqrt 2)⁻¹ := by
    have hLpos : 0 < Real.sqrt (2 / 5) * Real.sin (Real.pi / 5) := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsin1_pos
    have hRpos : 0 < (fibTotalDim * Real.sqrt 2)⁻¹ := inv_pos.mpr (mul_pos fibTotalDim_pos (Real.sqrt_pos.mpr (by norm_num)))
    have hsq : (Real.sqrt (2 / 5) * Real.sin (Real.pi / 5)) ^ 2 = ((fibTotalDim * Real.sqrt 2)⁻¹) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), inv_pow, mul_pow, fibTotalDim_sq, fibTotalDimSq_eq, Real.sq_sqrt (by norm_num)]
      have h2p : 2 + phi ≠ 0 := by linarith [phi_pos]
      field_simp [h2p]; nlinarith [hsin1_sq, phi_sq]
    nlinarith [sq_nonneg (Real.sqrt (2 / 5) * Real.sin (Real.pi / 5) - (fibTotalDim * Real.sqrt 2)⁻¹)]
  have hprefC : (Real.sqrt (2 / 5) : ℂ) * (Real.sin (Real.pi / 5) : ℂ) =
      (1 / (fibTotalDim : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹ := by
    have h := congrArg ((↑) : ℝ → ℂ) hpref
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at h; rw [h]; field_simp [fibTotalDim_ne_zero_C]
  have hs2 : Real.sin (2 * Real.pi / 5) = phi * Real.sin (Real.pi / 5) := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]; nlinarith [hcos5]
  have hs3 : Real.sin (3 * Real.pi / 5) = phi * Real.sin (Real.pi / 5) := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub, hs2]
  have hs4 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hs6 : Real.sin (6 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi]
  have hs8 : Real.sin (8 * Real.pi / 5) = -(phi * Real.sin (Real.pi / 5)) := by
    rw [show 8 * Real.pi / 5 = 3 * Real.pi / 5 + Real.pi by ring, Real.sin_add_pi, hs3]
  have hs9 : Real.sin (9 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
    rw [show 9 * Real.pi / 5 = 4 * Real.pi / 5 + Real.pi by ring, Real.sin_add_pi, hs4]
  have hs12 : Real.sin (12 * Real.pi / 5) = phi * Real.sin (Real.pi / 5) := by
    rw [show 12 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by ring, Real.sin_add_two_pi, hs2]
  have hs16 : Real.sin (16 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
    rw [show 16 * Real.pi / 5 = 6 * Real.pi / 5 + 2 * Real.pi by ring, Real.sin_add_two_pi, hs6]
  refine ⟨by unfold su2kCentralCharge; norm_num, by unfold su2kCentralCharge; norm_num, ?_, ?_,
    fun a b c => by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide⟩
  · intro a b; rw [fibS_eval, sMatrix_zmod2_eval (-1) (by decide)]
    fin_cases a <;> fin_cases b <;>
      simp only [su2kS, Matrix.of_apply, su2Level3EquivFibSemionBar, Equiv.coe_fn_mk, Fin.isValue,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, ↓reduceIte, one_ne_zero]
    all_goals
      rw [show (3 : ℝ) + 2 = 5 by norm_num]
      try rw [show Real.pi * ((0 + 1) * (0 + 1)) / 5 = Real.pi / 5 by ring]
      try rw [show Real.pi * ((0 + 1) * (1 + 1)) / 5 = 2 * Real.pi / 5 by ring, hs2]
      try rw [show Real.pi * ((0 + 1) * (2 + 1)) / 5 = 3 * Real.pi / 5 by ring, hs3]
      try rw [show Real.pi * ((0 + 1) * (3 + 1)) / 5 = 4 * Real.pi / 5 by ring, hs4]
      try rw [show Real.pi * ((1 + 1) * (0 + 1)) / 5 = 2 * Real.pi / 5 by ring, hs2]
      try rw [show Real.pi * ((1 + 1) * (1 + 1)) / 5 = 4 * Real.pi / 5 by ring, hs4]
      try rw [show Real.pi * ((1 + 1) * (2 + 1)) / 5 = 6 * Real.pi / 5 by ring, hs6]
      try rw [show Real.pi * ((1 + 1) * (3 + 1)) / 5 = 8 * Real.pi / 5 by ring, hs8]
      try rw [show Real.pi * ((2 + 1) * (0 + 1)) / 5 = 3 * Real.pi / 5 by ring, hs3]
      try rw [show Real.pi * ((2 + 1) * (1 + 1)) / 5 = 6 * Real.pi / 5 by ring, hs6]
      try rw [show Real.pi * ((2 + 1) * (2 + 1)) / 5 = 9 * Real.pi / 5 by ring, hs9]
      try rw [show Real.pi * ((2 + 1) * (3 + 1)) / 5 = 12 * Real.pi / 5 by ring, hs12]
      try rw [show Real.pi * ((3 + 1) * (0 + 1)) / 5 = 4 * Real.pi / 5 by ring, hs4]
      try rw [show Real.pi * ((3 + 1) * (1 + 1)) / 5 = 8 * Real.pi / 5 by ring, hs8]
      try rw [show Real.pi * ((3 + 1) * (2 + 1)) / 5 = 12 * Real.pi / 5 by ring, hs12]
      try rw [show Real.pi * ((3 + 1) * (3 + 1)) / 5 = 16 * Real.pi / 5 by ring, hs16]
      try simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      first | linear_combination hprefC | linear_combination -hprefC | linear_combination (phi : ℂ) * hprefC | linear_combination -(phi : ℂ) * hprefC
  · intro a; fin_cases a
    · simp [su2kTwist, su2Level3EquivFibSemionBar, fibTwist, evenTheta_zero]
    · simp only [su2kTwist, su2Level3EquivFibSemionBar, Equiv.coe_fn_mk, fibTwist, evenTheta,
        ZMod.val_one, Nat.cast_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, one_pow, mul_one]
      rw [← Complex.exp_add]; congr 1; norm_num; ring
    · simp only [su2kTwist, su2Level3EquivFibSemionBar, Equiv.coe_fn_mk, fibTwist, evenTheta_zero, mul_one]
      congr 1; norm_num; ring
    · simp only [su2kTwist, su2Level3EquivFibSemionBar, Equiv.coe_fn_mk, fibTwist, evenTheta,
        one_mul, ZMod.val_one, Nat.cast_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, one_pow, mul_one]
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩

/-- **Master Summary Theorem for the Infinite Family of `SU(2)_k` Modular Tensor Categories.** -/
theorem su2_level_k_mtc_master :
    (∀ (k : ℕ), 1 ≤ k →
      (su2kS k)ᵀ = su2kS k ∧ su2kS k * su2kS k = 1 ∧ (su2kS k)ᴴ * su2kS k = 1 ∧
      (∀ a : Fin (k + 1), 0 < su2kDim k a ∧ su2kS k 0 a / su2kS k 0 0 = (su2kDim k a : ℂ)) ∧
      ∑ a : Fin (k + 1), su2kDim k a ^ 2 = ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) ∧
      (∀ a b c : Fin (k + 1),
        ∑ m : Fin (k + 1), su2kS k a m * su2kS k b m * su2kS k c m / su2kS k 0 m = (su2kFusion k a b c : ℂ)) ∧
      (∀ a b : Fin (k + 1), su2kDim k a * su2kDim k b = ∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * su2kDim k c) ∧
      (∀ a b c d : Fin (k + 1),
        ∑ e : Fin (k + 1), su2kFusion k a b e * su2kFusion k e c d =
          ∑ f : Fin (k + 1), su2kFusion k b c f * su2kFusion k a f d) ∧
      (su2kS k * su2kT k) ^ 3 = su2kChiralPhase k • (su2kS k * su2kS k) ∧
      su2kChiralPhase k ≠ 1 ∧ ¬ ∃ v : Fin (k + 1) → ℕ, IsLagrangianVectorSU2K k v) ∧
    (su2kCentralCharge 1 = 1 ∧
      (∀ a b : Fin 2, su2kS 1 a b = sMatrix 2 1 (su2Level1EquivSemion a) (su2Level1EquivSemion b)) ∧
      (∀ a : Fin 2, su2kTwist 1 a = evenTheta 2 1 (su2Level1EquivSemion a))) ∧
    (su2kCentralCharge 2 = 3 / 2 ∧
      (∀ a b c : Fin 3, su2kFusion 2 a b c = isingN (su2Level2EquivIsing a) (su2Level2EquivIsing b) (su2Level2EquivIsing c)) ∧
      (∀ a b : Fin 3, su2kS 2 a b = isingS (su2Level2EquivIsing a) (su2Level2EquivIsing b))) ∧
    (su2kCentralCharge 3 = 9 / 5 ∧
      (∀ a b : Fin 4, su2kS 3 a b =
        fibS (su2Level3EquivFibSemionBar a).1 (su2Level3EquivFibSemionBar b).1 *
        sMatrix 2 (-1) (su2Level3EquivFibSemionBar a).2 (su2Level3EquivFibSemionBar b).2) ∧
      (∀ a : Fin 4, su2kTwist 3 a =
        fibTwist (su2Level3EquivFibSemionBar a).1 * evenTheta 2 (-1) (su2Level3EquivFibSemionBar a).2) ∧
      (∀ a b c : Fin 4, su2kFusion 3 a b c =
        fibN (su2Level3EquivFibSemionBar a).1 (su2Level3EquivFibSemionBar b).1 (su2Level3EquivFibSemionBar c).1 *
        (if (su2Level3EquivFibSemionBar a).2 + (su2Level3EquivFibSemionBar b).2 =
            (su2Level3EquivFibSemionBar c).2 then 1 else 0))) := by
  have h1 := su2_level1_semion_match; have h2 := su2_level2_ising_match; have h3 := su2_level3_fib_semionBar_equiv
  exact ⟨fun k hk => ⟨su2kS_symm k, su2kS_sq hk, su2kS_unitary hk,
      fun a => ⟨su2kDim_pos hk a, su2kS_ratio_eq_dim hk a⟩, sum_su2kDim_sq hk,
      su2k_verlinde_eq_fusion hk, su2kDim_mul hk, su2kFusion_assoc hk,
      su2k_modular_ST_cube hk, su2k_chiral_phase_ne_one hk, su2k_no_lagrangian hk⟩,
    h1, ⟨h2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2⟩, ⟨h3.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩⟩

end EverythingIsALie.TQFT.SU2LevelK
