/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.AbelianTQFTCondensation
import EverythingIsALie.TQFT.MTC.SU2LevelKGaussSum

/-!
# `SU(N)_1` Modular Data, Exact All-`N` Quadratic Gauss–Milgram Sum, & Modular `(S T)³`

Establishes the modular tensor category data, exact all-`N` quadratic Gauss–Milgram sum, and
exact modular relations for the `SU(N)_1` Chern–Simons / WZW theory for every `N ≥ 1`:
1. **`SU(N)_1` Anyon Data & Modularity:** Simple objects `a : ZMod N` (antisymmetric fundamental
   representations `Λ^a ℂ^N`), conformal weights `h_a = a(N - a)/(2N)`, topological spins
   `sunOneTheta N a = exp(π i a(N - a) / N)`, exact `N`-periodicity for all `N ≥ 1` (both even
   and odd), unit norm, charge-conjugation invariance `θ(-a) = θ(a)`, exact ribbon identity
   `θ(a + b) = θ(a) θ(b) B_{N,-1}(a, b)`, unitary symmetric `S`-matrix `sunOneS N = sMatrix N (-1)`,
   `S² = C`, `S⁴ = 1`, and the exact all-`N` Verlinde formula recovering `δ_{a + b, c}`.
2. **Exact All-`N` Quadratic Gauss–Milgram Sum & Chiral Central Charge:** Proves
   `∑_{a : ZMod N} sunOneTheta N a = √N · exp(2π i (N - 1) / 8)` for every `N ≥ 1` (both even
   and odd `N`) from `SU2LevelK.even_quadratic_gauss_sum`, yielding the exact chiral central
   charge phase `τ(SU(N)_1) = exp(2π i (N - 1) / 8)` (`c_- ≡ N - 1 mod 8`).
3. **Exact Modular `(S T)³` Relations & Low-Rank Checks:** Proves
   `(S T)³ = τ · 1` and `(Sᴴ T)³ = τ · C = τ · S²` for every `N ≥ 1`, with explicit evaluations
   at `N = 2, 3, 4` verifying the distinction between `(S T)³ = τ · 1` and `(Sᴴ T)³ = τ · C`.
-/

namespace EverythingIsALie.TQFT.SUNLevelOne
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix BigOperators
open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT EverythingIsALie.TQFT.SU2LevelK

/-! ### Local Helpers -/

private lemma zmodPhase_intCast_local {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    zmodPhase M (z : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ))) := by
  have : NeZero M := ⟨by omega⟩
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
      (M : ℤ) ∣ (z - (((z : ZMod M).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod M).val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : z = (((z : ZMod M).val : ℕ) : ℤ) + (M : ℤ) * q)
  have hdiff : 2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((((z : ZMod M).val : ℕ) : ℂ) / (M : ℂ)) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by rw [hqC]; field_simp [hM0]
  unfold zmodPhase; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma even_mul_one_sub (q : ℤ) : ∃ k : ℤ, q * (1 - q) = 2 * k := by
  rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (1 - (t + t)), by ring⟩
  · exact ⟨-(t * (2 * t + 1)), by ring⟩

private lemma even_mul_add_one (q : ℤ) : ∃ t : ℤ, q * (q + 1) = 2 * t := by
  rcases Int.even_or_odd q with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨s * (s + s + 1), by ring⟩
  · exact ⟨(2 * s + 1) * (s + 1), by ring⟩

private lemma sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (g : ℕ → ℂ) :
    ∑ a : ZMod N, g a.val = ∑ r ∈ Finset.range N, g r := by
  refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
    (fun a₁ _ a₂ _ h => ZMod.val_injective N h)
    (fun r hr => ⟨(r : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
    (fun _ _ => rfl)

/-! ### 1. `SU(N)_1` Anyon Data, Exact Periodicity, Ribbon Identity, & Modularity -/

/-- Conformal weight `h_a = a(N - a) / (2N)` of the `a`-th antisymmetric fundamental primary
`Λ^a ℂ^N` in `SU(N)_1`. -/
noncomputable def sunOneConformalWeight (N : ℕ) (a : ZMod N) : ℝ :=
  ((a.val : ℝ) * ((N : ℝ) - (a.val : ℝ))) / (2 * (N : ℝ))

/-- Quantum dimension `d_a = 1` of every simple object in the Abelian MTC `SU(N)_1`. -/
def sunOneDim (_N : ℕ) (_a : ZMod _N) : ℝ := 1

/-- Total quantum dimension `𝒟 = √N` of `SU(N)_1`. -/
noncomputable def sunOneTotalDim (N : ℕ) : ℝ := Real.sqrt (N : ℝ)

/-- Topological spin `θ_a = exp(2π i h_a) = exp(π i a(N - a) / N)` of `SU(N)_1`. -/
noncomputable def sunOneTheta (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((a.val : ℂ) * ((N : ℂ) - (a.val : ℂ))) / (N : ℂ))

/-- Modular `S`-matrix `S_{a,b} = N^{-1/2} exp(-2π i a b / N)` of `SU(N)_1`. -/
noncomputable def sunOneS (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ := sMatrix N (-1)

/-- Modular `T`-matrix `T = diag(θ_a)` of `SU(N)_1`. -/
noncomputable def sunOneT (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ := Matrix.diagonal (sunOneTheta N)

/-- Quadratic Gauss–Milgram sum `G(SU(N)_1) = ∑_{a : ZMod N} θ_a`. -/
noncomputable def sunOneGaussSum (N : ℕ) [NeZero N] : ℂ := ∑ a : ZMod N, sunOneTheta N a

/-- Normalized chiral central charge phase `τ(SU(N)_1) = G(SU(N)_1) / √N`. -/
noncomputable def sunOneChiralPhase (N : ℕ) [NeZero N] : ℂ :=
  sunOneGaussSum N / (Real.sqrt (N : ℝ) : ℂ)

theorem sunOneTheta_eq_exp_conformalWeight (N : ℕ) (a : ZMod N) :
    sunOneTheta N a = Complex.exp (2 * Real.pi * Complex.I * (sunOneConformalWeight N a : ℂ)) := by
  unfold sunOneTheta sunOneConformalWeight
  congr 1; push_cast; ring

theorem sum_sunOneDim_sq (N : ℕ) [NeZero N] :
    ∑ a : ZMod N, sunOneDim N a ^ 2 = (sunOneTotalDim N) ^ 2 := by
  simp [sunOneDim, sunOneTotalDim, ZMod.card, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- **Exact `N`-Periodicity for All `N ≥ 1` (Even and Odd):**
`sunOneTheta N (z : ZMod N) = exp(π i z (N - z) / N)` for every `z : ℤ`. -/
theorem sunOneTheta_intCast {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    sunOneTheta N (z : ZMod N) =
      Complex.exp (Real.pi * Complex.I * ((z : ℂ) * ((N : ℂ) - (z : ℂ))) / (N : ℂ)) := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℕ := (z : ZMod N).val
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [u] :
      (N : ℤ) ∣ (z - (u : ℤ))) with ⟨q, hq⟩
  rcases even_mul_one_sub q with ⟨k, hk⟩
  have hz_eq : z = (u : ℤ) + (N : ℤ) * q := by linarith
  have hint : z * ((N : ℤ) - z) = (u : ℤ) * ((N : ℤ) - (u : ℤ)) +
      2 * ((N : ℤ) * k - (u : ℤ) * q) * (N : ℤ) := by
    rw [hz_eq]; linear_combination (N : ℤ) ^ 2 * hk
  have hintC : (z : ℂ) * ((N : ℂ) - (z : ℂ)) = (u : ℂ) * ((N : ℂ) - (u : ℂ)) +
      2 * (((N : ℤ) * k - (u : ℤ) * q : ℤ) : ℂ) * (N : ℂ) := by exact_mod_cast hint
  have hdiff :
      Real.pi * Complex.I * ((z : ℂ) * ((N : ℂ) - (z : ℂ))) / (N : ℂ) =
      Real.pi * Complex.I * ((u : ℂ) * ((N : ℂ) - (u : ℂ))) / (N : ℂ) +
      (((N : ℤ) * k - (u : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hintC]; field_simp [hN0]
  unfold sunOneTheta; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sunOneTheta_zero (N : ℕ) : sunOneTheta N 0 = 1 := by simp [sunOneTheta]

theorem sunOneTheta_ne_zero (N : ℕ) (a : ZMod N) : sunOneTheta N a ≠ 0 := Complex.exp_ne_zero _

theorem sunOneTheta_norm (N : ℕ) (a : ZMod N) : ‖sunOneTheta N a‖ = 1 := by
  unfold sunOneTheta
  rw [show Real.pi * Complex.I * ((a.val : ℂ) * ((N : ℂ) - (a.val : ℂ))) / (N : ℂ) =
      (((Real.pi * ((a.val : ℝ) * ((N : ℝ) - (a.val : ℝ))) / (N : ℝ) : ℝ) : ℂ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem sunOneTheta_star (N : ℕ) (a : ZMod N) :
    star (sunOneTheta N a) =
      Complex.exp (-Real.pi * Complex.I * ((a.val : ℂ) * ((N : ℂ) - (a.val : ℂ))) / (N : ℂ)) := by
  unfold sunOneTheta; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring

theorem sunOneTheta_mul_star (N : ℕ) (a : ZMod N) :
    sunOneTheta N a * star (sunOneTheta N a) = 1 := by
  rw [sunOneTheta_star]; unfold sunOneTheta; rw [← Complex.exp_add]
  rw [show Real.pi * Complex.I * ((a.val : ℂ) * ((N : ℂ) - (a.val : ℂ))) / (N : ℂ) +
      -Real.pi * Complex.I * ((a.val : ℂ) * ((N : ℂ) - (a.val : ℂ))) / (N : ℂ) = 0 by ring,
    Complex.exp_zero]

/-- **Charge-Conjugation Invariance:** `θ(-a) = θ(a)` for all `N ≥ 1` and `a : ZMod N`. -/
theorem sunOneTheta_neg {N : ℕ} (hN : 1 ≤ N) (a : ZMod N) :
    sunOneTheta N (-a) = sunOneTheta N a := by
  have : NeZero N := ⟨by omega⟩
  rw [show -a = (((N : ℤ) - (a.val : ℤ) : ℤ) : ZMod N) by simp, sunOneTheta_intCast hN]
  unfold sunOneTheta; congr 1; push_cast; ring

/-- **Exact All-`N` Ribbon Identity:** `θ(a + b) = θ(a) θ(b) B_{N,-1}(a, b)` for all `N ≥ 1`. -/
theorem sunOneTheta_add {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) :
    sunOneTheta N (a + b) = sunOneTheta N a * sunOneTheta N b * tqftBraiding N (-1) a b := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show a + b = (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod N) by simp, sunOneTheta_intCast hN]
  unfold tqftBraiding
  rw [show ((-1 : ℤ) : ZMod N) * a * b = ((-((a.val : ℤ) * (b.val : ℤ)) : ℤ) : ZMod N) by simp,
    zmodPhase_intCast_local hN]
  unfold sunOneTheta; rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hN0]; ring

theorem sunOneS_apply (N : ℕ) (a b : ZMod N) :
    sunOneS N a b = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * tqftBraiding N (-1) a b := rfl

theorem sunOneS_transpose (N : ℕ) : (sunOneS N)ᵀ = sunOneS N := sMatrix_transpose N (-1)

theorem sunOneS_unitary {N : ℕ} [NeZero N] :
    (sunOneS N)ᴴ * sunOneS N = 1 ∧ sunOneS N * (sunOneS N)ᴴ = 1 :=
  sMatrix_unitary (M := N) (p := -1) (by simp)

theorem sunOneS_sq {N : ℕ} [NeZero N] : sunOneS N * sunOneS N = chargeConjMatrix N :=
  sMatrix_sq_eq_chargeConj (M := N) (p := -1) (by simp)

theorem sunOneS_pow_four {N : ℕ} [NeZero N] : (sunOneS N) ^ 4 = 1 :=
  sMatrix_pow_four (M := N) (p := -1) (by simp)

/-- **Exact All-`N` Verlinde Formula for `SU(N)_1`:**
`∑_m S_{a,m} S_{b,m} S^*_{c,m} / S_{0,m} = δ_{a + b, c}` for every `N ≥ 1`. -/
theorem sunOne_verlinde {N : ℕ} [NeZero N] (a b c : ZMod N) :
    ∑ m : ZMod N, sunOneS N a m * sunOneS N b m * star (sunOneS N c m) / sunOneS N 0 m =
      if a + b = c then 1 else 0 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : ((Real.sqrt (N : ℝ) : ℂ)) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := fun h => hN0 (by rw [← hsq, h, zero_pow (by decide)])
  have hstar_sqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hχ := tqftBraiding_isNondegenSymmBicharacter hN (p := -1) (by simp)
  have hterm : ∀ m : ZMod N,
      sunOneS N a m * sunOneS N b m * star (sunOneS N c m) / sunOneS N 0 m =
        (N : ℂ)⁻¹ * tqftBraiding N (-1) (a + b - c) m := fun m => by
    simp only [sunOneS_apply, star_mul', hstar_sqrt, hχ.zero_left, mul_one]
    have hB : tqftBraiding N (-1) a m * tqftBraiding N (-1) b m * star (tqftBraiding N (-1) c m) =
        tqftBraiding N (-1) (a + b - c) m := by
      rw [hχ.star_eq, ← hχ.add_left, ← hχ.add_left, sub_eq_add_neg]
    rw [show (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * tqftBraiding N (-1) a m) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * tqftBraiding N (-1) b m) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * star (tqftBraiding N (-1) c m)) /
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (tqftBraiding N (-1) a m * tqftBraiding N (-1) b m * star (tqftBraiding N (-1) c m)) by
      field_simp [hsqrt0]]
    rw [hB, ← mul_inv, ← sq, hsq]
  simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
  by_cases hab : a + b = c
  · simp [hab, sub_self, inv_mul_cancel₀ hN0]
  · simp [hab, sub_ne_zero.mpr hab]

/-! ### 2. Exact All-`N` Quadratic Gauss–Milgram Sum & Chiral Central Charge -/

private lemma conj_even_quadratic_gauss_sum {M : ℕ} (hM : 2 ≤ M) (heven : Even M) :
    ∑ r ∈ Finset.range M, Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / (M : ℂ)) =
      (Real.sqrt (M : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  have h := congrArg (starRingEnd ℂ) (even_quadratic_gauss_sum hM heven)
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at h
  have hL : ∑ r ∈ Finset.range M,
        Complex.exp ((starRingEnd ℂ) (Real.pi * Complex.I * (r : ℂ) ^ 2 / (M : ℂ))) =
      ∑ r ∈ Finset.range M, Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / (M : ℂ)) :=
    Finset.sum_congr rfl fun r _ => by
      congr 1; simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  rw [hL, Complex.conj_I] at h
  simpa [mul_neg, neg_mul] using h

private lemma sunOneGaussSum_even {N : ℕ} [NeZero N] (heven : Even N) :
    sunOneGaussSum N =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8) := by
  rcases heven with ⟨K, rfl⟩
  have hK : 1 ≤ K := by have := NeZero.ne (K + K); omega
  have hN0 : ((K + K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hper : ∀ z : ℤ,
      Complex.exp (-Real.pi * Complex.I * (z : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * ((((z : ZMod (K + K)).val : ℕ) : ℂ)) ^ 2 / ((K + K : ℕ) : ℂ)) := by
    intro z
    set u : ℕ := (z : ZMod (K + K)).val
    rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [u] :
        ((K + K : ℕ) : ℤ) ∣ (z - (u : ℤ))) with ⟨q, hq⟩
    have hqC : (z : ℂ) = (u : ℂ) + ((K + K : ℕ) : ℂ) * (q : ℂ) := by
      exact_mod_cast (by linarith : z = (u : ℤ) + ((K + K : ℕ) : ℤ) * q)
    have hdiff :
        -Real.pi * Complex.I * (z : ℂ) ^ 2 / ((K + K : ℕ) : ℂ) =
        -Real.pi * Complex.I * (u : ℂ) ^ 2 / ((K + K : ℕ) : ℂ) +
        ((-(q * (u : ℤ) + q ^ 2 * (K : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hqC]; push_cast; field_simp [hK0]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm : ∀ a : ZMod (K + K),
      sunOneTheta (K + K) a =
        Complex.exp (Real.pi * Complex.I * ((K + K : ℕ) : ℂ) / 4) *
        Complex.exp (-Real.pi * Complex.I * (((a - (K : ZMod (K + K))).val : ℕ) : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) := by
    intro a
    rw [show a - (K : ZMod (K + K)) = (((a.val : ℤ) - (K : ℤ) : ℤ) : ZMod (K + K)) by simp,
      ← hper ((a.val : ℤ) - (K : ℤ))]
    unfold sunOneTheta; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hK0]; ring
  unfold sunOneGaussSum
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.subRight (K : ZMod (K + K)))
      (fun a => Complex.exp (-Real.pi * Complex.I * (((a - (K : ZMod (K + K))).val : ℕ) : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)))
      (fun r => Complex.exp (-Real.pi * Complex.I * ((r.val : ℕ) : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)))
      (fun _ => rfl)]
  have hsum_range :
      ∑ r : ZMod (K + K), Complex.exp (-Real.pi * Complex.I * ((r.val : ℕ) : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) =
      ∑ r ∈ Finset.range (K + K), Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) :=
    sum_zmod_eq_sum_range (K + K) (fun r => Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)))
  rw [hsum_range, conj_even_quadratic_gauss_sum (by omega : 2 ≤ K + K) ⟨K, rfl⟩]
  rw [← mul_assoc, mul_comm (Complex.exp _) (Real.sqrt _ : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma sunOneGaussSum_odd {N : ℕ} [NeZero N] (hodd : Odd N) :
    sunOneGaussSum N =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8) := by
  rcases hodd with ⟨K, rfl⟩
  let N : ℕ := 2 * K + 1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℂ := fun r => Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ))
  have h4N : ∑ r ∈ Finset.range (4 * N), f r =
      2 * (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
    have h := conj_even_quadratic_gauss_sum (M := 4 * N) (by omega) ⟨2 * N, by omega⟩
    have hsqrt4N : (Real.sqrt ((4 * N : ℕ) : ℝ) : ℂ) = 2 * (Real.sqrt (N : ℝ) : ℂ) := by
      have hr : Real.sqrt ((4 * N : ℕ) : ℝ) = 2 * Real.sqrt (N : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
          show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact_mod_cast hr
    change ∑ r ∈ Finset.range (4 * N), Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ)) = _
    rw [h, hsqrt4N]
  -- Split range (4N) into even (2m) and odd (2m + 1) terms over range (2N)
  have hsplit_par : ∑ r ∈ Finset.range (4 * N), f r =
      ∑ m ∈ Finset.range (2 * N), f (2 * m) + ∑ m ∈ Finset.range (2 * N), f (2 * m + 1) := by
    rw [show 4 * N = 2 * (2 * N) by ring, ← Finset.sum_add_distrib]
    induction (2 * N) with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ← ih]; ring
  -- Even terms cancel pairwise: f(2(m + N)) = -f(2m)
  have heven_zero : ∑ m ∈ Finset.range (2 * N), f (2 * m) = 0 := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hneg : f (2 * (N + m)) = -f (2 * m) := by
      dsimp only [f]
      have harg : -Real.pi * Complex.I * ((2 * (N + m) : ℕ) : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ) =
          -Real.pi * Complex.I * ((2 * m : ℕ) : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ) +
          ((-((K : ℤ) + (m : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast; field_simp [hN0]; simp only [N]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_mul_I, mul_neg_one]
    rw [hneg, add_neg_cancel]
  -- Odd terms repeat: f(2(m + N) + 1) = f(2m + 1)
  have hodd_double : ∑ m ∈ Finset.range (2 * N), f (2 * m + 1) =
      2 * ∑ m ∈ Finset.range N, f (2 * m + 1) := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add]
    have hrep : ∑ m ∈ Finset.range N, f (2 * (N + m) + 1) = ∑ m ∈ Finset.range N, f (2 * m + 1) :=
      Finset.sum_congr rfl fun m _ => by
        dsimp only [f]
        have harg : -Real.pi * Complex.I * ((2 * (N + m) + 1 : ℕ) : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ) =
            -Real.pi * Complex.I * ((2 * m + 1 : ℕ) : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ) +
            ((-((K : ℤ) + (m : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hN0]; simp only [N]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrep]; ring
  have hodd_sum : ∑ m ∈ Finset.range N, f (2 * m + 1) =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
    rw [hsplit_par, heven_zero, zero_add, hodd_double] at h4N
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [mul_assoc] using h4N)
  -- Periodicity of exp(-π i (2z + 1)² / (4N)) modulo N
  have hper_odd : ∀ z : ℤ,
      Complex.exp (-Real.pi * Complex.I * (2 * (z : ℂ) + 1) ^ 2 / ((4 * N : ℕ) : ℂ)) =
      f (2 * (z : ZMod N).val + 1) := by
    intro z
    set u : ℕ := (z : ZMod N).val
    rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [u] :
        (N : ℤ) ∣ (z - (u : ℤ))) with ⟨q, hq⟩
    have hz_eq : z = (u : ℤ) + (N : ℤ) * q := by linarith
    rcases even_mul_add_one q with ⟨t, ht⟩
    have hint : (2 * z + 1) ^ 2 = (2 * (u : ℤ) + 1) ^ 2 +
        8 * (N : ℤ) * ((u : ℤ) * q + (K : ℤ) * q ^ 2 + t) := by
      have hNint : (N : ℤ) = 2 * (K : ℤ) + 1 := by simp [N]
      rw [hz_eq]; linear_combination 4 * (N : ℤ) * ht + 4 * (N : ℤ) * q ^ 2 * hNint
    have hintC : (2 * (z : ℂ) + 1) ^ 2 = ((2 * u + 1 : ℕ) : ℂ) ^ 2 +
        8 * (N : ℂ) * (((u : ℤ) * q + (K : ℤ) * q ^ 2 + t : ℤ) : ℂ) := by
      exact_mod_cast hint
    have harg : -Real.pi * Complex.I * (2 * (z : ℂ) + 1) ^ 2 / ((4 * N : ℕ) : ℂ) =
        -Real.pi * Complex.I * ((2 * u + 1 : ℕ) : ℂ) ^ 2 / ((4 * N : ℕ) : ℂ) +
        ((-((u : ℤ) * q + (K : ℤ) * q ^ 2 + t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hintC]; push_cast; field_simp [hN0]; ring
    dsimp only [f]; rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Complete the square: a(N - a) / N = N / 4 - (2(a - K - 1) + 1)² / (4N)
  have hterm : ∀ a : ZMod N,
      sunOneTheta N a =
        Complex.exp (Real.pi * Complex.I * (N : ℂ) / 4) *
          f (2 * (a - ((K + 1 : ℕ) : ZMod N)).val + 1) := by
    intro a
    rw [show a - ((K + 1 : ℕ) : ZMod N) = (((a.val : ℤ) - ((K + 1 : ℕ) : ℤ) : ℤ) : ZMod N) by simp,
      ← hper_odd ((a.val : ℤ) - ((K + 1 : ℕ) : ℤ))]
    unfold sunOneTheta; rw [← Complex.exp_add]; congr 1
    have hNdef : (N : ℂ) = 2 * (K : ℂ) + 1 := by simp [N]
    push_cast; field_simp [hN0]; rw [hNdef]; ring
  change ∑ a : ZMod N, sunOneTheta N a = _
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.subRight ((K + 1 : ℕ) : ZMod N))
      (fun a => f (2 * (a - ((K + 1 : ℕ) : ZMod N)).val + 1))
      (fun m => f (2 * m.val + 1)) (fun _ => rfl)]
  have hsum_range : ∑ m : ZMod N, f (2 * m.val + 1) = ∑ m ∈ Finset.range N, f (2 * m + 1) :=
    sum_zmod_eq_sum_range N (fun m => f (2 * m + 1))
  rw [hsum_range, hodd_sum]
  rw [← mul_assoc, mul_comm (Complex.exp _) (Real.sqrt _ : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; simp only [N]; push_cast; ring

/-- **Exact All-`N` Quadratic Gauss–Milgram Sum for `SU(N)_1`:**
For EVERY `N ≥ 1` (both even and odd),
`∑_{a : ZMod N} sunOneTheta N a = √N · exp(2π i (N - 1) / 8)`. -/
theorem sunOneGaussSum_eq (N : ℕ) [NeZero N] :
    sunOneGaussSum N =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8) := by
  rcases Nat.even_or_odd N with heven | hodd
  · exact sunOneGaussSum_even heven
  · exact sunOneGaussSum_odd hodd

/-- **Exact All-`N` Chiral Central Charge Phase:** `τ(SU(N)_1) = exp(2π i (N - 1) / 8)`,
so `c_-(SU(N)_1) ≡ N - 1 (mod 8)` for every `N ≥ 1`. -/
theorem sunOneChiralPhase_eq (N : ℕ) [NeZero N] :
    sunOneChiralPhase N = Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8) := by
  have hsqrt0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))).ne'
  unfold sunOneChiralPhase; rw [sunOneGaussSum_eq, mul_div_cancel_left₀ _ hsqrt0]

theorem sunOneChiralPhase_norm (N : ℕ) [NeZero N] : ‖sunOneChiralPhase N‖ = 1 := by
  rw [sunOneChiralPhase_eq]
  rw [show 2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8 =
      (((2 * Real.pi * (((N : ℤ) - 1 : ℤ) : ℝ) / 8 : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### 3. Exact Modular `(S T)³` Relations & Explicit `N = 2, 3, 4` Verification -/

/-- **Exact All-`N` Modular `(S T)³` Relations for `SU(N)_1`:**
With `S = sunOneS N` (`S_{a,b} = N^{-1/2} B_{N,-1}(a, b)`),
- `(S T)³ = exp(2π i (N - 1) / 8) · 1`,
- `(Sᴴ T)³ = exp(2π i (N - 1) / 8) · C = exp(2π i (N - 1) / 8) · S²`. -/
theorem sunOne_modular_ST_cube (N : ℕ) [NeZero N] :
    (sunOneS N * sunOneT N) ^ 3 = sunOneChiralPhase N • (1 : Matrix (ZMod N) (ZMod N) ℂ) ∧
    ((sunOneS N)ᴴ * sunOneT N) ^ 3 = sunOneChiralPhase N • chargeConjMatrix N ∧
    ((sunOneS N)ᴴ * sunOneT N) ^ 3 = sunOneChiralPhase N • (sunOneS N * sunOneS N) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcop : Nat.Coprime (-1 : ℤ).natAbs N := by simp
  have hχ := tqftBraiding_isNondegenSymmBicharacter hN hcop
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : ((Real.sqrt (N : ℝ) : ℂ)) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := fun h => hN0 (by rw [← hsq, h, zero_pow (by decide)])
  have hSTS : ∀ a c : ZMod N, (sunOneS N * sunOneT N * sunOneS N) a c =
      (sunOneGaussSum N / (N : ℂ)) * star (sunOneTheta N a) * star (sunOneTheta N c) *
        star (tqftBraiding N (-1) a c) := fun a c => by
    have hterm : ∀ b : ZMod N, (sunOneS N * sunOneT N) a b * sunOneS N b c =
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (sunOneTheta N b * tqftBraiding N (-1) (a + c) b) := fun b => by
      rw [show (sunOneS N * sunOneT N) a b = sunOneS N a b * sunOneTheta N b by
        simp [sunOneT, Matrix.mul_apply, Matrix.diagonal_apply]]
      simp only [sunOneS_apply]; rw [hχ.add_left, hχ.symm b c]; ring
    have hshift : ∀ b : ZMod N, sunOneTheta N b * tqftBraiding N (-1) (a + c) b =
        sunOneTheta N (b + (a + c)) * star (sunOneTheta N (a + c)) := fun b => by
      rw [sunOneTheta_add hN b (a + c), hχ.symm b (a + c)]
      linear_combination -(sunOneTheta N b * tqftBraiding N (-1) (a + c) b) * sunOneTheta_mul_star N (a + c)
    rw [Matrix.mul_apply]; simp_rw [hterm, ← Finset.mul_sum, hshift, ← Finset.sum_mul]
    rw [Fintype.sum_equiv (Equiv.addRight (a + c)) (fun x => sunOneTheta N (x + (a + c)))
        (fun u => sunOneTheta N u) (fun _ => rfl),
      show star (sunOneTheta N (a + c)) =
          star (sunOneTheta N a) * star (sunOneTheta N c) * star (tqftBraiding N (-1) a c) by
        rw [sunOneTheta_add hN a c, star_mul', star_mul'],
      show ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ by
        rw [← mul_inv, ← sq, hsq], div_eq_mul_inv]
    unfold sunOneGaussSum; ring
  have hST3 : (sunOneS N * sunOneT N) ^ 3 = sunOneChiralPhase N • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    rw [show (sunOneS N * sunOneT N) ^ 3 =
        (sunOneS N * sunOneT N * sunOneS N) * (sunOneT N * sunOneS N * sunOneT N) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    ext a d; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ c : ZMod N, (sunOneS N * sunOneT N * sunOneS N) a c *
        (sunOneT N * sunOneS N * sunOneT N) c d =
        ((sunOneGaussSum N / (N : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          star (sunOneTheta N a) * sunOneTheta N d) * tqftBraiding N (-1) (d - a) c := fun c => by
      rw [hSTS a c, show (sunOneT N * sunOneS N * sunOneT N) c d =
          sunOneTheta N c * ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * tqftBraiding N (-1) c d) * sunOneTheta N d by
        simp [sunOneT, Matrix.mul_apply, Matrix.diagonal_apply, sunOneS_apply]]
      have hB : star (tqftBraiding N (-1) a c) * tqftBraiding N (-1) c d =
          tqftBraiding N (-1) (d - a) c := by
        rw [hχ.star_eq, hχ.symm c d, sub_eq_add_neg, hχ.add_left, mul_comm]
      calc _ = ((sunOneGaussSum N / (N : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              star (sunOneTheta N a) * sunOneTheta N d) *
              (star (sunOneTheta N c) * sunOneTheta N c) *
              (star (tqftBraiding N (-1) a c) * tqftBraiding N (-1) c d) := by ring
        _ = _ := by rw [mul_comm (star (sunOneTheta N c)), sunOneTheta_mul_star N c, mul_one, hB]
    simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
    by_cases had : a = d
    · subst had; simp only [sub_self, ite_true, mul_one]
      calc _ = (sunOneGaussSum N / (N : ℂ)) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            (star (sunOneTheta N a) * sunOneTheta N a) * (N : ℂ) := by ring
        _ = sunOneChiralPhase N := by
            rw [mul_comm (star (sunOneTheta N a)), sunOneTheta_mul_star N a, mul_one]
            unfold sunOneChiralPhase; field_simp [hN0, hsqrt0]
    · simp [had, sub_ne_zero.mpr (Ne.symm had)]
  have hSstar : (sunOneS N)ᴴ = chargeConjMatrix N * sunOneS N := by
    ext a b
    have hstar_sqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_eq_single (-a)]
    · simp only [chargeConjMatrix, Matrix.of_apply, add_neg_cancel, ite_true, one_mul,
        sunOneS_apply, star_mul', hstar_sqrt]
      rw [hχ.star_eq, hχ.symm (-b) a, hχ.symm (-a) b]; congr 1; unfold tqftBraiding; congr 1; ring
    · intro x _ hx
      simp [chargeConjMatrix, show a + x ≠ 0 from fun h => hx (eq_neg_of_add_eq_zero_right h)]
    · simp
  have hCS : chargeConjMatrix N * sunOneS N = sunOneS N * chargeConjMatrix N := by
    rw [← sunOneS_sq]; rw [mul_assoc]
  have hCT : chargeConjMatrix N * sunOneT N = sunOneT N * chargeConjMatrix N := by
    ext a b
    simp only [Matrix.mul_apply, sunOneT, Matrix.diagonal_apply, chargeConjMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
      Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases h0 : a + b = 0
    · have hb : b = -a := eq_neg_of_add_eq_zero_right h0; simp [hb, sunOneTheta_neg hN a]
    · simp [h0]
  have hC_comm : Commute (chargeConjMatrix N) (sunOneS N * sunOneT N) := by
    change chargeConjMatrix N * (sunOneS N * sunOneT N) = (sunOneS N * sunOneT N) * chargeConjMatrix N
    rw [← mul_assoc, hCS, mul_assoc, hCT, ← mul_assoc]
  have hSdagT3 : ((sunOneS N)ᴴ * sunOneT N) ^ 3 = sunOneChiralPhase N • chargeConjMatrix N := by
    rw [hSstar, mul_assoc, hC_comm.mul_pow,
      show chargeConjMatrix N ^ 3 = chargeConjMatrix N by
        rw [pow_succ, pow_two, chargeConjMatrix_sq, one_mul],
      hST3, Matrix.mul_smul, Matrix.mul_one]
  exact ⟨hST3, hSdagT3, by rw [sunOneS_sq]; exact hSdagT3⟩

/-- **Explicit Low-Rank Verification (`N = 2, 3, 4`):** Verifies the exact chiral central charge
phases (`c_- = 1, 2, 3`), Gauss sums, and the sign distinction between `(S T)³ = τ · 1` and
`(Sᴴ T)³ = τ · C` (which coincide at `N = 2` where `C = 1`, and separate at `N = 3, 4` where
`C ≠ 1`). -/
theorem sunOne_low_rank_modular_checks :
    (sunOneChiralPhase 2 = Complex.exp (Real.pi * Complex.I / 4) ∧
      chargeConjMatrix 2 = 1 ∧
      (sunOneS 2 * sunOneT 2) ^ 3 = sunOneChiralPhase 2 • (sunOneS 2 * sunOneS 2)) ∧
    (sunOneChiralPhase 3 = Complex.I ∧
      chargeConjMatrix 3 ≠ 1 ∧
      (sunOneS 3 * sunOneT 3) ^ 3 = Complex.I • (1 : Matrix (ZMod 3) (ZMod 3) ℂ) ∧
      ((sunOneS 3)ᴴ * sunOneT 3) ^ 3 = Complex.I • chargeConjMatrix 3 ∧
      (sunOneS 3 * sunOneT 3) ^ 3 ≠ Complex.I • chargeConjMatrix 3) ∧
    (sunOneChiralPhase 4 = Complex.exp (3 * Real.pi * Complex.I / 4) ∧
      chargeConjMatrix 4 ≠ 1 ∧
      (sunOneS 4 * sunOneT 4) ^ 3 = sunOneChiralPhase 4 • (1 : Matrix (ZMod 4) (ZMod 4) ℂ) ∧
      ((sunOneS 4)ᴴ * sunOneT 4) ^ 3 = sunOneChiralPhase 4 • chargeConjMatrix 4 ∧
      (sunOneS 4 * sunOneT 4) ^ 3 ≠ sunOneChiralPhase 4 • chargeConjMatrix 4) := by
  have hτ2 : sunOneChiralPhase 2 = Complex.exp (Real.pi * Complex.I / 4) := by
    rw [sunOneChiralPhase_eq]; congr 1; push_cast; ring
  have hC2 : chargeConjMatrix 2 = 1 := by
    ext a b
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl <;>
      simp [chargeConjMatrix]
    decide
  have hτ3 : sunOneChiralPhase 3 = Complex.I := by
    rw [sunOneChiralPhase_eq, show 2 * Real.pi * Complex.I * ((((3 : ℕ) : ℤ) - 1 : ℤ) : ℂ) / 8 =
        Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hC3 : chargeConjMatrix 3 ≠ 1 := fun h => by
    have h11 := congrFun (congrFun h 1) 1
    simp [chargeConjMatrix, show (1 : ZMod 3) + 1 ≠ 0 by decide] at h11
  have hτ4 : sunOneChiralPhase 4 = Complex.exp (3 * Real.pi * Complex.I / 4) := by
    rw [sunOneChiralPhase_eq]; congr 1; push_cast; ring
  have hC4 : chargeConjMatrix 4 ≠ 1 := fun h => by
    have h11 := congrFun (congrFun h 1) 1
    simp [chargeConjMatrix, show (1 : ZMod 4) + 1 ≠ 0 by decide] at h11
  have hm2 := sunOne_modular_ST_cube 2
  have hm3 := sunOne_modular_ST_cube 3
  have hm4 := sunOne_modular_ST_cube 4
  refine ⟨⟨hτ2, hC2, by rw [sunOneS_sq, hC2]; exact hm2.1⟩,
    ⟨hτ3, hC3, by rw [← hτ3]; exact hm3.1, by rw [← hτ3]; exact hm3.2.1, fun h => by
      rw [hm3.1, hτ3] at h
      have h11 := congrFun (congrFun h 1) 1
      simp [chargeConjMatrix, show (1 : ZMod 3) + 1 ≠ 0 by decide] at h11⟩,
    ⟨hτ4, hC4, hm4.1, hm4.2.1, fun h => by
      rw [hm4.1] at h
      have h11 := congrFun (congrFun h 1) 1
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, chargeConjMatrix,
        Matrix.of_apply, show (1 : ZMod 4) + 1 ≠ 0 by decide, ↓reduceIte, mul_zero] at h11
      rw [hτ4] at h11; exact Complex.exp_ne_zero _ h11⟩⟩

end EverythingIsALie.TQFT.SUNLevelOne
