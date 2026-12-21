/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.AbelianTQFTCondensation

/-!
# Even-Order Minimal Abelian TQFTs, Quadratic Gauss Sums, & All-Order ABJ Bridge

Completes `AbelianTQFTCondensation.lean` from odd order `M` to all orders `M ≥ 1`:
1. **Even-Order Minimal Abelian MTC `𝒜^{M, p}` (`Even M`, `2 ≤ M`):** Bosonic topological spin
   `θ^{even}_{M,p}(a) = exp(π i p a² / M)`, exact `M`-periodicity, unit norm, `θ(-a) = θ(a)`,
   exact ribbon identity `θ(a + b) / (θ(a) θ(b)) = B_{M,p}(a, b)`, and contrast with the
   antiperiodicity of the unshifted formula when `M` and `p` are both odd.
2. **Quadratic Gauss Sums & Modular `(S T)³` Relations:** `|G(M, p)|² = M`, `‖G(M, p)‖ = √M`,
   and exact modular relations `(S T)³ = τ · 1` and `(Sᴴ T)³ = τ · C = τ · S²`
   (`τ = G(M, p) / √M`), with explicit chiral central charge witnesses for Semion
   `𝒜^{2,1} = U(1)₂`, `𝒜^{2,-1}`, and `U(1)₄ = 𝒜^{4,1}`.
3. **Stacking `𝒜^{M, p} ⊠ 𝒜^{M, -p}` & Twisted vs. Untwisted SymTFT Separation:** For every
   even `M ≥ 2` and coprime `p`, `Δ = {(a, a)}` is a maximal bosonic Lagrangian subgroup of order
   `M`, while `𝒜^{M, p} ⊠ 𝒜^{M, -p}` admits NO spin-preserving map into untwisted `Z(Vec_{ℤ_M})`
   (`θ(1, 0)^M = -1` vs `θ_SymTFT^M = 1`), specializing at `M = 2` to Double Semion vs. Toric Code.
4. **Unified All-Order Minimal Abelian TQFT & ABJ Non-Invertible Defect Bridge:** Unifies odd and
   even `M ≥ 1` via `unifiedTheta`, proves the exact odd/even stacking dichotomy, and attaches the
   full modular TQFT and condensation package to every `ABJDefect`, instantiated on QED axial
   defects for `M = 2, 3, 4, 5, 6`.
-/

namespace EverythingIsALie.TQFT.EvenAbelianTQFT
open EverythingIsALie.GeneralizedSymmetries

open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open scoped Matrix

private lemma zmodPhase_intCast' {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    zmodPhase M (z : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ))) := by
  have : NeZero M := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
      (M : ℤ) ∣ (z - (((z : ZMod M).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod M).val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : z = (((z : ZMod M).val : ℕ) : ℤ) + (M : ℤ) * q)
  have hdiff : 2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((((z : ZMod M).val : ℕ) : ℂ) / (M : ℂ)) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by rw [hqC]; field_simp [hM0]
  unfold zmodPhase; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 1. Even-Order Minimal Abelian MTC `𝒜^{M, p}` -/

/-- Bosonic topological spin `θ^{even}_{M,p}(a) = exp(π i p a² / M)` of `𝒜^{M, p}` for even `M`. -/
noncomputable def evenTheta (M : ℕ) (p : ℤ) (a : ZMod M) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (p : ℂ) * ((a.val : ℂ) ^ 2) / (M : ℂ))

/-- **Well-Definedness on `ℤ / Mℤ`:** For even `M ≥ 2`, `evenTheta M p (z : ZMod M)` depends
only on `z mod M` and equals `exp(π i p z² / M)`. -/
theorem evenTheta_intCast {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p z : ℤ) :
    evenTheta M p (z : ZMod M) =
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * ((z : ℂ) ^ 2) / (M : ℂ)) := by
  have : NeZero M := ⟨by omega⟩; rcases heven with ⟨k, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
      ((k + k : ℕ) : ℤ) ∣ (z - (((z : ZMod (k + k)).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod (k + k)).val : ℕ) : ℂ) + ((k + k : ℕ) : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith :
      z = (((z : ZMod (k + k)).val : ℕ) : ℤ) + ((k + k : ℕ) : ℤ) * q)
  have hdiff :
      Real.pi * Complex.I * (p : ℂ) * ((z : ℂ) ^ 2) / ((k + k : ℕ) : ℂ) =
      Real.pi * Complex.I * (p : ℂ) * ((((z : ZMod (k + k)).val : ℕ) : ℂ) ^ 2) / ((k + k : ℕ) : ℂ) +
      ((p * (q * (((z : ZMod (k + k)).val : ℕ) : ℤ) + q ^ 2 * (k : ℤ)) : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by rw [hqC]; push_cast; field_simp [hk0]; ring
  unfold evenTheta; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Exact `M`-Periodicity for Even `M`:** `exp(π i p (z + M)² / M) = exp(π i p z² / M)`. -/
theorem evenTheta_add_M {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p z : ℤ) :
    Complex.exp (Real.pi * Complex.I * (p : ℂ) * (((z + (M : ℤ) : ℤ) : ℂ) ^ 2) / (M : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * ((z : ℂ) ^ 2) / (M : ℂ)) := by
  rw [← evenTheta_intCast hM heven, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, evenTheta_intCast hM heven]
theorem evenTheta_zero (M : ℕ) (p : ℤ) : evenTheta M p 0 = 1 := by simp [evenTheta]
theorem evenTheta_ne_zero (M : ℕ) (p : ℤ) (a : ZMod M) : evenTheta M p a ≠ 0 := Complex.exp_ne_zero _
theorem evenTheta_star (M : ℕ) (p : ℤ) (a : ZMod M) : star (evenTheta M p a) = evenTheta M (-p) a := by
  unfold evenTheta; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]; ring
theorem evenTheta_mul_star (M : ℕ) (p : ℤ) (a : ZMod M) : evenTheta M p a * star (evenTheta M p a) = 1 := by
  rw [evenTheta_star]; unfold evenTheta; rw [← Complex.exp_add]
  rw [show Real.pi * Complex.I * (p : ℂ) * ((a.val : ℂ) ^ 2) / (M : ℂ) +
      Real.pi * Complex.I * ((-p : ℤ) : ℂ) * ((a.val : ℂ) ^ 2) / (M : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
theorem evenTheta_norm (M : ℕ) (p : ℤ) (a : ZMod M) : ‖evenTheta M p a‖ = 1 := by
  unfold evenTheta
  rw [show Real.pi * Complex.I * (p : ℂ) * ((a.val : ℂ) ^ 2) / (M : ℂ) =
      (((Real.pi * (p : ℝ) * ((a.val : ℝ) ^ 2) / (M : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
theorem evenTheta_neg {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p : ℤ) (a : ZMod M) : evenTheta M p (-a) = evenTheta M p a := by
  have : NeZero M := ⟨by omega⟩
  rw [show -a = ((-(a.val : ℤ) : ℤ) : ZMod M) by simp, evenTheta_intCast hM heven]; unfold evenTheta; congr 1; push_cast; ring

/-- **Exact Ribbon Identity for Even `M`:** `θ(a + b) = θ(a) θ(b) B_{M,p}(a, b)`. -/
theorem evenTheta_add {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p : ℤ) (a b : ZMod M) :
    evenTheta M p (a + b) = evenTheta M p a * evenTheta M p b * tqftBraiding M p a b := by
  have : NeZero M := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show a + b = (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod M) by simp, evenTheta_intCast hM heven]
  unfold tqftBraiding
  rw [show (p : ZMod M) * a * b = ((p * (a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod M) by simp,
    zmodPhase_intCast' hM]
  unfold evenTheta; rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM0]; ring

theorem evenTheta_div_mul {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p : ℤ) (a b : ZMod M) :
    evenTheta M p (a + b) / (evenTheta M p a * evenTheta M p b) = tqftBraiding M p a b := by
  rw [evenTheta_add hM heven, mul_div_cancel_left₀ _
    (mul_ne_zero (evenTheta_ne_zero M p a) (evenTheta_ne_zero M p b))]

theorem evenTheta_sq {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a : ZMod M) :
    evenTheta M p a ^ 2 = tqftSpin M p a := by
  have : NeZero M := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold evenTheta tqftSpin
  rw [show (p : ZMod M) * a * a = ((p * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ZMod M) by simp,
    zmodPhase_intCast' hM, sq, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM0]; ring

/-- **Odd-Order Antiperiodicity Contrast:** When both `M` and `p` are odd, `exp(π i p z² / M)`
is antiperiodic under `z ↦ z + M` (the spin-TQFT fermion sign), explaining why odd `M` requires
the `2⁻¹`-normalized spin `tqftHalfSpin`. -/
theorem odd_naive_theta_antiperiodic {M : ℕ} (hM : 1 ≤ M) (hoddM : Odd M) {p : ℤ} (hoddp : Odd p)
    (z : ℤ) :
    Complex.exp (Real.pi * Complex.I * (p : ℂ) * (((z + (M : ℤ) : ℤ) : ℂ) ^ 2) / (M : ℂ)) =
      -Complex.exp (Real.pi * Complex.I * (p : ℂ) * ((z : ℂ) ^ 2) / (M : ℂ)) := by
  rcases hoddM with ⟨k, rfl⟩; rcases hoddp with ⟨r, rfl⟩
  have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hexp :
      Real.pi * Complex.I * ((2 * r + 1 : ℤ) : ℂ) *
          (((z + ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2) / ((2 * k + 1 : ℕ) : ℂ) =
      Real.pi * Complex.I * ((2 * r + 1 : ℤ) : ℂ) * ((z : ℂ) ^ 2) / ((2 * k + 1 : ℕ) : ℂ) +
      (((2 * r + 1) * z + (2 * r + 1) * (k : ℤ) + r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
      Real.pi * Complex.I := by push_cast; field_simp [h2k1]; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_pi_mul_I, mul_neg_one]

/-! ### 2. Quadratic Gauss Sums & Modular `(S T)³` Relations -/

private lemma ribbon_gaussSum_normSq {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M)
    {θ : ZMod M → ℂ} (hzero : θ 0 = 1)
    (hadd : ∀ a b, θ (a + b) = θ a * θ b * tqftBraiding M p a b)
    (hunit : ∀ a, θ a * star (θ a) = 1) : Complex.normSq (∑ a : ZMod M, θ a) = (M : ℝ) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  have hC : (Complex.normSq (∑ a : ZMod M, θ a) : ℂ) = (M : ℂ) := by
    rw [← Complex.mul_conj]; change (∑ a : ZMod M, θ a) * star (∑ a : ZMod M, θ a) = (M : ℂ)
    rw [star_sum, Finset.sum_mul_sum]
    have hreindex : ∑ a : ZMod M, ∑ b : ZMod M, θ a * star (θ b) =
        ∑ b : ZMod M, ∑ c : ZMod M, θ (b + c) * star (θ b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)).symm
    have hrib : ∀ b c : ZMod M, θ (b + c) * star (θ b) = θ c * tqftBraiding M p c b := fun b c => by
      rw [hadd b c, hχ.symm b c]; linear_combination (θ c * tqftBraiding M p c b) * hunit b
    rw [hreindex]; simp_rw [hrib]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
    rw [Finset.sum_eq_single (0 : ZMod M)]
    · simp [hzero]
    · intro c _ hc; simp [hc]
    · simp
  exact_mod_cast hC

private lemma norm_and_phase_of_normSq {M : ℕ} [NeZero M] {G : ℂ} (h : Complex.normSq G = (M : ℝ)) :
    ‖G‖ = Real.sqrt M ∧ ‖G / (Real.sqrt M : ℂ)‖ = 1 := by
  have hnorm : ‖G‖ = Real.sqrt M := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, h]
  have hpos : 0 < Real.sqrt M :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  exact ⟨hnorm, by rw [norm_div, hnorm, Complex.norm_of_nonneg (le_of_lt hpos), div_self (ne_of_gt hpos)]⟩

private lemma ribbon_modular_ST_cube {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M)
    {θ : ZMod M → ℂ} (hneg : ∀ a, θ (-a) = θ a)
    (hadd : ∀ a b, θ (a + b) = θ a * θ b * tqftBraiding M p a b)
    (hunit : ∀ a, θ a * star (θ a) = 1) :
    let S := sMatrix M p; let T := Matrix.diagonal θ
    let τ := (∑ a : ZMod M, θ a) / (Real.sqrt M : ℂ)
    (S * T) ^ 3 = τ • (1 : Matrix (ZMod M) (ZMod M) ℂ) ∧
    (Sᴴ * T) ^ 3 = τ • chargeConjMatrix M ∧ (Sᴴ * T) ^ 3 = τ • (S * S) := by
  intro S T τ
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsq : ((Real.sqrt M : ℂ)) ^ 2 = (M : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M)
  have hsqrt0 : (Real.sqrt M : ℂ) ≠ 0 := fun h => hM0 (by rw [← hsq, h, zero_pow (by decide)])
  have hSTS : ∀ a c : ZMod M, (S * T * S) a c =
      ((∑ u : ZMod M, θ u) / (M : ℂ)) * star (θ a) * star (θ c) * star (tqftBraiding M p a c) := fun a c => by
    have hterm : ∀ b : ZMod M, (S * T) a b * S b c =
        (((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt M : ℂ)⁻¹)) * (θ b * tqftBraiding M p (a + c) b) := fun b => by
      rw [show (S * T) a b = S a b * θ b by simp [T, Matrix.mul_apply, Matrix.diagonal_apply]]
      simp only [S, sMatrix, Matrix.of_apply]; rw [hχ.add_left, hχ.symm b c]; ring
    have hshift : ∀ b : ZMod M, θ b * tqftBraiding M p (a + c) b = θ (b + (a + c)) * star (θ (a + c)) := fun b => by
      rw [hadd b (a + c), hχ.symm b (a + c)]; linear_combination -(θ b * tqftBraiding M p (a + c) b) * hunit (a + c)
    rw [Matrix.mul_apply]; simp_rw [hterm, ← Finset.mul_sum, hshift, ← Finset.sum_mul]
    rw [Fintype.sum_equiv (Equiv.addRight (a + c)) (fun x => θ (x + (a + c))) (fun u => θ u) (fun _ => rfl),
      show star (θ (a + c)) = star (θ a) * star (θ c) * star (tqftBraiding M p a c) by rw [hadd a c, star_mul', star_mul'],
      show ((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt M : ℂ)⁻¹) = (M : ℂ)⁻¹ by rw [← mul_inv, ← sq, hsq], div_eq_mul_inv]; ring
  have hST3 : (S * T) ^ 3 = τ • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
    rw [show (S * T) ^ 3 = (S * T * S) * (T * S * T) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    ext a d; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ c : ZMod M, (S * T * S) a c * (T * S * T) c d =
        (((∑ u : ZMod M, θ u) / (M : ℂ)) * ((Real.sqrt M : ℂ)⁻¹) * star (θ a) * θ d) *
          tqftBraiding M p (d - a) c := fun c => by
      rw [hSTS a c, show (T * S * T) c d = θ c * ((Real.sqrt M : ℂ)⁻¹ * tqftBraiding M p c d) * θ d by
        simp [T, Matrix.mul_apply, Matrix.diagonal_apply, S, sMatrix]]
      have hB : star (tqftBraiding M p a c) * tqftBraiding M p c d = tqftBraiding M p (d - a) c := by
        rw [hχ.star_eq, hχ.symm c d, sub_eq_add_neg, hχ.add_left, mul_comm]
      calc _ = (((∑ u : ZMod M, θ u) / (M : ℂ)) * ((Real.sqrt M : ℂ)⁻¹) * star (θ a) * θ d) *
              (star (θ c) * θ c) * (star (tqftBraiding M p a c) * tqftBraiding M p c d) := by ring
        _ = _ := by rw [mul_comm (star (θ c)), hunit c, mul_one, hB]
    simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
    by_cases had : a = d
    · subst had; simp only [sub_self, ite_true, mul_one]
      calc _ = ((∑ u : ZMod M, θ u) / (M : ℂ)) * ((Real.sqrt M : ℂ)⁻¹) * (star (θ a) * θ a) * (M : ℂ) := by ring
        _ = τ := by rw [mul_comm (star (θ a)), hunit a, mul_one]; unfold τ; field_simp [hM0, hsqrt0]
    · simp [had, sub_ne_zero.mpr (Ne.symm had)]
  have hSstar : Sᴴ = chargeConjMatrix M * S := by
    ext a b
    have hstar_sqrt : star ((Real.sqrt M : ℂ)⁻¹) = (Real.sqrt M : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_eq_single (-a)]
    · simp only [chargeConjMatrix, Matrix.of_apply, add_neg_cancel, ite_true, one_mul,
        S, sMatrix, star_mul', hstar_sqrt]
      rw [hχ.star_eq, hχ.symm (-b) a, hχ.symm (-a) b]; congr 1; unfold tqftBraiding; congr 1; ring
    · intro x _ hx; simp [chargeConjMatrix, show a + x ≠ 0 from fun h => hx (eq_neg_of_add_eq_zero_right h)]
    · simp
  have hCS : chargeConjMatrix M * S = S * chargeConjMatrix M := by
    rw [← sMatrix_sq_eq_chargeConj hcop]; change S * S * S = S * (S * S); rw [mul_assoc]
  have hCT : chargeConjMatrix M * T = T * chargeConjMatrix M := by
    ext a b; simp only [Matrix.mul_apply, T, Matrix.diagonal_apply, chargeConjMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
      Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases h0 : a + b = 0
    · have hb : b = -a := eq_neg_of_add_eq_zero_right h0; simp [hb, hneg a]
    · simp [h0]
  have hC_comm : Commute (chargeConjMatrix M) (S * T) := by
    change chargeConjMatrix M * (S * T) = (S * T) * chargeConjMatrix M
    rw [← mul_assoc, hCS, mul_assoc, hCT, ← mul_assoc]
  have hSdagT3 : (Sᴴ * T) ^ 3 = τ • chargeConjMatrix M := by
    rw [hSstar, mul_assoc, hC_comm.mul_pow,
      show chargeConjMatrix M ^ 3 = chargeConjMatrix M by rw [pow_succ, pow_two, chargeConjMatrix_sq, one_mul],
      hST3, Matrix.mul_smul, Matrix.mul_one]
  exact ⟨hST3, hSdagT3, by rw [sMatrix_sq_eq_chargeConj hcop]; exact hSdagT3⟩

/-- Even-order quadratic Gauss sum, normalized chiral central charge phase, and modular `T`-matrix. -/
noncomputable def evenGaussSum (M : ℕ) [NeZero M] (p : ℤ) : ℂ := ∑ a : ZMod M, evenTheta M p a
noncomputable def evenChiralCentralPhase (M : ℕ) [NeZero M] (p : ℤ) : ℂ := evenGaussSum M p / (Real.sqrt M : ℂ)
noncomputable def evenTMatrix (M : ℕ) (p : ℤ) : Matrix (ZMod M) (ZMod M) ℂ := Matrix.diagonal (evenTheta M p)

theorem evenGaussSum_normSq {M : ℕ} [NeZero M] (heven : Even M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    Complex.normSq (evenGaussSum M p) = (M : ℝ) :=
  ribbon_gaussSum_normSq hcop (evenTheta_zero M p) (evenTheta_add (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) heven p) (evenTheta_mul_star M p)
theorem evenGaussSum_norm {M : ℕ} [NeZero M] (heven : Even M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    ‖evenGaussSum M p‖ = Real.sqrt M := (norm_and_phase_of_normSq (evenGaussSum_normSq heven hcop)).1
theorem evenChiralCentralPhase_norm {M : ℕ} [NeZero M] (heven : Even M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    ‖evenChiralCentralPhase M p‖ = 1 := (norm_and_phase_of_normSq (evenGaussSum_normSq heven hcop)).2
/-- **Exact Modular `(S T)³` Relations for Even-Order `𝒜^{M, p}`:**
`(S T)³ = τ · 1` and `(Sᴴ T)³ = τ · C = τ · S²` where `τ = G^{even}(M, p) / √M`. -/
theorem even_modular_ST_cube {M : ℕ} [NeZero M] (heven : Even M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (sMatrix M p * evenTMatrix M p) ^ 3 = evenChiralCentralPhase M p • (1 : Matrix (ZMod M) (ZMod M) ℂ) ∧
    ((sMatrix M p)ᴴ * evenTMatrix M p) ^ 3 = evenChiralCentralPhase M p • chargeConjMatrix M ∧
    ((sMatrix M p)ᴴ * evenTMatrix M p) ^ 3 = evenChiralCentralPhase M p • (sMatrix M p * sMatrix M p) :=
  ribbon_modular_ST_cube hcop (evenTheta_neg (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) heven p)
    (evenTheta_add (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) heven p) (evenTheta_mul_star M p)

/-- **Explicit Chiral Central Charge Witnesses:** Semion `𝒜^{2,1} = U(1)₂` (`G = 1 + i`,
`τ = e^{iπ/4}`, `c_- ≡ 1 mod 8`), `𝒜^{2,-1}` (`G = 1 - i`, `τ = e^{-iπ/4}`), and
`U(1)₄ = 𝒜^{4,1}` (`G = 2 e^{iπ/4}`, `τ = e^{iπ/4}`, `c_- ≡ 1 mod 8`). -/
theorem semion_and_u1_4_gaussSum_witnesses :
    evenGaussSum 2 1 = 1 + Complex.I ∧
    evenChiralCentralPhase 2 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ∧
    evenGaussSum 2 (-1) = 1 - Complex.I ∧
    evenChiralCentralPhase 2 (-1) = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) ∧
    evenGaussSum 4 1 = 2 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ∧
    evenChiralCentralPhase 4 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hsqrt2sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hexp_pi4 : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; push_cast; field_simp [hsqrt2]
    linear_combination (1 + Complex.I) * hsqrt2sq
  have hexp_neg_pi4 : Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    have h := congrArg star hexp_pi4
    rw [Complex.star_def, ← Complex.exp_conj] at h
    simp only [map_mul, map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I,
      ← sub_eq_add_neg] at h
    simpa [mul_neg, neg_mul] using h
  have hG21 : evenGaussSum 2 1 = 1 + Complex.I := by
    unfold evenGaussSum
    rw [show (∑ a : ZMod 2, evenTheta 2 1 a) = evenTheta 2 1 0 + evenTheta 2 1 1 from Fin.sum_univ_two _,
      evenTheta_zero]; unfold evenTheta
    simp only [ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
    rw [show Real.pi * Complex.I * 1 * 1 ^ 2 / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hG2m1 : evenGaussSum 2 (-1) = 1 - Complex.I := by
    rw [show evenGaussSum 2 (-1) = star (evenGaussSum 2 1) by simp [evenGaussSum, star_sum, evenTheta_star],
      hG21]; simp [sub_eq_add_neg]
  have hG41 : evenGaussSum 4 1 = 2 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    unfold evenGaussSum
    rw [show (∑ a : ZMod 4, evenTheta 4 1 a) =
        evenTheta 4 1 0 + evenTheta 4 1 1 + evenTheta 4 1 2 + evenTheta 4 1 3 from Fin.sum_univ_four _,
      evenTheta_zero, show evenTheta 4 1 3 = evenTheta 4 1 1 by
        simpa [show (3 : ZMod 4) = -(1 : ZMod 4) by decide] using
          evenTheta_neg (M := 4) (by omega) ⟨2, rfl⟩ 1 1,
      show evenTheta 4 1 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) by
        unfold evenTheta; rw [show (1 : ZMod 4).val = 1 by decide]; push_cast; congr 1; ring,
      show evenTheta 4 1 2 = -1 by
        unfold evenTheta; rw [show (2 : ZMod 4).val = 2 by decide]; push_cast
        rw [show Real.pi * Complex.I * 1 * (2 : ℂ) ^ 2 / 4 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]]
    ring
  have hsqrt4 : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
    exact_mod_cast (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] : Real.sqrt 4 = 2)
  exact ⟨hG21, by unfold evenChiralCentralPhase; rw [hG21, hexp_pi4]; norm_num,
    hG2m1, by unfold evenChiralCentralPhase; rw [hG2m1, hexp_neg_pi4]; norm_num,
    hG41, by unfold evenChiralCentralPhase; rw [hG41, hsqrt4]; ring⟩

/-! ### 3. Stacking `𝒜^{M, p} ⊠ 𝒜^{M, -p}` & Twisted vs. Untwisted SymTFT Separation -/

/-- Stacked topological spin on `𝒜^{M, p} ⊠ 𝒜^{M, -p}` for even `M`. -/
noncomputable def evenStackedSpin (M : ℕ) (p : ℤ) (x : ZMod M × ZMod M) : ℂ :=
  evenTheta M p x.1 * evenTheta M (-p) x.2

theorem evenStackedSpin_add {M : ℕ} (hM : 1 ≤ M) (heven : Even M) (p : ℤ) (x y : ZMod M × ZMod M) :
    evenStackedSpin M p (x + y) =
      evenStackedSpin M p x * evenStackedSpin M p y * stackedBraiding M p x y := by
  unfold evenStackedSpin stackedBraiding
  rw [Prod.fst_add, Prod.snd_add, evenTheta_add hM heven p, evenTheta_add hM heven (-p)]; ring

theorem diagonalSubgroup_card (M : ℕ) [NeZero M] : Nat.card (diagonalSubgroup M) = M := by
  let e : diagonalSubgroup M ≃ ZMod M :=
    ⟨fun x => x.1.1, fun a => ⟨(a, a), rfl⟩,
     fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl (by simpa [diagonalSubgroup] using h)), fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

theorem diagonalSubgroup_self_orthogonal {M : ℕ} (hM : 1 ≤ M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) (x : ZMod M × ZMod M) :
    (∀ y ∈ diagonalSubgroup M, stackedBraiding M p x y = 1) ↔ x ∈ diagonalSubgroup M := by
  have hχ := tqftBraiding_isNondegenSymmBicharacter hM hcop
  have hdiag : ∀ b : ZMod M, stackedBraiding M p x (b, b) = tqftBraiding M p (x.1 - x.2) b := fun b => by
    unfold stackedBraiding tqftBraiding
    rw [show ((-p : ℤ) : ZMod M) * x.2 * b = -((p : ZMod M) * x.2 * b) by push_cast; ring]
    have h1 := ((zmodBicharacter_spec hM).add_left ((p : ZMod M) * x.1 * b)
      (-((p : ZMod M) * x.2 * b)) 1).symm
    simp only [zmodBicharacter, mul_one] at h1; rw [h1]; congr 1; ring
  refine ⟨fun h => sub_eq_zero.mp ((tqftBraiding_nondegen hM hcop (x.1 - x.2)).mp fun b => by
      rw [← hdiag b]; exact h (b, b) rfl), fun hx y hy => ?_⟩
  change x.1 = x.2 at hx; change y.1 = y.2 at hy
  rw [(Prod.ext rfl hy.symm : y = (y.1, y.1)), hdiag, hx, sub_self]; exact hχ.zero_left y.1

private lemma ribbon_diagonal_isMaximalBosonicLagrangian {M : ℕ} [NeZero M] {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) {σ : ZMod M × ZMod M → ℂ}
    (hbos : ∀ x ∈ diagonalSubgroup M, σ x = 1)
    (hadd : ∀ x y, σ (x + y) = σ x * σ y * stackedBraiding M p x y) :
    (∀ x ∈ diagonalSubgroup M, σ x = 1) ∧ Nat.card (diagonalSubgroup M) = M ∧
    (∀ x : ZMod M × ZMod M, (∀ y ∈ diagonalSubgroup M, stackedBraiding M p x y = 1) ↔ x ∈ diagonalSubgroup M) ∧
    (∀ L : AddSubgroup (ZMod M × ZMod M), diagonalSubgroup M ≤ L → (∀ x ∈ L, σ x = 1) → L = diagonalSubgroup M) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  exact ⟨hbos, diagonalSubgroup_card M, diagonalSubgroup_self_orthogonal hM hcop,
    fun L hle hLbos => le_antisymm (fun x hx => (diagonalSubgroup_self_orthogonal hM hcop x).mp fun y hy => by
      have hxy := hadd x y
      rw [hLbos (x + y) (L.add_mem hx (hle hy)), hLbos x hx, hLbos y (hle hy), mul_one, one_mul] at hxy
      exact hxy.symm) hle⟩

/-- **Maximal Bosonic Lagrangian Subgroup in `𝒜^{M, p} ⊠ 𝒜^{M, -p}` (Even `M`):**
`Δ = {(a, a)}` consists solely of bosons, has order `M`, is self-orthogonal, and is maximal. -/
theorem even_diagonalSubgroup_isMaximalBosonicLagrangian {M : ℕ} [NeZero M] (heven : Even M)
    {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (∀ x ∈ diagonalSubgroup M, evenStackedSpin M p x = 1) ∧ Nat.card (diagonalSubgroup M) = M ∧
    (∀ x : ZMod M × ZMod M, (∀ y ∈ diagonalSubgroup M, stackedBraiding M p x y = 1) ↔ x ∈ diagonalSubgroup M) ∧
    (∀ L : AddSubgroup (ZMod M × ZMod M), diagonalSubgroup M ≤ L →
      (∀ x ∈ L, evenStackedSpin M p x = 1) → L = diagonalSubgroup M) :=
  ribbon_diagonal_isMaximalBosonicLagrangian hcop
    (fun x hx => by change x.1 = x.2 at hx; unfold evenStackedSpin; rw [← hx, ← evenTheta_star, evenTheta_mul_star])
    (evenStackedSpin_add (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) heven p)

/-- Every anyon spin in untwisted `Z(Vec_{ℤ_M})` is an `M`-th root of unity (`θ(y)^M = 1`). -/
theorem topologicalSpin_pow_eq_one {M : ℕ} (hM : 1 ≤ M) (y : LineCharge M) :
    topologicalSpin M y ^ M = 1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [topologicalSpin_eq_exp hM, ← Complex.exp_nat_mul,
    show (M : ℂ) * (2 * Real.pi * Complex.I * (((y.1.val : ℂ) * (y.2.val : ℂ)) / (M : ℂ))) =
      (((y.1.val * y.2.val : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hM0]]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- For every even `M ≥ 2` and coprime `p`, `(1, 0)` in `𝒜^{M, p} ⊠ 𝒜^{M, -p}` has `θ(1, 0)^M = -1`. -/
theorem evenStackedSpin_one_zero_pow {M : ℕ} (hM : 2 ≤ M) (heven : Even M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) : evenStackedSpin M p ((1 : ZMod M), 0) ^ M = -1 := by
  have : Fact (1 < M) := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hoddp : Odd p := by
    rcases heven with ⟨k, rfl⟩
    have hndvd : ¬ (2 ∣ p.natAbs) := fun h2 => by
      have h2M : 2 ∣ k + k := ⟨k, by omega⟩
      have := Nat.dvd_gcd h2 h2M; rw [hcop.gcd_eq_one] at this; omega
    have h1 : p.natAbs % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun ⟨r, hr⟩ => hndvd ⟨r, by omega⟩)
    exact Int.odd_iff.mpr (by omega)
  rcases hoddp with ⟨r, rfl⟩
  unfold evenStackedSpin; rw [evenTheta_zero, mul_one]; unfold evenTheta
  rw [ZMod.val_one, ← Complex.exp_nat_mul,
    show (M : ℂ) * (Real.pi * Complex.I * ((2 * r + 1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / (M : ℂ)) =
      (r : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; field_simp [hM0],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

/-- **Sharp Odd vs. Even Stacking Obstruction:** For EVERY even `M ≥ 2` and `gcd(|p|, M) = 1`,
`𝒜^{M, p} ⊠ 𝒜^{M, -p}` admits NO spin-preserving map into untwisted `Z(Vec_{ℤ_M})`. -/
theorem even_stack_not_equiv_untwisted_symtft {M : ℕ} (hM : 2 ≤ M) (heven : Even M) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) :
    ¬ ∃ f : ZMod M × ZMod M → LineCharge M,
      ∀ x : ZMod M × ZMod M, topologicalSpin M (f x) = evenStackedSpin M p x := by
  rintro ⟨f, hf⟩
  have h1 := topologicalSpin_pow_eq_one (by omega : 1 ≤ M) (f ((1 : ZMod M), 0))
  rw [hf ((1 : ZMod M), 0), evenStackedSpin_one_zero_pow hM heven hcop] at h1; norm_num at h1

/-- **Double Semion vs. Toric Code (`M = 2, p = 1`):** Double Semion `𝒜^{2,1} ⊠ 𝒜^{2,-1}` has
spins `{1, i, -i, 1}` (zero fermions), whereas Toric Code `Z(Vec_{ℤ_2})` has a fermion `(1, 1)`
with spin `-1`; hence no spin-preserving bijection exists between them. -/
theorem doubleSemion_vs_toricCode :
    evenStackedSpin 2 1 (0, 0) = 1 ∧ evenStackedSpin 2 1 (1, 0) = Complex.I ∧
    evenStackedSpin 2 1 (0, 1) = -Complex.I ∧ evenStackedSpin 2 1 (1, 1) = 1 ∧
    (∀ x : ZMod 2 × ZMod 2, evenStackedSpin 2 1 x ≠ -1) ∧
    topologicalSpin 2 ((1 : ZMod 2), (1 : ZMod 2)) = -1 ∧
    ¬ ∃ f : (ZMod 2 × ZMod 2) ≃ LineCharge 2,
      ∀ x : ZMod 2 × ZMod 2, topologicalSpin 2 (f x) = evenStackedSpin 2 1 x := by
  have h1 : evenTheta 2 1 1 = Complex.I := by
    unfold evenTheta; simp only [ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
    rw [show Real.pi * Complex.I * 1 * 1 ^ 2 / 2 = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have hm1 : evenTheta 2 (-1) 1 = -Complex.I := by rw [← evenTheta_star, h1, Complex.star_def, Complex.conj_I]
  have s00 : evenStackedSpin 2 1 (0, 0) = 1 := by simp [evenStackedSpin, evenTheta_zero]
  have s10 : evenStackedSpin 2 1 (1, 0) = Complex.I := by simp [evenStackedSpin, evenTheta_zero, h1]
  have s01 : evenStackedSpin 2 1 (0, 1) = -Complex.I := by simp [evenStackedSpin, evenTheta_zero, hm1]
  have s11 : evenStackedSpin 2 1 (1, 1) = 1 := by simp [evenStackedSpin, h1, hm1]
  refine ⟨s00, s10, s01, s11, fun ⟨a, b⟩ => ?_, su2_ast_spin_lattice_not_bosonic_lagrangian.2.2.1,
    fun ⟨f, hf⟩ => even_stack_not_equiv_untwisted_symtft (M := 2) (by omega) ⟨1, rfl⟩ (p := 1) (by decide) ⟨f, hf⟩⟩
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl
  · rw [s00]; norm_num
  · rw [s01]; intro h; simpa using congrArg Complex.re h
  · rw [s10]; intro h; simpa using congrArg Complex.re h
  · rw [s11]; norm_num

/-! ### 4. Unified All-Order Minimal Abelian TQFT & ABJ Non-Invertible Defect Bridge -/

/-- Unified bosonic spin, Gauss sum, chiral central phase, `T`-matrix, and stacked spin (`M ≥ 1`). -/
noncomputable def unifiedTheta (M : ℕ) (p : ℤ) (a : ZMod M) : ℂ := if Even M then evenTheta M p a else tqftHalfSpin M p a
noncomputable def unifiedGaussSum (M : ℕ) [NeZero M] (p : ℤ) : ℂ := ∑ a : ZMod M, unifiedTheta M p a
noncomputable def unifiedChiralCentralPhase (M : ℕ) [NeZero M] (p : ℤ) : ℂ := unifiedGaussSum M p / (Real.sqrt M : ℂ)
noncomputable def unifiedTMatrix (M : ℕ) (p : ℤ) : Matrix (ZMod M) (ZMod M) ℂ := Matrix.diagonal (unifiedTheta M p)
noncomputable def unifiedStackedSpin (M : ℕ) (p : ℤ) (x : ZMod M × ZMod M) : ℂ := unifiedTheta M p x.1 * unifiedTheta M (-p) x.2

theorem unifiedTheta_zero (M : ℕ) (p : ℤ) : unifiedTheta M p 0 = 1 := by
  unfold unifiedTheta; split_ifs <;> simp [evenTheta_zero, tqftHalfSpin_zero]
theorem unifiedTheta_neg {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a : ZMod M) : unifiedTheta M p (-a) = unifiedTheta M p a := by
  unfold unifiedTheta; split_ifs with h <;> [exact evenTheta_neg hM h p a; exact tqftHalfSpin_neg M p a]
theorem unifiedTheta_star {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a : ZMod M) : star (unifiedTheta M p a) = unifiedTheta M (-p) a := by
  unfold unifiedTheta; split_ifs with h
  · exact evenTheta_star M p a
  · unfold tqftHalfSpin
    have hstar := (zmodBicharacter_spec hM).star_eq ((p : ZMod M) * invTwo M * a * a) 1
    simp only [zmodBicharacter, mul_one] at hstar; rw [hstar]; congr 1; push_cast; ring
theorem unifiedTheta_mul_star {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a : ZMod M) : unifiedTheta M p a * star (unifiedTheta M p a) = 1 := by
  unfold unifiedTheta; split_ifs with h
  · exact evenTheta_mul_star M p a
  · unfold tqftHalfSpin
    have h1 := (zmodBicharacter_spec hM).star_eq ((p : ZMod M) * invTwo M * a * a) 1
    have h2 := (zmodBicharacter_spec hM).add_left ((p : ZMod M) * invTwo M * a * a) (-((p : ZMod M) * invTwo M * a * a)) 1
    simp only [zmodBicharacter, mul_one, add_neg_cancel] at h1 h2; rw [h1, ← h2]; simp [zmodPhase]
theorem unifiedTheta_add {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a b : ZMod M) :
    unifiedTheta M p (a + b) = unifiedTheta M p a * unifiedTheta M p b * tqftBraiding M p a b := by
  unfold unifiedTheta; split_ifs with h <;>
    [exact evenTheta_add hM h p a b; exact tqftHalfSpin_add hM (Nat.not_even_iff_odd.mp h) p a b]
theorem unifiedTheta_sq {M : ℕ} (hM : 1 ≤ M) (p : ℤ) (a : ZMod M) : unifiedTheta M p a ^ 2 = tqftSpin M p a := by
  unfold unifiedTheta; split_ifs with h <;>
    [exact evenTheta_sq hM p a; exact tqftHalfSpin_sq hM (Nat.not_even_iff_odd.mp h) p a]

/-- **All-Order Quadratic Gauss Sum Norm & Modular `(S T)³` Relations (`M ≥ 1`, `gcd(|p|, M) = 1`).** -/
theorem unifiedGaussSum_normSq {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    Complex.normSq (unifiedGaussSum M p) = (M : ℝ) :=
  ribbon_gaussSum_normSq hcop (unifiedTheta_zero M p)
    (unifiedTheta_add (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) p)
    (unifiedTheta_mul_star (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) p)
theorem unifiedGaussSum_norm {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    ‖unifiedGaussSum M p‖ = Real.sqrt M := (norm_and_phase_of_normSq (unifiedGaussSum_normSq hcop)).1
theorem unifiedChiralCentralPhase_norm {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    ‖unifiedChiralCentralPhase M p‖ = 1 := (norm_and_phase_of_normSq (unifiedGaussSum_normSq hcop)).2
theorem unified_modular_ST_cube {M : ℕ} [NeZero M] {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (sMatrix M p * unifiedTMatrix M p) ^ 3 = unifiedChiralCentralPhase M p • (1 : Matrix (ZMod M) (ZMod M) ℂ) ∧
    ((sMatrix M p)ᴴ * unifiedTMatrix M p) ^ 3 = unifiedChiralCentralPhase M p • chargeConjMatrix M ∧
    ((sMatrix M p)ᴴ * unifiedTMatrix M p) ^ 3 = unifiedChiralCentralPhase M p • (sMatrix M p * sMatrix M p) :=
  ribbon_modular_ST_cube hcop (unifiedTheta_neg (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) p)
    (unifiedTheta_add (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) p)
    (unifiedTheta_mul_star (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) p)

theorem unified_diagonalSubgroup_isMaximalBosonicLagrangian {M : ℕ} [NeZero M] {p : ℤ}
    (hcop : Nat.Coprime p.natAbs M) :
    (∀ x ∈ diagonalSubgroup M, unifiedStackedSpin M p x = 1) ∧ Nat.card (diagonalSubgroup M) = M ∧
    (∀ x : ZMod M × ZMod M, (∀ y ∈ diagonalSubgroup M, stackedBraiding M p x y = 1) ↔ x ∈ diagonalSubgroup M) ∧
    (∀ L : AddSubgroup (ZMod M × ZMod M), diagonalSubgroup M ≤ L →
      (∀ x ∈ L, unifiedStackedSpin M p x = 1) → L = diagonalSubgroup M) :=
  let hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  ribbon_diagonal_isMaximalBosonicLagrangian hcop
    (fun x hx => by change x.1 = x.2 at hx; unfold unifiedStackedSpin; rw [← hx, ← unifiedTheta_star hM, unifiedTheta_mul_star hM])
    (fun x y => by unfold unifiedStackedSpin stackedBraiding; rw [Prod.fst_add, Prod.snd_add, unifiedTheta_add hM p, unifiedTheta_add hM (-p)]; ring)

/-- **Exact Odd vs. Even Stacking Dichotomy:** For `gcd(|p|, M) = 1`, odd `M` yields an explicit
braided equivalence `𝒜^{M, p} ⊠ 𝒜^{M, -p} ≃+ Z(Vec_{ℤ_M})`, whereas even `M` admits no
spin-preserving map into untwisted `Z(Vec_{ℤ_M})`. -/
theorem stacking_odd_even_dichotomy {M : ℕ} (hM : 1 ≤ M) {p : ℤ} (hcop : Nat.Coprime p.natAbs M) :
    (Odd M → ∃ e : (ZMod M × ZMod M) ≃+ LineCharge M,
      (∀ x, topologicalSpin M (e x) = unifiedStackedSpin M p x) ∧
      (∀ x y, symtftBraiding M (e x) (e y) = stackedBraiding M p x y) ∧
      AddSubgroup.map e.toAddMonoidHom (diagonalSubgroup M) = pureMagneticSubgroup M) ∧
    (Even M → ¬ ∃ f : ZMod M × ZMod M → LineCharge M,
      ∀ x, topologicalSpin M (f x) = unifiedStackedSpin M p x) := by
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have hsp : ∀ x, unifiedStackedSpin M p x = stackedSpin M p x := fun x => by
      simp [unifiedStackedSpin, stackedSpin, unifiedTheta, Nat.not_even_iff_odd.mpr hodd]
    exact ⟨stackEquivSymTFT hodd hcop, fun x => by rw [hsp]; exact stackEquivSymTFT_preserves_spin hM hodd hcop x,
      stackEquivSymTFT_preserves_braiding hM hodd hcop, stackEquivSymTFT_map_diagonal hodd hcop⟩
  · have hM2 : 2 ≤ M := by rcases heven with ⟨k, rfl⟩; omega
    have hsp : ∀ x, unifiedStackedSpin M p x = evenStackedSpin M p x := fun x => by
      simp [unifiedStackedSpin, evenStackedSpin, unifiedTheta, heven]
    rintro ⟨f, hf⟩
    exact even_stack_not_equiv_untwisted_symtft hM2 heven hcop ⟨f, fun x => by rw [← hsp]; exact hf x⟩

/-- **Unified All-Order ABJ Minimal TQFT Package:** For EVERY `ABJDefect` (odd or even order `M`),
attaches the bosonic minimal Abelian MTC `𝒜^{M, p}` with unitary `S`-matrix, exact modular
`(Sᴴ T)³ = τ · C`, Gauss sum norm `√M`, idempotent condensation projector `C_M`, maximal bosonic
diagonal Lagrangian subgroup `Δ`, and triviality iff `d.naiveGaugeInvariant`. -/
theorem all_order_abj_minimal_tqft_package (d : ABJDefect) :
    let M := abjEffectiveOrder d.N d.kABJ; let p := abjMinimalLevel d
    have : NeZero M := ⟨by have := abjEffectiveOrder_pos d.hN d.kABJ; omega⟩
    Nat.Coprime p.natAbs M ∧
    ((sMatrix M p)ᴴ * sMatrix M p = 1 ∧ sMatrix M p * (sMatrix M p)ᴴ = 1) ∧
    (∀ a b : ZMod M, unifiedTheta M p (a + b) = unifiedTheta M p a * unifiedTheta M p b * tqftBraiding M p a b) ∧
    ‖unifiedGaussSum M p‖ = Real.sqrt M ∧ ‖unifiedChiralCentralPhase M p‖ = 1 ∧
    ((sMatrix M p)ᴴ * unifiedTMatrix M p) ^ 3 = unifiedChiralCentralPhase M p • chargeConjMatrix M ∧
    (condensationMatrix M * condensationMatrix M = condensationMatrix M ∧ (condensationMatrix M)ᴴ = condensationMatrix M) ∧
    ((∀ x ∈ diagonalSubgroup M, unifiedStackedSpin M p x = 1) ∧ Nat.card (diagonalSubgroup M) = M ∧
      (∀ x : ZMod M × ZMod M, (∀ y ∈ diagonalSubgroup M, stackedBraiding M p x y = 1) ↔ x ∈ diagonalSubgroup M)) ∧
    ((M = 1 ↔ d.naiveGaugeInvariant) ∧ (sMatrix M p = 1 ↔ d.naiveGaugeInvariant) ∧
      (condensationMatrix M = 1 ↔ d.naiveGaugeInvariant)) := by
  intro M p; have hM : 1 ≤ M := abjEffectiveOrder_pos d.hN d.kABJ; have : NeZero M := ⟨by omega⟩
  have hcop : Nat.Coprime p.natAbs M := abjMinimalLevel_coprime d
  have hinv : M = 1 ↔ d.naiveGaugeInvariant := abj_invertible_iff_dvd d.hN d.kABJ
  have hlag := unified_diagonalSubgroup_isMaximalBosonicLagrangian (M := M) hcop
  exact ⟨hcop, sMatrix_unitary hcop, unifiedTheta_add hM p, unifiedGaussSum_norm hcop,
    unifiedChiralCentralPhase_norm hcop, (unified_modular_ST_cube hcop).2.1,
    ⟨condensationMatrix_idempotent, condensationMatrix_hermitian M⟩, ⟨hlag.1, hlag.2.1, hlag.2.2.1⟩,
    ⟨hinv, (abelianTQFT_invertible_iff p).2.1.trans hinv, (abelianTQFT_invertible_iff p).2.2.trans hinv⟩⟩

/-- **Concrete QED Axial Defect Witnesses Across `M = 2, 3, 4, 5, 6`:**
4D QED (`k_ABJ = 2`) at `N = 4, 3, 8, 5, 12` yields minimal Abelian TQFTs `𝒜^{2,1}` (Semion),
`𝒜^{3,2}`, `𝒜^{4,1}` (`U(1)₄`), `𝒜^{5,2}`, and `𝒜^{6,1}` (`U(1)₆`). -/
theorem all_order_abj_qed_witnesses :
    let qed (N : ℕ) (hN : 1 ≤ N) : ABJDefect := ⟨N, hN, 1, Nat.coprime_one_left N, 2⟩
    let ok (N : ℕ) (hN : 1 ≤ N) (M : ℕ) [NeZero M] (p : ℤ) : Prop :=
      abjEffectiveOrder (qed N hN).N (qed N hN).kABJ = M ∧ abjMinimalLevel (qed N hN) = p ∧
      ¬ (qed N hN).naiveGaugeInvariant ∧ ‖unifiedGaussSum M p‖ = Real.sqrt M ∧ (sMatrix M p)ᴴ * sMatrix M p = 1
    ok 4 (by omega) 2 1 ∧ ok 3 (by omega) 3 2 ∧ ok 8 (by omega) 4 1 ∧ ok 5 (by omega) 5 2 ∧ ok 12 (by omega) 6 1 := by
  have h : ∀ (N : ℕ) (hN : 1 ≤ N) (M : ℕ) [NeZero M] (p : ℤ), abjEffectiveOrder N 2 = M →
      (2 : ℤ) / (Nat.gcd N 2 : ℤ) = p → ¬ ((N : ℤ) ∣ 2) → Nat.Coprime p.natAbs M →
      abjEffectiveOrder N 2 = M ∧ abjMinimalLevel ⟨N, hN, 1, Nat.coprime_one_left N, 2⟩ = p ∧
        ¬ (⟨N, hN, 1, Nat.coprime_one_left N, 2⟩ : ABJDefect).naiveGaugeInvariant ∧
        ‖unifiedGaussSum M p‖ = Real.sqrt M ∧ (sMatrix M p)ᴴ * sMatrix M p = 1 :=
    fun _ _ _ _ _ hM hp hndvd hcop => ⟨hM, hp, hndvd, unifiedGaussSum_norm hcop, (sMatrix_unitary hcop).1⟩
  exact ⟨h 4 (by omega) 2 1 (by decide) (by decide) (by decide) (by decide),
    h 3 (by omega) 3 2 (by decide) (by decide) (by decide) (by decide),
    h 8 (by omega) 4 1 (by decide) (by decide) (by decide) (by decide),
    h 5 (by omega) 5 2 (by decide) (by decide) (by decide) (by decide),
    h 12 (by omega) 6 1 (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 5. Master Summary Theorem -/

/-- **Master Summary Theorem for Even-Order and All-Order Minimal Abelian TQFTs.** -/
theorem even_and_all_order_abelian_tqft_master :
    (∀ (M : ℕ) [NeZero M] (heven : Even M) (p : ℤ), Nat.Coprime p.natAbs M →
      (∀ a b : ZMod M, evenTheta M p (a + b) / (evenTheta M p a * evenTheta M p b) = tqftBraiding M p a b) ∧
      Complex.normSq (evenGaussSum M p) = (M : ℝ) ∧
      ((sMatrix M p)ᴴ * evenTMatrix M p) ^ 3 = evenChiralCentralPhase M p • chargeConjMatrix M ∧
      (∀ x ∈ diagonalSubgroup M, evenStackedSpin M p x = 1) ∧ Nat.card (diagonalSubgroup M) = M ∧
      (2 ≤ M → ¬ ∃ f : ZMod M × ZMod M → LineCharge M, ∀ x, topologicalSpin M (f x) = evenStackedSpin M p x)) ∧
    (evenGaussSum 2 1 = 1 + Complex.I ∧ evenChiralCentralPhase 2 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ∧
      evenGaussSum 2 (-1) = 1 - Complex.I ∧ evenGaussSum 4 1 = 2 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) ∧
    ((∀ x : ZMod 2 × ZMod 2, evenStackedSpin 2 1 x ≠ -1) ∧
      topologicalSpin 2 ((1 : ZMod 2), (1 : ZMod 2)) = -1 ∧
      ¬ ∃ f : (ZMod 2 × ZMod 2) ≃ LineCharge 2, ∀ x, topologicalSpin 2 (f x) = evenStackedSpin 2 1 x) ∧
    (∀ d : ABJDefect,
      let M := abjEffectiveOrder d.N d.kABJ; let p := abjMinimalLevel d
      have : NeZero M := ⟨by have := abjEffectiveOrder_pos d.hN d.kABJ; omega⟩
      ((sMatrix M p)ᴴ * sMatrix M p = 1) ∧ ‖unifiedGaussSum M p‖ = Real.sqrt M ∧
      ((sMatrix M p)ᴴ * unifiedTMatrix M p) ^ 3 = unifiedChiralCentralPhase M p • chargeConjMatrix M ∧
      condensationMatrix M * condensationMatrix M = condensationMatrix M ∧
      (sMatrix M p = 1 ↔ d.naiveGaugeInvariant)) := by
  refine ⟨fun M _ heven p hcop => ?_, ?_, ?_, fun d => ?_⟩
  · have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
    have hlag := even_diagonalSubgroup_isMaximalBosonicLagrangian (M := M) heven hcop
    exact ⟨evenTheta_div_mul hM heven p, evenGaussSum_normSq heven hcop,
      (even_modular_ST_cube heven hcop).2.1, hlag.1, hlag.2.1,
      fun hM2 => even_stack_not_equiv_untwisted_symtft hM2 heven hcop⟩
  · exact ⟨semion_and_u1_4_gaussSum_witnesses.1, semion_and_u1_4_gaussSum_witnesses.2.1,
      semion_and_u1_4_gaussSum_witnesses.2.2.1, semion_and_u1_4_gaussSum_witnesses.2.2.2.2.1⟩
  · exact ⟨doubleSemion_vs_toricCode.2.2.2.2.1, doubleSemion_vs_toricCode.2.2.2.2.2.1,
      doubleSemion_vs_toricCode.2.2.2.2.2.2⟩
  · have hpkg := all_order_abj_minimal_tqft_package d
    exact ⟨hpkg.2.1.1, hpkg.2.2.2.1, hpkg.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.1.1, hpkg.2.2.2.2.2.2.2.2.2.1⟩

end EverythingIsALie.TQFT.EvenAbelianTQFT
