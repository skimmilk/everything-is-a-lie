/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.TFIMFourierModes

/-!
# Exact Bogoliubov Diagonalization of the 1+1D Transverse-Field Ising Chain

Diagonalizes the momentum-space parity-sector Hamiltonian `sectorHam L hL (sectorSign sec) g`
from `TFIMFourierModes.lean` for every `L ≥ 2`, `sec ∈ {NS, R}`, and `g : ℝ`:

1. **Exact Dispersion:** `ε(k, g) = 2 √(1 + g² - 2 g cos k)` with uniform lower bound
   `ε(k, g) ≥ 2 |1 - g|` and critical simplification `ε(k, 1) = 4 |sin(k / 2)|`.
2. **Bogoliubov Quasiparticles `η_m, η_m†`:** Exact real Bogoliubov coefficients `(u_m, v_m)`
   satisfying `u_m² + v_m² = 1`, `u_{-m} = u_m`, `v_{-m} = -v_m`, exact Hermiticity
   `(η_m)† = η_m†`, parity anticommutation `{P, η_m} = 0`, and exact CAR
   `{η_m, η_{m'}†} = δ_{m, m'}`, `{η_m, η_{m'}} = 0`, `{η_m†, η_{m'}†} = 0`.
3. **Exact Diagonal Operator Identity (`sectorHam_diagonal`):**
   `H_sec(g) = ∑_m ε̃_m (η_m† η_m - 1/2)` with `ε̃_m = ε(k_m, g)` for all `g ≥ 0` except the
   Ramond `k = 0` mode where `ε̃_0 = 2(g - 1)`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Quasiparticle Dispersion and Real Bogoliubov Coefficients -/

/-- Exact TFIM quasiparticle dispersion `ε(k, g) = 2 √(1 + g² - 2 g cos k)`. -/
noncomputable def dispersion (k g : ℝ) : ℝ :=
  2 * Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos k)

lemma dispersion_radicand_eq (k g : ℝ) :
    1 + g ^ 2 - 2 * g * Real.cos k = (g - Real.cos k) ^ 2 + (Real.sin k) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq k; nlinarith

lemma dispersion_radicand_nonneg (k g : ℝ) : 0 ≤ 1 + g ^ 2 - 2 * g * Real.cos k := by
  rw [dispersion_radicand_eq]; positivity

lemma dispersion_nonneg (k g : ℝ) : 0 ≤ dispersion k g := by unfold dispersion; positivity

lemma dispersion_sq (k g : ℝ) : (dispersion k g) ^ 2 = 4 * (1 + g ^ 2 - 2 * g * Real.cos k) := by
  unfold dispersion; rw [mul_pow, Real.sq_sqrt (dispersion_radicand_nonneg k g)]; ring

/-- Exact uniform dispersion lower bound `ε(k, g) ≥ 2 |1 - |g||` for all `k, g : ℝ`. -/
theorem dispersion_ge_two_abs_sub_abs (k g : ℝ) : 2 * abs (1 - |g|) ≤ dispersion k g := by
  unfold dispersion
  have h1 : (1 - |g|) ^ 2 ≤ 1 + g ^ 2 - 2 * g * Real.cos k := by
    have hgc : g * Real.cos k ≤ |g| := by
      calc g * Real.cos k ≤ |g * Real.cos k| := le_abs_self _
        _ = |g| * |Real.cos k| := abs_mul _ _
        _ ≤ |g| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one k) (abs_nonneg g)
        _ = |g| := mul_one _
    have hsq : |g| ^ 2 = g ^ 2 := sq_abs g
    nlinarith
  have h2 : abs (1 - |g|) ≤ Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos k) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  linarith

/-- Exact dispersion lower bound `ε(k, g) ≥ 2 |1 - g|` for all `k : ℝ` and `g ≥ 0`. -/
theorem dispersion_ge_two_abs_sub (k : ℝ) {g : ℝ} (hg : 0 ≤ g) : 2 * |1 - g| ≤ dispersion k g := by
  simpa [abs_of_nonneg hg] using dispersion_ge_two_abs_sub_abs k g

theorem dispersion_at_one (k : ℝ) : dispersion k 1 = 4 * |Real.sin (k / 2)| := by
  unfold dispersion
  have h : 1 + (1 : ℝ) ^ 2 - 2 * 1 * Real.cos k = (2 * Real.sin (k / 2)) ^ 2 := by
    have hc := Real.cos_two_mul (k / 2)
    have hs := Real.sin_sq_add_cos_sq (k / 2)
    rw [show 2 * (k / 2) = k by ring] at hc; nlinarith
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

theorem dispersion_at_zero_k (g : ℝ) : dispersion 0 g = 2 * |1 - g| := by
  unfold dispersion; rw [Real.cos_zero, show 1 + g ^ 2 - 2 * g * 1 = (1 - g) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

theorem dispersion_at_pi_k (g : ℝ) : dispersion Real.pi g = 2 * |1 + g| := by
  unfold dispersion; rw [Real.cos_pi, show 1 + g ^ 2 - 2 * g * (-1) = (1 + g) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- Signed mode energy `ε̃_m`: equals `2(g - cos k_m)` on unpaired modes (`k = 0, π`) and
`ε(k_m, g) > 0` on paired modes (`m ≠ negMode m`). -/
noncomputable def signedModeEnergy (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : ℝ :=
  if negMode L sec m = m then 2 * (g - Real.cos (momentum L sec m))
  else dispersion (momentum L sec m) g

/-- Bogoliubov cosine coefficient `u_m ∈ [0, 1]`. -/
noncomputable def bogU (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : ℝ :=
  if negMode L sec m = m then 1
  else Real.sqrt ((dispersion (momentum L sec m) g / 2 + (g - Real.cos (momentum L sec m))) /
    dispersion (momentum L sec m) g)

/-- Bogoliubov sine coefficient `v_m ∈ [-1, 1]` with `v_{-m} = -v_m`. -/
noncomputable def bogV (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : ℝ :=
  if negMode L sec m = m then 0
  else (if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) *
    Real.sqrt ((dispersion (momentum L sec m) g / 2 - (g - Real.cos (momentum L sec m))) /
      dispersion (momentum L sec m) g)

lemma signedModeEnergy_R_zero {L : ℕ} [NeZero L] (g : ℝ) :
    signedModeEnergy L .R g ⟨0, NeZero.pos L⟩ = 2 * (g - 1) := by
  unfold signedModeEnergy; simp [negMode, momentum]

lemma signedModeEnergy_eq_dispersion_of_nonneg {L : ℕ} [NeZero L] (sec : Sector) {g : ℝ}
    (hg : 0 ≤ g) (m : Fin L) (hnotR0 : sec = .NS ∨ m.val ≠ 0) :
    signedModeEnergy L sec g m = dispersion (momentum L sec m) g := by
  unfold signedModeEnergy; split_ifs with hfix
  · have hadd := momentum_add_negMode sec m
    have hnot : ¬(sec = .R ∧ m.val = 0) := by
      rintro ⟨rfl, hm0⟩; rcases hnotR0 with h | h <;> [exact absurd h (by decide); exact h hm0]
    rw [hfix, if_neg hnot] at hadd
    have hpi : momentum L sec m = Real.pi := by linarith
    rw [hpi, Real.cos_pi, dispersion_at_pi_k, abs_of_nonneg (by linarith)]; ring
  · rfl

private lemma dispersion_pos_of_ne_negMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) {m : Fin L}
    (hne : negMode L sec m ≠ m) : 0 < dispersion (momentum L sec m) g := by
  have hs : Real.sin (momentum L sec m) ≠ 0 := mt (sin_momentum_eq_zero_iff sec m).mp hne
  unfold dispersion; rw [dispersion_radicand_eq]
  have hpos : 0 < (g - Real.cos (momentum L sec m)) ^ 2 + (Real.sin (momentum L sec m)) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hs, sq_nonneg (g - Real.cos (momentum L sec m))]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)

lemma signedModeEnergy_negMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    signedModeEnergy L sec g (negMode L sec m) = signedModeEnergy L sec g m := by
  unfold signedModeEnergy
  have hiff : negMode L sec (negMode L sec m) = negMode L sec m ↔ negMode L sec m = m := by
    rw [negMode_involutive]; exact eq_comm
  rw [if_congr hiff rfl rfl, cos_momentum_negMode]; unfold dispersion; rw [cos_momentum_negMode]

lemma bogU_negMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    bogU L sec g (negMode L sec m) = bogU L sec g m := by
  unfold bogU
  have hiff : negMode L sec (negMode L sec m) = negMode L sec m ↔ negMode L sec m = m := by
    rw [negMode_involutive]; exact eq_comm
  rw [if_congr hiff rfl rfl, cos_momentum_negMode]; unfold dispersion; rw [cos_momentum_negMode]

lemma bogV_negMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    bogV L sec g (negMode L sec m) = -bogV L sec g m := by
  unfold bogV
  have hiff : negMode L sec (negMode L sec m) = negMode L sec m ↔ negMode L sec m = m := by
    rw [negMode_involutive]; exact eq_comm
  rw [if_congr hiff rfl rfl]
  by_cases hfix : negMode L sec m = m
  · simp [hfix]
  · simp only [hfix, ite_false]
    have hsne : Real.sin (momentum L sec m) ≠ 0 := mt (sin_momentum_eq_zero_iff sec m).mp hfix
    rw [sin_momentum_negMode, cos_momentum_negMode]; unfold dispersion; rw [cos_momentum_negMode]
    by_cases hpos : 0 ≤ Real.sin (momentum L sec m)
    · have hlt : 0 < Real.sin (momentum L sec m) := lt_of_le_of_ne hpos (Ne.symm hsne)
      rw [if_pos hpos, if_neg (by linarith)]; ring
    · rw [if_neg hpos, if_pos (by linarith)]; ring

private lemma half_disp_ge_abs {L : ℕ} (sec : Sector) (g : ℝ) (m : Fin L) :
    |g - Real.cos (momentum L sec m)| ≤ dispersion (momentum L sec m) g / 2 := by
  unfold dispersion; rw [dispersion_radicand_eq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin (momentum L sec m))])

lemma bogU_sq_add_bogV_sq {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    (bogU L sec g m) ^ 2 + (bogV L sec g m) ^ 2 = 1 := by
  unfold bogU bogV
  by_cases hfix : negMode L sec m = m
  · simp [hfix]
  · simp only [hfix, ite_false]
    have hd : 0 < dispersion (momentum L sec m) g := dispersion_pos_of_ne_negMode sec g hfix
    have hab := abs_le.mp (half_disp_ge_abs sec g m)
    have hsign : (if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [mul_pow, hsign, one_mul, Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hd)),
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hd))]
    field_simp [ne_of_gt hd]; ring

lemma bog_diag_cos {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    (signedModeEnergy L sec g m / 2) * ((bogU L sec g m) ^ 2 - (bogV L sec g m) ^ 2) =
      g - Real.cos (momentum L sec m) := by
  unfold signedModeEnergy bogU bogV
  by_cases hfix : negMode L sec m = m
  · simp [hfix]
  · simp only [hfix, ite_false]
    have hd : 0 < dispersion (momentum L sec m) g := dispersion_pos_of_ne_negMode sec g hfix
    have hab := abs_le.mp (half_disp_ge_abs sec g m)
    have hsign : (if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [mul_pow, hsign, one_mul, Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hd)),
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hd))]
    field_simp [ne_of_gt hd]; ring

lemma bog_diag_sin {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    signedModeEnergy L sec g m * bogU L sec g m * bogV L sec g m =
      Real.sin (momentum L sec m) := by
  unfold signedModeEnergy bogU bogV
  by_cases hfix : negMode L sec m = m
  · simp [hfix, (sin_momentum_eq_zero_iff sec m).mpr hfix]
  · simp only [hfix, ite_false]
    have hd : 0 < dispersion (momentum L sec m) g := dispersion_pos_of_ne_negMode sec g hfix
    have hab := abs_le.mp (half_disp_ge_abs sec g m)
    set d := dispersion (momentum L sec m) g
    set a := g - Real.cos (momentum L sec m)
    have hprod : Real.sqrt ((d / 2 + a) / d) * Real.sqrt ((d / 2 - a) / d) =
        |Real.sin (momentum L sec m)| / d := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith) (le_of_lt hd))]
      have hsq : ((d / 2 + a) / d) * ((d / 2 - a) / d) = (Real.sin (momentum L sec m) / d) ^ 2 := by
        have hd2 : d ^ 2 = 4 * (a ^ 2 + (Real.sin (momentum L sec m)) ^ 2) := by
          dsimp only [d, a]; rw [dispersion_sq, dispersion_radicand_eq]
        field_simp [ne_of_gt hd]; linear_combination (1 : ℝ) * hd2
      rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hd]
    calc d * Real.sqrt ((d / 2 + a) / d) *
          ((if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) * Real.sqrt ((d / 2 - a) / d))
        = (if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) *
            (d * (Real.sqrt ((d / 2 + a) / d) * Real.sqrt ((d / 2 - a) / d))) := by ring
      _ = (if 0 ≤ Real.sin (momentum L sec m) then (1 : ℝ) else -1) * |Real.sin (momentum L sec m)| := by
          rw [hprod, mul_div_cancel₀ _ (ne_of_gt hd)]
      _ = Real.sin (momentum L sec m) := by
          split_ifs with hp
          · rw [one_mul, abs_of_nonneg hp]
          · rw [abs_of_neg (lt_of_not_ge hp)]; ring

/-! ### 2. Bogoliubov Quasiparticles `η_m, η_m†`, CAR, and Exact Diagonalization -/

/-- Bogoliubov quasiparticle annihilation operator `η_m = u_m f_m - i v_m f_{-m}†`. -/
noncomputable def etaMode (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : Op L :=
  (bogU L sec g m : ℂ) • fOp L sec m -
    (Complex.I * (bogV L sec g m : ℂ)) • fDag L sec (negMode L sec m)

/-- Bogoliubov quasiparticle creation operator `η_m† = u_m f_m† + i v_m f_{-m}`. -/
noncomputable def etaModeDag (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : Op L :=
  (bogU L sec g m : ℂ) • fDag L sec m +
    (Complex.I * (bogV L sec g m : ℂ)) • fOp L sec (negMode L sec m)

theorem adjoint_etaMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    adjoint (etaMode L sec g m) = etaModeDag L sec g m := by
  unfold etaMode etaModeDag
  rw [adjoint_sub, adjoint_smul, adjoint_smul, adjoint_fOp, adjoint_fDag, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  exact op_ext fun ψ s => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem adjoint_etaModeDag {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    adjoint (etaModeDag L sec g m) = etaMode L sec g m := by
  rw [← adjoint_etaMode, adjoint_involutive]

theorem etaOp_mul_etaMode {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    etaOp L * etaMode L sec g m = -(etaMode L sec g m * etaOp L) := by
  unfold etaMode
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    etaOp_mul_fOp, etaOp_mul_fDag]
  exact op_ext fun ψ s => by
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem etaOp_mul_etaModeDag {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    etaOp L * etaModeDag L sec g m = -(etaModeDag L sec g m * etaOp L) := by
  unfold etaModeDag
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    etaOp_mul_fDag, etaOp_mul_fOp]
  exact op_ext fun ψ s => by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem etaMode_etaModeDag_anticomm {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m m' : Fin L) :
    anticomm (etaMode L sec g m) (etaModeDag L sec g m') = if m = m' then 1 else 0 := by
  have hff := fOp_fDag_anticomm sec m m'
  have hnn := fOp_fDag_anticomm sec (negMode L sec m') (negMode L sec m)
  have h1 := fOp_anticomm sec m (negMode L sec m')
  have h2 := fDag_anticomm sec (negMode L sec m) m'
  unfold anticomm at hff hnn h1 h2 ⊢; unfold etaMode etaModeDag
  have hexp : ((bogU L sec g m : ℂ) • fOp L sec m - (Complex.I * (bogV L sec g m : ℂ)) • fDag L sec (negMode L sec m)) *
      ((bogU L sec g m' : ℂ) • fDag L sec m' + (Complex.I * (bogV L sec g m' : ℂ)) • fOp L sec (negMode L sec m')) +
      ((bogU L sec g m' : ℂ) • fDag L sec m' + (Complex.I * (bogV L sec g m' : ℂ)) • fOp L sec (negMode L sec m')) *
      ((bogU L sec g m : ℂ) • fOp L sec m - (Complex.I * (bogV L sec g m : ℂ)) • fDag L sec (negMode L sec m)) =
      ((bogU L sec g m : ℂ) * (bogU L sec g m' : ℂ)) • (fOp L sec m * fDag L sec m' + fDag L sec m' * fOp L sec m) +
      ((bogV L sec g m : ℂ) * (bogV L sec g m' : ℂ)) • (fOp L sec (negMode L sec m') * fDag L sec (negMode L sec m) +
        fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m')) +
      (Complex.I * (bogU L sec g m : ℂ) * (bogV L sec g m' : ℂ)) • (fOp L sec m * fOp L sec (negMode L sec m') +
        fOp L sec (negMode L sec m') * fOp L sec m) -
      (Complex.I * (bogV L sec g m : ℂ) * (bogU L sec g m' : ℂ)) • (fDag L sec (negMode L sec m) * fDag L sec m' +
        fDag L sec m' * fDag L sec (negMode L sec m)) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((bogV L sec g m : ℂ) * (bogV L sec g m' : ℂ) *
      ((fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m')) ψ s +
       (fOp L sec (negMode L sec m') * fDag L sec (negMode L sec m)) ψ s)) * Complex.I_mul_I
  rw [hexp, hff, hnn, h1, h2, smul_zero, smul_zero, add_zero, sub_zero]
  have hiff : negMode L sec m' = negMode L sec m ↔ m = m' :=
    ⟨fun h => by have := congrArg (negMode L sec) h; rw [negMode_involutive, negMode_involutive] at this; exact this.symm,
     by rintro rfl; rfl⟩
  rw [if_congr hiff rfl rfl]; split_ifs with h
  · subst h; rw [← add_smul]
    have h1' : (bogU L sec g m : ℂ) * (bogU L sec g m : ℂ) + (bogV L sec g m : ℂ) * (bogV L sec g m : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using bogU_sq_add_bogV_sq sec g m)
    rw [h1', one_smul]
  · simp

theorem etaMode_anticomm {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m m' : Fin L) :
    anticomm (etaMode L sec g m) (etaMode L sec g m') = 0 := by
  have h1 := fOp_anticomm sec m m'
  have h2 := fDag_anticomm sec (negMode L sec m) (negMode L sec m')
  have h3 := fOp_fDag_anticomm sec m (negMode L sec m')
  have h4 := fOp_fDag_anticomm sec m' (negMode L sec m)
  unfold anticomm at h1 h2 h3 h4 ⊢; unfold etaMode
  have hexp : ((bogU L sec g m : ℂ) • fOp L sec m - (Complex.I * (bogV L sec g m : ℂ)) • fDag L sec (negMode L sec m)) *
      ((bogU L sec g m' : ℂ) • fOp L sec m' - (Complex.I * (bogV L sec g m' : ℂ)) • fDag L sec (negMode L sec m')) +
      ((bogU L sec g m' : ℂ) • fOp L sec m' - (Complex.I * (bogV L sec g m' : ℂ)) • fDag L sec (negMode L sec m')) *
      ((bogU L sec g m : ℂ) • fOp L sec m - (Complex.I * (bogV L sec g m : ℂ)) • fDag L sec (negMode L sec m)) =
      ((bogU L sec g m : ℂ) * (bogU L sec g m' : ℂ)) • (fOp L sec m * fOp L sec m' + fOp L sec m' * fOp L sec m) -
      ((bogV L sec g m : ℂ) * (bogV L sec g m' : ℂ)) • (fDag L sec (negMode L sec m) * fDag L sec (negMode L sec m') +
        fDag L sec (negMode L sec m') * fDag L sec (negMode L sec m)) -
      (Complex.I * (bogU L sec g m : ℂ) * (bogV L sec g m' : ℂ)) • (fOp L sec m * fDag L sec (negMode L sec m') +
        fDag L sec (negMode L sec m') * fOp L sec m) -
      (Complex.I * (bogV L sec g m : ℂ) * (bogU L sec g m' : ℂ)) • (fOp L sec m' * fDag L sec (negMode L sec m) +
        fDag L sec (negMode L sec m) * fOp L sec m') := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((bogV L sec g m : ℂ) * (bogV L sec g m' : ℂ) *
      ((fDag L sec (negMode L sec m) * fDag L sec (negMode L sec m')) ψ s +
       (fDag L sec (negMode L sec m') * fDag L sec (negMode L sec m)) ψ s)) * Complex.I_mul_I
  rw [hexp, h1, h2, h3, h4, smul_zero, smul_zero, sub_self]
  have hiff : m' = negMode L sec m ↔ m = negMode L sec m' := by
    constructor <;> (rintro rfl; exact (negMode_involutive sec _).symm)
  rw [if_congr hiff rfl rfl]; split_ifs with h
  · subst h; rw [bogU_negMode, bogV_negMode]
    exact op_ext fun ψ s => by
      simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.smul_apply,
        Module.End.one_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_neg]; ring
  · simp

theorem etaModeDag_anticomm {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m m' : Fin L) :
    anticomm (etaModeDag L sec g m) (etaModeDag L sec g m') = 0 := by
  have h := congrArg adjoint (etaMode_anticomm sec g m m')
  unfold anticomm at h ⊢
  rw [adjoint_add, adjoint_mul, adjoint_mul, adjoint_etaMode, adjoint_etaMode, adjoint_zero, add_comm] at h
  exact h

/-- **Exact Bogoliubov Diagonalization:** On every parity sector (`NS` or `R`), for all `L ≥ 2`
and all `g : ℝ`, `H_sec(g) = ∑_m ε̃_m (η_m† η_m - 1/2)`. -/
theorem sectorHam_diagonal {L : ℕ} [NeZero L] (hL : 2 ≤ L) (sec : Sector) (g : ℝ) :
    sectorHam L hL (sectorSign sec) g =
      ∑ m : Fin L, ((signedModeEnergy L sec g m : ℂ) •
        (etaModeDag L sec g m * etaMode L sec g m - (2 : ℂ)⁻¹ • 1)) := by
  rw [sectorHam_fourier hL sec g]
  have hmode : ∀ m : Fin L,
      etaModeDag L sec g m * etaMode L sec g m - (2 : ℂ)⁻¹ • 1 =
      (((bogU L sec g m) ^ 2 : ℝ) : ℂ) • (fDag L sec m * fOp L sec m) -
      (((bogV L sec g m) ^ 2 : ℝ) : ℂ) • (fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m)) +
      (((bogV L sec g m) ^ 2 - (bogU L sec g m) ^ 2 : ℝ) / 2 : ℂ) • 1 -
      (Complex.I * ((bogU L sec g m * bogV L sec g m : ℝ) : ℂ)) •
        (fDag L sec m * fDag L sec (negMode L sec m) + fOp L sec m * fOp L sec (negMode L sec m)) := fun m => by
    unfold etaModeDag etaMode
    have hcar := fOp_fDag_anticomm sec (negMode L sec m) (negMode L sec m)
    unfold anticomm at hcar; simp only [ite_true] at hcar
    have hswap1 : fOp L sec (negMode L sec m) * fDag L sec (negMode L sec m) =
        1 - fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m) := eq_sub_of_add_eq hcar
    have hswap2 : fOp L sec (negMode L sec m) * fOp L sec m =
        -(fOp L sec m * fOp L sec (negMode L sec m)) :=
      eq_neg_of_add_eq_zero_right (fOp_anticomm sec m (negMode L sec m))
    have huv : (bogU L sec g m : ℂ) ^ 2 + (bogV L sec g m : ℂ) ^ 2 = 1 := by
      exact_mod_cast bogU_sq_add_bogV_sq sec g m
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, hswap1, hswap2]
    refine op_ext fun ψ s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination ((bogV L sec g m : ℂ) ^ 2 *
      ((fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m)) ψ s - ψ s)) * Complex.I_mul_I +
      (2 : ℂ)⁻¹ * (ψ s) * huv
  simp only [hmode, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  let e : Fin L ≃ Fin L := ⟨negMode L sec, negMode L sec, negMode_involutive sec, negMode_involutive sec⟩
  have hreindex : (∑ m : Fin L, ((signedModeEnergy L sec g m : ℂ) * (((bogV L sec g m) ^ 2 : ℝ) : ℂ)) •
        (fDag L sec (negMode L sec m) * fOp L sec (negMode L sec m))) =
      ∑ m : Fin L, ((signedModeEnergy L sec g m : ℂ) * (((bogV L sec g m) ^ 2 : ℝ) : ℂ)) •
        (fDag L sec m * fOp L sec m) :=
    (Fintype.sum_equiv e _ _ fun m => by
      simp only [e, Equiv.coe_fn_mk, negMode_involutive, signedModeEnergy_negMode, bogV_negMode, neg_sq]).symm
  conv_rhs => rw [hreindex]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcos : (signedModeEnergy L sec g m : ℂ) * (((bogU L sec g m) ^ 2 : ℝ) : ℂ) -
      (signedModeEnergy L sec g m : ℂ) * (((bogV L sec g m) ^ 2 : ℝ) : ℂ) =
      2 * ((g - Real.cos (momentum L sec m) : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [bog_diag_cos sec g m] : _)
  have hsin : (signedModeEnergy L sec g m : ℂ) * (Complex.I * ((bogU L sec g m * bogV L sec g m : ℝ) : ℂ)) =
      Complex.I * (Real.sin (momentum L sec m) : ℂ) := by
    calc _ = Complex.I * ((signedModeEnergy L sec g m * bogU L sec g m * bogV L sec g m : ℝ) : ℂ) := by
          push_cast; ring
      _ = _ := by rw [bog_diag_sin sec g m]
  have h1 : (signedModeEnergy L sec g m : ℂ) * ((((bogV L sec g m) ^ 2 - (bogU L sec g m) ^ 2 : ℝ) / 2 : ℂ)) =
      -((g - Real.cos (momentum L sec m) : ℝ) : ℂ) := by
    have hR : signedModeEnergy L sec g m * (((bogV L sec g m) ^ 2 - (bogU L sec g m) ^ 2) / 2) =
        -(g - Real.cos (momentum L sec m)) := by linarith [bog_diag_cos sec g m]
    exact_mod_cast hR
  rw [hsin, h1]
  exact op_ext fun ψ s => by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((fDag L sec m * fOp L sec m) ψ s) * hcos

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
