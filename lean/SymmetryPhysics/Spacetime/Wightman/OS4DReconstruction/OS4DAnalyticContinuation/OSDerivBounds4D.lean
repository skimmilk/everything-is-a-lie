/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSGevreyNorm4D

/-!
# Inductive Multi-Cut 4D OS 1975 Time-Derivative Bounds (`E0'` + Iterated Cauchy–Schwarz)

Combines `norm_osEmbed_le_of_hasGevreyBound4D`, `inner_prependPrefix4D_eq`, and the sharp
single-cut OS Cauchy estimate `norm_inner_osAlgDerivIter_shift_le` to prove unconditionally for
every `E : OSSchwingerSystem4D` and every `d : ℕ`:

`norm_regStateVec4D_deriv_le`:
`‖osEmbed E (regStatePoly4D ε hε d α τ hτ y)‖ ≤ C_d * ε⁻¹^N_d * (∏ α_j! / τ_j^{α_j}) * (1 + ∑ α_j)^{D_d} * ∏ (1 + τ_j + ‖y_j‖)^{Q_d}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

private lemma iter_sq_bound {x : ℕ → ℝ} {K : ℝ} (hx : ∀ r, 0 ≤ x r) (hK : 0 ≤ K)
    (hstep : ∀ r, (x r) ^ 2 ≤ K * x (r + 1)) :
    ∀ r : ℕ, (x 0) ^ (2 ^ r) ≤ K ^ (2 ^ r - 1) * x r
  | 0 => by simp
  | r + 1 => by
    have ih := iter_sq_bound hx hK hstep r
    have hsq := pow_le_pow_left₀ (pow_nonneg (hx 0) _) ih 2
    rw [← pow_mul, mul_comm (2 ^ r) 2, ← pow_succ', mul_pow, ← pow_mul] at hsq
    refine hsq.trans ((mul_le_mul_of_nonneg_left (hstep r) (by positivity)).trans_eq ?_)
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hexp : (2 ^ r - 1) * 2 + 1 = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    rw [← mul_assoc, ← pow_succ, hexp]

private lemma pm_root_step_algebra
    {A_E eps_inv S_xy rad : ℝ} {d s_E β_E E_n N_tot P_m n_tot : ℕ}
    (hAE1 : 1 ≤ A_E) (heps1 : 1 ≤ eps_inv) (hS1 : 1 ≤ S_xy) (hrad_nn : 0 ≤ rad)
    (hPm_ge : N_tot + 1 ≤ P_m) (hPm_le : P_m ≤ 2 * (N_tot + 1)) (hn_le : n_tot ≤ E_n * P_m)
    (hrad_bound : 1 + rad ≤ ((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy) :
    ((d + 1 : ℕ) : ℝ) ^ N_tot * A_E ^ (n_tot + 1) * ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot) *
      (1 + rad) ^ (s_E * n_tot) * eps_inv ^ ((4 + 4 * s_E) * n_tot + N_tot) *
      (128 : ℝ) ^ N_tot * ((N_tot.factorial : ℝ) ^ 2) * S_xy ^ N_tot ≤
    ((((d + 1 : ℕ) : ℝ) * (128 : ℝ) * A_E ^ (E_n + 1) *
        ((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) *
        ((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) * (2 : ℝ) ^ (s_E * E_n)) *
      eps_inv ^ ((4 + 4 * s_E) * E_n + 1) *
      (1 + (N_tot : ℝ)) ^ (β_E * E_n + s_E * E_n + 2) *
      S_xy ^ (s_E * E_n + 1)) ^ P_m := by
  have h1N : (1 : ℝ) ≤ 1 + (N_tot : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N_tot]
  have hw_le : ((d + 1 : ℕ) : ℝ) ^ N_tot ≤ ((d + 1 : ℕ) : ℝ) ^ P_m :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos d) (by omega)
  have hA_le : A_E ^ (n_tot + 1) ≤ (A_E ^ (E_n + 1)) ^ P_m := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hAE1 (by nlinarith)
  have h2n_le : ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot) ≤
      (((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) * (1 + (N_tot : ℝ)) ^ (β_E * E_n)) ^ P_m := by
    have hbase : ((2 * n_tot + 1 : ℕ) : ℝ) ≤ ((4 * E_n + 1 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) := by
      have h1 : 2 * n_tot + 1 ≤ (4 * E_n + 1) * (N_tot + 1) := by
        have : n_tot ≤ E_n * (2 * (N_tot + 1)) := hn_le.trans (Nat.mul_le_mul_left E_n hPm_le)
        nlinarith
      have h2 : ((2 * n_tot + 1 : ℕ) : ℝ) ≤ (((4 * E_n + 1) * (N_tot + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢; linarith
    have hbase1 : (1 : ℝ) ≤ ((4 * E_n + 1 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos _) h1N
    calc ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot)
        ≤ (((4 * E_n + 1 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (β_E * n_tot) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      _ ≤ (((4 * E_n + 1 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ ((β_E * E_n) * P_m) :=
          pow_le_pow_right₀ hbase1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left β_E hn_le)
      _ = (((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) * (1 + (N_tot : ℝ)) ^ (β_E * E_n)) ^ P_m := by
          rw [pow_mul, mul_pow]
  have hrad_pow_le : (1 + rad) ^ (s_E * n_tot) ≤
      (((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) * (2 : ℝ) ^ (s_E * E_n) *
        (1 + (N_tot : ℝ)) ^ (s_E * E_n) * S_xy ^ (s_E * E_n)) ^ P_m := by
    have hge1 : 1 ≤ ((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast Nat.succ_pos _) (by linarith)) hS1
    calc (1 + rad) ^ (s_E * n_tot)
        ≤ (((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy) ^ (s_E * n_tot) :=
          pow_le_pow_left₀ (by linarith) hrad_bound _
      _ ≤ (((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy) ^ ((s_E * E_n) * P_m) :=
          pow_le_pow_right₀ hge1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left s_E hn_le)
      _ = (((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) * (2 : ℝ) ^ (s_E * E_n) *
            (1 + (N_tot : ℝ)) ^ (s_E * E_n) * S_xy ^ (s_E * E_n)) ^ P_m := by
          rw [pow_mul]; congr 1; rw [mul_pow, mul_pow, mul_pow]; ring
  have heps_le : eps_inv ^ ((4 + 4 * s_E) * n_tot + N_tot) ≤
      (eps_inv ^ ((4 + 4 * s_E) * E_n + 1)) ^ P_m := by
    rw [← pow_mul]
    refine pow_le_pow_right₀ heps1 ?_
    have : (4 + 4 * s_E) * n_tot ≤ (4 + 4 * s_E) * (E_n * P_m) := Nat.mul_le_mul_left _ hn_le
    nlinarith
  have h128_le : (128 : ℝ) ^ N_tot ≤ (128 : ℝ) ^ P_m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac_le : ((N_tot.factorial : ℝ) ^ 2) ≤ ((1 + (N_tot : ℝ)) ^ 2) ^ P_m := by
    have h1 : (N_tot.factorial : ℝ) ≤ (1 + (N_tot : ℝ)) ^ P_m := by
      have hnat : N_tot.factorial ≤ N_tot ^ N_tot := Nat.factorial_le_pow N_tot
      calc (N_tot.factorial : ℝ) ≤ (N_tot : ℝ) ^ N_tot := by exact_mod_cast hnat
        _ ≤ (1 + (N_tot : ℝ)) ^ N_tot := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
        _ ≤ (1 + (N_tot : ℝ)) ^ P_m := pow_le_pow_right₀ h1N (by omega)
    calc ((N_tot.factorial : ℝ) ^ 2) ≤ ((1 + (N_tot : ℝ)) ^ P_m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = ((1 + (N_tot : ℝ)) ^ 2) ^ P_m := by rw [← pow_mul, mul_comm, pow_mul]
  have hSxy_le : S_xy ^ N_tot ≤ S_xy ^ P_m := pow_le_pow_right₀ hS1 (by omega)
  have hprod :
      ((d + 1 : ℕ) : ℝ) ^ N_tot * A_E ^ (n_tot + 1) * ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot) *
        (1 + rad) ^ (s_E * n_tot) * eps_inv ^ ((4 + 4 * s_E) * n_tot + N_tot) *
        (128 : ℝ) ^ N_tot * ((N_tot.factorial : ℝ) ^ 2) * S_xy ^ N_tot ≤
      ((d + 1 : ℕ) : ℝ) ^ P_m * (A_E ^ (E_n + 1)) ^ P_m *
        (((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) * (1 + (N_tot : ℝ)) ^ (β_E * E_n)) ^ P_m *
        (((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) * (2 : ℝ) ^ (s_E * E_n) *
          (1 + (N_tot : ℝ)) ^ (s_E * E_n) * S_xy ^ (s_E * E_n)) ^ P_m *
        (eps_inv ^ ((4 + 4 * s_E) * E_n + 1)) ^ P_m *
        (128 : ℝ) ^ P_m * ((1 + (N_tot : ℝ)) ^ 2) ^ P_m * S_xy ^ P_m := by
    have hnn1 : 0 ≤ ((d + 1 : ℕ) : ℝ) ^ N_tot := by positivity
    have hnn2 : 0 ≤ A_E ^ (n_tot + 1) := by positivity
    have hnn3 : 0 ≤ ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot) := by positivity
    have hnn4 : 0 ≤ (1 + rad) ^ (s_E * n_tot) := by positivity
    have hnn5 : 0 ≤ eps_inv ^ ((4 + 4 * s_E) * n_tot + N_tot) := by positivity
    have hnn6 : 0 ≤ (128 : ℝ) ^ N_tot := by positivity
    have hnn7 : 0 ≤ ((N_tot.factorial : ℝ) ^ 2) := by positivity
    have hnn8 : 0 ≤ S_xy ^ N_tot := by positivity
    gcongr
  refine hprod.trans_eq ?_
  rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  congr 1
  rw [pow_add, pow_add, pow_add, pow_one]
  ring

/-- **Headline Inductive Multi-Cut 4D OS 1975 Time-Derivative Bound:**
for every `E : OS1975SchwingerSystem4D` and `d : ℕ`, there exist `C_d ≥ 1` and `N_d D_d Q_d : ℕ`
(independent of `ε, α, τ, y`) such that for ALL `ε ∈ (0, 1]`, `α : Fin d → ℕ`, `τ : Fin d → ℝ`
with `∀ j, 0 < τ j`, and `y : Fin d → Fin 3 → ℝ`:
`‖osEmbed1975 E (regStatePoly4D ε hε d α τ hτ y)‖ ≤ C_d * ε⁻¹^N_d * (∏ α_j! / τ_j^{α_j}) * (1 + ∑ α_j)^{D_d} * ∏ (1 + τ_j + ‖y_j‖)^{Q_d}`. -/
theorem norm_regStateVec4D_deriv_le (E : OS1975SchwingerSystem4D) (d : ℕ) :
    ∃ (C_d : ℝ) (N_d D_d Q_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (α : Fin d → ℕ)
        (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ),
        ‖osEmbed1975 E (regStatePoly4D ε hε d α τ hτ y)‖ ≤
          C_d * ε⁻¹ ^ N_d *
            (∏ j : Fin d, ((α j).factorial : ℝ) / (τ j) ^ (α j)) *
            (1 + (∑ j : Fin d, α j : ℝ)) ^ D_d *
            ∏ j : Fin d, (1 + τ j + ‖y j‖) ^ Q_d := by
  obtain ⟨A_E, s_E, β_E, hAE1, hGev⟩ := norm_osEmbed_le_of_hasGevreyBound4D E
  induction d with
  | zero =>
    refine ⟨A_E ^ 2 * (3 : ℝ) ^ β_E * (2 : ℝ) ^ s_E, 4 + 4 * s_E, 0, 0, ?_, fun {ε} hε hε1 _ _ _ _ => ?_⟩
    · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hAE1) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (by norm_num))
    · have h0 := hGev hε hε1 (half_pos hε).le (hasGevreyBound4D_base ε hε)
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero,
        pow_zero, mul_one, one_mul, Nat.factorial_zero, Nat.cast_one, one_pow, regStatePoly4D] at h0 ⊢
      have hrad : 1 + ε / 2 ≤ 2 := by linarith
      have hrad_pow : (1 + ε / 2) ^ s_E ≤ (2 : ℝ) ^ s_E := pow_le_pow_left₀ (by positivity) hrad s_E
      calc ‖osEmbed1975 E (Finsupp.single (orderedSingle (gevreyPosBump4D ε hε)) 1)‖
          ≤ A_E ^ 2 * (3 : ℝ) ^ β_E * (1 + ε / 2) ^ s_E * ε⁻¹ ^ (4 + 4 * s_E) := by simpa [mul_one] using h0
        _ ≤ A_E ^ 2 * (3 : ℝ) ^ β_E * (2 : ℝ) ^ s_E * ε⁻¹ ^ (4 + 4 * s_E) := by gcongr
  | succ d ih =>
    rcases ih with ⟨C_d, N_d, D_d, Q_d, hCd1, hIH⟩
    let E_n : ℕ := d + 2
    let K_step : ℝ :=
      ((d + 1 : ℕ) : ℝ) * (128 : ℝ) * A_E ^ (E_n + 1) *
        ((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) *
        ((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) * (2 : ℝ) ^ (s_E * E_n)
    have hK_ge1 : 1 ≤ K_step := by
      have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have h2 : (1 : ℝ) ≤ (128 : ℝ) := by norm_num
      have h3 : (1 : ℝ) ≤ A_E ^ (E_n + 1) := one_le_pow₀ hAE1
      have h4 : (1 : ℝ) ≤ ((4 * E_n + 1 : ℕ) : ℝ) ^ (β_E * E_n) := one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
      have h5 : (1 : ℝ) ≤ ((2 * d + 5 : ℕ) : ℝ) ^ (s_E * E_n) := one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
      have h6 : (1 : ℝ) ≤ (2 : ℝ) ^ (s_E * E_n) := one_le_pow₀ (by norm_num)
      dsimp only [K_step]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6
    let N_step : ℕ := (4 + 4 * s_E) * E_n + 1
    let D_step : ℕ := β_E * E_n + s_E * E_n + 2
    let Q_step : ℕ := s_E * E_n + 1
    refine ⟨C_d * K_step, N_d + N_step, D_d + D_step, Q_d + Q_step,
      one_le_mul_of_one_le_of_one_le hCd1 hK_ge1, fun {ε} hε hε1 α τ hτ y => ?_⟩
    have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hτ0 : 0 < τ 0 := hτ 0
    let α' : Fin d → ℕ := fun j => α j.succ
    let τ' : Fin d → ℝ := fun j => τ j.succ
    let hτ' : ∀ j, 0 < τ' j := fun j => hτ j.succ
    let y' : Fin d → Fin 3 → ℝ := fun j => y j.succ
    let tail : OrderedBorchersAlg := regStatePoly4D ε hε d α' τ' hτ' y'
    let R : OrderedBorchersAlg := osTimeAlgAct1975 (τ 0) hτ0.le (osSpaceAlgAct1975 (y 0) (osAlgDerivIter (α 0) tail))
    let N_tot : ℕ := ∑ j : Fin (d + 1), α j
    let N_tail : ℕ := ∑ j : Fin d, α' j
    have hN_eq : N_tot = α 0 + N_tail := Fin.sum_univ_succ _
    let U_d : ℝ := C_d * ε⁻¹ ^ N_d *
      (∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j)) *
      (1 + (N_tail : ℝ)) ^ D_d * ∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d
    have htail_le : ‖osEmbed1975 E tail‖ ≤ U_d := by
      simpa only [U_d, N_tail, Nat.cast_sum] using hIH hε hε1 α' τ' hτ' y'
    let K_tilde : ℝ := (((α 0).factorial : ℝ) / (τ 0) ^ (α 0)) * U_d
    have hK_pos : 0 < K_tilde := by
      have h1 : 0 < ∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j) :=
        Finset.prod_pos fun j _ => by have := hτ' j; positivity
      have h2 : 0 < ∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d :=
        Finset.prod_pos fun j _ => pow_pos (by linarith [hτ' j, norm_nonneg (y' j)]) _
      have h0 : 0 < ((α 0).factorial : ℝ) / (τ 0) ^ (α 0) := by positivity
      dsimp only [K_tilde, U_d]; positivity
    let W : ℕ → ℝ := fun r => ‖osEmbed1975 E (prependPrefix4D ε hε (2 ^ r) R)‖
    have hW_step (r : ℕ) : (W r) ^ 2 ≤ K_tilde * W (r + 1) := by
      have hsq : (W r) ^ 2 = ‖⟪osEmbed1975 E (prependPrefix4D ε hε (2 ^ r) R),
          osEmbed1975 E (prependPrefix4D ε hε (2 ^ r) R)⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      rw [hsq, inner_prependPrefix4D_eq E ε hε (2 ^ r) R R, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']]
      have hR_emb : osEmbed1975 E R =
          osTimeT1975 E (τ 0) hτ0.le (osSpaceU1975 E (y 0) (osEmbed1975 E (osAlgDerivIter (α 0) tail))) := by
        rw [osSpaceU1975_embed, osTimeT1975_embed]
      rw [hR_emb]
      have hc := norm_inner_osAlgDerivIter_shift_le E (α 0)
        (osEmbed1975 E (prependPrefix4D ε hε (2 ^ (r + 1)) R)) tail hτ0 (y 0)
      refine hc.trans ?_
      dsimp only [K_tilde, W]
      have h0 : 0 ≤ ((α 0).factorial : ℝ) / (τ 0) ^ (α 0) := by positivity
      have hmul := mul_le_mul_of_nonneg_left htail_le
        (mul_nonneg h0 (norm_nonneg (osEmbed1975 E (prependPrefix4D ε hε (2 ^ (r + 1)) R))))
      linarith
    obtain ⟨m_opt, hPm_ge, hPm_le⟩ :
        ∃ m_opt : ℕ, N_tot + 1 ≤ 2 ^ m_opt ∧ 2 ^ m_opt ≤ 2 * (N_tot + 1) := by
      refine ⟨Nat.clog 2 (N_tot + 1), Nat.le_pow_clog (by norm_num) (N_tot + 1), ?_⟩
      by_cases h0 : N_tot = 0
      · simp [h0]
      · have hclog : 1 ≤ Nat.clog 2 (N_tot + 1) := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (Nat.clog 2 (N_tot + 1) - 1) < N_tot + 1 := by
          by_contra hnot; push Not at hnot
          have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnot; omega
        have hpow : 2 ^ Nat.clog 2 (N_tot + 1) = 2 * 2 ^ (Nat.clog 2 (N_tot + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog]
        omega
    set P_m : ℕ := 2 ^ m_opt
    have hPm_pos : 0 < P_m := by positivity
    let S_xy : ℝ := ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖)
    have hS_xy_ge1 : 1 ≤ S_xy := Finset.one_le_prod fun j _ => by linarith [hτ j, norm_nonneg (y j)]
    have hK_lower : 1 ≤ K_tilde * S_xy ^ N_tot := by
      have hprod_inv : ∏ j : Fin (d + 1), ((1 + τ j + ‖y j‖) ^ (α j))⁻¹ ≤ K_tilde := by
        rw [Fin.prod_univ_succ]
        have h0 : ((1 + τ 0 + ‖y 0‖) ^ (α 0))⁻¹ ≤ ((α 0).factorial : ℝ) / (τ 0) ^ (α 0) := by
          rw [div_eq_mul_inv]
          have h1 : ((1 + τ 0 + ‖y 0‖) ^ (α 0))⁻¹ ≤ ((τ 0) ^ (α 0))⁻¹ :=
            inv_anti₀ (pow_pos hτ0 _) (pow_le_pow_left₀ hτ0.le (by linarith [norm_nonneg (y 0)]) _)
          exact h1.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos (α 0)))
        have hU : ∏ j : Fin d, ((1 + τ' j + ‖y' j‖) ^ (α' j))⁻¹ ≤ U_d := by
          have hp : ∏ j : Fin d, ((1 + τ' j + ‖y' j‖) ^ (α' j))⁻¹ ≤
              ∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j) :=
            Finset.prod_le_prod (fun j _ => by have := hτ' j; positivity) fun j _ => by
              rw [div_eq_mul_inv]
              have h1 : ((1 + τ' j + ‖y' j‖) ^ (α' j))⁻¹ ≤ ((τ' j) ^ (α' j))⁻¹ :=
                inv_anti₀ (pow_pos (hτ' j) _) (pow_le_pow_left₀ (hτ' j).le (by linarith [norm_nonneg (y' j)]) _)
              exact h1.trans (le_mul_of_one_le_left (by have := hτ' j; positivity)
                (by exact_mod_cast Nat.factorial_pos (α' j)))
          have hpref1 : 1 ≤ C_d * ε⁻¹ ^ N_d := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hεinv1)
          have hN1 : 1 ≤ (1 + (N_tail : ℝ)) ^ D_d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N_tail])
          have hQ1 : 1 ≤ ∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d :=
            Finset.one_le_prod fun j _ => one_le_pow₀ (by linarith [hτ' j, norm_nonneg (y' j)])
          have hnn : 0 ≤ ∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j) :=
            Finset.prod_nonneg fun j _ => by have := hτ' j; positivity
          dsimp only [U_d]
          calc ∏ j : Fin d, ((1 + τ' j + ‖y' j‖) ^ (α' j))⁻¹
              ≤ ∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j) := hp
            _ ≤ (C_d * ε⁻¹ ^ N_d) * _ := le_mul_of_one_le_left hnn hpref1
            _ ≤ _ * (1 + (N_tail : ℝ)) ^ D_d := le_mul_of_one_le_right (by positivity) hN1
            _ ≤ _ * ∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d := le_mul_of_one_le_right (by positivity) hQ1
        exact mul_le_mul h0 hU (Finset.prod_nonneg fun j _ => by have := hτ' j; positivity) (by positivity)
      have hprod_le : ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ (α j) ≤ S_xy ^ N_tot := by
        dsimp only [S_xy]; rw [← Finset.prod_pow]
        exact Finset.prod_le_prod (fun j _ => by have := hτ j; positivity) fun j _ =>
          pow_le_pow_right₀ (by linarith [hτ j, norm_nonneg (y j)])
            (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      have hpos_p : 0 < ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ (α j) :=
        Finset.prod_pos fun j _ => pow_pos (by linarith [hτ j, norm_nonneg (y j)]) _
      calc (1 : ℝ) = (∏ j : Fin (d + 1), ((1 + τ j + ‖y j‖) ^ (α j))⁻¹) *
            ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ (α j) := by rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hpos_p.ne']
        _ ≤ K_tilde * S_xy ^ N_tot := mul_le_mul hprod_inv hprod_le hpos_p.le hK_pos.le
    let M : ℝ := K_step * ε⁻¹ ^ N_step * (1 + (N_tot : ℝ)) ^ D_step * S_xy ^ Q_step
    have hM_nn : 0 ≤ M := by positivity
    have hWm_le : W m_opt * S_xy ^ N_tot ≤ M ^ P_m := by
      have hgb_tail := hasGevreyBound4D_regStatePoly4D ε hε hε1 d α' τ' hτ' y'
      have hgb_R := hasGevreyBound4D_timeShift
        (hasGevreyBound4D_spaceShift (hasGevreyBound4D_osAlgDerivIter hgb_tail (α 0)) (y 0)) hτ0.le
      have hrad_nn : 0 ≤ (2 * (d : ℝ) + 1) + (∑ j : Fin d, (τ' j + ‖y' j‖)) + ‖y 0‖ + τ 0 := by
        have hsn : 0 ≤ ∑ j : Fin d, (τ' j + ‖y' j‖) :=
          Finset.sum_nonneg fun j _ => add_nonneg (hτ' j).le (norm_nonneg _)
        linarith [hτ0, norm_nonneg (y 0)]
      have hgb_Pm := hasGevreyBound4D_prependPrefix4D hrad_nn hgb_R P_m
      set rad_Pm : ℝ := (2 * (d : ℝ) + 1) + (∑ j : Fin d, (τ' j + ‖y' j‖)) + ‖y 0‖ + τ 0 +
        (P_m : ℝ) * ε + ε / 2
      have hrad_Pm_nn : 0 ≤ rad_Pm := by dsimp only [rad_Pm]; positivity
      have hbd_Pm := hGev hε hε1 hrad_Pm_nn hgb_Pm
      set n_tot : ℕ := P_m + (d + 1)
      have hn_le : n_tot ≤ E_n * P_m := by dsimp only [n_tot, E_n]; nlinarith
      have hdeg_eq : N_tail + α 0 = N_tot := by omega
      have hrad_bound : 1 + rad_Pm ≤ ((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy := by
        have hsum_le : 1 + ∑ j : Fin (d + 1), (τ j + ‖y j‖) ≤ S_xy := by
          have h := one_add_sum_le_prod_one_add Finset.univ (fun j : Fin (d + 1) => τ j + ‖y j‖)
            (fun j _ => add_nonneg (hτ j).le (norm_nonneg _))
          simpa only [S_xy, add_assoc] using h
        have hsum_split : (∑ j : Fin d, (τ' j + ‖y' j‖)) + ‖y 0‖ + τ 0 = ∑ j : Fin (d + 1), (τ j + ‖y j‖) := by
          rw [Fin.sum_univ_succ]; ring
        have hPm_r : (P_m : ℝ) ≤ 2 * (1 + (N_tot : ℝ)) := by
          have : (P_m : ℝ) ≤ (2 * (N_tot + 1) : ℕ) := by exact_mod_cast hPm_le
          push_cast at this; linarith
        have hPm_eps : (P_m : ℝ) * ε ≤ 2 * (1 + (N_tot : ℝ)) :=
          (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1).trans hPm_r
        have h1_le_2N : (1 : ℝ) ≤ 2 * (1 + (N_tot : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) N_tot]
        have hlhs_eq : 1 + rad_Pm = 1 + (2 * (d : ℝ) + 1) + (∑ j : Fin (d + 1), (τ j + ‖y j‖)) +
            (P_m : ℝ) * ε + ε / 2 := by dsimp only [rad_Pm]; rw [← hsum_split]; ring
        have h2d4_S : 2 * (d : ℝ) + 4 ≤ (2 * (d : ℝ) + 4) * S_xy :=
          le_mul_of_one_le_right (by positivity) hS_xy_ge1
        have h2N_S : 2 * (1 + (N_tot : ℝ)) ≤ 2 * (1 + (N_tot : ℝ)) * S_xy :=
          le_mul_of_one_le_right (by positivity) hS_xy_ge1
        have hlhs_le : 1 + rad_Pm ≤ (2 * (d : ℝ) + 4) * S_xy + 2 * (1 + (N_tot : ℝ)) * S_xy := by
          rw [hlhs_eq]
          have hsum_le' : ∑ j : Fin (d + 1), (τ j + ‖y j‖) ≤ S_xy := by linarith [hsum_le]
          have h1 : 1 + (2 * (d : ℝ) + 1) + (∑ j : Fin (d + 1), (τ j + ‖y j‖)) + (P_m : ℝ) * ε + ε / 2 ≤
              (2 * (d : ℝ) + 3) + S_xy + 2 * (1 + (N_tot : ℝ)) := by linarith [hε1, hPm_eps, hsum_le']
          have h2 : (2 * (d : ℝ) + 3) + S_xy ≤ (2 * (d : ℝ) + 4) * S_xy := by
            have h3 : (2 * (d : ℝ) + 3) ≤ (2 * (d : ℝ) + 3) * S_xy :=
              le_mul_of_one_le_right (by positivity) hS_xy_ge1
            linarith
          linarith
        have hrhs_eq : ((2 * d + 5 : ℕ) : ℝ) * (2 * (1 + (N_tot : ℝ))) * S_xy =
            (2 * (d : ℝ) + 4) * (2 * (1 + (N_tot : ℝ))) * S_xy + 2 * (1 + (N_tot : ℝ)) * S_xy := by
          push_cast; ring
        have hmul_S : (2 * (d : ℝ) + 4) * S_xy ≤ (2 * (d : ℝ) + 4) * (2 * (1 + (N_tot : ℝ))) * S_xy := by
          have h0 : 0 ≤ (2 * (d : ℝ) + 4) := by positivity
          have h1 : (2 * (d : ℝ) + 4) ≤ (2 * (d : ℝ) + 4) * (2 * (1 + (N_tot : ℝ))) :=
            le_mul_of_one_le_right h0 h1_le_2N
          exact mul_le_mul_of_nonneg_right h1 (by linarith [hS_xy_ge1])
        rw [hrhs_eq]; linarith
      have hw_eq : ((d + 1 : ℕ) : ℝ) ^ (α 0) * ((d + 1 : ℕ) : ℝ) ^ ∑ j : Fin d, α' j = ((d + 1 : ℕ) : ℝ) ^ N_tot := by
        rw [← pow_add, ← hN_eq]
      have hdeg_eq' : ∑ j : Fin d, α' j + α 0 = N_tot := hdeg_eq
      have hbd_Pm' : W m_opt ≤
          ((d + 1 : ℕ) : ℝ) ^ N_tot * A_E ^ (n_tot + 1) * ((2 * n_tot + 1 : ℕ) : ℝ) ^ (β_E * n_tot) *
          (1 + rad_Pm) ^ (s_E * n_tot) * ε⁻¹ ^ ((4 + 4 * s_E) * n_tot + N_tot) *
          (128 : ℝ) ^ N_tot * ((N_tot.factorial : ℝ) ^ 2) := by
        refine le_trans hbd_Pm (le_of_eq ?_)
        rw [hdeg_eq', hw_eq]
      refine (mul_le_mul_of_nonneg_right hbd_Pm' (pow_nonneg (by linarith [hS_xy_ge1]) _)).trans ?_
      dsimp only [M, K_step, N_step, D_step, Q_step]
      exact pm_root_step_algebra hAE1 hεinv1 hS_xy_ge1 hrad_Pm_nn hPm_ge hPm_le hn_le hrad_bound
    have hiter : (W 0) ^ P_m ≤ K_tilde ^ (P_m - 1) * W m_opt :=
      iter_sq_bound (fun _ => norm_nonneg _) hK_pos.le hW_step m_opt
    have hW0_pow : (W 0) ^ P_m ≤ (K_tilde * M) ^ P_m := by
      rw [mul_pow]
      have hK_split : K_tilde ^ P_m = K_tilde ^ (P_m - 1) * K_tilde := by
        rw [← pow_succ]; congr 1; omega
      have hWm_nn : 0 ≤ W m_opt := norm_nonneg _
      have h1 : (W 0) ^ P_m ≤ K_tilde ^ (P_m - 1) * (W m_opt * (K_tilde * S_xy ^ N_tot)) :=
        hiter.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hWm_nn hK_lower)
          (pow_nonneg hK_pos.le _))
      have h2 : K_tilde ^ (P_m - 1) * (W m_opt * (K_tilde * S_xy ^ N_tot)) =
          K_tilde ^ P_m * (W m_opt * S_xy ^ N_tot) := by
        rw [hK_split]; ring
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left hWm_le (pow_nonneg hK_pos.le _)))
    have hW0_le : W 0 ≤ K_tilde * M :=
      le_of_pow_le_pow_left₀ hPm_pos.ne' (mul_nonneg hK_pos.le hM_nn) hW0_pow
    have hreg_eq : ‖osEmbed1975 E (regStatePoly4D ε hε (d + 1) α τ hτ y)‖ = W 0 := by
      simp only [W, pow_zero, regStatePoly4D, R, tail, α', τ', y']
    rw [hreg_eq]
    refine hW0_le.trans ?_
    have hNtail_le : (1 + (N_tail : ℝ)) ^ D_d ≤ (1 + (N_tot : ℝ)) ^ D_d :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr (by omega : N_tail ≤ N_tot))) _
    have hQ_tail : (∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d) ≤ ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ Q_d := by
      rw [Fin.prod_univ_succ]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => by have := hτ' j; positivity)
        (one_le_pow₀ (by linarith [hτ0, norm_nonneg (y 0)]))
    have hprod_fac : (((α 0).factorial : ℝ) / (τ 0) ^ (α 0)) *
        (∏ j : Fin d, ((α' j).factorial : ℝ) / (τ' j) ^ (α' j)) =
        ∏ j : Fin (d + 1), ((α j).factorial : ℝ) / (τ j) ^ (α j) := by
      dsimp only [α', τ']
      exact (Fin.prod_univ_succ fun j : Fin (d + 1) => ((α j).factorial : ℝ) / (τ j) ^ (α j)).symm
    have hprod_Q : (∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ Q_d) * S_xy ^ Q_step =
        ∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ (Q_d + Q_step) := by
      dsimp only [S_xy]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm
    have hsum_cast : (N_tot : ℝ) = ∑ j : Fin (d + 1), (α j : ℝ) := by
      dsimp only [N_tot]; exact Nat.cast_sum Finset.univ α
    rw [← hsum_cast, ← hprod_Q, pow_add ε⁻¹ N_d N_step, pow_add (1 + (N_tot : ℝ)) D_d D_step]
    have hnn_f : 0 ≤ ∏ j : Fin (d + 1), ((α j).factorial : ℝ) / (τ j) ^ (α j) :=
      Finset.prod_nonneg fun j _ => by have := hτ j; positivity
    have hnn_c : 0 ≤ C_d * K_step := by linarith [one_le_mul_of_one_le_of_one_le hCd1 hK_ge1]
    have hnn_e : 0 ≤ ε⁻¹ ^ N_d * ε⁻¹ ^ N_step := by positivity
    have hnn_D : 0 ≤ (1 + (N_tot : ℝ)) ^ D_step := by positivity
    have hnn_Q : 0 ≤ S_xy ^ Q_step := by positivity
    have hstep1 : K_tilde * M =
        (C_d * K_step) * (ε⁻¹ ^ N_d * ε⁻¹ ^ N_step) *
          (∏ j : Fin (d + 1), ((α j).factorial : ℝ) / (τ j) ^ (α j)) *
          ((1 + (N_tail : ℝ)) ^ D_d * (1 + (N_tot : ℝ)) ^ D_step) *
          ((∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d) * S_xy ^ Q_step) := by
      rw [← hprod_fac]; dsimp only [K_tilde, U_d, M]; ring
    rw [hstep1]
    have hD_mul : (1 + (N_tail : ℝ)) ^ D_d * (1 + (N_tot : ℝ)) ^ D_step ≤
        (1 + (N_tot : ℝ)) ^ D_d * (1 + (N_tot : ℝ)) ^ D_step :=
      mul_le_mul_of_nonneg_right hNtail_le hnn_D
    have hQ_mul : (∏ j : Fin d, (1 + τ' j + ‖y' j‖) ^ Q_d) * S_xy ^ Q_step ≤
        (∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ Q_d) * S_xy ^ Q_step :=
      mul_le_mul_of_nonneg_right hQ_tail hnn_Q
    have hleft_nn : 0 ≤ (C_d * K_step) * (ε⁻¹ ^ N_d * ε⁻¹ ^ N_step) *
        (∏ j : Fin (d + 1), ((α j).factorial : ℝ) / (τ j) ^ (α j)) := by positivity
    have hD_nn : 0 ≤ (1 + (N_tail : ℝ)) ^ D_d * (1 + (N_tot : ℝ)) ^ D_step := by positivity
    have hQ_nn : 0 ≤ (∏ j : Fin (d + 1), (1 + τ j + ‖y j‖) ^ Q_d) * S_xy ^ Q_step := by
      refine mul_nonneg (Finset.prod_nonneg fun j _ => by have := hτ j; positivity) hnn_Q
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD_mul hleft_nn) hQ_mul
      (mul_nonneg (Finset.prod_nonneg fun j _ => by have := hτ' j; positivity) hnn_Q)
      (mul_nonneg hleft_nn (by positivity))

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
