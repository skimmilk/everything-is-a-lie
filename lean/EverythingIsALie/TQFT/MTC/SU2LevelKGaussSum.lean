/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Topology.DiracEta.GaussianPoissonSummation

/-!
# Exact All-Even Quadratic Gauss Sum and Shifted Gauss Sum

Proves the exact 1D quadratic Gauss sum evaluation for every even integer modulus `M ≥ 2`:
1. `even_quadratic_gauss_sum`:
   `∑_{r=0}^{M-1} exp(π i r² / M) = √M · exp(iπ/4)`
   via two applications of 1D complex Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`)
   and the shifted theta limit (`VanDerBlij.tendsto_shifted_theta`).
2. `shifted_even_gauss_sum`:
   `∑_{m=0}^{2K-1} exp(π i (m² + 2 r m) / (2K)) = exp(-π i r² / (2K)) · √(2K) · exp(iπ/4)`
   for every `K ≥ 1` and `r : ℤ`, by completing the square and reindexing modulo `2K`.
-/

namespace EverythingIsALie.TQFT.SU2LevelK

open scoped BigOperators
open Complex Real Filter _root_.Topology
open EverythingIsALie.Topology.VanDerBlij

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2; apply Complex.ext
  · simp [Complex.log_re, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz), abs_of_pos hr]
  · simp [Complex.log_im, Complex.arg_real_mul z hr, Complex.arg_ofReal_of_nonneg hr.le]

private lemma exp_neg_I_div_nat_cpow_half {M : ℕ} (hM : 1 ≤ M) :
    (-Complex.I / (M : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (M : ℝ) : ℂ)⁻¹) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show -Complex.I / (M : ℂ) = (((M : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
    ofReal_mul_cpow (inv_pos.mpr hMpos) (neg_ne_zero.mpr Complex.I_ne_zero)]
  have h1 : (((M : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (M : ℝ) : ℂ)⁻¹) := by
    have hr : (((M : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((((M : ℝ)⁻¹ ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (inv_nonneg.mpr hMpos.le) (1 / 2 : ℝ)).symm
    rw [hr, Real.inv_rpow hMpos.le, ← Real.sqrt_eq_rpow]; push_cast; rfl
  have h2 : (-Complex.I : ℂ) ^ (1 / 2 : ℂ) = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
    have hlog : Complex.log (-Complex.I) = -(Real.pi / 2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_neg_I]
    rw [hlog]; congr 1; push_cast; ring
  rw [h1, h2]

private lemma tendsto_theta_osc_tail (c : ℝ) :
    Tendsto
      (fun t : ℝ => ∑' m : ℤ, Complex.exp (-Real.pi * (1 / (t : ℂ) + Complex.I * (c : ℂ)) * (m : ℂ) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hbound : ∀ t : ℝ, 0 < t →
      ‖(∑' m : ℤ, Complex.exp (-Real.pi * (1 / (t : ℂ) + Complex.I * (c : ℂ)) * (m : ℂ) ^ 2)) - 1‖ ≤
        ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2)).re - 1 := by
    intro t ht
    let g : ℤ → ℂ := fun m => Complex.exp (-Real.pi * (1 / (t : ℂ) + Complex.I * (c : ℂ)) * (m : ℂ) ^ 2)
    have hgnorm : ∀ m : ℤ, ‖g m‖ = Real.exp (-Real.pi / t * (m : ℝ) ^ 2) := fun m => by
      dsimp only [g]; rw [Complex.norm_exp]; congr 1
      rw [show -Real.pi * (1 / (t : ℂ) + Complex.I * (c : ℂ)) * (m : ℂ) ^ 2 =
          ((-Real.pi / t * (m : ℝ) ^ 2 : ℝ) : ℂ) + ((-Real.pi * c * (m : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hsg_norm : Summable (fun m : ℤ => ‖g m‖) :=
      (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos ht)).congr fun m => by rw [hgnorm m, neg_div]
    have hsg : Summable g := Summable.of_norm hsg_norm
    let g' : ℤ → ℂ := fun m => if m = 0 then 0 else g m
    have hg0 : g 0 = 1 := by simp [g]
    have hsub : (∑' m : ℤ, g m) - 1 = ∑' m : ℤ, g' m := by
      have hsplit := hsg.tsum_eq_add_tsum_ite (0 : ℤ); rw [hg0] at hsplit; linear_combination hsplit
    have hsg'_norm : Summable (fun m : ℤ => ‖g' m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by dsimp only [g']; split_ifs <;> simp [norm_nonneg]) hsg_norm
    have hnorm_split : (∑' m : ℤ, ‖g m‖) - 1 = ∑' m : ℤ, ‖g' m‖ := by
      have hsplit := hsg_norm.tsum_eq_add_tsum_ite (0 : ℤ); rw [hg0, norm_one] at hsplit
      have hcongr : (∑' m : ℤ, ‖g' m‖) = ∑' m : ℤ, if m = 0 then 0 else ‖g m‖ :=
        tsum_congr fun m => by dsimp only [g']; split_ifs <;> simp
      rw [hcongr]; linarith
    have hreal_poisson : ∑' m : ℤ, ‖g m‖ =
        ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2)).re := by
      have ha : 0 < (1 / (t : ℂ)).re := by
        rw [show (1 / (t : ℂ)) = (((1 / t : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_re]; exact one_div_pos.mpr ht
      have hpow : 1 / (1 / (t : ℂ)) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
        have h1 : (1 / (t : ℂ)) ^ (1 / 2 : ℂ) = (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
          rw [show (1 / (t : ℂ)) = (((1 / t : ℝ)) : ℂ) by push_cast; rfl]
          simpa using (Complex.ofReal_cpow (one_div_pos.mpr ht).le (1 / 2 : ℝ)).symm
        have h2 : (t : ℂ) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_cpow ht.le (1 / 2 : ℝ)).symm
        rw [h1, h2, ← Complex.ofReal_one, ← Complex.ofReal_div]; congr 1
        rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow, one_div_one_div]
      have hC : ((∑' m : ℤ, ‖g m‖ : ℝ) : ℂ) =
          (t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2) := by
        rw [Complex.ofReal_tsum]
        calc ∑' m : ℤ, (‖g m‖ : ℂ)
            = ∑' m : ℤ, Complex.exp (-Real.pi * (1 / (t : ℂ)) * (m : ℂ) ^ 2 + 2 * Real.pi * 0 * (m : ℂ)) :=
              tsum_congr fun m => by rw [hgnorm m, Complex.ofReal_exp]; congr 1; push_cast; ring
          _ = 1 / (1 / (t : ℂ)) ^ (1 / 2 : ℂ) *
                ∑' k : ℤ, Complex.exp (-Real.pi / (1 / (t : ℂ)) * ((k : ℂ) + Complex.I * 0) ^ 2) :=
              Complex.tsum_exp_neg_quadratic ha 0
          _ = (t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2) := by
              rw [hpow]; congr 1; refine tsum_congr fun k => ?_; congr 1
              field_simp [Complex.ofReal_ne_zero.mpr ht.ne']; ring
      rw [← hC, Complex.ofReal_re]
    rw [hsub, ← hreal_poisson, hnorm_split]; exact norm_tsum_le_tsum_norm hsg'_norm
  have hlim_rhs : Tendsto
      (fun t : ℝ => ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2)).re - 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => (t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * (t : ℂ) * (k : ℂ) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [Complex.ofReal_zero, add_zero] using tendsto_shifted_theta 0
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp h0).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Function.comp_apply, Complex.one_re, sub_self] using hre
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; exact hbound t ht

/-- **Exact All-Even Quadratic Gauss Sum:** For every even integer `M ≥ 2`,
`∑_{r=0}^{M-1} exp(π i r² / M) = √M · exp(iπ/4)`. -/
theorem even_quadratic_gauss_sum {M : ℕ} (hM : 2 ≤ M) (heven : Even M) :
    ∑ r ∈ Finset.range M, Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / (M : ℂ)) =
      (Real.sqrt (M : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rcases heven with ⟨K, rfl⟩
  let N : ℕ := K + K
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ → ℂ := fun s =>
    (N : ℂ) * (s : ℂ) ^ (1 / 2 : ℂ) *
      ∑' k : ℤ, Complex.exp (-Real.pi * ((s : ℂ) - Complex.I / (N : ℂ)) * (k : ℂ) ^ 2)
  have hM2s : Tendsto (fun s : ℝ => (N : ℝ) ^ 2 * s) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [mul_zero] using
        ((continuous_const_mul ((N : ℝ) ^ 2)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact mul_pos (sq_pos_of_pos hNpos) hs
  have hpow_Ms : ∀ s : ℝ, 0 < s →
      (((N : ℝ) ^ 2 * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (N : ℂ) * (s : ℂ) ^ (1 / 2 : ℂ) := fun s hs => by
    have h1 : (((N : ℝ) ^ 2 * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((((N : ℝ) ^ 2 * s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 * s) (1 / 2 : ℝ)).symm
    have h2 : (s : ℂ) ^ (1 / 2 : ℂ) = ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hs.le (1 / 2 : ℝ)).symm
    rw [h1, h2, Real.mul_rpow (sq_nonneg _) hs.le, ← Real.sqrt_eq_rpow ((N : ℝ) ^ 2),
      Real.sqrt_sq hNpos.le]; push_cast; rfl
  -- Step 1: LHS limit = ∑_{r=0}^{N-1} exp(π i r² / N)
  have hLHS : Tendsto f (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ r ∈ Finset.range N, Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / (N : ℂ)))) := by
    let eMod : Fin N × ℤ ≃ ℤ :=
      { toFun := fun p => (N : ℤ) * p.2 + (p.1.1 : ℤ)
        invFun := fun k => (⟨(k % (N : ℤ)).toNat, by
            have := Int.emod_nonneg k (by omega : (N : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < N); omega⟩, k / (N : ℤ))
        left_inv := fun ⟨⟨r, hr⟩, q⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp only
            rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · dsimp only
            rw [Int.mul_add_ediv_left _ _ (by omega : (N : ℤ) ≠ 0),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        right_inv := fun k => by
          dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)), Int.mul_ediv_add_emod] }
    have hsplit_eq : ∀ s : ℝ, 0 < s →
        f s = ∑ r : Fin N, Complex.exp (Real.pi * Complex.I * (r.1 : ℂ) ^ 2 / (N : ℂ)) *
          ((((N : ℝ) ^ 2 * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            ∑' q : ℤ, Complex.exp (-Real.pi * (((N : ℝ) ^ 2 * s : ℝ) : ℂ) *
              ((q : ℂ) + (((r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ)) ^ 2)) := by
      intro s hs
      let h : ℤ → ℂ := fun k => Complex.exp (-Real.pi * ((s : ℂ) - Complex.I / (N : ℂ)) * (k : ℂ) ^ 2)
      have hsh : Summable h := by
        refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (mul_pos Real.pi_pos hs)) fun k => ?_
        dsimp only [h]; rw [Complex.norm_exp]; apply le_of_eq; congr 1
        rw [show -Real.pi * ((s : ℂ) - Complex.I / (N : ℂ)) * (k : ℂ) ^ 2 =
            ((-Real.pi * s * (k : ℝ) ^ 2 : ℝ) : ℂ) + ((Real.pi / (N : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hsp : Summable (fun p : Fin N × ℤ => h (eMod p)) := (eMod.summable_iff (f := h)).mpr hsh
      have htsum : (∑' k : ℤ, h k) = ∑ r : Fin N, ∑' q : ℤ, h (eMod (r, q)) := by
        rw [← eMod.tsum_eq, hsp.tsum_prod' (fun r => hsp.comp_injective (Prod.mk_right_injective r)), tsum_fintype]
      have hterm : ∀ (r : Fin N) (q : ℤ),
          h (eMod (r, q)) = Complex.exp (Real.pi * Complex.I * (r.1 : ℂ) ^ 2 / (N : ℂ)) *
            Complex.exp (-Real.pi * (((N : ℝ) ^ 2 * s : ℝ) : ℂ) *
              ((q : ℂ) + (((r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ)) ^ 2) := fun r q => by
        simp only [h, eMod, Equiv.coe_fn_mk]; rw [← Complex.exp_add]
        have hper : Complex.exp ((((K : ℤ) * q ^ 2 + q * (r.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I _
        rw [← mul_one (Complex.exp (_ + _)), ← hper, ← Complex.exp_add]
        have hK0C : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        congr 1; simp only [N]; push_cast; field_simp [hK0C]; ring
      dsimp only [f]; rw [← hpow_Ms s hs, htsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_; simp_rw [hterm r, tsum_mul_left]; ring
    have hsum_lim : Tendsto
        (fun s : ℝ => ∑ r : Fin N, Complex.exp (Real.pi * Complex.I * (r.1 : ℂ) ^ 2 / (N : ℂ)) *
          ((((N : ℝ) ^ 2 * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            ∑' q : ℤ, Complex.exp (-Real.pi * (((N : ℝ) ^ 2 * s : ℝ) : ℂ) *
              ((q : ℂ) + (((r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ)) ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ r : Fin N, Complex.exp (Real.pi * Complex.I * (r.1 : ℂ) ^ 2 / (N : ℂ)) * 1)) :=
      tendsto_finsetSum Finset.univ fun r _ =>
        tendsto_const_nhds.mul ((tendsto_shifted_theta ((r.1 : ℝ) / (N : ℝ))).comp hM2s)
    rw [show (∑ r : Fin N, Complex.exp (Real.pi * Complex.I * (r.1 : ℂ) ^ 2 / (N : ℂ)) * 1) =
        ∑ r ∈ Finset.range N, Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / (N : ℂ)) by
      simp_rw [mul_one]
      exact Fin.sum_univ_eq_sum_range (fun r : ℕ => Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / (N : ℂ))) N] at hsum_lim
    refine hsum_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs; exact (hsplit_eq s hs).symm
  -- Step 2: RHS limit = √N · exp(πi/4) via double 1D Poisson summation
  have hRHS : Tendsto f (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.sqrt (N : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))) := by
    let u : ℝ → ℂ := fun s => (1 - Complex.I * (N : ℂ) * (s : ℂ)) / (((N : ℝ) ^ 2 * s ^ 2 + 1 : ℝ) : ℂ)
    have hdouble : ∀ s : ℝ, 0 < s →
        f s = (1 / ((s : ℂ) - Complex.I / (N : ℂ)) ^ (1 / 2 : ℂ)) * (1 / (u s) ^ (1 / 2 : ℂ)) *
          ∑' m : ℤ, Complex.exp (-Real.pi * (1 / (((N : ℝ) ^ 2 * s : ℝ) : ℂ) +
            Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ)) * (m : ℂ) ^ 2) := by
      intro s hs
      set a : ℂ := (s : ℂ) - Complex.I / (N : ℂ)
      have ha : 0 < a.re := by
        rw [show a = (s : ℂ) + (-(1 / (N : ℝ)) : ℝ) * Complex.I by simp only [a]; push_cast; ring]
        simpa using hs
      have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
      have hden0 : (((N : ℝ) ^ 2 * s ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      set z : ℂ := 1 / a - Complex.I * (N : ℂ)
      have haz : a * z = -Complex.I * (N : ℂ) * (s : ℂ) := by
        simp only [z]; rw [mul_sub, mul_one_div_cancel ha0]; simp only [a]
        field_simp [hN0C]; ring_nf; rw [Complex.I_sq]; ring
      have hz_eq : z = (((N : ℝ) ^ 2 * s : ℝ) : ℂ) * u s := by
        apply mul_left_cancel₀ ha0; rw [haz]; simp only [a, u]
        have hden0C : (N : ℂ) ^ 2 * (s : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 * s ^ 2 + 1).ne'
        push_cast; field_simp [hN0C, hden0C]; ring_nf; rw [Complex.I_sq]; ring
      have hz_re : 0 < z.re := by
        rw [hz_eq]
        have hzr : ((((N : ℝ) ^ 2 * s : ℝ) : ℂ) * u s).re = (N : ℝ) ^ 2 * s / ((N : ℝ) ^ 2 * s ^ 2 + 1) := by
          rw [show (((N : ℝ) ^ 2 * s : ℝ) : ℂ) * u s =
              ((((N : ℝ) ^ 2 * s / ((N : ℝ) ^ 2 * s ^ 2 + 1) : ℝ)) : ℂ) +
              (((-((N : ℝ) ^ 3 * s ^ 2) / ((N : ℝ) ^ 2 * s ^ 2 + 1) : ℝ)) : ℂ) * Complex.I by
            simp only [u]; push_cast; field_simp [hden0]; ring,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        rw [hzr]; positivity
      have hz0 : z ≠ 0 := fun h => by rw [h] at hz_re; simp at hz_re
      have hu0 : u s ≠ 0 := fun h => hz0 (by rw [hz_eq, h, mul_zero])
      have hinv_z : 1 / z = 1 / (((N : ℝ) ^ 2 * s : ℝ) : ℂ) + Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ) := by
        rw [div_eq_iff hz0]; apply mul_left_cancel₀ ha0
        rw [mul_one, ← mul_assoc, mul_comm a (1 / _ + _), mul_assoc, haz]
        simp only [a]; push_cast; field_simp [hN0C, Complex.ofReal_ne_zero.mpr hs.ne']
        linear_combination ((N : ℂ) * (s : ℂ)) * Complex.I_sq
      have hper : ∀ n : ℤ, Complex.exp (-Real.pi / a * (n : ℂ) ^ 2) = Complex.exp (-Real.pi * z * (n : ℂ) ^ 2) := fun n => by
        have h1 : Complex.exp (((-(K : ℤ) * n ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I _
        rw [← mul_one (Complex.exp (-Real.pi * z * (n : ℂ) ^ 2)), ← h1, ← Complex.exp_add]
        congr 1; simp only [z, N]; push_cast; ring
      have hz_cpow : z ^ (1 / 2 : ℂ) = ((N : ℂ) * (s : ℂ) ^ (1 / 2 : ℂ)) * (u s) ^ (1 / 2 : ℂ) := by
        rw [hz_eq, ofReal_mul_cpow (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 * s) hu0, hpow_Ms s hs]
      have hs12 : (s : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hs.ne'))
      have hstep1 : (∑' k : ℤ, Complex.exp (-Real.pi * a * (k : ℂ) ^ 2)) =
          1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * z * (n : ℂ) ^ 2) := by
        simpa [hper] using Complex.tsum_exp_neg_quadratic ha 0
      have hstep2 : (∑' n : ℤ, Complex.exp (-Real.pi * z * (n : ℂ) ^ 2)) =
          1 / z ^ (1 / 2 : ℂ) * ∑' m : ℤ, Complex.exp (-Real.pi * (1 / (((N : ℝ) ^ 2 * s : ℝ) : ℂ) +
            Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ)) * (m : ℂ) ^ 2) := by
        have hq2' : (∑' n : ℤ, Complex.exp (-Real.pi * z * (n : ℂ) ^ 2)) =
            1 / z ^ (1 / 2 : ℂ) * ∑' m : ℤ, Complex.exp (-Real.pi / z * (m : ℂ) ^ 2) := by
          simpa using Complex.tsum_exp_neg_quadratic hz_re 0
        rw [hq2']; congr 1; refine tsum_congr fun m => ?_; congr 1; rw [div_eq_mul_inv, ← one_div, hinv_z]
      dsimp only [f]; rw [hstep1, hstep2, hz_cpow]; field_simp [hN0C, hs12]
    have hlim1 : Tendsto (fun s : ℝ => 1 / ((s : ℂ) - Complex.I / (N : ℂ)) ^ (1 / 2 : ℂ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Real.sqrt (N : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))) := by
      have ha_lim : Tendsto (fun s : ℝ => (s : ℂ) - Complex.I / (N : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I / (N : ℂ))) := by
        have h0 : ((0 : ℝ) : ℂ) - Complex.I / (N : ℂ) = -Complex.I / (N : ℂ) := by simp [neg_div]
        rw [← h0]; exact ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      have hslit : -Complex.I / (N : ℂ) ∈ Complex.slitPlane := Or.inr <| by
        rw [show -Complex.I / (N : ℂ) = (-(1 / (N : ℝ)) : ℝ) * Complex.I by push_cast; ring]
        have hN0 : N ≠ 0 := by omega
        simp [hN0]
      have hcpow := ha_lim.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hslit
      have hne0 : (-Complex.I / (N : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [exp_neg_I_div_nat_cpow_half (by omega)]
        exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne')) (Complex.exp_ne_zero _)
      have hval : 1 / (-Complex.I / (N : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (N : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
        rw [exp_neg_I_div_nat_cpow_half (by omega), one_div, mul_inv, inv_inv, ← Complex.exp_neg]
        congr 2; ring
      have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hcpow hne0
      rw [hval] at hdiv
      exact hdiv
    have hlim2 : Tendsto (fun s : ℝ => 1 / (u s) ^ (1 / 2 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hu_lim : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hcont : ContinuousAt u 0 := ContinuousAt.div
          (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
          (Complex.continuous_ofReal.continuousAt.comp (by fun_prop)) (by simp)
        simpa [u] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hcpow := hu_lim.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) (Or.inl zero_lt_one : (1 : ℂ) ∈ Complex.slitPlane)
      have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hcpow (by simp)
      rw [show (1 : ℂ) / (1 : ℂ) ^ (1 / 2 : ℂ) = 1 by simp] at hdiv
      exact hdiv
    have hlim3 := (tendsto_theta_osc_tail (1 / (N : ℝ))).comp hM2s
    have hprod := (hlim1.mul hlim2).mul hlim3; simp only [mul_one] at hprod
    refine hprod.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs; exact (hdouble s hs).symm
  exact tendsto_nhds_unique hLHS hRHS

/-- **Shifted Even Quadratic Gauss Sum:** For every `K ≥ 1` and `r : ℤ`,
`∑_{m=0}^{2K-1} exp(π i (m² + 2 r m) / (2K)) = exp(-π i r² / (2K)) · √(2K) · exp(iπ/4)`. -/
theorem shifted_even_gauss_sum {K : ℕ} (hK : 1 ≤ K) (r : ℤ) :
    ∑ m ∈ Finset.range (2 * K),
        Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * (r : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) *
        (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2K0 : ((2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ∀ m : ℕ,
      Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + 2 * (r : ℂ) * (m : ℂ)) / ((2 * K : ℕ) : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (((m : ℤ) + r : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) := fun m => by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [h2K0]; ring
  simp_rw [hsq, ← Finset.mul_sum]
  have hper : ∀ z : ℤ, Complex.exp (Real.pi * Complex.I * (z : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (((z % ((2 * K : ℕ) : ℤ)).toNat : ℕ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) := by
    intro z
    set u : ℕ := (z % ((2 * K : ℕ) : ℤ)).toNat
    have hu : (u : ℤ) = z % ((2 * K : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    set q : ℤ := z / ((2 * K : ℕ) : ℤ)
    have hdiv : z = (u : ℤ) + ((2 * K : ℕ) : ℤ) * q := by have := Int.mul_ediv_add_emod z ((2 * K : ℕ) : ℤ); linarith
    have h1 : Complex.exp (((q * (u : ℤ) + q ^ 2 * (K : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I _
    rw [← mul_one (Complex.exp (Real.pi * Complex.I * (u : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ))), ← h1, ← Complex.exp_add]
    congr 1; have hzC : (z : ℂ) = (u : ℂ) + ((2 * K : ℕ) : ℂ) * (q : ℂ) := by exact_mod_cast hdiv
    rw [hzC]; push_cast; field_simp [hK0]; ring
  have hreindex : ∑ m ∈ Finset.range (2 * K),
      Complex.exp (Real.pi * Complex.I * (((m : ℤ) + r : ℤ) : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) =
      ∑ u ∈ Finset.range (2 * K), Complex.exp (Real.pi * Complex.I * (u : ℂ) ^ 2 / ((2 * K : ℕ) : ℂ)) := by
    refine Finset.sum_bij (fun m _ => (((m : ℤ) + r) % ((2 * K : ℕ) : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro m _; simp only [Finset.mem_range]
      have := Int.emod_nonneg ((m : ℤ) + r) (by omega : ((2 * K : ℕ) : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((m : ℤ) + r) (by omega : (0 : ℤ) < (2 * K : ℕ)); omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_range] at hm₁ hm₂
      have := Int.emod_nonneg ((m₁ : ℤ) + r) (by omega : ((2 * K : ℕ) : ℤ) ≠ 0)
      have := Int.emod_nonneg ((m₂ : ℤ) + r) (by omega : ((2 * K : ℕ) : ℤ) ≠ 0)
      have hmod : ((m₁ : ℤ) + r) % ((2 * K : ℕ) : ℤ) = ((m₂ : ℤ) + r) % ((2 * K : ℕ) : ℤ) := by omega
      have hdvd : ((2 * K : ℕ) : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) := by
        have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
        rw [show ((m₁ : ℤ) + r) - ((m₂ : ℤ) + r) = (m₁ : ℤ) - (m₂ : ℤ) by ring] at this
        exact Int.dvd_of_emod_eq_zero this
      rcases hdvd with ⟨q, hq⟩; push_cast at hq
      have hq0 : q = 0 := by nlinarith [show (m₁ : ℤ) < 2 * K by omega, show (m₂ : ℤ) < 2 * K by omega]
      subst hq0; omega
    · intro u hu; simp only [Finset.mem_range] at hu
      set m : ℕ := (((u : ℤ) - r) % ((2 * K : ℕ) : ℤ)).toNat
      have h1 := Int.emod_nonneg ((u : ℤ) - r) (by omega : ((2 * K : ℕ) : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos ((u : ℤ) - r) (by omega : (0 : ℤ) < (2 * K : ℕ))
      refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show (m : ℤ) = ((u : ℤ) - r) % ((2 * K : ℕ) : ℤ) from Int.toNat_of_nonneg h1,
        Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · intro m _; exact hper ((m : ℤ) + r)
  rw [hreindex, even_quadratic_gauss_sum (by omega : 2 ≤ 2 * K) ⟨K, by omega⟩]; ring

end EverythingIsALie.TQFT.SU2LevelK
