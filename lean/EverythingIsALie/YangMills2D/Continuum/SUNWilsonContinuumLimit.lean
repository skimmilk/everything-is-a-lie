/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.UNCharExpansion
import EverythingIsALie.YangMills2D.Continuum.SUNSchwingerDyson
import EverythingIsALie.YangMills2D.Continuum.SUNAreaLaw
import EverythingIsALie.YangMills2D.Continuum.SUNCasimirAndWeyl

/-!
# Rigorous All-`N` (`N ≥ 2`) 2D `SU(N)` Wilson-Lattice-to-Continuum Limit

Combines the exact all-`N` Schwinger–Dyson identity and Fierz remainder decomposition in
`YangMills2DSUNSchwingerDyson` with maximal-torus eigenangle bounds and exponential Boltzmann
tail suppression to prove the exact 2D `SU(N)` Wilson-lattice-to-continuum limit for every `N ≥ 2`:
- `suN_rem_bounds`: global quadratic and near-identity cubic remainder bounds for `suNRem`.
- `tendsto_suN_fundEigenvalue_asymp`: `(β / N) * (1 - fundEigenvalue N β) → (N² - 1) / (2 N)` as `β → ∞`.
- `tendsto_suN_stringTension_continuum`, `tendsto_suN_rectWilsonLoop_continuum`: continuum limits
  for string tension and refined rectangular Wilson loops, packaged with `SU(2)` (`3/4`) and
  `SU(3)` (`4/3`) benchmarks in `yang_mills_2d_suN_wilson_continuum_master`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.YangMills2D.FierzIdentities EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.U1Wilson MeasureTheory

noncomputable section

/-! ### 1. Eigenangle Decomposition and Global / Near-Identity Remainder Bounds -/

private lemma one_sub_cos_ge_sq {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |x| / 2) (by linarith : |x| / 2 ≤ Real.pi / 2)
  rw [show 2 / Real.pi * (|x| / 2) = |x| / Real.pi by field_simp [hpi.ne']] at hsin
  have hsq : (|x| / Real.pi) ^ 2 ≤ (Real.sin (|x| / 2)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))).mpr hsin
  have hcos : 1 - Real.cos x = 2 * (Real.sin (|x| / 2)) ^ 2 := by
    rw [show Real.cos x = Real.cos (2 * (|x| / 2)) by rw [show 2 * (|x| / 2) = |x| by ring, Real.cos_abs],
      Real.cos_two_mul', Real.cos_sq']; ring
  rw [hcos, div_pow, sq_abs] at *; linarith [show (2 / Real.pi ^ 2) * x ^ 2 = 2 * (x ^ 2 / Real.pi ^ 2) by ring]

private lemma abs_sin_sub_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := fun t ht => by
    have h1 : MonotoneOn (fun u : ℝ => u - Real.sin u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub Real.continuous_sin).continuousOn
        (differentiable_id.sub Real.differentiable_sin).differentiableOn fun u _ => by
          have hd : HasDerivAt (fun v : ℝ => v - Real.sin v) (1 - Real.cos u) u := (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
          rw [hd.deriv]; linarith [Real.cos_le_one u]
    have h1_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu => by simpa using h1 h0mem hu hu
    have h2 : MonotoneOn (fun u : ℝ => u ^ 2 / 2 - (1 - Real.cos u)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
        ((((differentiable_pow 2).div_const 2).sub ((differentiable_const (1 : ℝ)).sub Real.differentiable_cos)).differentiableOn)
        fun u hu => by
          have hd : HasDerivAt (fun v : ℝ => v ^ 2 / 2 - (1 - Real.cos v)) (u - Real.sin u) u :=
            (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).sub (((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
          rw [hd.deriv]; exact h1_ge u (interior_subset hu)
    have h2_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - (1 - Real.cos u) := fun u hu => by simpa using h2 h0mem hu hu
    have h3 : MonotoneOn (fun u : ℝ => u ^ 3 / 6 - (u - Real.sin u)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)).continuousOn
        ((((differentiable_pow 3).div_const 6).sub (differentiable_id.sub Real.differentiable_sin)).differentiableOn)
        fun u hu => by
          have hd : HasDerivAt (fun v : ℝ => v ^ 3 / 6 - (v - Real.sin v)) (u ^ 2 / 2 - (1 - Real.cos u)) u :=
            (((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)).sub ((hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
          rw [hd.deriv]; exact h2_ge u (interior_subset hu)
    exact ⟨h1_ge t ht, by linarith [show 0 ≤ t ^ 3 / 6 - (t - Real.sin t) by simpa using h3 h0mem ht ht]⟩
  rcases le_total 0 x with hx | hx
  · obtain ⟨h0, hle⟩ := hnonneg x hx; rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg hx]; exact hle
  · obtain ⟨h0, hle⟩ := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [show |Real.sin x - x| = |-x - Real.sin (-x)| by rw [Real.sin_neg, show -x - -Real.sin x = Real.sin x - x by ring],
      abs_of_nonneg h0, abs_of_nonpos hx]; exact hle

private lemma suN_eigenangle_decomp {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    ∃ α : Fin N → ℝ, (∀ j, |α j| ≤ Real.pi) ∧
      Complex.exp (((∑ j : Fin N, α j : ℝ) : ℂ) * Complex.I) = 1 ∧
      (U.1.trace).re = ∑ j : Fin N, Real.cos (α j) ∧ (U.1.trace).im = ∑ j : Fin N, Real.sin (α j) ∧
      (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re = 4 * ∑ j : Fin N, (1 - Real.cos (α j)) ^ 2 := by
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U
  let α : Fin N → ℝ := fun j => Complex.arg (suNTorusDiag N θ j)
  have hexp (j : Fin N) : Complex.exp ((α j : ℂ) * Complex.I) = suNTorusDiag N θ j := by
    have hnorm : ‖suNTorusDiag N θ j‖ = 1 := by
      change ‖Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ j : ℂ) * Complex.I)‖ = 1; simp [Complex.norm_exp_ofReal_mul_I]
    simpa [α, hnorm] using Complex.norm_mul_exp_arg_mul_I (suNTorusDiag N θ j)
  have htrU : U.1.trace = ∑ j : Fin N, Complex.exp ((α j : ℂ) * Complex.I) := by
    have h1 : (V * U * V⁻¹).1.trace = U.1.trace := by
      change (V.1 * U.1 * V⁻¹.1).trace = U.1.trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
    rw [← h1, hV]; simp only [suNTorus, Matrix.trace_diagonal, hexp]
  refine ⟨α, fun j => abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]; simp_rw [hexp]; exact Matrix.det_diagonal.symm.trans (suNTorus N θ).2.2
  · rw [htrU, Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => Complex.exp_ofReal_mul_I_re (α j)
  · rw [htrU, Complex.im_sum]; exact Finset.sum_congr rfl fun j _ => Complex.exp_ofReal_mul_I_im (α j)
  · let A : Matrix (Fin N) (Fin N) ℂ := 2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j => ((2 - 2 * Real.cos (α j) : ℝ) : ℂ))
    have hVV : V.1 * V⁻¹.1 = 1 := Matrix.mem_unitaryGroup_iff.mp V.2.1
    have hVinvV : V⁻¹.1 * V.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2.1
    have hconjA : V.1 * A * V⁻¹.1 = D := by
      have hUconj : V.1 * U.1 * V⁻¹.1 = Matrix.diagonal (fun j => Complex.exp ((α j : ℂ) * Complex.I)) := by
        simpa [suNTorus, hexp] using congrArg Subtype.val hV
      have hUhconj : V.1 * U.1ᴴ * V⁻¹.1 = Matrix.diagonal (fun j => Complex.exp (-((α j : ℂ) * Complex.I))) := by
        have h := congrArg Matrix.conjTranspose hUconj
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show (V⁻¹.1)ᴴ = V.1 from by change star (star V.1) = V.1; rw [star_star],
          show V.1ᴴ = V⁻¹.1 from rfl, ← Matrix.mul_assoc] at h
        rw [h]; ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_I]
        · simp [Matrix.conjTranspose_apply, Matrix.diagonal, hij, Ne.symm hij]
      rw [show V.1 * A * V⁻¹.1 = 2 • (1 : Matrix (Fin N) (Fin N) ℂ) - (V.1 * U.1 * V⁻¹.1) - (V.1 * U.1ᴴ * V⁻¹.1) by
        dsimp only [A]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV], hUconj, hUhconj]
      ext i j; by_cases hij : i = j
      · subst hij; dsimp only [D]
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, nsmul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_ofNat,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hcos : Complex.exp ((α i : ℂ) * Complex.I) + Complex.exp (-((α i : ℂ) * Complex.I)) = 2 * (Real.cos (α i) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
        linear_combination -hcos
      · dsimp only [D]; rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]; simp
    have htr_sq : (A ^ 2).trace = (D ^ 2).trace := by
      have h1 : (V.1 * (A ^ 2) * V⁻¹.1).trace = (A ^ 2).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
      rw [← h1, show V.1 * (A ^ 2) * V⁻¹.1 = D ^ 2 by
        rw [← hconjA, sq, sq]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V⁻¹.1, hVinvV, Matrix.one_mul]]
    rw [htr_sq, sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring

/-- **Global and Near-Identity Remainder Bounds for `suNRem` (`N ≥ 2`):**
1. Both remainder terms are nonnegative and `suNRem N U ≤ N - Re Tr U` everywhere.
2. Globally, `(1 / 8) Re Tr((2 I - U - Uᴴ)²) ≤ (1 / 2) (N - Re Tr U)²`.
3. Whenever `N - Re Tr U ≤ 1 / N²`, `(Im Tr U)² ≤ (π⁶ / 288) (N - Re Tr U)³` and
   `suNRem N U ≤ (1 / 2 + π⁶ / 576) (N - Re Tr U)²`. -/
theorem suN_rem_bounds {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    (0 ≤ suNRem N U ∧ suNRem N U ≤ (N : ℝ) - (U.1.trace).re) ∧
    (0 ≤ (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re ∧
      (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re ≤
        (1 / 2 : ℝ) * ((N : ℝ) - (U.1.trace).re) ^ 2) ∧
    ((N : ℝ) - (U.1.trace).re ≤ 1 / (N : ℝ) ^ 2 →
      ((U.1.trace).im) ^ 2 ≤ (Real.pi ^ 6 / 288) * ((N : ℝ) - (U.1.trace).re) ^ 3 ∧
      suNRem N U ≤ (1 / 2 + Real.pi ^ 6 / 576) * ((N : ℝ) - (U.1.trace).re) ^ 2) := by
  obtain ⟨α, hα_le, hexp1, hre, him, hsq4⟩ := suN_eigenangle_decomp hN U
  have hD_eq : (N : ℝ) - (U.1.trace).re = ∑ j : Fin N, (1 - Real.cos (α j)) := by
    rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1c_nn (j : Fin N) : 0 ≤ 1 - Real.cos (α j) := sub_nonneg.mpr (Real.cos_le_one _)
  have hsum_sq_le : ∑ j : Fin N, (1 - Real.cos (α j)) ^ 2 ≤ (∑ j : Fin N, (1 - Real.cos (α j))) ^ 2 := by
    calc ∑ j : Fin N, (1 - Real.cos (α j)) ^ 2
        = ∑ j : Fin N, (1 - Real.cos (α j)) * (1 - Real.cos (α j)) := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ j : Fin N, (1 - Real.cos (α j)) * ∑ k : Fin N, (1 - Real.cos (α k)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => h1c_nn k) (Finset.mem_univ j)) (h1c_nn j)
      _ = (∑ j : Fin N, (1 - Real.cos (α j))) ^ 2 := by rw [← Finset.sum_mul, sq]
  have ht1_nn : 0 ≤ (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re := by
    rw [hsq4]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have ht1_le : (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re ≤
      (1 / 2 : ℝ) * ((N : ℝ) - (U.1.trace).re) ^ 2 := by rw [hsq4, hD_eq]; nlinarith
  have hrem_nn : 0 ≤ suNRem N U := add_nonneg ht1_nn (mul_nonneg (by positivity) (sq_nonneg _))
  have hrem_le : suNRem N U ≤ (N : ℝ) - (U.1.trace).re := by
    have hfi := suN_fierz_im_sq_identity hN U
    have hsq_nn : 0 ≤ ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold suNRem; linarith
  refine ⟨⟨hrem_nn, hrem_le⟩, ⟨ht1_nn, ht1_le⟩, fun hsmall => ?_⟩
  set D := (N : ℝ) - (U.1.trace).re
  have hD_nn : 0 ≤ D := hD_eq ▸ Finset.sum_nonneg fun j _ => h1c_nn j
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hα_sq (j : Fin N) : α j ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos (α j)) := by
    have hmul := mul_le_mul_of_nonneg_right (one_sub_cos_ge_sq (hα_le j)) (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    have hsimp : (2 / Real.pi ^ 2) * α j ^ 2 * (Real.pi ^ 2 / 2) = α j ^ 2 := by field_simp [(sq_pos_of_pos Real.pi_pos).ne']
    linarith
  have hsum_α_sq : ∑ j : Fin N, α j ^ 2 ≤ (Real.pi ^ 2 / 2) * D := by
    rw [hD_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hα_sq j
  have hα_abs_le (j : Fin N) : |α j| ≤ Real.pi / Real.sqrt 2 * Real.sqrt D := by
    have h1 : α j ^ 2 ≤ (Real.pi ^ 2 / 2) * D :=
      (hα_sq j).trans (mul_le_mul_of_nonneg_left (hD_eq ▸ Finset.single_le_sum (fun k _ => h1c_nn k) (Finset.mem_univ j)) (by positivity))
    have h2 : (Real.pi / Real.sqrt 2 * Real.sqrt D) ^ 2 = (Real.pi ^ 2 / 2) * D := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hD_nn]
    rw [← sq_abs] at h1; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (h2.symm ▸ h1)
  have hsum_α_zero : ∑ j : Fin N, α j = 0 := by
    have hlt_pi (j : Fin N) : |α j| < Real.pi / (N : ℝ) := by
      have hsq : α j ^ 2 < (Real.pi / (N : ℝ)) ^ 2 := lt_of_le_of_lt
        ((hα_sq j).trans (mul_le_mul_of_nonneg_left ((hD_eq ▸ Finset.single_le_sum (fun k _ => h1c_nn k) (Finset.mem_univ j)).trans hsmall) (by positivity)))
        (by rw [div_pow, show (Real.pi ^ 2 / 2) * (1 / (N : ℝ) ^ 2) = (1 / 2 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) by ring]
            linarith [show 0 < Real.pi ^ 2 / (N : ℝ) ^ 2 by positivity])
      rw [← sq_abs] at hsq; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hsum_lt : |∑ j : Fin N, α j| < Real.pi :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt <| (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => hlt_pi j).trans_eq
        (by simp [Finset.sum_const, mul_div_cancel₀ _ hNpos.ne'])
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hmr : ∑ j : Fin N, α j = (m : ℝ) * (2 * Real.pi) := by
      have him_m := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at him_m
      linarith
    rw [hmr, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsum_lt
    have hm1 : |m| < 1 := by exact_mod_cast (show |(m : ℝ)| < 1 by nlinarith [Real.pi_pos])
    rw [hmr, show m = 0 by exact abs_lt.mp hm1 |> fun ⟨_, _⟩ => by omega]; simp
  have him_le : |(U.1.trace).im| ≤ (Real.pi ^ 3 / (12 * Real.sqrt 2)) * (D * Real.sqrt D) := by
    rw [show (U.1.trace).im = ∑ j : Fin N, (Real.sin (α j) - α j) by rw [him, Finset.sum_sub_distrib, hsum_α_zero, sub_zero]]
    calc |∑ j : Fin N, (Real.sin (α j) - α j)|
        ≤ ∑ j : Fin N, |Real.sin (α j) - α j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |α j| ^ 3 / 6 := Finset.sum_le_sum fun j _ => abs_sin_sub_le_cube (α j)
      _ ≤ ∑ j : Fin N, ((Real.pi / Real.sqrt 2 * Real.sqrt D) * α j ^ 2) / 6 :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
            (by rw [pow_succ', sq_abs]; exact mul_le_mul_of_nonneg_right (hα_abs_le j) (sq_nonneg _)) (by positivity)
      _ = (Real.pi / Real.sqrt 2 * Real.sqrt D) / 6 * ∑ j : Fin N, α j ^ 2 := by rw [← Finset.sum_div, ← Finset.mul_sum]; ring
      _ ≤ (Real.pi / Real.sqrt 2 * Real.sqrt D) / 6 * ((Real.pi ^ 2 / 2) * D) := mul_le_mul_of_nonneg_left hsum_α_sq (by positivity)
      _ = (Real.pi ^ 3 / (12 * Real.sqrt 2)) * (D * Real.sqrt D) := by ring
  have him_sq : ((U.1.trace).im) ^ 2 ≤ (Real.pi ^ 6 / 288) * D ^ 3 := by
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr him_le; rw [sq_abs] at h1
    refine h1.trans_eq ?_; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow, Real.sq_sqrt hD_nn]; ring
  refine ⟨him_sq, ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hD_le1 : D ≤ 1 := hsmall.trans ((div_le_one (sq_pos_of_pos hNpos)).mpr (by nlinarith))
  have ht2_le : (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2 ≤ (Real.pi ^ 6 / 576) * D ^ 2 := by
    have h1 : (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2 ≤ (1 / 2 : ℝ) * ((Real.pi ^ 6 / 288) * D ^ 3) :=
      mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith)) him_sq (sq_nonneg _) (by positivity)
    have h2 : (1 / 2 : ℝ) * ((Real.pi ^ 6 / 288) * D ^ 3) ≤ (Real.pi ^ 6 / 576) * D ^ 2 := by
      rw [show (1 / 2 : ℝ) * ((Real.pi ^ 6 / 288) * D ^ 3) = (Real.pi ^ 6 / 576) * (D ^ 2 * D) by ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le1 (sq_nonneg D)) (by positivity)).trans_eq (by ring)
    exact h1.trans h2
  unfold suNRem; linarith

/-! ### 2. Exponential Tail Suppression and Exact `β → ∞` Fundamental Eigenvalue Limit -/

private lemma boltzmann_tail_bound {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ {κ : ℝ}, 0 < κ →
      (∫ U : CompactSU N, Set.indicator {W : CompactSU N | ε < (N : ℝ) - (W.1.trace).re}
          (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) /
        (∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N)) ≤
      (1 / m) * Real.exp (-(κ * ε / 2)) := by
  let B : Set (CompactSU N) := {W | (N : ℝ) - (W.1.trace).re < ε / 2}
  let A : Set (CompactSU N) := {W | ε < (N : ℝ) - (W.1.trace).re}
  have hD_cont : Continuous (fun W : CompactSU N => (N : ℝ) - (W.1.trace).re) := continuous_const.sub (suNReTr_continuous N)
  have hB_open : IsOpen B := isOpen_lt hD_cont continuous_const
  have hA_open : IsOpen A := isOpen_lt continuous_const hD_cont
  have h1_mem : (1 : CompactSU N) ∈ B := by
    change (N : ℝ) - ((1 : CompactSU N).1.trace).re < ε / 2
    rw [show ((1 : CompactSU N).1.trace).re = (N : ℝ) from suNReTr_one N]; linarith
  let m : ℝ := (suNHaarMeasure N).real B
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (hB_open.measure_ne_zero (suNHaarMeasure N) ⟨1, h1_mem⟩), measure_lt_top _ B⟩
  refine ⟨m, hm_pos, fun {κ} hκ => ?_⟩
  have hint_exp : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) (suNHaarMeasure N) :=
    (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hden_ge : m * Real.exp (κ * ((N : ℝ) - ε / 2)) ≤ ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) := by
    simpa [m, integral_indicator_const _ hB_open.measurableSet, smul_eq_mul] using
      integral_mono ((integrable_const (Real.exp (κ * ((N : ℝ) - ε / 2)))).indicator hB_open.measurableSet) hint_exp fun W => by
        by_cases hW : W ∈ B
        · rw [Set.indicator_of_mem hW]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by change (N : ℝ) - W.1.trace.re < ε / 2 at hW; linarith) hκ.le)
        · rw [Set.indicator_of_notMem hW]; exact (Real.exp_pos _).le
  have hnum_le : ∫ U : CompactSU N, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) ≤ Real.exp (κ * ((N : ℝ) - ε)) := by
    simpa [integral_const, probReal_univ] using
      integral_mono (hint_exp.indicator hA_open.measurableSet) (integrable_const (Real.exp (κ * ((N : ℝ) - ε)))) fun W => by
        by_cases hW : W ∈ A
        · rw [Set.indicator_of_mem hW]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by change ε < (N : ℝ) - W.1.trace.re at hW; linarith) hκ.le)
        · rw [Set.indicator_of_notMem hW]; exact (Real.exp_pos _).le
  exact (div_le_div₀ (Real.exp_nonneg _) hnum_le (mul_pos hm_pos (Real.exp_pos _)) hden_ge).trans_eq <| by
    rw [show Real.exp (κ * ((N : ℝ) - ε)) / (m * Real.exp (κ * ((N : ℝ) - ε / 2))) =
        (1 / m) * (Real.exp (κ * ((N : ℝ) - ε)) / Real.exp (κ * ((N : ℝ) - ε / 2))) by ring, ← Real.exp_sub]; congr 2; ring

private lemma tendsto_mul_exp_neg_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => x * Real.exp (-(c * x))) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun x : ℝ => 2 / c ^ 2 * x⁻¹) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 / c ^ 2); rwa [mul_zero] at h
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun x hx => mul_nonneg hx (Real.exp_nonneg _)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩) hlim
  have hx0 : 0 < x := by linarith
  have hcx : 0 ≤ c * x := by positivity
  have hexp_ge : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have hsum := Real.sum_le_exp_of_nonneg hcx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum; norm_num at hsum; linarith
  have hinv : Real.exp (-(c * x)) ≤ 2 / (c * x) ^ 2 := by
    rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos (mul_pos hc hx0)), inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  exact (mul_le_mul_of_nonneg_left hinv hx0.le).trans_eq (by field_simp [hc.ne', hx0.ne'])

private lemma fundEigenvalue_eq_boltzmann_ratio (N : ℕ) (β : ℝ) :
    fundEigenvalue N β =
      ((1 / (N : ℝ)) * ∫ W : CompactSU N, Real.exp ((β / (N : ℝ)) * (W.1.trace).re) * (W.1.trace).re ∂(suNHaarMeasure N)) /
        (∫ W : CompactSU N, Real.exp ((β / (N : ℝ)) * (W.1.trace).re) ∂(suNHaarMeasure N)) := by
  unfold fundEigenvalue linkKernel linkPartition; simp_rw [one_mul, linkWeight_inv, linkWeight, suNReTr, div_mul_eq_mul_div]; rw [integral_div]; ring

private lemma integral_boltzmann_D {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    let κ := β / (N : ℝ); let Z := ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) ∂(suNHaarMeasure N)
    ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re) ∂(suNHaarMeasure N) = (N : ℝ) * Z * (1 - fundEigenvalue N β) := by
  intro κ Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hZ_pos : 0 < Z := linkPartition_pos N β
  have hcont_w : Continuous (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
  have hint_tr : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * (W.1.trace).re) (suNHaarMeasure N) :=
    (hcont_w.mul (suNReTr_continuous N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) =
      fun W => (N : ℝ) * Real.exp (κ * (W.1.trace).re) - Real.exp (κ * (W.1.trace).re) * (W.1.trace).re from funext fun _ => by ring,
    integral_sub ((hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) hint_tr, integral_const_mul]
  have hf : fundEigenvalue N β = ((1 / (N : ℝ)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * (W.1.trace).re ∂(suNHaarMeasure N)) / Z :=
    fundEigenvalue_eq_boltzmann_ratio N β
  rw [hf]; change (N : ℝ) * Z - _ = _; field_simp [hNpos.ne', hZ_pos.ne']

private lemma tendsto_fundEigenvalue_one {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun β : ℝ => fundEigenvalue N β) Filter.atTop (nhds 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := min (δ / 2) 1; have hε_pos : 0 < ε := lt_min (half_pos hδ) zero_lt_one
  obtain ⟨m, hm_pos, htail⟩ := boltzmann_tail_bound (N := N) hε_pos
  have hlim : Filter.Tendsto (fun β : ℝ => (2 / m) * Real.exp (-((β / (N : ℝ)) * ε / 2))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun β : ℝ => -((β / (N : ℝ)) * ε / 2)) Filter.atTop Filter.atBot :=
      (Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (by positivity : 0 < ε / (2 * (N : ℝ)))) Filter.tendsto_id).congr fun β => by simp only [id_eq]; ring
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (2 / m)
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp hlim) (δ / 2) (half_pos hδ)
  refine ⟨max B 1, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hβ)
  have hκ_pos : 0 < β / (N : ℝ) := div_pos hβ_pos hNpos
  set κ := β / (N : ℝ); set Z := ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) ∂(suNHaarMeasure N)
  have hZ_pos : 0 < Z := linkPartition_pos N β
  have hint_w : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) (suNHaarMeasure N) :=
    (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_D : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) (suNHaarMeasure N) :=
    ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).mul (continuous_const.sub (suNReTr_continuous N))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : Set (CompactSU N) := {W | ε < (N : ℝ) - (W.1.trace).re}
  have hA_open : IsOpen A := isOpen_lt continuous_const (continuous_const.sub (suNReTr_continuous N))
  have hmono : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re) ∂(suNHaarMeasure N) ≤
      ε * Z + (2 * (N : ℝ)) * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) := by
    have h1 := integral_mono hint_D ((hint_w.const_mul ε).add ((hint_w.indicator hA_open.measurableSet).const_mul (2 * (N : ℝ)))) fun W => by
      dsimp only [Pi.add_apply]; by_cases hW : W ∈ A
      · rw [Set.indicator_of_mem hW]; have habs : |(W.1.trace).re| ≤ (N : ℝ) := abs_suNReTr_le N W
        nlinarith [Real.exp_pos (κ * (W.1.trace).re), (abs_le.mp habs).1]
      · rw [Set.indicator_of_notMem hW, mul_zero, add_zero]; exact (mul_le_mul_of_nonneg_left (not_lt.mp hW) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    exact h1.trans_eq (by dsimp only [Pi.add_apply]; rw [integral_add (hint_w.const_mul ε) ((hint_w.indicator hA_open.measurableSet).const_mul (2 * (N : ℝ))), integral_const_mul, integral_const_mul])
  have h1m_le : 1 - fundEigenvalue N β ≤ ε / (N : ℝ) + (2 / m) * Real.exp (-(κ * ε / 2)) := by
    have hD_int := integral_boltzmann_D hN β; dsimp only at hD_int; rw [hD_int] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono (mul_pos hNpos hZ_pos).le
    have ht : (∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z ≤ (1 / m) * Real.exp (-(κ * ε / 2)) := htail hκ_pos
    rw [show (N : ℝ) * Z * (1 - fundEigenvalue N β) / ((N : ℝ) * Z) = 1 - fundEigenvalue N β by field_simp [hNpos.ne', hZ_pos.ne'],
      show (ε * Z + 2 * (N : ℝ) * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / ((N : ℝ) * Z) =
        ε / (N : ℝ) + 2 * ((∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z) by field_simp [hNpos.ne', hZ_pos.ne']] at hdiv
    linarith [show 2 * ((1 / m) * Real.exp (-(κ * ε / 2))) = (2 / m) * Real.exp (-(κ * ε / 2)) by ring]
  have h1m_nn : 0 ≤ 1 - fundEigenvalue N β := by have hb := fundEigenvalue_bounds hN hβ_pos; linarith [hb.2.1, hb.2.2]
  have htail_lt : (2 / m) * Real.exp (-(κ * ε / 2)) < δ / 2 := by
    have h := hB β ((le_max_left B 1).trans hβ); rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  have hε_div : ε / (N : ℝ) ≤ δ / 2 := (div_le_self hε_pos.le (by exact_mod_cast (by omega : 1 ≤ N))).trans (min_le_left _ _)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h1m_nn]; linarith

/-- **Exact All-`N` (`N ≥ 2`) `β → ∞` Fundamental Eigenvalue Asymptotic Limit:**
`(β / N) * (1 - fundEigenvalue N β) → (N² - 1) / (2 N)` (equivalently
`β * (1 - fundEigenvalue N β) → (N² - 1) / 2`) as `β → ∞`. -/
theorem tendsto_suN_fundEigenvalue_asymp {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun β : ℝ => (β / (N : ℝ)) * (1 - fundEigenvalue N β))
      Filter.atTop (nhds (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set c₀ : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
  have hc₀_pos : 0 < c₀ := div_pos (by have hN2 : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN); nlinarith) (by positivity)
  set K : ℝ := 1 / 2 + Real.pi ^ 6 / 576; have hK_pos : 0 < K := by positivity
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := min (1 / (N : ℝ) ^ 2) (min (1 / (2 * K)) (δ / (4 * K * c₀)))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_le_N : ε ≤ 1 / (N : ℝ) ^ 2 := min_le_left _ _
  have hKε_le : K * ε ≤ 1 / 2 := by
    have hε2 : ε ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hε2 hK_pos.le
    rwa [show K * (1 / (2 * K)) = 1 / 2 by field_simp [hK_pos.ne']] at h1
  have hKε_c0 : 2 * K * ε * c₀ ≤ δ / 2 := by
    have hε3 : ε ≤ δ / (4 * K * c₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hε3 (by positivity : 0 ≤ 2 * K * c₀)
    linarith [show 2 * K * c₀ * (δ / (4 * K * c₀)) = δ / 2 by
      rw [show 4 * K * c₀ = 2 * (2 * K * c₀) by ring, ← div_div, mul_div_cancel₀ _ (by positivity : 2 * K * c₀ ≠ 0)]]
  obtain ⟨m, hm_pos, htail⟩ := boltzmann_tail_bound (N := N) hε_pos
  have hlim_tail : Filter.Tendsto (fun β : ℝ => (4 / m) * ((β / (N : ℝ)) * Real.exp (-((ε / 2) * (β / (N : ℝ)))))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_mul_exp_neg_zero (half_pos hε_pos)).comp (Filter.Tendsto.atTop_div_const hNpos Filter.tendsto_id)).const_mul (4 / m)
  obtain ⟨B₁, hB₁⟩ := (Metric.tendsto_atTop.mp hlim_tail) (δ / 2) (half_pos hδ)
  obtain ⟨B₂, hB₂⟩ := (Metric.tendsto_atTop.mp (tendsto_fundEigenvalue_one hN)) (δ / c₀) (div_pos hδ hc₀_pos)
  refine ⟨max (max B₁ B₂) 1, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hβ)
  have hκ_pos : 0 < β / (N : ℝ) := div_pos hβ_pos hNpos
  set κ := β / (N : ℝ); set Z := ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) ∂(suNHaarMeasure N)
  have hZ_pos : 0 < Z := linkPartition_pos N β
  have hcont_w : Continuous (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
  have hint_w : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) (suNHaarMeasure N) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_D : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) (suNHaarMeasure N) :=
    (hcont_w.mul (continuous_const.sub (suNReTr_continuous N))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * suNRem N W) (suNHaarMeasure N) := by
    let C2 : Matrix (Fin N) (Fin N) ℂ := 2 • (1 : Matrix (Fin N) (Fin N) ℂ)
    have hsq : Continuous (fun W : CompactSU N => (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - W.1 - W.1ᴴ) ^ 2).trace).re) := by
      rw [show (fun W : CompactSU N => (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - W.1 - W.1ᴴ) ^ 2).trace).re) =
          fun W => (∑ i : Fin N, ∑ k : Fin N, (C2 i k - W.1 i k - star (W.1 k i)) * (C2 k i - W.1 k i - star (W.1 i k))).re from
        funext fun W => by congr 1; rw [sq]; change ((C2 - W.1 - W.1ᴴ) * (C2 - W.1 - W.1ᴴ)).trace = _
                           simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]]
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        ((continuous_const.sub (continuous_suN_entry N i k)).sub (continuous_star.comp (continuous_suN_entry N k i))).mul
        ((continuous_const.sub (continuous_suN_entry N k i)).sub (continuous_star.comp (continuous_suN_entry N i k))))
    exact (hcont_w.mul ((continuous_const.mul hsq).add (continuous_const.mul
      ((Complex.continuous_im.comp (continuous_finsetSum _ fun i _ => continuous_suN_entry N i i)).pow 2)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsd_div : c₀ * fundEigenvalue N β =
      κ * (1 - fundEigenvalue N β) - (κ / ((N : ℝ) * Z)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N) := by
    have hsd := suN_plaq_schwinger_dyson (by omega : 1 ≤ N) κ
    simp_rw [show ∀ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * (∑ a : SUNGenIdx N, ((suNGen N a * W.1).trace).im ^ 2) =
        Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re) - Real.exp (κ * (W.1.trace).re) * suNRem N W from fun W => by
      have h := suN_fierz_im_sq_identity hN W; unfold suNRem
      rw [show ∑ a : SUNGenIdx N, ((suNGen N a * W.1).trace).im ^ 2 = ((N : ℝ) - (W.1.trace).re) -
        ((1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - W.1 - W.1ᴴ) ^ 2).trace).re + (1 / (2 * (N : ℝ))) * ((W.1.trace).im) ^ 2) by linarith]; ring] at hsd
    rw [integral_sub hint_D hint_R] at hsd
    have hD_int := integral_boltzmann_D hN β; dsimp only at hD_int
    have htr_int : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * (W.1.trace).re ∂(suNHaarMeasure N) = (N : ℝ) * Z * fundEigenvalue N β := by
      rw [show fundEigenvalue N β = ((1 / (N : ℝ)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * (W.1.trace).re ∂(suNHaarMeasure N)) / Z from
        fundEigenvalue_eq_boltzmann_ratio N β]; field_simp [hNpos.ne', hZ_pos.ne']
    rw [hD_int, htr_int] at hsd
    have hNZ : (N : ℝ) * Z ≠ 0 := mul_ne_zero hNpos.ne' hZ_pos.ne'
    have hR : κ * ((N : ℝ) * Z * (1 - fundEigenvalue N β) - ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N)) / ((N : ℝ) * Z) =
        κ * (1 - fundEigenvalue N β) - (κ / ((N : ℝ) * Z)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N) := by field_simp [hNZ]
    exact (show c₀ * ((N : ℝ) * Z * fundEigenvalue N β) / ((N : ℝ) * Z) = c₀ * fundEigenvalue N β by field_simp [hNZ]).symm.trans
      ((congrArg (fun x : ℝ => x / ((N : ℝ) * Z)) hsd).trans hR)
  have hR_nn : 0 ≤ ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N) :=
    integral_nonneg fun W => mul_nonneg (Real.exp_pos _).le (suN_rem_bounds hN W).1.1
  let A : Set (CompactSU N) := {W | ε < (N : ℝ) - (W.1.trace).re}
  have hA_open : IsOpen A := isOpen_lt continuous_const (continuous_const.sub (suNReTr_continuous N))
  have hR_int_le :
      (κ / ((N : ℝ) * Z)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N) ≤
      (K * ε) * (κ * (1 - fundEigenvalue N β)) + (2 / m) * (κ * Real.exp (-((ε / 2) * κ))) := by
    have hmono : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * suNRem N W ∂(suNHaarMeasure N) ≤
        (K * ε) * ((N : ℝ) * Z * (1 - fundEigenvalue N β)) + (2 * (N : ℝ)) * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) := by
      have h1 := integral_mono hint_R ((hint_D.const_mul (K * ε)).add ((hint_w.indicator hA_open.measurableSet).const_mul (2 * (N : ℝ)))) fun W => by
        dsimp only [Pi.add_apply]; have hb := suN_rem_bounds hN W; have habs : |(W.1.trace).re| ≤ (N : ℝ) := abs_suNReTr_le N W
        have hD_nn : 0 ≤ (N : ℝ) - (W.1.trace).re := by linarith [(abs_le.mp habs).2]
        by_cases hW : W ∈ A
        · rw [Set.indicator_of_mem hW]
          have hle2N : suNRem N W ≤ 2 * (N : ℝ) := hb.1.2.trans (by linarith [(abs_le.mp habs).1])
          nlinarith [Real.exp_pos (κ * (W.1.trace).re), mul_nonneg (mul_nonneg hK_pos.le hε_pos.le) (mul_nonneg (Real.exp_pos (κ * (W.1.trace).re)).le hD_nn)]
        · rw [Set.indicator_of_notMem hW, mul_zero, add_zero]
          have hD_le : (N : ℝ) - (W.1.trace).re ≤ ε := not_lt.mp hW
          have hR_le : suNRem N W ≤ K * ε * ((N : ℝ) - (W.1.trace).re) :=
            (hb.2.2 (hD_le.trans hε_le_N)).2.trans (by
              change K * ((N : ℝ) - (W.1.trace).re) ^ 2 ≤ K * ε * ((N : ℝ) - (W.1.trace).re)
              rw [sq]; nlinarith [mul_nonneg hK_pos.le hD_nn])
          exact (mul_le_mul_of_nonneg_left hR_le (Real.exp_pos _).le).trans_eq (by ring)
      exact h1.trans_eq (by dsimp only [Pi.add_apply]; rw [integral_add (hint_D.const_mul _) ((hint_w.indicator hA_open.measurableSet).const_mul _),
        integral_const_mul, integral_const_mul]; have hD_int := integral_boltzmann_D hN β; dsimp only at hD_int; rw [hD_int])
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ κ / ((N : ℝ) * Z))
    rw [show κ / ((N : ℝ) * Z) * (K * ε * ((N : ℝ) * Z * (1 - fundEigenvalue N β)) +
        2 * (N : ℝ) * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) =
        K * ε * (κ * (1 - fundEigenvalue N β)) + 2 * κ * ((∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z) by
      field_simp [hNpos.ne', hZ_pos.ne']] at hmul
    have ht2 : 2 * κ * ((∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z) ≤
        (2 / m) * (κ * Real.exp (-((ε / 2) * κ))) :=
      (mul_le_mul_of_nonneg_left (htail hκ_pos) (by positivity : 0 ≤ 2 * κ)).trans_eq
        (by rw [show -(κ * ε / 2) = -((ε / 2) * κ) by ring]; ring)
    linarith
  have hf_le1 : fundEigenvalue N β ≤ 1 := by have hb := fundEigenvalue_bounds hN hβ_pos; linarith [hb.2.1, hb.2.2]
  have hf_close : 1 - fundEigenvalue N β < δ / c₀ := by
    have h := hB₂ β ((le_max_right B₁ B₂).trans ((le_max_left _ 1).trans hβ))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf_le1)] at h
  have hlower : c₀ - δ < κ * (1 - fundEigenvalue N β) := by
    linarith [mul_nonneg (by positivity : 0 ≤ κ / ((N : ℝ) * Z)) hR_nn, (lt_div_iff₀' hc₀_pos).mp hf_close]
  have htail_small : (4 / m) * (κ * Real.exp (-((ε / 2) * κ))) < δ / 2 := by
    have h := hB₁ β ((le_max_left B₁ B₂).trans ((le_max_left _ 1).trans hβ))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  have hupper : κ * (1 - fundEigenvalue N β) < c₀ + δ := by
    set X := κ * (1 - fundEigenvalue N β); set T := (2 / m) * (κ * Real.exp (-((ε / 2) * κ)))
    have hX_nn : 0 ≤ X := mul_nonneg hκ_pos.le (sub_nonneg.mpr hf_le1); have hT_nn : 0 ≤ T := by positivity
    have h2 : X ≤ 2 * (c₀ + T) := by nlinarith
    have h3 : (K * ε) * X ≤ (K * ε) * (2 * (c₀ + T)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK_pos.le hε_pos.le)
    have h5 : 2 * T < δ / 2 := by linarith [show 2 * T = (4 / m) * (κ * Real.exp (-((ε / 2) * κ))) by dsimp only [T]; ring]
    nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Equivalent unrescaled form `β * (1 - fundEigenvalue N β) → (N² - 1) / 2` as `β → ∞`. -/
theorem tendsto_suN_fundEigenvalue_asymp_mul {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun β : ℝ => β * (1 - fundEigenvalue N β))
      Filter.atTop (nhds (((N : ℝ) ^ 2 - 1) / 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (tendsto_suN_fundEigenvalue_asymp hN).const_mul (N : ℝ)
  rw [show (N : ℝ) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) = ((N : ℝ) ^ 2 - 1) / 2 by field_simp [hN0]] at h
  exact h.congr' (Filter.Eventually.of_forall fun β => by field_simp [hN0])

/-! ### 3. Continuum Limit of 2D `SU(N)` String Tension, Rectangular Wilson Loops & Benchmarks -/

/-- **Exact All-`N` (`N ≥ 2`) Continuum Limit of 2D `SU(N)` String Tension:**
with Wilson coupling `β(a) = N / a²` (matching `β(a) = 2 / a²` at `N = 2`),
`suNStringTension N (N / a²) / a² → suNCasimir N (fundPart N) = (N² - 1) / (2 N)` as `a → 0⁺`. -/
theorem tendsto_suN_stringTension_continuum {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun a : ℝ => suNStringTension N ((N : ℝ) / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq_zero : Filter.Tendsto (fun a : ℝ => a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a (ha : 0 < a) => sq_pos_of_pos ha)
  have hβ_top : Filter.Tendsto (fun a : ℝ => (N : ℝ) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hNpos (tendsto_inv_nhdsGT_zero.comp hsq_zero)).congr fun a => by simp [div_eq_mul_inv]
  have h1m_lim : Filter.Tendsto (fun a : ℝ => (1 - fundEigenvalue N ((N : ℝ) / a ^ 2)) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) :=
    ((tendsto_suN_fundEigenvalue_asymp hN).comp hβ_top).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      dsimp only [Function.comp_apply]; field_simp [hNpos.ne', ha.ne']
  have hlog_ratio : Filter.Tendsto (fun x : ℝ => -Real.log x / (1 - x)) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)).mono_left (nhdsWithin_mono 1 fun x (hx : x < 1) => hx.ne)
    rw [inv_one] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp only [slope_def_field, Real.log_one, sub_zero]; rw [show x - 1 = -(1 - x) by ring, div_neg, neg_div]
  have hf_lt1 : Filter.Tendsto (fun a : ℝ => fundEigenvalue N ((N : ℝ) / a ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((tendsto_fundEigenvalue_one hN).comp hβ_top)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a (ha : 0 < a) =>
        lt_of_le_of_lt (fundEigenvalue_bounds hN (div_pos hNpos (sq_pos_of_pos ha))).2.1 (fundEigenvalue_bounds hN (div_pos hNpos (sq_pos_of_pos ha))).2.2)
  have hprod := h1m_lim.mul (hlog_ratio.comp hf_lt1); rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hb := fundEigenvalue_bounds hN (div_pos hNpos (sq_pos_of_pos ha))
  have hne : 1 - fundEigenvalue N ((N : ℝ) / a ^ 2) ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt hb.2.1 hb.2.2).ne'
  dsimp only [Function.comp_apply, suNStringTension]; field_simp [hne, ha.ne']

/-- **Exact All-`N` (`N ≥ 2`) Continuum Limit of 2D `SU(N)` Rectangular Wilson Loops:**
on any refined open grid `(k * Lx) × (k * Ly)` with lattice spacing `a_k = a₀ / k → 0`,
`⟨W_{(k R₀) × (k T₀)}⟩(N k² / a₀²) → exp(-suNCasimir N (fundPart N) * (R₀ T₀ a₀²))`. -/
theorem tendsto_suN_rectWilsonLoop_continuum {N Lx Ly x₀ y₀ R₀ T₀ : ℕ} (hN : 2 ≤ N)
    (hx : x₀ + R₀ ≤ Lx) (hy : y₀ + T₀ ≤ Ly) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Filter.Tendsto
      (fun k : ℕ => rectWilsonLoopExpectation N (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2))
      Filter.atTop (nhds ((Real.exp (-suNCasimir N (fundPart N) * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ)) := by
  have hak : Filter.Tendsto (fun k : ℕ => a₀ / (k : ℝ)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a₀)
      (Filter.eventually_atTop.mpr ⟨1, fun k hk => div_pos ha₀ (Nat.cast_pos.mpr (by omega))⟩)
  have hc := (Complex.continuous_ofReal.tendsto _).comp <| (Real.continuous_exp.tendsto _).comp <|
    (((tendsto_suN_stringTension_continuum hN).comp hak).neg).mul_const ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)
  rw [← suNCasimir_fund hN] at hc
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_eq : (N : ℝ) / (a₀ / (k : ℝ)) ^ 2 = (N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2 := by field_simp [ha₀.ne', hk_pos.ne']
  have hxk : k * x₀ + k * R₀ ≤ k * Lx := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx
  have hyk : k * y₀ + k * T₀ ≤ k * Ly := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy
  have harea := yangMills2D_suN_area_law (N := N) (Lx := k * Lx) (Ly := k * Ly) (x₀ := k * x₀) (y₀ := k * y₀)
    (R := k * R₀) (T := k * T₀) hN hxk hyk (by positivity : 0 < (N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2)
  dsimp only [Function.comp_apply]; rw [harea.1, ← Complex.ofReal_pow, harea.2.1, hβ_eq]
  congr 2; push_cast; field_simp [ha₀.ne', hk_pos.ne']

/-- Concrete `SU(2)` (`3/4`) and `SU(3)` QCD (`4/3`) continuum string-tension and Wilson-loop benchmarks. -/
theorem su2_su3_wilson_continuum_benchmarks {Lx Ly x₀ y₀ R₀ T₀ : ℕ}
    (hx : x₀ + R₀ ≤ Lx) (hy : y₀ + T₀ ≤ Ly) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Filter.Tendsto (fun a : ℝ => suNStringTension 2 (2 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 4 : ℝ)) ∧
    Filter.Tendsto (fun a : ℝ => suNStringTension 3 (3 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / 3 : ℝ)) ∧
    Filter.Tendsto (fun k : ℕ => rectWilsonLoopExpectation 2 (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) (2 * (k : ℝ) ^ 2 / a₀ ^ 2))
      Filter.atTop (nhds ((Real.exp (-(3 / 4 : ℝ) * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ)) ∧
    Filter.Tendsto (fun k : ℕ => rectWilsonLoopExpectation 3 (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) (3 * (k : ℝ) ^ 2 / a₀ ^ 2))
      Filter.atTop (nhds ((Real.exp (-(4 / 3 : ℝ) * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ)) := by
  have h2s := tendsto_suN_stringTension_continuum (N := 2) (by decide)
  have h3s := tendsto_suN_stringTension_continuum (N := 3) (by decide)
  have h2w := tendsto_suN_rectWilsonLoop_continuum (N := 2) (by decide) hx hy ha₀
  have h3w := tendsto_suN_rectWilsonLoop_continuum (N := 3) (by decide) hx hy ha₀
  rw [suNCasimir_fund (by decide : 2 ≤ 2), show (((2 : ℕ) : ℝ) ^ 2 - 1) / (2 * ((2 : ℕ) : ℝ)) = 3 / 4 by norm_num] at h2w
  rw [suNCasimir_fund (by decide : 2 ≤ 3), show (((3 : ℕ) : ℝ) ^ 2 - 1) / (2 * ((3 : ℕ) : ℝ)) = 4 / 3 by norm_num] at h3w
  rw [show (((2 : ℕ) : ℝ) ^ 2 - 1) / (2 * ((2 : ℕ) : ℝ)) = 3 / 4 by norm_num] at h2s
  rw [show (((3 : ℕ) : ℝ) ^ 2 - 1) / (2 * ((3 : ℕ) : ℝ)) = 4 / 3 by norm_num] at h3s
  exact ⟨by simpa using h2s, by simpa using h3s, by simpa using h2w, by simpa using h3w⟩

/-- **Master Theorem for All-`N` 2D `U(N)` Bessel Character Expansion and `SU(N)` Wilson Continuum Limit:**
packages generalized all-`N` `U(N)` Bessel-determinant character coefficients, the exact all-`N`
`SU(N)` Schwinger–Dyson and Fierz remainder identities, exact `β → ∞` fundamental eigenvalue
asymptotics, exact continuum limits of 2D `SU(N)` string tension and rectangular Wilson loops for
every `N ≥ 2`, and concrete `SU(2)` (`3/4`) and `SU(3)` (`4/3`) benchmarks. -/
theorem yang_mills_2d_suN_wilson_continuum_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ (lam : Fin N → ℤ) (β : ℝ), uNPlaqCharCoeff N lam β = Matrix.det (fun j k : Fin N => besselIZ (lam j - (j : ℤ) + (k : ℤ)) β)) ∧
    (∀ κ : ℝ, (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * (U.1.trace).re ∂(suNHaarMeasure N) =
      κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * (∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2) ∂(suNHaarMeasure N)) ∧
    (∀ U : CompactSU N, (N : ℝ) - (U.1.trace).re - ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2 =
      (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re + (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2) ∧
    Filter.Tendsto (fun β : ℝ => (β / (N : ℝ)) * (1 - fundEigenvalue N β)) Filter.atTop (nhds (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) ∧
    Filter.Tendsto (fun a : ℝ => suNStringTension N ((N : ℝ) / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N (fundPart N))) ∧
    (∀ {Lx Ly x₀ y₀ R₀ T₀ : ℕ} (hx : x₀ + R₀ ≤ Lx) (hy : y₀ + T₀ ≤ Ly) {a₀ : ℝ} (ha₀ : 0 < a₀),
      Filter.Tendsto (fun k : ℕ => rectWilsonLoopExpectation N (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2))
        Filter.atTop (nhds ((Real.exp (-suNCasimir N (fundPart N) * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ))) ∧
    Filter.Tendsto (fun a : ℝ => suNStringTension 2 (2 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 4 : ℝ)) ∧
    Filter.Tendsto (fun a : ℝ => suNStringTension 3 (3 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / 3 : ℝ)) := by
  have hbench := su2_su3_wilson_continuum_benchmarks (Lx := 1) (Ly := 1) (x₀ := 0) (y₀ := 0) (R₀ := 1) (T₀ := 1) (by decide) (by decide) zero_lt_one
  refine ⟨fun lam β => uNPlaqCharCoeff_eq_det_besselIZ (by omega) lam β, suN_plaq_schwinger_dyson (by omega), suN_fierz_im_sq_identity hN,
    tendsto_suN_fundEigenvalue_asymp hN, ?_, fun {_ _ _ _ _ _} hx hy {_} ha₀ => tendsto_suN_rectWilsonLoop_continuum hN hx hy ha₀,
    hbench.1, hbench.2.1⟩
  rw [suNCasimir_fund hN]; exact tendsto_suN_stringTension_continuum hN

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
