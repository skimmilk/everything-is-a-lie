/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusCovariance
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Pointwise Bounded Convergence of 2D Neumann Cosine Expansions

Proves that for every periodic Fourier mode `k : ℤ × ℤ` and unit cell `j : Fin L × Fin L`,
the 2D Neumann cosine partial sums
`∑_{n ∈ [0,K]²} projCoeff L (j, n) k * cos2D n x`
converge pointwise and uniformly boundedly to `fourierBasis2D k (cellPt L j x)` on `[0, 1]²`.

The proof lifts `w ∘ fold1D` to a continuous 1-periodic function on `AddCircle 1` via
`arccos (cos (2π u)) / π = fold1D u`, proves `O(n⁻²)` decay of its cosine coefficients by two
integrations by parts, and invokes `has_pointwise_sum_fourier_series_of_summable`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

private lemma arccos_cos_two_pi_div_pi {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.arccos (Real.cos (2 * Real.pi * u)) / Real.pi = fold1D u := by
  unfold fold1D; split_ifs with h
  · rw [Real.arccos_cos (by nlinarith [Real.pi_pos, hu.1]) (by nlinarith [Real.pi_pos, h])]
    field_simp [Real.pi_ne_zero]
  · rw [show Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * (1 - u)) by
        rw [show 2 * Real.pi * (1 - u) = -(2 * Real.pi * u) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg],
      Real.arccos_cos (by nlinarith [Real.pi_pos, hu.2]) (by nlinarith [Real.pi_pos, h])]
    field_simp [Real.pi_ne_zero]

private lemma cos1D_coeff_decay {w w' w'' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (w'' t) t) (hw'' : Continuous w'') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → |∫ t in (0 : ℝ)..1, w t * cos1D n t| ≤ C / (n : ℝ) ^ 2 := by
  have hw'_c : Continuous w' := continuous_iff_continuousAt.mpr fun t => (hw' t).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw''.continuousOn
  let C := Real.sqrt 2 * (|w' 0| + |w' 1| + max M 0) / Real.pi ^ 2
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have h1 := integral_cos1D_ibp hw hw'_c n
  have hderiv2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => w' s * cos1D n s) (w'' t * cos1D n t - Real.pi * (n : ℝ) * (w' t * sin1D n t)) t := fun t _ => by
    have hc : HasDerivAt (cos1D n) (-(Real.pi * (n : ℝ) * sin1D n t)) t := by
      unfold cos1D sin1D; simp only [hn, ↓reduceIte]
      have ha : HasDerivAt (fun s => Real.pi * (n : ℝ) * s) (Real.pi * (n : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi * (n : ℝ))
      simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using ((Real.hasDerivAt_cos _).comp t ha).const_mul (Real.sqrt 2)
    have hmul := (hw' t).mul hc
    exact hmul.congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun t => w'' t * cos1D n t) volume 0 1 :=
    (hw''.mul (continuous_cos1D n)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => Real.pi * (n : ℝ) * (w' t * sin1D n t)) volume 0 1 :=
    (continuous_const.mul (hw'_c.mul (continuous_sin1D n))).intervalIntegrable 0 1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc2
  have hsq_eq : (Real.pi * (n : ℝ)) ^ 2 * (∫ t in (0 : ℝ)..1, w t * cos1D n t) =
      w' 1 * cos1D n 1 - w' 0 * cos1D n 0 - ∫ t in (0 : ℝ)..1, w'' t * cos1D n t := by
    have hmul : (Real.pi * (n : ℝ)) ^ 2 * (∫ t in (0 : ℝ)..1, w t * cos1D n t) =
        -(Real.pi * (n : ℝ) * (∫ t in (0 : ℝ)..1, w' t * sin1D n t)) := by
      calc _ = (Real.pi * (n : ℝ)) * (Real.pi * (n : ℝ) * ∫ t in (0 : ℝ)..1, w t * cos1D n t) := by ring
        _ = _ := by rw [h1]; ring
    linarith
  have hint_bd : |∫ t in (0 : ℝ)..1, w'' t * cos1D n t| ≤ Real.sqrt 2 * max M 0 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Real.sqrt 2 * max M 0)
      (f := fun t => w'' t * cos1D n t) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul (abs_cos1D_le n t) ((by simpa [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2⟩ : |_| ≤ M).trans (le_max_left _ _))
          (abs_nonneg _) (Real.sqrt_nonneg 2)
    simpa [Real.norm_eq_abs] using hle
  have hnum_bd : |(Real.pi * (n : ℝ)) ^ 2 * (∫ t in (0 : ℝ)..1, w t * cos1D n t)| ≤
      Real.sqrt 2 * (|w' 0| + |w' 1| + max M 0) := by
    rw [hsq_eq]
    have h1a : |w' 1 * cos1D n 1| ≤ Real.sqrt 2 * |w' 1| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_cos1D_le n 1) (abs_nonneg _)
    have h0a : |w' 0 * cos1D n 0| ≤ Real.sqrt 2 * |w' 0| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_cos1D_le n 0) (abs_nonneg _)
    have ht1 := abs_sub (w' 1 * cos1D n 1 - w' 0 * cos1D n 0) (∫ t in (0 : ℝ)..1, w'' t * cos1D n t)
    have ht2 := abs_sub (w' 1 * cos1D n 1) (w' 0 * cos1D n 0)
    linarith
  have hpos : (0 : ℝ) < (Real.pi * (n : ℝ)) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity
  rw [abs_mul, abs_of_pos hpos] at hnum_bd
  have hdiv := (le_div_iff₀' hpos).mpr hnum_bd
  exact hdiv.trans_eq (by dsimp only [C]; ring)

private lemma tendsto_cos1D_proj_of_C2 {w w' w'' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (w'' t) t) (hw'' : Continuous w'') :
    (∃ B : ℝ, ∀ K : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w s * cos1D n.1 s) * cos1D n.1 t| ≤ B) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun K : ℕ => ∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w s * cos1D n.1 s) * cos1D n.1 t)
          atTop (𝓝 (w t)) := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  obtain ⟨C, hC, hdecay⟩ := cos1D_coeff_decay hw hw' hw''
  have hsum_nat : Summable (fun n : ℕ => |∫ s in (0 : ℝ)..1, w s * cos1D n s|) := by
    have hinv2 : Summable (fun n : ℕ => C * ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C
    have h0_sum : Summable (fun n : ℕ => if n = 0 then |∫ s in (0 : ℝ)..1, w s * cos1D 0 s| else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have hne : n ≠ 0 := Finset.mem_singleton.not.mp hn
        simp [hne]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (hinv2.add h0_sum)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero, div_eq_mul_inv] at hdecay ⊢; exact hdecay n hn
  refine ⟨⟨Real.sqrt 2 * ∑' n : ℕ, |∫ s in (0 : ℝ)..1, w s * cos1D n s|, fun K t _ => ?_⟩, fun t ht => ?_⟩
  · calc |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w s * cos1D n.1 s) * cos1D n.1 t|
        ≤ ∑ n : Fin (K + 1), |(∫ s in (0 : ℝ)..1, w s * cos1D n.1 s) * cos1D n.1 t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin (K + 1), Real.sqrt 2 * |∫ s in (0 : ℝ)..1, w s * cos1D n.1 s| :=
          Finset.sum_le_sum fun n _ => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_cos1D_le n.1 t) (abs_nonneg _)
      _ = Real.sqrt 2 * ∑ n ∈ Finset.range (K + 1), |∫ s in (0 : ℝ)..1, w s * cos1D n s| := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n => |∫ s in (0 : ℝ)..1, w s * cos1D n s|) (K + 1)]
      _ ≤ Real.sqrt 2 * ∑' n : ℕ, |∫ s in (0 : ℝ)..1, w s * cos1D n s| :=
          mul_le_mul_of_nonneg_left (hsum_nat.sum_le_tsum _ fun _ _ => abs_nonneg _) (Real.sqrt_nonneg 2)
  · have hfact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hfold_c : Continuous fun u : ℝ => Real.arccos (Real.cos (2 * Real.pi * u)) / Real.pi :=
      (Real.continuous_arccos.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _
    let φ : ℝ → ℂ := fun u => (w (Real.arccos (Real.cos (2 * Real.pi * u)) / Real.pi) : ℂ)
    have hper : Function.Periodic φ 1 := fun u => by
      dsimp only [φ]; rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hφ_c : Continuous φ := Complex.continuous_ofReal.comp (hwc.comp hfold_c)
    let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, hφ_c.quotient_liftOn' _⟩
    have hcoeff : ∀ k : ℤ, fourierCoeff F k =
        ((if k = 0 then ∫ s in (0 : ℝ)..1, w s * cos1D 0 s
          else (Real.sqrt 2)⁻¹ * ∫ s in (0 : ℝ)..1, w s * cos1D k.natAbs s : ℝ) : ℂ) := fun k => by
      rw [fourierCoeff_eq_intervalIntegral F k 0, zero_add, div_one, one_smul]
      have hcongr : ∫ u in (0 : ℝ)..1, fourier (-k) (u : AddCircle (1 : ℝ)) • F (u : AddCircle (1 : ℝ)) =
          ∫ u in (0 : ℝ)..1, ((w (fold1D u) * Real.cos (2 * Real.pi * (k : ℝ) * u) : ℝ) : ℂ) -
            Complex.I * ((w (fold1D u) * Real.sin (2 * Real.pi * (k : ℝ) * u) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hFu : F (u : AddCircle (1 : ℝ)) = (w (fold1D u) : ℂ) := by
          change hper.lift (u : AddCircle (1 : ℝ)) = _; rw [Function.Periodic.lift_coe]; dsimp only [φ]; rw [arccos_cos_two_pi_div_pi hu]
        rw [hFu, smul_eq_mul, fourier_coe_apply]
        rw [show 2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (u : ℂ) / ((1 : ℝ) : ℂ) =
            ((-(2 * Real.pi * (k : ℝ) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      have hre_int : IntervalIntegrable (fun u => ((w (fold1D u) * Real.cos (2 * Real.pi * (k : ℝ) * u) : ℝ) : ℂ)) volume 0 1 :=
        ((Complex.continuous_ofReal.comp ((hwc.comp hfold_c).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id : Continuous fun u : ℝ => 2 * Real.pi * (k : ℝ) * u)))).intervalIntegrable 0 1).congr fun u hu => by
            rw [Set.uIoc_of_le zero_le_one] at hu; simp [arccos_cos_two_pi_div_pi ⟨hu.1.le, hu.2⟩]
      have him_int : IntervalIntegrable (fun u => Complex.I * ((w (fold1D u) * Real.sin (2 * Real.pi * (k : ℝ) * u) : ℝ) : ℂ)) volume 0 1 :=
        (((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp ((hwc.comp hfold_c).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id : Continuous fun u : ℝ => 2 * Real.pi * (k : ℝ) * u))))).intervalIntegrable 0 1).congr fun u hu => by
            rw [Set.uIoc_of_le zero_le_one] at hu; simp [arccos_cos_two_pi_div_pi ⟨hu.1.le, hu.2⟩]
      have hsin_zero : ∫ u in (0 : ℝ)..1, w (fold1D u) * Real.sin (2 * Real.pi * (k : ℝ) * u) = 0 := by
        have hsym := intervalIntegral.integral_comp_sub_left (fun u => w (fold1D u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) (1 : ℝ) (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at hsym
        have hneg : ∫ u in (0 : ℝ)..1, w (fold1D (1 - u)) * Real.sin (2 * Real.pi * (k : ℝ) * (1 - u)) =
            -(∫ u in (0 : ℝ)..1, w (fold1D u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) := by
          rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          have hfold : fold1D (1 - u) = fold1D u := by
            unfold fold1D; by_cases h : u ≤ 1 / 2
            · by_cases heq : u = 1 / 2
              · subst heq; norm_num
              · have hlt : u < 1 / 2 := lt_of_le_of_ne h heq
                rw [if_pos h, if_neg (by linarith)]; ring
            · rw [if_neg h, if_pos (by linarith)]
          rw [hfold, show 2 * Real.pi * (k : ℝ) * (1 - u) = -(2 * Real.pi * (k : ℝ) * u) + (k : ℝ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
        linarith
      rw [hcongr, intervalIntegral.integral_sub hre_int him_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero, Complex.ofReal_zero, mul_zero, sub_zero]
      congr 1
      obtain ⟨Mw, hMw⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hwc.continuousOn
      have hfold_eq : ∫ u in (0 : ℝ)..1, w (fold1D u) * Real.cos (2 * Real.pi * (k : ℝ) * u) =
          ∫ s in (0 : ℝ)..1, w s * Real.cos (Real.pi * (k.natAbs : ℝ) * s) := by
        have hcos : ∀ u, Real.cos (2 * Real.pi * (k : ℝ) * u) = Real.cos (Real.pi * (k.natAbs : ℝ) * fold1D u) := fun u => by
          rw [show (k.natAbs : ℝ) = ((k.natAbs : ℤ) : ℝ) by simp, cos_pi_mul_fold1D]
          rcases Int.natAbs_eq k with hk | hk
          · rw [hk]; simp
          · rw [hk]; push_cast
            simp only [abs_neg, abs_abs, mul_neg, neg_mul, Real.cos_neg]
        simp_rw [hcos]
        exact integral_fold1D_eq (hwc.measurable.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable) (M := max Mw 0) fun s hs => by
          dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
            ((by simpa [Real.norm_eq_abs] using hMw s hs : |_| ≤ Mw).trans (le_max_left _ _))
      rw [hfold_eq]; by_cases hk : k = 0
      · subst hk; simp [cos1D]
      · simp only [hk, ↓reduceIte, cos1D, Int.natAbs_eq_zero.not.mpr hk]
        rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ => ?_
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs]
    have hsumF : Summable (fourierCoeff F) := by
      refine Summable.of_norm ?_
      have hbd : ∀ k : ℤ, ‖fourierCoeff F k‖ ≤ |∫ s in (0 : ℝ)..1, w s * cos1D k.natAbs s| := fun k => by
        rw [hcoeff k, Complex.norm_real, Real.norm_eq_abs]; split_ifs with hk
        · subst hk; simp
        · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
          exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num)))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd ?_
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hsum_nat, by simpa using hsum_nat⟩
    have hsym_lim : Tendsto (fun K : ℕ => (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), fourierCoeff F k • fourier k ((t / 2 : ℝ) : AddCircle (1 : ℝ))).re)
        atTop (𝓝 (F ((t / 2 : ℝ) : AddCircle (1 : ℝ))).re) := by
      have hhas := has_pointwise_sum_fourier_series_of_summable hsumF ((t / 2 : ℝ) : AddCircle (1 : ℝ))
      have hfilt : Tendsto (fun K : ℕ => Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s => ⟨s.sup (fun k : ℤ => k.natAbs), fun K hK k hk => by
          simp only [Finset.mem_Icc]; have := Finset.le_sup (f := fun k : ℤ => k.natAbs) hk; omega⟩
      exact (Complex.continuous_re.tendsto _).comp (hhas.comp hfilt)
    have hFval : (F ((t / 2 : ℝ) : AddCircle (1 : ℝ))).re = w t := by
      change (hper.lift ((t / 2 : ℝ) : AddCircle (1 : ℝ))).re = w t
      rw [Function.Periodic.lift_coe]; dsimp only [φ]
      rw [arccos_cos_two_pi_div_pi ⟨by linarith [ht.1], by linarith [ht.2]⟩, fold1D, if_pos (by linarith [ht.2])]
      simp [mul_div_cancel₀]
    rw [hFval] at hsym_lim
    refine hsym_lim.congr fun K => ?_
    rw [Complex.re_sum]
    have hpair : ∀ k : ℤ, (fourierCoeff F k • fourier k ((t / 2 : ℝ) : AddCircle (1 : ℝ))).re =
        (if k = 0 then ∫ s in (0 : ℝ)..1, w s * cos1D 0 s
          else (Real.sqrt 2)⁻¹ * ∫ s in (0 : ℝ)..1, w s * cos1D k.natAbs s) * Real.cos (Real.pi * (k : ℝ) * t) := fun k => by
      rw [hcoeff k, smul_eq_mul, fourier_coe_apply,
        show 2 * Real.pi * Complex.I * (k : ℂ) * ((t / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = ((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    simp_rw [hpair]
    induction K with
    | zero => simp [cos1D]
    | succ r ih =>
      have hsplit : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, Fin.sum_univ_castSucc (n := r + 1)]
      simp only [Fin.val_castSucc, Fin.val_last, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
        neg_eq_zero, Nat.cast_eq_zero, Nat.succ_ne_zero, ↓reduceIte]
      rw [show Real.pi * -((r + 1 : ℕ) : ℝ) * t = -(Real.pi * ((r + 1 : ℕ) : ℝ) * t) by ring, Real.cos_neg,
        show cos1D (r + 1) t = Real.sqrt 2 * Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * t) by simp [cos1D]]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs]
      linear_combination -((∫ s in (0 : ℝ)..1, w s * cos1D (r + 1) s) * Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) * t)) * hs2

/-- **Pointwise bounded convergence of 2D Neumann cosine projections** for every periodic mode `k`
and unit cell `j : Fin L × Fin L`. -/
theorem tendsto_cos2D_proj_fourierBasis2D (L : ℕ) (j : Fin L × Fin L) (k : ℤ × ℤ) :
    (∃ B : ℝ, ∀ K : ℕ, ∀ x ∈ unitSquare,
        |∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x| ≤ B) ∧
      ∀ x ∈ unitSquare,
        Tendsto (fun K : ℕ => ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x)
          atTop (𝓝 (fourierBasis2D k (cellPt L j x))) := by
  have hcos_fn : ∀ a b : ℝ,
      (∃ B, ∀ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, Real.cos (a * s + b) * cos1D n.1 s) * cos1D n.1 t| ≤ B) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun K => ∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, Real.cos (a * s + b) * cos1D n.1 s) * cos1D n.1 t)
        atTop (𝓝 (Real.cos (a * t + b))) := fun a b =>
    tendsto_cos1D_proj_of_C2 (w' := fun t => -a * Real.sin (a * t + b)) (w'' := fun t => -(a ^ 2) * Real.cos (a * t + b))
      (fun t => ((Real.hasDerivAt_cos _).comp t (((hasDerivAt_id t).const_mul a).add_const b)).congr_deriv (by simp only [id_eq]; ring))
      (fun t => (((Real.hasDerivAt_sin _).comp t (((hasDerivAt_id t).const_mul a).add_const b)).const_mul (-a)).congr_deriv (by simp only [id_eq]; ring))
      (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)))
  have hsin_fn : ∀ a b : ℝ,
      (∃ B, ∀ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, Real.sin (a * s + b) * cos1D n.1 s) * cos1D n.1 t| ≤ B) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun K => ∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, Real.sin (a * s + b) * cos1D n.1 s) * cos1D n.1 t)
        atTop (𝓝 (Real.sin (a * t + b))) := fun a b =>
    tendsto_cos1D_proj_of_C2 (w' := fun t => a * Real.cos (a * t + b)) (w'' := fun t => -(a ^ 2) * Real.sin (a * t + b))
      (fun t => ((Real.hasDerivAt_sin _).comp t (((hasDerivAt_id t).const_mul a).add_const b)).congr_deriv (by simp only [id_eq]; ring))
      (fun t => (((Real.hasDerivAt_cos _).comp t (((hasDerivAt_id t).const_mul a).add_const b)).const_mul a).congr_deriv (by simp only [id_eq]; ring))
      (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)))
  have hprod : ∀ (w₁ w₂ : ℝ → ℝ), Continuous w₁ → Continuous w₂ →
      ((∃ B₁, ∀ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₁ s * cos1D n.1 s) * cos1D n.1 t| ≤ B₁) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun K => ∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₁ s * cos1D n.1 s) * cos1D n.1 t) atTop (𝓝 (w₁ t))) →
      ((∃ B₂, ∀ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, |∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₂ s * cos1D n.1 s) * cos1D n.1 t| ≤ B₂) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun K => ∑ n : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₂ s * cos1D n.1 s) * cos1D n.1 t) atTop (𝓝 (w₂ t))) →
      (∃ B, ∀ K, ∀ x ∈ unitSquare, |∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, (w₁ y.1 * w₂ y.2) * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x| ≤ B) ∧
      ∀ x ∈ unitSquare, Tendsto (fun K => ∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, (w₁ y.1 * w₂ y.2) * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x)
        atTop (𝓝 (w₁ x.1 * w₂ x.2)) := fun w₁ w₂ hw₁ hw₂ ⟨⟨B₁, hB₁⟩, ht₁⟩ ⟨⟨B₂, hB₂⟩, ht₂⟩ => by
    have hfact : ∀ K x, ∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, (w₁ y.1 * w₂ y.2) * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x =
        (∑ n₁ : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₁ s * cos1D n₁.1 s) * cos1D n₁.1 x.1) *
        (∑ n₂ : Fin (K + 1), (∫ s in (0 : ℝ)..1, w₂ s * cos1D n₂.1 s) * cos1D n₂.1 x.2) := fun K x => by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      have hint : IntegrableOn (fun y : ℝ × ℝ => (w₁ y.1 * w₂ y.2) * cos2D (n₁.1, n₂.1) y) unitSquare volume :=
        (((hw₁.comp continuous_fst).mul (hw₂.comp continuous_snd)).mul (continuous_cos2D _)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [integral_unitSquare_eq hint]
      have hsep : ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, (w₁ y₁ * w₂ y₂) * cos2D (n₁.1, n₂.1) (y₁, y₂) =
          (∫ s in (0 : ℝ)..1, w₁ s * cos1D n₁.1 s) * (∫ s in (0 : ℝ)..1, w₂ s * cos1D n₂.1 s) := by
        have hin : ∀ y₁, ∫ y₂ in (0 : ℝ)..1, (w₁ y₁ * w₂ y₂) * cos2D (n₁.1, n₂.1) (y₁, y₂) =
            (w₁ y₁ * cos1D n₁.1 y₁) * ∫ y₂ in (0 : ℝ)..1, w₂ y₂ * cos1D n₂.1 y₂ := fun y₁ => by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y₂; unfold cos2D; ring
        simp_rw [hin, intervalIntegral.integral_mul_const]
      rw [hsep, cos2D]; ring
    simp_rw [hfact]
    exact ⟨⟨max B₁ 0 * max B₂ 0, fun K x hx => by
      rw [abs_mul]; exact mul_le_mul ((hB₁ K x.1 hx.1).trans (le_max_left _ _)) ((hB₂ K x.2 hx.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩,
      fun x hx => (ht₁ x.1 hx.1).mul (ht₂ x.2 hx.2)⟩
  have hlin : ∀ (c₁ c₂ : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      (∀ x, fourierBasis2D k (cellPt L j x) = c₁ * f₁ x + c₂ * f₂ x) →
      ((∃ B₁, ∀ K, ∀ x ∈ unitSquare, |∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₁ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x| ≤ B₁) ∧
        ∀ x ∈ unitSquare, Tendsto (fun K => ∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₁ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x) atTop (𝓝 (f₁ x))) →
      ((∃ B₂, ∀ K, ∀ x ∈ unitSquare, |∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₂ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x| ≤ B₂) ∧
        ∀ x ∈ unitSquare, Tendsto (fun K => ∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₂ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x) atTop (𝓝 (f₂ x))) →
      (∃ B, ∀ K, ∀ x ∈ unitSquare, |∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x| ≤ B) ∧
      ∀ x ∈ unitSquare, Tendsto (fun K => ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x) atTop (𝓝 (fourierBasis2D k (cellPt L j x))) :=
    fun c₁ c₂ f₁ f₂ hf₁ hf₂ heq ⟨⟨B₁, hB₁⟩, ht₁⟩ ⟨⟨B₂, hB₂⟩, ht₂⟩ => by
      have hsplit : ∀ K x, ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x =
          c₁ * (∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₁ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x) +
          c₂ * (∑ n : Fin (K + 1) × Fin (K + 1), (∫ y in unitSquare, f₂ y * cos2D (n.1.1, n.2.1) y) * cos2D (n.1.1, n.2.1) x) := fun K x => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold projCoeff; simp_rw [heq, add_mul, mul_assoc]
        have hi1 : IntegrableOn (fun y => c₁ * (f₁ y * cos2D (n.1.1, n.2.1) y)) unitSquare volume :=
          (continuous_const.mul (hf₁.mul (continuous_cos2D _))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have hi2 : IntegrableOn (fun y => c₂ * (f₂ y * cos2D (n.1.1, n.2.1) y)) unitSquare volume :=
          (continuous_const.mul (hf₂.mul (continuous_cos2D _))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]; ring
      simp_rw [hsplit, heq]
      exact ⟨⟨|c₁| * max B₁ 0 + |c₂| * max B₂ 0, fun K x hx =>
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hB₁ K x hx).trans (le_max_left _ _)) (abs_nonneg _))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hB₂ K x hx).trans (le_max_left _ _)) (abs_nonneg _)))⟩,
        fun x hx => ((ht₁ x hx).const_mul c₁).add ((ht₂ x hx).const_mul c₂)⟩
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hfb0 : ∀ y, fourierBasis2D (0, 0) y = 1 := fun y => by simp [fourierBasis2D, h1]
    have hconst : ∀ K x, ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) (0, 0) * cos2D (n.1.1, n.2.1) x = 1 := fun K x => by
      rw [Finset.sum_eq_single ((0 : Fin (K + 1)), (0 : Fin (K + 1)))]
      · simp [projCoeff, hfb0, cos2D, cos1D, Measure.real_def]
      · intro n _ hne; unfold projCoeff; simp only [hfb0, one_mul]
        have hint : IntegrableOn (fun y : ℝ × ℝ => cos2D (n.1.1, n.2.1) y) unitSquare volume :=
          (continuous_cos2D _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [integral_unitSquare_eq hint]
        have hsep : ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, cos2D (n.1.1, n.2.1) (y₁, y₂) =
            (∫ s in (0 : ℝ)..1, cos1D 0 s * cos1D n.1.1 s) * (∫ s in (0 : ℝ)..1, cos1D 0 s * cos1D n.2.1 s) := by
          simp_rw [cos2D, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, cos1D]; simp
        rw [hsep, integral_cos1D_mul_cos1D, integral_cos1D_mul_cos1D]
        have : n.1.1 ≠ 0 ∨ n.2.1 ≠ 0 := by
          by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        rcases this with h' | h' <;> simp [Ne.symm h']
      · exact fun h => absurd (Finset.mem_univ _) h
    exact ⟨⟨1, fun K x _ => by rw [hconst]; norm_num⟩, fun x _ => by simp_rw [hconst, hfb0]; exact tendsto_const_nhds⟩
  · let a₁ := 2 * Real.pi * (k.1 : ℝ) / (L : ℝ); let b₁ := 2 * Real.pi * (k.1 : ℝ) * (j.1.1 : ℝ) / (L : ℝ)
    let a₂ := 2 * Real.pi * (k.2 : ℝ) / (L : ℝ); let b₂ := 2 * Real.pi * (k.2 : ℝ) * (j.2.1 : ℝ) / (L : ℝ)
    have hc1 : Continuous fun t : ℝ => Real.cos (a₁ * t + b₁) := Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hc2 : Continuous fun t : ℝ => Real.cos (a₂ * t + b₂) := Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hs1 : Continuous fun t : ℝ => Real.sin (a₁ * t + b₁) := Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hs2 : Continuous fun t : ℝ => Real.sin (a₂ * t + b₂) := Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    refine hlin (Real.sqrt 2) (-Real.sqrt 2) (fun x => Real.cos (a₁ * x.1 + b₁) * Real.cos (a₂ * x.2 + b₂))
      (fun x => Real.sin (a₁ * x.1 + b₁) * Real.sin (a₂ * x.2 + b₂))
      ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd))
      ((hs1.comp continuous_fst).mul (hs2.comp continuous_snd)) (fun x => by
        simp only [fourierBasis2D, h1, ↓reduceIte, cellPt]
        rw [show 2 * Real.pi * ((k.1 : ℝ) * (((j.1.1 : ℝ) + x.1) / (L : ℝ)) + (k.2 : ℝ) * (((j.2.1 : ℝ) + x.2) / (L : ℝ))) =
          (a₁ * x.1 + b₁) + (a₂ * x.2 + b₂) by dsimp only [a₁, b₁, a₂, b₂]; ring, Real.cos_add]; ring)
      (hprod _ _ hc1 hc2 (hcos_fn a₁ b₁) (hcos_fn a₂ b₂))
      (hprod _ _ hs1 hs2 (hsin_fn a₁ b₁) (hsin_fn a₂ b₂))
  · let a₁ := 2 * Real.pi * ((-k).1 : ℝ) / (L : ℝ); let b₁ := 2 * Real.pi * ((-k).1 : ℝ) * (j.1.1 : ℝ) / (L : ℝ)
    let a₂ := 2 * Real.pi * ((-k).2 : ℝ) / (L : ℝ); let b₂ := 2 * Real.pi * ((-k).2 : ℝ) * (j.2.1 : ℝ) / (L : ℝ)
    have hc1 : Continuous fun t : ℝ => Real.cos (a₁ * t + b₁) := Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hc2 : Continuous fun t : ℝ => Real.cos (a₂ * t + b₂) := Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hs1 : Continuous fun t : ℝ => Real.sin (a₁ * t + b₁) := Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hs2 : Continuous fun t : ℝ => Real.sin (a₂ * t + b₂) := Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    refine hlin (Real.sqrt 2) (Real.sqrt 2) (fun x => Real.sin (a₁ * x.1 + b₁) * Real.cos (a₂ * x.2 + b₂))
      (fun x => Real.cos (a₁ * x.1 + b₁) * Real.sin (a₂ * x.2 + b₂))
      ((hs1.comp continuous_fst).mul (hc2.comp continuous_snd))
      ((hc1.comp continuous_fst).mul (hs2.comp continuous_snd)) (fun x => by
        simp only [fourierBasis2D, h1, h2, ↓reduceIte, cellPt]
        rw [show 2 * Real.pi * (((-k).1 : ℝ) * (((j.1.1 : ℝ) + x.1) / (L : ℝ)) + ((-k).2 : ℝ) * (((j.2.1 : ℝ) + x.2) / (L : ℝ))) =
          (a₁ * x.1 + b₁) + (a₂ * x.2 + b₂) by dsimp only [a₁, b₁, a₂, b₂]; ring, Real.sin_add]; ring)
      (hprod _ _ hs1 hc2 (hsin_fn a₁ b₁) (hcos_fn a₂ b₂))
      (hprod _ _ hc1 hs2 (hcos_fn a₁ b₁) (hsin_fn a₂ b₂))

end

end EverythingIsALie.Bridge.Phi42D
