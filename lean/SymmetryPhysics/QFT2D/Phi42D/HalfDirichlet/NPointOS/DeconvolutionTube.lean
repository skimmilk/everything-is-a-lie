/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionTubeBase

/-!
# Joint `ℂ`-Holomorphy and Per-Coordinate Polynomial Bounds for `uncondTube`

Proves:
1. Uniform summable shell majorant `uncondTubeTerm_uniform_summable_bound` on compact subsets of
   `ForwardTube2D k`.
2. Joint `ℂ`-holomorphy `uncondTube_differentiableOn` of `uncondTube hm hlam k` on all of
   `ForwardTube2D k` via Cauchy derivative estimates and `hasFDerivAt_tsum_of_isPreconnected`.
3. Uniform per-coordinate joint polynomial boundary growth `uncondTube_poly_bound` on all of
   `ForwardTube2D k`, matching the exact hypothesis of `polytubeLaplaceData`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section UncondTubeBounds

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

lemma uncondTubeTerm_integrand_bound (k : ℕ) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ (r : ℕ) (ζ : Fin k → ℂ × ℂ) (u : LCIdx k → ℝ),
      ‖(4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
          (regTubeInvLaplace hm hlam k (shellEps_pos k r) u *
            lcDiagDeriv (regTubeBoundP hm hlam k + 2) (shellKernel k r (tubeToLC ζ)) u)‖ ≤
        if (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r) then
          C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ (regTubeBoundP hm hlam k + 2)) *
            ∏ ι : LCIdx k, (1 + u ι) ^ (regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k + regTubeBoundN hm hlam k + 1) *
              Real.exp (-(tubeToLC ζ ι).re * u ι)
        else 0 := by
  let d := regTubeBoundP hm hlam k + 2
  let M := regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k
  let N := regTubeBoundN hm hlam k
  obtain ⟨B, hB, hKbd⟩ := lcDiagDeriv_shellKernel_bdd k d
  let C_inv : ℝ := regTubeBoundC hm hlam k * (Real.exp 1 * (2 : ℝ) ^ M) ^ (2 * k)
  let C_int : ℝ := (4 : ℝ) ^ (k * d) * C_inv * (128 + 64 * (k : ℝ)) ^ N * B
  refine ⟨C_int, mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity))) (by positivity)) hB,
    fun r ζ u => ?_⟩
  by_cases hcond : (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r)
  · rw [if_pos hcond]
    rcases hcond with ⟨hu_nn, hu_supp⟩
    have hF := regTubeInvLaplace_poly_bound hm hlam k (shellEps_pos k r) (shellEps_le_one k r) hu_nn
    have hK := hKbd r (tubeToLC ζ) u hu_nn
    have heps := (inv_shellEps_le_of_mem_tsupport hu_nn hu_supp).trans
      (mul_le_mul_of_nonneg_left (one_add_sum_le_prod_one_add_univ hu_nn) (by positivity))
    have hepsN : (shellEps k r)⁻¹ ^ N ≤ (128 + 64 * (k : ℝ)) ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ N := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr (shellEps_pos k r).le) heps N
      rw [mul_pow, ← Finset.prod_pow] at h1; exact h1
    have hF' : ‖regTubeInvLaplace hm hlam k (shellEps_pos k r) u‖ ≤
        C_inv * (128 + 64 * (k : ℝ)) ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1) := by
      have hprod_comb : (∏ ι : LCIdx k, (1 + u ι) ^ N) * (∏ ι : LCIdx k, (1 + u ι) ^ (M + 1)) =
          ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ι _ => by rw [← pow_add]; congr 1; omega
      have hCinv_nn : 0 ≤ C_inv := mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity)
      have hpu_nn : 0 ≤ ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1) :=
        Finset.prod_nonneg fun ι _ => pow_nonneg (by linarith [hu_nn ι]) _
      calc ‖regTubeInvLaplace hm hlam k (shellEps_pos k r) u‖
          ≤ C_inv * (shellEps k r)⁻¹ ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1) := hF
        _ ≤ C_inv * ((128 + 64 * (k : ℝ)) ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ N) *
              ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hepsN hCinv_nn) hpu_nn
        _ = C_inv * (128 + 64 * (k : ℝ)) ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1) := by
            rw [← hprod_comb]; ring
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have hprod_exp : (∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1)) * Real.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι) =
        ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1) * Real.exp (-(tubeToLC ζ ι).re * u ι) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 2; exact Finset.sum_congr rfl fun ι _ => by ring
    have hCinv_nn : 0 ≤ C_inv := mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity)
    have hpu_nn : 0 ≤ ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1) :=
      Finset.prod_nonneg fun ι _ => pow_nonneg (by linarith [hu_nn ι]) _
    have hmul := mul_le_mul hF' hK (norm_nonneg _) (mul_nonneg (mul_nonneg hCinv_nn (by positivity)) hpu_nn)
    calc (4 : ℝ) ^ (k * d) * (‖regTubeInvLaplace hm hlam k (shellEps_pos k r) u‖ *
            ‖lcDiagDeriv d (shellKernel k r (tubeToLC ζ)) u‖)
        ≤ (4 : ℝ) ^ (k * d) * ((C_inv * (128 + 64 * (k : ℝ)) ^ N * ∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1)) *
            (B * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) * Real.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
            ((∏ ι : LCIdx k, (1 + u ι) ^ (M + N + 1)) * Real.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι)) := by
          dsimp only [C_int]; ring
      _ = _ := by rw [hprod_exp]
  · rw [if_neg hcond]
    by_cases hu_nn : ∀ ι, 0 ≤ u ι
    · have hnot : u ∉ tsupport (shellCut (k := k) r) := fun hs => hcond ⟨hu_nn, hs⟩
      rw [lcDiagDeriv_shellKernel_eq_zero_of_notMem_tsupport k d r (tubeToLC ζ) hnot, mul_zero, mul_zero, norm_zero]
    · push Not at hu_nn; rcases hu_nn with ⟨ι₀, hι₀⟩
      rw [regTubeInvLaplace_eq_zero_of_neg hm hlam k (shellEps_pos k r) (shellEps_le_one k r) hι₀,
        zero_mul, mul_zero, norm_zero]

/-- Uniform per-coordinate summable bound on `‖uncondTubeTerm hm hlam k r ζ‖` over any region
with uniform upper bound on `‖tubeToLC ζ ι‖` and uniform positive lower bound `σ₀` on `(tubeToLC ζ ι).re`. -/
theorem uncondTubeTerm_uniform_summable_bound (k : ℕ) {R_z σ₀ : ℝ} (hRz : 0 ≤ R_z) (hσ₀ : 0 < σ₀) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ r, 0 ≤ M r) ∧
      ∀ (r : ℕ) (ζ : Fin k → ℂ × ℂ),
        (∀ ι : LCIdx k, ‖tubeToLC ζ ι‖ ≤ R_z ∧ σ₀ ≤ (tubeToLC ζ ι).re) →
        ‖uncondTubeTerm hm hlam k r ζ‖ ≤ M r := by
  let d := regTubeBoundP hm hlam k + 2
  let L := regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k + regTubeBoundN hm hlam k + 1
  obtain ⟨C_int, hCint, hbd⟩ := uncondTubeTerm_integrand_bound hm hlam k
  have h1d := integrable_orthant_poly_exp_sigma L (half_pos hσ₀)
  let I_val : ℝ := ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(σ₀ / 2) * t) else 0
  have hI_nn : 0 ≤ I_val := integral_nonneg fun t => by split_ifs <;> positivity
  let A₀ : ℝ := C_int * ((1 + R_z) ^ d) ^ (2 * k) * I_val ^ (2 * k)
  let M : ℕ → ℝ := fun r => A₀ * (if r = 0 then 1 else Real.exp (-(σ₀ / 2) * (2 : ℝ) ^ (r - 1)))
  have hM_nn (r : ℕ) : 0 ≤ M r := mul_nonneg (mul_nonneg (mul_nonneg hCint (by positivity)) (by positivity))
    (by split_ifs <;> positivity)
  have hM_sum : Summable M := by
    have hgeom : Summable (fun r : ℕ => Real.exp (-(σ₀ / 2)) ^ r) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hcomp : Summable (fun r : ℕ => A₀ * (Real.exp (σ₀ / 2) * Real.exp (-(σ₀ / 2)) ^ r)) :=
      (hgeom.mul_left _).mul_left A₀
    refine Summable.of_nonneg_of_le hM_nn (fun r => ?_) hcomp
    dsimp only [M]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hCint (by positivity)) (by positivity))
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [↓reduceIte, pow_zero, mul_one]
      exact Real.one_le_exp (by linarith)
    · rw [if_neg hr0, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpow_ge : (r : ℝ) - 1 ≤ (2 : ℝ) ^ (r - 1) := by
        have hnat : r - 1 ≤ 2 ^ (r - 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
        have h1 : ((r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast hnat
        have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr0), Nat.cast_one]
        linarith
      nlinarith
  refine ⟨M, hM_sum, hM_nn, fun r ζ hζ => ?_⟩
  unfold uncondTubeTerm
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  let coeff : ℝ := C_int * ((1 + R_z) ^ d) ^ (2 * k) *
    (if r = 0 then 1 else Real.exp (-(σ₀ / 2) * (2 : ℝ) ^ (r - 1)))
  have hdom_int : Integrable (fun u : LCIdx k → ℝ => coeff * ∏ ι : LCIdx k,
      if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) volume :=
    (Integrable.fintype_prod fun _ : LCIdx k => h1d.1).const_mul coeff
  have hdom_eval : (∫ u : LCIdx k → ℝ, coeff * ∏ ι : LCIdx k,
      if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) = M r := by
    rw [integral_const_mul]
    have hpi : (∫ u : LCIdx k → ℝ, ∏ ι : LCIdx k,
        if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) = I_val ^ (2 * k) := by
      change (∫ u : LCIdx k → ℝ, ∏ ι : LCIdx k,
        if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0 ∂Measure.pi fun _ => volume) = _
      rw [integral_fintype_prod_eq_prod fun (_ : LCIdx k) (t : ℝ) =>
        if 0 ≤ t then (1 + t) ^ L * Real.exp (-(σ₀ / 2) * t) else 0,
        Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm k 2]
    rw [hpi]; dsimp only [coeff, M, A₀]; ring
  rw [← hdom_eval]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_int (ae_of_all _ fun u => ?_)
  refine (hbd r ζ u).trans ?_
  by_cases hcond : (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r)
  · rw [if_pos hcond]
    rcases hcond with ⟨hu_nn, hu_supp⟩
    have hcard : Fintype.card (LCIdx k) = 2 * k := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    have hz_le : (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) ≤ ((1 + R_z) ^ d) ^ (2 * k) := by
      calc (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d)
          ≤ ∏ _ι : LCIdx k, (1 + R_z) ^ d := Finset.prod_le_prod (fun _ _ => by positivity) fun ι _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [(hζ ι).1]) d
        _ = ((1 + R_z) ^ d) ^ (2 * k) := by rw [Finset.prod_const, Finset.card_univ, hcard]
    have hexp_split : (∏ ι : LCIdx k, (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι)) ≤
        (if r = 0 then 1 else Real.exp (-(σ₀ / 2) * (2 : ℝ) ^ (r - 1))) *
          ∏ ι : LCIdx k, (if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) := by
      have hprod_eq : (∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) =
          (∏ ι : LCIdx k, (1 + u ι) ^ L) * ∏ ι : LCIdx k, Real.exp (-(σ₀ / 2) * u ι) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun ι _ => by simp [hu_nn ι]
      have hprod_lhs : (∏ ι : LCIdx k, (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι)) =
          (∏ ι : LCIdx k, (1 + u ι) ^ L) * ∏ ι : LCIdx k, Real.exp (-(tubeToLC ζ ι).re * u ι) :=
        Finset.prod_mul_distrib
      rw [hprod_eq, hprod_lhs, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun ι _ => pow_nonneg (by linarith [hu_nn ι]) _)
      rw [← Real.exp_sum, ← Real.exp_sum]
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [if_pos rfl, one_mul]
        refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun ι _ => by nlinarith [(hζ ι).2, hu_nn ι])
      · rw [if_neg hr0, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hge := tsupport_shellCut_sum_ge (Nat.one_le_iff_ne_zero.mpr hr0) hu_supp
        have hsum_le : ∑ ι : LCIdx k, (-(tubeToLC ζ ι).re * u ι) ≤ ∑ ι : LCIdx k, (-σ₀ * u ι) :=
          Finset.sum_le_sum fun ι _ => by nlinarith [(hζ ι).2, hu_nn ι]
        have hrew1 : ∑ ι : LCIdx k, (-σ₀ * u ι) = -σ₀ * ∑ ι : LCIdx k, u ι := (Finset.mul_sum _ _ _).symm
        have hrew2 : ∑ ι : LCIdx k, (-(σ₀ / 2) * u ι) = -(σ₀ / 2) * ∑ ι : LCIdx k, u ι := (Finset.mul_sum _ _ _).symm
        rw [hrew1] at hsum_le; rw [hrew2]; nlinarith
    calc C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
            ∏ ι : LCIdx k, (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι)
        ≤ C_int * ((1 + R_z) ^ d) ^ (2 * k) *
            ((if r = 0 then 1 else Real.exp (-(σ₀ / 2) * (2 : ℝ) ^ (r - 1))) *
              ∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(σ₀ / 2) * u ι) else 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_le hCint) hexp_split
            (Finset.prod_nonneg fun ι _ => mul_nonneg (pow_nonneg (by linarith [hu_nn ι]) _) (Real.exp_pos _).le)
            (mul_nonneg hCint (by positivity))
      _ = _ := by dsimp only [coeff]; ring
  · rw [if_neg hcond]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCint (by positivity)) (by split_ifs <;> positivity))
      (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)

private lemma norm_fderiv_le_of_ball_tube {F : (Fin k → ℂ × ℂ) → ℂ} {a : Fin k → ℂ × ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hF : DifferentiableOn ℂ F (Metric.ball a R))
    (hbd : ∀ w ∈ Metric.ball a R, ‖F w‖ ≤ M) {η : Fin k → ℂ × ℂ} (hη : η ∈ Metric.closedBall a (R / 2)) :
    ‖fderiv ℂ F η‖ ≤ M / (R / 4) := by
  have hR4 : 0 < R / 4 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hR4.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Fin k → ℂ × ℂ := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
    have hun : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    let g : ℂ → ℂ := fun t => F (η + t • u)
    have hmap : ∀ t ∈ Metric.closedBall (0 : ℂ) (R / 4), η + t • u ∈ Metric.ball a R := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖η - a‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hη
      have h2 : ‖t‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      have heq : η + t • u - a = (η - a) + t • u := by abel
      rw [heq]
      calc ‖(η - a) + t • u‖ ≤ ‖η - a‖ + ‖t • u‖ := norm_add_le _ _
        _ = ‖η - a‖ + ‖t‖ * 1 := by rw [norm_smul, hun]
        _ < R := by linarith
    have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (R / 4)) := by
      have hcl : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (R / 4)) := fun t ht =>
        ((hF.differentiableAt (Metric.isOpen_ball.mem_nhds (hmap t ht))).comp t
          ((differentiableAt_const η).add (differentiableAt_id.smul_const u))).differentiableWithinAt
      exact ⟨hcl.mono Metric.ball_subset_closedBall,
        by rw [closure_ball (0 : ℂ) hR4.ne']; exact hcl.continuousOn⟩
    have hderiv_bd : ‖deriv g 0‖ ≤ M / (R / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR4 hg_diff
        fun t ht => hbd _ (hmap t (Metric.sphere_subset_closedBall ht))
    have hη_ball : η ∈ Metric.ball a R := by simpa using hmap 0 (Metric.mem_closedBall_self hR4.le)
    have hline : HasDerivAt (fun t : ℂ => η + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add η
    have hF_at : HasFDerivAt F (fderiv ℂ F η) (η + (0 : ℂ) • u) := by
      simpa using (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hη_ball)).hasFDerivAt
    have hdg : deriv g 0 = fderiv ℂ F η u := (hF_at.comp_hasDerivAt 0 hline).deriv
    rw [hdg] at hderiv_bd
    have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
      dsimp only [u]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvn.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hderiv_bd hvn.le

/-- **Joint `ℂ`-Holomorphy of `uncondTube` on ALL of `ForwardTube2D k`.** -/
theorem uncondTube_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (uncondTube hm hlam k) (ForwardTube2D k) := fun ζ₀ hζ₀ => by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_forwardTube2D k) ζ₀ hζ₀
  let R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  have hcball : Metric.closedBall ζ₀ R ⊆ ForwardTube2D k := fun η hη =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hη) (by dsimp only [R]; linarith)))
  have hcomp_z (ι : LCIdx k) : Continuous (fun η : Fin k → ℂ × ℂ => tubeToLC η ι) :=
    (continuous_apply ι).comp (differentiable_tubeToLC k).continuous
  have hRz_ex (ι : LCIdx k) := (isCompact_closedBall ζ₀ R).exists_bound_of_continuousOn (hcomp_z ι).continuousOn
  have hRe_ex : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ η ∈ Metric.closedBall ζ₀ R, ∀ ι : LCIdx k, σ₀ ≤ (tubeToLC η ι).re := by
    by_cases hk : k = 0
    · subst hk; exact ⟨1, zero_lt_one, fun _ _ ι => Fin.elim0 ι.1⟩
    · have hne : (Finset.univ : Finset (LCIdx k)).Nonempty := ⟨(⟨0, Nat.pos_of_ne_zero hk⟩, false), Finset.mem_univ _⟩
      have hmin (ι : LCIdx k) : ∃ s : ℝ, 0 < s ∧ ∀ η ∈ Metric.closedBall ζ₀ R, s ≤ (tubeToLC η ι).re := by
        obtain ⟨η₀, hη₀, hle⟩ := (isCompact_closedBall ζ₀ R).exists_isMinOn
          ⟨ζ₀, Metric.mem_closedBall_self hR.le⟩ (Complex.continuous_re.comp (hcomp_z ι)).continuousOn
        exact ⟨(tubeToLC η₀ ι).re, tubeToLC_mem_rightPolytube (hcball hη₀) ι, fun η hη => hle hη⟩
      let σ₀ : ℝ := Finset.univ.inf' hne fun ι => (hmin ι).choose
      refine ⟨σ₀, (Finset.lt_inf'_iff hne).mpr fun ι _ => (hmin ι).choose_spec.1, fun η hη ι =>
        (Finset.inf'_le (f := fun κ => (hmin κ).choose) (Finset.mem_univ ι)).trans ((hmin ι).choose_spec.2 η hη)⟩
  obtain ⟨σ₀, hσ₀, hRe_ge⟩ := hRe_ex
  have hRz_all : ∃ Rz : ℝ, 0 ≤ Rz ∧ ∀ η ∈ Metric.closedBall ζ₀ R, ∀ ι : LCIdx k, ‖tubeToLC η ι‖ ≤ Rz := by
    by_cases hk : k = 0
    · subst hk; exact ⟨0, le_rfl, fun _ _ ι => Fin.elim0 ι.1⟩
    · have hne : (Finset.univ : Finset (LCIdx k)).Nonempty := ⟨(⟨0, Nat.pos_of_ne_zero hk⟩, false), Finset.mem_univ _⟩
      let Rz : ℝ := max 0 (Finset.univ.sup' hne fun ι => (hRz_ex ι).choose)
      exact ⟨Rz, le_max_left _ _, fun η hη ι =>
        ((hRz_ex ι).choose_spec η hη).trans ((Finset.le_sup' (f := fun κ => (hRz_ex κ).choose) (Finset.mem_univ ι)).trans (le_max_right _ _))⟩
  obtain ⟨Rz, hRz, hNorm_le⟩ := hRz_all
  obtain ⟨M, hM_sum, hM_nn, hM_bd⟩ := uncondTubeTerm_uniform_summable_bound hm hlam k hRz hσ₀
  have hfd_bd (n : ℕ) (η : Fin k → ℂ × ℂ) (hη : η ∈ Metric.ball ζ₀ (R / 2)) :
      ‖fderiv ℂ (uncondTubeTerm hm hlam k n) η‖ ≤ M n / (R / 4) :=
    norm_fderiv_le_of_ball_tube hR (hM_nn n) (uncondTubeTerm_differentiable hm hlam k n).differentiableOn
      (fun w hw => hM_bd n w fun ι => ⟨hNorm_le w (Metric.ball_subset_closedBall hw) ι,
        hRe_ge w (Metric.ball_subset_closedBall hw) ι⟩)
      (Metric.ball_subset_closedBall hη)
  have hhd := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (s := Metric.ball ζ₀ (R / 2))
    (u := fun n => M n / (R / 4)) (hM_sum.div_const (R / 4))
    Metric.isOpen_ball (convex_ball ζ₀ (R / 2)).isPreconnected
    (fun n η _ => (uncondTubeTerm_differentiable hm hlam k n η).hasFDerivAt)
    hfd_bd (Metric.mem_ball_self (half_pos hR))
    (Summable.of_norm_bounded hM_sum fun n => hM_bd n ζ₀ fun ι =>
      ⟨hNorm_le ζ₀ (Metric.mem_closedBall_self hR.le) ι, hRe_ge ζ₀ (Metric.mem_closedBall_self hR.le) ι⟩)
    (Metric.mem_ball_self (half_pos hR))
  exact hhd.differentiableAt.differentiableWithinAt

/-- **Uniform Per-Coordinate Joint Polynomial Boundary Bound on `ForwardTube2D k`:**
exact input required by `polytubeLaplaceData` to construct `DirHDTemperedNPointData k`. -/
theorem uncondTube_poly_bound (k : ℕ) :
    ∃ (C_u : ℝ) (P_u Q_u : ℕ), 0 ≤ C_u ∧
      ∀ ζ ∈ ForwardTube2D k,
        ‖uncondTube hm hlam k ζ‖ ≤
          C_u * ∏ j : Fin k, (1 + ‖ζ j‖) ^ P_u * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_u := by
  let d := regTubeBoundP hm hlam k + 2
  let L := regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k + regTubeBoundN hm hlam k + 1
  obtain ⟨C_int, hCint, hbd⟩ := uncondTubeTerm_integrand_bound hm hlam k
  let C_1d : ℝ := (2 : ℝ) ^ (2 * L + 1) * (1 + (L.factorial : ℝ))
  let C_u : ℝ := 3 * C_int * (C_1d * (2 : ℝ) ^ (L + 1)) ^ (2 * k)
  refine ⟨C_u, 2 * d, 2 * (L + 1), mul_nonneg (mul_nonneg (by positivity) hCint) (by positivity), fun ζ hζ => ?_⟩
  have hz := tubeToLC_mem_rightPolytube hζ
  let F_r (r : ℕ) (u : LCIdx k → ℝ) : ℝ :=
    if (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r) then
      C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
        ∏ ι : LCIdx k, (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι)
    else 0
  let G_u (u : LCIdx k → ℝ) : ℝ :=
    C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
      ∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι) else 0
  have hG_int : Integrable G_u volume :=
    (Integrable.fintype_prod fun ι : LCIdx k => (integrable_orthant_poly_exp_sigma L (hz ι)).1).const_mul _
  have hF_int (r : ℕ) : Integrable (F_r r) volume := by
    have hmeas_orth : MeasurableSet {u : LCIdx k → ℝ | ∀ ι, 0 ≤ u ι} := by
      rw [show {u : LCIdx k → ℝ | ∀ ι, 0 ≤ u ι} = ⋂ ι : LCIdx k, (fun u : LCIdx k → ℝ => u ι) ⁻¹' Set.Ici 0 by ext; simp]
      exact MeasurableSet.iInter fun ι => measurableSet_Ici.preimage (measurable_pi_apply ι)
    have hmeas_set : MeasurableSet ({u : LCIdx k → ℝ | ∀ ι, 0 ≤ u ι} ∩ tsupport (shellCut (k := k) r)) :=
      hmeas_orth.inter (isClosed_tsupport _).measurableSet
    refine hG_int.mono' ?_ (ae_of_all _ fun u => ?_)
    · have hind : F_r r = ({u : LCIdx k → ℝ | ∀ ι, 0 ≤ u ι} ∩ tsupport (shellCut (k := k) r)).indicator
          (fun u => C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
            ∏ ι : LCIdx k, (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι)) := by
        funext u
        by_cases h : u ∈ ({u : LCIdx k → ℝ | ∀ ι, 0 ≤ u ι} ∩ tsupport (shellCut (k := k) r))
        · rw [Set.indicator_of_mem h]; exact if_pos h
        · rw [Set.indicator_of_notMem h]; exact if_neg h
      rw [hind]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator hmeas_set
    · dsimp only [F_r, G_u]
      by_cases h : (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r)
      · rw [if_pos h, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCint (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun ι _ => mul_nonneg (pow_nonneg (by linarith [h.1 ι]) _) (Real.exp_pos _).le))]
        refine le_of_eq (congr_arg _ (Finset.prod_congr rfl fun ι _ => by simp [h.1 ι]))
      · rw [if_neg h, norm_zero]
        exact mul_nonneg (mul_nonneg hCint (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)
  have hfin_sum (S : Finset ℕ) : ∑ r ∈ S, ‖uncondTubeTerm hm hlam k r ζ‖ ≤ 3 * ∫ u : LCIdx k → ℝ, G_u u := by
    calc ∑ r ∈ S, ‖uncondTubeTerm hm hlam k r ζ‖
        ≤ ∑ r ∈ S, ∫ u : LCIdx k → ℝ, F_r r u := Finset.sum_le_sum fun r _ => by
            unfold uncondTubeTerm; rw [← integral_const_mul]
            exact (norm_integral_le_integral_norm _).trans
              (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hF_int r) (ae_of_all _ fun u => hbd r ζ u))
      _ = ∫ u : LCIdx k → ℝ, ∑ r ∈ S, F_r r u := (integral_finsetSum S fun r _ => hF_int r).symm
      _ ≤ ∫ u : LCIdx k → ℝ, 3 * G_u u := by
          refine integral_mono (integrable_finsetSum S fun r _ => hF_int r) (hG_int.const_mul 3) fun u => ?_
          let S_u := S.filter fun r => u ∈ tsupport (shellCut (k := k) r)
          have hcard : S_u.card ≤ 3 := shell_tsupport_overlap_card_le S_u fun r hr => (Finset.mem_filter.mp hr).2
          have hsum_filt : ∑ r ∈ S, F_r r u = ∑ r ∈ S_u, F_r r u := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ S) fun r hrS hnot => ?_
            have hnot_ts : u ∉ tsupport (shellCut (k := k) r) := fun h => hnot (Finset.mem_filter.mpr ⟨hrS, h⟩)
            simp [F_r, hnot_ts]
          rw [hsum_filt]
          have hterm_le (r : ℕ) : F_r r u ≤ G_u u := by
            dsimp only [F_r, G_u]
            by_cases h : (∀ ι, 0 ≤ u ι) ∧ u ∈ tsupport (shellCut (k := k) r)
            · rw [if_pos h]; refine le_of_eq (congr_arg _ (Finset.prod_congr rfl fun ι _ => by simp [h.1 ι]))
            · rw [if_neg h]
              exact mul_nonneg (mul_nonneg hCint (Finset.prod_nonneg fun _ _ => by positivity))
                (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)
          calc ∑ r ∈ S_u, F_r r u ≤ ∑ _r ∈ S_u, G_u u := Finset.sum_le_sum fun r _ => hterm_le r
            _ = (S_u.card : ℝ) * G_u u := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 3 * G_u u := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (mul_nonneg (mul_nonneg hCint (Finset.prod_nonneg fun _ _ => by positivity))
                  (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity))
      _ = 3 * ∫ u : LCIdx k → ℝ, G_u u := integral_const_mul _ _
  have hsum_norm : Summable (fun r : ℕ => ‖uncondTubeTerm hm hlam k r ζ‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_sum
  have htsum_le : ‖uncondTube hm hlam k ζ‖ ≤ 3 * ∫ u : LCIdx k → ℝ, G_u u :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_of_sum_le hfin_sum)
  refine htsum_le.trans ?_
  have hG_eval : ∫ u : LCIdx k → ℝ, G_u u =
      C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
        ∏ ι : LCIdx k, ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0 := by
    dsimp only [G_u]; rw [integral_const_mul]
    congr 1
    change (∫ u : LCIdx k → ℝ, ∏ ι : LCIdx k,
      if 0 ≤ u ι then (1 + u ι) ^ L * Real.exp (-(tubeToLC ζ ι).re * u ι) else 0 ∂Measure.pi fun _ => volume) = _
    rw [integral_fintype_prod_eq_prod fun (ι : LCIdx k) (t : ℝ) =>
      if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0]
  rw [hG_eval]
  have hcard : Fintype.card (LCIdx k) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have h1d_prod : (∏ ι : LCIdx k, ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0) ≤
      (C_1d * (2 : ℝ) ^ (L + 1)) ^ (2 * k) *
        ∏ j : Fin k, (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (2 * (L + 1)) := by
    have hstep1 : (∏ ι : LCIdx k, ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0) ≤
        ∏ ι : LCIdx k, C_1d * (1 + ((tubeToLC ζ ι).re)⁻¹) ^ (L + 1) :=
      Finset.prod_le_prod (fun ι _ => integral_nonneg fun t => by split_ifs <;> positivity)
        fun ι _ => (integrable_orthant_poly_exp_sigma L (hz ι)).2
    refine hstep1.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, mul_pow C_1d, mul_assoc (C_1d ^ (2 * k))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (show 0 ≤ C_1d by dsimp only [C_1d]; positivity) (2 * k))
    rw [Fintype.prod_prod_type]
    have hpow2 : ((2 : ℝ) ^ (L + 1)) ^ (2 * k) = ∏ _j : Fin k, ((2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (L + 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have : (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (L + 1) = ((2 : ℝ) ^ (L + 1)) ^ 2 := (sq _).symm
      rw [this, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [hpow2, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun b _ =>
      pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (hz (j, b)).le)) _) fun j _ => ?_
    rw [Fintype.prod_bool]
    have hmarg_pos : 0 < (ζ j).1.re - |(ζ j).2.im| := sub_pos.mpr (hζ j)
    have hre_ge (b : Bool) : ((ζ j).1.re - |(ζ j).2.im|) / 2 ≤ (tubeToLC ζ (j, b)).re := by
      cases b
      · have hre : (tubeToLC ζ (j, false)).re = ((ζ j).1.re + (ζ j).2.im) / 2 := by
          simp [tubeToLC]
        rw [hre]; linarith [neg_le_abs (ζ j).2.im]
      · have hre : (tubeToLC ζ (j, true)).re = ((ζ j).1.re - (ζ j).2.im) / 2 := by
          simp [tubeToLC]; ring
        rw [hre]; linarith [le_abs_self (ζ j).2.im]
    have hinv_le (b : Bool) : 1 + ((tubeToLC ζ (j, b)).re)⁻¹ ≤ 2 * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) := by
      have h1 : ((tubeToLC ζ (j, b)).re)⁻¹ ≤ (((ζ j).1.re - |(ζ j).2.im|) / 2)⁻¹ :=
        inv_anti₀ (half_pos hmarg_pos) (hre_ge b)
      rw [inv_div, div_eq_mul_inv] at h1; linarith
    have hp1 : (1 + ((tubeToLC ζ (j, true)).re)⁻¹) ^ (L + 1) ≤
        (2 * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹)) ^ (L + 1) :=
      pow_le_pow_left₀ (by have h1 : 0 < (tubeToLC ζ (j, true)).re := hz (j, true); positivity) (hinv_le true) (L + 1)
    have hp2 : (1 + ((tubeToLC ζ (j, false)).re)⁻¹) ^ (L + 1) ≤
        (2 * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹)) ^ (L + 1) :=
      pow_le_pow_left₀ (by have h1 : 0 < (tubeToLC ζ (j, false)).re := hz (j, false); positivity) (hinv_le false) (L + 1)
    rw [mul_pow] at hp1 hp2
    calc (1 + ((tubeToLC ζ (j, true)).re)⁻¹) ^ (L + 1) * (1 + ((tubeToLC ζ (j, false)).re)⁻¹) ^ (L + 1)
        ≤ ((2 : ℝ) ^ (L + 1) * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (L + 1)) *
            ((2 : ℝ) ^ (L + 1) * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (L + 1)) :=
          mul_le_mul hp1 hp2 (by have h1 : 0 < (tubeToLC ζ (j, false)).re := hz (j, false); positivity) (by positivity)
      _ = (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (L + 1) * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (2 * (L + 1)) := by
          rw [two_mul, pow_add]; ring
  have hnorm_prod : (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) ≤ ∏ j : Fin k, (1 + ‖ζ j‖) ^ (2 * d) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    rw [Fintype.prod_bool]
    have hle_b (b : Bool) : ‖tubeToLC ζ (j, b)‖ ≤ ‖ζ j‖ := by
      have h1 : ‖(ζ j).1‖ ≤ ‖ζ j‖ := le_max_left _ _
      have h2 : ‖(ζ j).2‖ ≤ ‖ζ j‖ := le_max_right _ _
      cases b
      · have heq : tubeToLC ζ (j, false) = (2 : ℂ)⁻¹ * ((ζ j).1 - I * (ζ j).2) := by
          simp [tubeToLC]; ring
        rw [heq, norm_mul, norm_inv, Complex.norm_ofNat]
        calc (2 : ℝ)⁻¹ * ‖(ζ j).1 - I * (ζ j).2‖
            ≤ (2 : ℝ)⁻¹ * (‖(ζ j).1‖ + ‖I * (ζ j).2‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ = (2 : ℝ)⁻¹ * (‖(ζ j).1‖ + ‖(ζ j).2‖) := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ ‖ζ j‖ := by linarith
      · have heq : tubeToLC ζ (j, true) = (2 : ℂ)⁻¹ * ((ζ j).1 + I * (ζ j).2) := by
          simp [tubeToLC]; ring
        rw [heq, norm_mul, norm_inv, Complex.norm_ofNat]
        calc (2 : ℝ)⁻¹ * ‖(ζ j).1 + I * (ζ j).2‖
            ≤ (2 : ℝ)⁻¹ * (‖(ζ j).1‖ + ‖I * (ζ j).2‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = (2 : ℝ)⁻¹ * (‖(ζ j).1‖ + ‖(ζ j).2‖) := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ ‖ζ j‖ := by linarith
    have hp1 : (1 + ‖tubeToLC ζ (j, true)‖) ^ d ≤ (1 + ‖ζ j‖) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [hle_b true]) d
    have hp2 : (1 + ‖tubeToLC ζ (j, false)‖) ^ d ≤ (1 + ‖ζ j‖) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [hle_b false]) d
    calc (1 + ‖tubeToLC ζ (j, true)‖) ^ d * (1 + ‖tubeToLC ζ (j, false)‖) ^ d
        ≤ (1 + ‖ζ j‖) ^ d * (1 + ‖ζ j‖) ^ d := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = (1 + ‖ζ j‖) ^ (2 * d) := by rw [← pow_add, two_mul]
  have hmul_all := mul_le_mul hnorm_prod h1d_prod
    (Finset.prod_nonneg fun ι _ => integral_nonneg fun t => by split_ifs <;> positivity)
    (Finset.prod_nonneg fun _ _ => by positivity)
  calc 3 * (C_int * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
          ∏ ι : LCIdx k, ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0)
      = 3 * C_int * ((∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
          ∏ ι : LCIdx k, ∫ t : ℝ, if 0 ≤ t then (1 + t) ^ L * Real.exp (-(tubeToLC ζ ι).re * t) else 0) := by ring
    _ ≤ 3 * C_int * ((∏ j : Fin k, (1 + ‖ζ j‖) ^ (2 * d)) *
          ((C_1d * (2 : ℝ) ^ (L + 1)) ^ (2 * k) *
            ∏ j : Fin k, (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (2 * (L + 1)))) :=
        mul_le_mul_of_nonneg_left hmul_all (by positivity)
    _ = C_u * ∏ j : Fin k, (1 + ‖ζ j‖) ^ (2 * d) * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ (2 * (L + 1)) := by
        rw [Finset.prod_mul_distrib]; dsimp only [C_u]; ring

end UncondTubeBounds

end

end SymmetryPhysics.QFT2D.Phi42D
