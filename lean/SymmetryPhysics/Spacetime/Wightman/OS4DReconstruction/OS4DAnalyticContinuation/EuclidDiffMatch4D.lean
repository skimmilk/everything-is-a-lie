/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidMollifier4D

/-!
# Exact Euclidean-to-Momentum Matching on Compactly-Supported Positive-Time Test Functions

Proves the central Euclidean matching identity:
```lean
theorem schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT (E : OSSchwingerSystem4D) {m : ℕ}
    (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    schwingerDiff4D E m G = osMomDist4D E m (euclidLaplaceFT m G hδ hR0 hR hsupp)
```
by taking `ε → 0⁺` in the exact identity
`E.S (m + 1) (mollified_ε (diffLift unitGauss4D G)) = osMomDist4D E m (regMult4DCLM m hε (euclidLaplaceFT m (shiftTimeNeg4D m ε G) ...))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical Matrix

noncomputable section

/-! ### Positive-Time Shift and Unshifted Multiplier `regMultNoShift4D` -/

/-- Constant Euclidean-time shift vector `j ↦ (c, 0, 0, 0)` on `Fin m → Momentum`. -/
def timeShiftVec4D (m : ℕ) (c : ℝ) : Fin m → Momentum := fun _ => euclidTimeVec c

lemma norm_timeShiftVec4D_le {m : ℕ} {c : ℝ} (hc : 0 ≤ c) : ‖timeShiftVec4D m c‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun _ =>
    (pi_norm_le_iff_of_nonneg hc).mpr fun μ => by
      fin_cases μ <;> simp [timeShiftVec4D, euclidTimeVec, Real.norm_eq_abs, abs_of_nonneg hc, hc]

/-- Negative-time-shifted Schwartz function `ξ ↦ G (ξ + timeShiftVec4D m ε)`. -/
def shiftTimeNeg4D (m : ℕ) (ε : ℝ) (G : SchwartzConfig m) : SchwartzConfig m :=
  SchwartzMap.compSubConstCLM ℂ (-timeShiftVec4D m ε) G

lemma shiftTimeNeg4D_apply {m : ℕ} (ε : ℝ) (G : SchwartzConfig m) (ξ : Fin m → Momentum) :
    shiftTimeNeg4D m ε G ξ = G (ξ + timeShiftVec4D m ε) := by
  change G (ξ - (-timeShiftVec4D m ε)) = _; rw [sub_neg_eq_add]

lemma euclidLaplaceRaw_shiftTimeNeg4D {m : ℕ} (ε : ℝ) (G : SchwartzConfig m) (p : Fin m → Momentum) :
    euclidLaplaceRaw m (shiftTimeNeg4D m ε G) p =
      Complex.exp ((ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)) * euclidLaplaceRaw m G p := by
  unfold euclidLaplaceRaw
  rw [← integral_const_mul]
  have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun ξ : Fin m → Momentum =>
      G ξ * Complex.exp (euclidPhase m (ξ - timeShiftVec4D m ε) p)) (timeShiftVec4D m ε)
  have h1 : (∫ ξ : Fin m → Momentum, shiftTimeNeg4D m ε G ξ * Complex.exp (euclidPhase m ξ p)) =
      ∫ ξ : Fin m → Momentum, G (ξ + timeShiftVec4D m ε) *
        Complex.exp (euclidPhase m ((ξ + timeShiftVec4D m ε) - timeShiftVec4D m ε) p) := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only; rw [shiftTimeNeg4D_apply, add_sub_cancel_right]
  rw [h1, hsh]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  have hph : euclidPhase m (ξ - timeShiftVec4D m ε) p =
      euclidPhase m ξ p + (ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ) := by
    rw [euclidPhase_apply, euclidPhase_apply]
    have h0 (j : Fin m) : ((ξ - timeShiftVec4D m ε) j 0 : ℂ) = (ξ j 0 : ℂ) - (ε : ℂ) := by
      simp [timeShiftVec4D, euclidTimeVec]
    have hsp (j : Fin m) (a : Fin 3) : ((ξ - timeShiftVec4D m ε) j a.succ : ℂ) = (ξ j a.succ : ℂ) := by
      fin_cases a <;> simp [timeShiftVec4D, euclidTimeVec]
    simp_rw [h0, hsp, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hph, Complex.exp_add]; ring

/-- Exponential-cancelling multiplier `p ↦ exp (ε ∑ p_j⁰) * regMult4D m ε p`. -/
def regMultNoShift4D (m : ℕ) (ε : ℝ) (p : Fin m → Momentum) : ℂ :=
  Complex.exp ((ε : ℂ) * ∑ j : Fin m, (p j 0 : ℂ)) * regMult4D m ε p

private lemma regMultNoShift4D_zero {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    regMultNoShift4D m ε 0 = 1 := by
  unfold regMultNoShift4D regMult4D
  have h0 : ∑ j : Fin m, ((0 : Fin m → Momentum) j 0 : ℂ) = 0 := by simp
  rw [h0, mul_zero, Complex.exp_zero, one_mul]
  have hint : (∫ u : Fin (m + 1) → Momentum, (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u 0)) =
      ∫ u : Fin (m + 1) → Momentum, (regBumpWeight m ε u : ℂ) :=
    integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [map_zero, Complex.exp_zero, mul_one])
  rw [hint]
  exact (Complex.ofRealCLM.integral_comp_comm (regBumpWeight_integrable (m := m) hε)).trans
    (by rw [Complex.ofRealCLM_apply, regBumpWeight_integral (m := m) hε, Complex.ofReal_one])

private lemma contDiff_exp_timeSum (m : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => Complex.exp ((ε : ℂ) * ∑ j : Fin m, (q j 0 : ℂ))) := by
  have hfun : (fun q : Fin m → Momentum => Complex.exp ((ε : ℂ) * ∑ j : Fin m, (q j 0 : ℂ))) =
      fun q => Complex.ofRealCLM (Real.exp (ε * ∑ j : Fin m, q j 0)) := funext fun q => by
    rw [Complex.ofRealCLM_apply, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j))))

private lemma norm_iteratedFDeriv_exp_timeSum_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (i : ℕ)
    (p : Fin m → Momentum) :
    ‖iteratedFDeriv ℝ i (fun q : Fin m → Momentum => Complex.exp ((ε : ℂ) * ∑ j : Fin m, (q j 0 : ℂ))) p‖ ≤
      ((m : ℝ) * ε) ^ i * Real.exp (ε * ∑ j : Fin m, p j 0) := by
  let L : (Fin m → Momentum) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => ε * ∑ j : Fin m, q j 0
      map_add' := fun q₁ q₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum]; ring }
  have hL_norm : ‖L‖ ≤ (m : ℝ) * ε := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
    change ‖ε * ∑ j : Fin m, q j 0‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have hs : |∑ j : Fin m, q j 0| ≤ (m : ℝ) * ‖q‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin m, |q j 0| ≤ ∑ _j : Fin m, ‖q‖ := Finset.sum_le_sum fun j _ => by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm (q j) 0).trans (norm_le_pi_norm q j)
        _ = (m : ℝ) * ‖q‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ε * |∑ j : Fin m, q j 0| ≤ ε * ((m : ℝ) * ‖q‖) := mul_le_mul_of_nonneg_left hs hε.le
      _ = (m : ℝ) * ε * ‖q‖ := by ring
  have hfun : (fun q : Fin m → Momentum => Complex.exp ((ε : ℂ) * ∑ j : Fin m, (q j 0 : ℂ))) =
      Complex.ofRealCLM ∘ (Real.exp ∘ L) := funext fun q => by
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [hfun]
  have hcomp1 : iteratedFDeriv ℝ i (Complex.ofRealCLM ∘ (Real.exp ∘ L)) p =
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ i (Real.exp ∘ L) p) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left ((Real.contDiff_exp.comp L.contDiff).contDiffAt) (by exact_mod_cast le_top)
  rw [hcomp1]
  have hcomp2 : iteratedFDeriv ℝ i (Real.exp ∘ L) p =
      (iteratedFDeriv ℝ i Real.exp (L p)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right Real.contDiff_exp p (by exact_mod_cast le_top)
  refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have hclm1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [Complex.norm_real]
  refine (mul_le_mul_of_nonneg_right hclm1 (norm_nonneg _)).trans ?_
  rw [one_mul, hcomp2]
  refine ((iteratedFDeriv ℝ i Real.exp (L p)).norm_compContinuousLinearMap_le _).trans ?_
  have hiter_exp : iteratedDeriv i Real.exp = Real.exp := by
    clear hcomp1 hcomp2; induction i with
    | zero => rfl
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (Real.hasDerivAt_exp x).deriv
  have hexp_n : ‖iteratedFDeriv ℝ i Real.exp (L p)‖ = Real.exp (L p) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hprod : ∏ _j : Fin i, ‖L‖ ≤ ((m : ℝ) * ε) ^ i := by
    calc ∏ _j : Fin i, ‖L‖ ≤ ∏ _j : Fin i, ((m : ℝ) * ε) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL_norm
      _ = ((m : ℝ) * ε) ^ i := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hexp_n, mul_comm]
  exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

private lemma norm_iteratedFDeriv_regMultNoShift4D_halfSpace_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {p : Fin m → Momentum} (hp : ∀ j : Fin m, -2 ≤ p j 0) :
    ‖iteratedFDeriv ℝ n (regMultNoShift4D m ε) p‖ ≤
      (6 * (m : ℝ) * ε) ^ n * Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) := by
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (contDiff_exp_timeSum m ε) (contDiff_regMult4D hε) p (by exact_mod_cast le_top)
  refine hleib.trans ?_
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q => Complex.exp ((ε : ℂ) * ∑ j : Fin m, (q j 0 : ℂ))) p‖ *
        ‖iteratedFDeriv ℝ (n - i) (regMult4D m ε) p‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (((m : ℝ) * ε) ^ i * (5 * (m : ℝ) * ε) ^ (n - i)) *
        (Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_iteratedFDeriv_exp_timeSum_le hε i p
    have h2 := norm_iteratedFDeriv_regMult4D_halfSpace_le hε (n - i) hp
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc (n.choose i : ℝ) * _ * _ = (n.choose i : ℝ) * (_ * _) := by ring
      _ ≤ (n.choose i : ℝ) * (((m : ℝ) * ε) ^ i * Real.exp (ε * ∑ j : Fin m, p j 0) *
            ((5 * (m : ℝ) * ε) ^ (n - i) * Real.exp (4 * (m : ℝ) * ε))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = _ := by ring
  refine hsum.trans_eq ?_
  rw [← Finset.sum_mul]
  have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (((m : ℝ) * ε) ^ i * (5 * (m : ℝ) * ε) ^ (n - i)) =
      ((m : ℝ) * ε + 5 * (m : ℝ) * ε) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hbin, show (m : ℝ) * ε + 5 * (m : ℝ) * ε = 6 * (m : ℝ) * ε by ring]; ring

private lemma norm_regMultNoShift4D_sub_one_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Fin m → Momentum} (hp : ∀ j : Fin m, -2 ≤ p j 0) :
    ‖regMultNoShift4D m ε p - 1‖ ≤
      (6 * (m : ℝ) * ε) * Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) * ‖p‖ := by
  rw [← regMultNoShift4D_zero (m := m) hε]
  let S : Set (Fin m → Momentum) := segment ℝ (0 : Fin m → Momentum) p
  have hconv : Convex ℝ S := convex_segment 0 p
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (regMultNoShift4D m ε) q := fun q _ =>
    ((contDiff_exp_timeSum m ε).mul (contDiff_regMult4D hε)).differentiable (by simp) q
  have hbd : ∀ q ∈ S, ‖fderiv ℝ (regMultNoShift4D m ε) q‖ ≤
      (6 * (m : ℝ) * ε) * Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) := by
    intro q hq
    rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add]
    have hq_hs : ∀ j : Fin m, -2 ≤ (b • p) j 0 := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have hb1 : b ≤ 1 := by linarith
      nlinarith [hp j]
    have h1 := norm_iteratedFDeriv_regMultNoShift4D_halfSpace_le hε 1 hq_hs
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    refine h1.trans ?_
    have hexp_le : Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, (b • p) j 0) ≤
        Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsum_le : ∑ j : Fin m, (b • p) j 0 ≤ 2 * (m : ℝ) + ∑ j : Fin m, p j 0 := by
        have h1j (j : Fin m) : b * p j 0 ≤ 2 + p j 0 := by
          have hb1 : b ≤ 1 := by linarith
          nlinarith [hp j]
        calc ∑ j : Fin m, (b • p) j 0 = ∑ j : Fin m, (b * p j 0) := rfl
          _ ≤ ∑ j : Fin m, (2 + p j 0) := Finset.sum_le_sum fun j _ => h1j j
          _ = 2 * (m : ℝ) + ∑ j : Fin m, p j 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith
    calc (6 * (m : ℝ) * ε) * Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, (b • p) j 0)
        = (6 * (m : ℝ) * ε) * (Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, (b • p) j 0)) := by ring
      _ ≤ (6 * (m : ℝ) * ε) * (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  simpa [sub_zero] using hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p)

/-! ### Convergence of `regMult4DCLM m hε (euclidLaplaceFT m (shiftTimeNeg4D m ε G))` as `ε → 0⁺` -/

private lemma weighted_deriv_bound_smulLeft_halfSpaceCutoff {m : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    (ψ : SchwartzConfig m)
    (hψ : ∀ K n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum,
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (⇑ψ) p‖ ≤ M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0))
    (K n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin m → Momentum,
      (1 + ‖p‖) ^ K * ‖iteratedFDeriv ℝ n (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ) p‖ ≤
        M * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) := by
  have hcut_tg := hasTemperateGrowth_halfSpaceCutoff m
  choose k_c C_c hC_c_nn hC_c using fun i => hcut_tg.norm_iteratedFDeriv_le_uniform i
  let Kmax : ℕ := K + (Finset.range (n + 1)).sup k_c
  choose M_big hM_big_nn hM_big using fun i => hψ Kmax i
  let M_tot : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_c i * M_big (n - i)
  refine ⟨M_tot, Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i)) (hM_big_nn _), fun p => ?_⟩
  have hfun : (⇑(SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ) : (Fin m → Momentum) → ℂ) =
      fun q => halfSpaceCutoff m q * ψ q := funext fun q => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hcut_tg, smul_eq_mul]
  rw [hfun]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞)) hcut_tg.1 (ψ.smooth ⊤) p (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hleib (by positivity)).trans ?_
  rw [Finset.mul_sum]; dsimp only [M_tot]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hpow : (1 + ‖p‖) ^ K * (1 + ‖p‖) ^ (k_c i) ≤ (1 + ‖p‖) ^ Kmax := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Nat.add_le_add_left (Finset.le_sup hi) K)
  calc (1 + ‖p‖) ^ K * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (halfSpaceCutoff m) p‖ *
          ‖iteratedFDeriv ℝ (n - i) (⇑ψ) p‖)
      ≤ (1 + ‖p‖) ^ K * ((n.choose i : ℝ) * (C_c i * (1 + ‖p‖) ^ (k_c i)) * ‖iteratedFDeriv ℝ (n - i) (⇑ψ) p‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hC_c i i le_rfl p) (Nat.cast_nonneg _)) (norm_nonneg _)) (by positivity)
    _ = (n.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ K * (1 + ‖p‖) ^ (k_c i) * ‖iteratedFDeriv ℝ (n - i) (⇑ψ) p‖) := by ring
    _ ≤ (n.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ Kmax * ‖iteratedFDeriv ℝ (n - i) (⇑ψ) p‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
    _ ≤ (n.choose i : ℝ) * C_c i * (M_big (n - i) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) :=
        mul_le_mul_of_nonneg_left (hM_big (n - i) p) (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
    _ = _ := by ring

/-- **Exact Euclidean-to-Momentum Matching Theorem:**
for every compactly-supported `G : SchwartzConfig m` supported in `{ξ | (∀ j, δ ≤ ξ j 0) ∧ ‖ξ‖ ≤ R}`
(`δ > 0`), `schwingerDiff4D E m G = osMomDist4D E m (euclidLaplaceFT m G hδ hR0 hR hsupp)`. -/
theorem schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT (E : OS1975SchwingerSystem4D) {m : ℕ}
    (G : SchwartzConfig m) {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R) (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    schwingerDiff4D E m ⟨G, mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hsupp ξ hξ j)⟩ =
      osMomDist4D E m (euclidLaplaceFT m G hδ hR0 hR hsupp) := by
  have hG_s0 : G ∈ ZeroAtDiffCoincidences m :=
    mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hsupp ξ hξ j)
  obtain ⟨Wext, hWext⟩ := exists_s0_continuous_extension (E.S (m + 1))
  let ε₀ : ℝ := min 1 (δ / 4)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by linarith)
  let I : Type := { t : ℝ // 0 < t }
  let lF : Filter I := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hne : NeBot lF := by
    refine comap_neBot fun s hs => ?_
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hs with ⟨b, hb, hsub⟩
    exact ⟨⟨b / 2, half_pos hb⟩, hsub ⟨half_pos hb, half_lt_self hb⟩⟩
  let f_LHS (e : I) : ℂ :=
    Wext ((nPointMinkFourierPosCLE (m + 1)).symm
      (SchwartzMap.smulLeftCLM ℂ
        (nPointMinkFourierPosCLE (m + 1) (prodSchwartz fun _ : Fin (m + 1) => gevreyBump4D e.1 e.2))
        (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G))))
  -- Limit 1: `f_LHS → schwingerDiff4D E m ⟨G, hG_s0⟩` along `lF`.
  have hlim1 : Tendsto f_LHS lF (𝓝 (schwingerDiff4D E m ⟨G, hG_s0⟩)) := by
    let T_hat : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
      Wext.comp (nPointMinkFourierPosCLE (m + 1)).symm.toContinuousLinearMap
    have hval : T_hat (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G)) =
        schwingerDiff4D E m ⟨G, hG_s0⟩ := by
      dsimp only [T_hat, schwingerDiff4D]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      exact hWext (diffLiftS0CLM m unitGauss4D ⟨G, hG_s0⟩)
    rw [← hval]
    exact (T_hat.continuous.tendsto _).comp (tendsto_fourier_gevreyBump_smul (m + 1) _)
  -- Limit 2: for `0 < e.1 ≤ ε₀`, `f_LHS e = osMomDist4D E m (χ e)` where `χ e → smulLeftCLM (halfSpaceCutoff m) (euclidLaplaceFT m G ...)`.
  let ψG : SchwartzConfig m := euclidLaplaceFT m G hδ hR0 hR hsupp
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψG
  have hψ₀_eq : osMomDist4D E m ψ₀ = osMomDist4D E m ψG :=
    halfSpace_dist_smulLeft_cutoff (fun χ h => osMomDist4D_eq_zero_of_disjoint_halfSpace E m h) ψG
  have hχ_def (e : I) (he : e.1 ≤ ε₀) :
      ∃ χ : SchwartzConfig m,
        f_LHS e = osMomDist4D E m χ ∧
        ∀ p : Fin m → Momentum, χ p = regMultNoShift4D m e.1 p * ψ₀ p := by
    have he1 : e.1 ≤ 1 := he.trans (min_le_left _ _)
    have heδ : e.1 ≤ δ / 4 := he.trans (min_le_right _ _)
    have hR_sh : ∀ ξ, shiftTimeNeg4D m e.1 G ξ ≠ 0 → ‖ξ‖ ≤ R + 1 := fun ξ hne => by
      rw [shiftTimeNeg4D_apply] at hne
      have h1 := hR _ hne
      have h2 : ‖ξ‖ ≤ ‖ξ + timeShiftVec4D m e.1‖ + ‖timeShiftVec4D m e.1‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (ξ + timeShiftVec4D m e.1) (timeShiftVec4D m e.1)
      linarith [norm_timeShiftVec4D_le (m := m) e.2.le]
    have hδ_sh : ∀ ξ, shiftTimeNeg4D m e.1 G ξ ≠ 0 → ∀ j : Fin m, δ / 2 ≤ ξ j 0 := fun ξ hne j => by
      rw [shiftTimeNeg4D_apply] at hne
      have h1 := hsupp _ hne j
      have h2 : (ξ + timeShiftVec4D m e.1) j 0 = ξ j 0 + e.1 := by simp [timeShiftVec4D, euclidTimeVec]
      rw [h2] at h1; linarith
    let ψ_sh : SchwartzConfig m := euclidLaplaceFT m (shiftTimeNeg4D m e.1 G) (half_pos hδ) (by linarith) hR_sh hδ_sh
    refine ⟨regMult4DCLM m e.2 ψ_sh, ?_, fun p => ?_⟩
    · rw [osMomDist4D_regMult4DCLM E m e.2 he1,
        regMomDist4D_eval_euclidLaplaceFT E e.2 he1 (shiftTimeNeg4D m e.1 G) (half_pos hδ) (by linarith) hR_sh hδ_sh]
      dsimp only [f_LHS]
      rw [schwinger_regConv_eq_integral E Wext hWext G hδ hsupp e.2 he1 heδ]
      have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun ξ : Fin m → Momentum => G ξ *
          regTube4D E m e.1 e.2 (fun j => (((ξ - timeShiftVec4D m e.1) j 0 : ℝ) : ℂ))
            (fun j a => (ξ - timeShiftVec4D m e.1) j a.succ)) (timeShiftVec4D m e.1)
      have hl : (∫ ξ : Fin m → Momentum, G ξ *
            regTube4D E m e.1 e.2 (fun j => ((ξ j 0 - e.1 : ℝ) : ℂ)) (fun j a => ξ j a.succ)) =
          ∫ ξ : Fin m → Momentum, G ξ *
            regTube4D E m e.1 e.2 (fun j => (((ξ - timeShiftVec4D m e.1) j 0 : ℝ) : ℂ))
              (fun j a => (ξ - timeShiftVec4D m e.1) j a.succ) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only; congr 1
        refine congrArg₂ (regTube4D E m e.1 e.2) ?_ ?_
        · funext j; simp [timeShiftVec4D, euclidTimeVec]
        · funext j a; fin_cases a <;> simp [timeShiftVec4D, euclidTimeVec]
      rw [hl, ← hsh]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [shiftTimeNeg4D_apply, add_sub_cancel_right]
    · rw [regMult4DCLM_apply]
      dsimp only [ψ_sh, ψ₀, ψG]
      rw [euclidLaplaceFT_apply, euclidLaplaceRaw_shiftTimeNeg4D,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m), smul_eq_mul,
        euclidLaplaceFT_apply, regMultNoShift4D]
      ring
  let χ (e : I) : SchwartzConfig m := if he : e.1 ≤ ε₀ then (hχ_def e he).choose else ψ₀
  have hχ_tendsto : Tendsto χ lF (𝓝 ψ₀) := by
    rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
    intro ⟨k, N⟩ r hr
    choose M_ψ hM_ψ_nn hM_ψ using fun K n =>
      weighted_deriv_bound_smulLeft_halfSpaceCutoff hδ ψG (weighted_deriv_bound_euclidLaplaceFT G hδ hR0 hR hsupp) K n
    let C_bnd : ℝ := Real.exp (6 * (m : ℝ) + δ * (m : ℝ)) *
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if i = 0 then (6 * (m : ℝ)) * M_ψ (k + 1) N
         else (6 * (m : ℝ)) ^ i * M_ψ k (N - i))
    have hC_nn : 0 ≤ C_bnd := mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        split_ifs
        · exact mul_nonneg (by positivity) (hM_ψ_nn _ _)
        · exact mul_nonneg (by positivity) (hM_ψ_nn _ _)))
    let δ₁ : ℝ := min ε₀ (r / (C_bnd + 1))
    have hδ₁_pos : 0 < δ₁ := lt_min hε₀_pos (div_pos hr (by linarith))
    refine Filter.mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsGT hδ₁_pos)) fun ⟨ε, hε⟩ hε_mem => ?_
    have he₀ : ε ≤ ε₀ := hε_mem.2.le.trans (min_le_left _ _)
    have he1 : ε ≤ 1 := he₀.trans (min_le_left _ _)
    have heδ : ε ≤ δ / 4 := he₀.trans (min_le_right _ _)
    have her : ε < r / (C_bnd + 1) := lt_of_lt_of_le hε_mem.2 (min_le_right _ _)
    have hχ_eq : χ ⟨ε, hε⟩ = (hχ_def ⟨ε, hε⟩ he₀).choose := dif_pos he₀
    have hχ_pt : ∀ p, (χ ⟨ε, hε⟩ - ψ₀) p = (regMultNoShift4D m ε p - 1) * ψ₀ p := fun p => by
      rw [sub_apply, hχ_eq, (hχ_def ⟨ε, hε⟩ he₀).choose_spec.2 p]; ring
    have hle : SchwartzMap.seminorm ℂ k N (χ ⟨ε, hε⟩ - ψ₀) ≤ ε * C_bnd := by
      refine SchwartzMap.seminorm_le_bound ℂ k N _ (mul_nonneg hε.le hC_nn) fun p => ?_
      by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
      · have hdiff_eq : (⇑(χ ⟨ε, hε⟩ - ψ₀) : (Fin m → Momentum) → ℂ) =
            fun q => (regMultNoShift4D m ε q - 1) * ψ₀ q := funext hχ_pt
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q => regMultNoShift4D m ε q - 1) :=
          ((contDiff_exp_timeSum m ε).mul (contDiff_regMult4D hε)).sub (contDiff_const (c := (1 : ℂ)))
        rw [hdiff_eq]
        have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞)) hg_smooth (ψ₀.smooth ⊤) p
          (by exact_mod_cast le_top)
        have hexp_comb : Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) *
            Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0) ≤ Real.exp (6 * (m : ℝ) + δ * (m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hsum : -2 * (m : ℝ) ≤ ∑ j : Fin m, p j 0 := by
            calc -2 * (m : ℝ) = ∑ _j : Fin m, (-2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              _ ≤ ∑ j : Fin m, p j 0 := Finset.sum_le_sum fun j _ => hp j
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
        have h4le6 : Real.exp (4 * (m : ℝ) * ε) ≤ Real.exp (6 * (m : ℝ) * ε) :=
          Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith)
        refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
        rw [Finset.mul_sum]; dsimp only [C_bnd]; rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte, Nat.sub_zero, norm_iteratedFDeriv_zero]
          have h0 := norm_regMultNoShift4D_sub_one_le hε hp
          have hψ_bd := hM_ψ (k + 1) N p
          have hpk1 : ‖p‖ ^ k * ‖p‖ ≤ (1 + ‖p‖) ^ (k + 1) := by
            rw [← pow_succ]; exact pow_le_pow_left₀ (norm_nonneg p) (by linarith) (k + 1)
          calc ‖p‖ ^ k * ((N.choose 0 : ℝ) * ‖regMultNoShift4D m ε p - 1‖ * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖)
              ≤ ‖p‖ ^ k * ((N.choose 0 : ℝ) *
                  ((6 * (m : ℝ) * ε) * Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) * ‖p‖) *
                  ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
            _ = ε * (N.choose 0 : ℝ) * (6 * (m : ℝ)) *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  (‖p‖ ^ k * ‖p‖ * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) := by ring
            _ ≤ ε * (N.choose 0 : ℝ) * (6 * (m : ℝ)) *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  (M_ψ (k + 1) N * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) :=
                mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_right hpk1 (norm_nonneg _)).trans hψ_bd) (by positivity)
            _ = ε * (N.choose 0 : ℝ) * (6 * (m : ℝ)) * M_ψ (k + 1) N *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) := by ring
            _ ≤ ε * (N.choose 0 : ℝ) * (6 * (m : ℝ)) * M_ψ (k + 1) N * Real.exp (6 * (m : ℝ) + δ * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg (by positivity) (hM_ψ_nn _ _))
            _ = _ := by ring
        · simp only [if_neg hi0]
          have hsub_d : iteratedFDeriv ℝ i (fun q => regMultNoShift4D m ε q - 1) p =
              iteratedFDeriv ℝ i (regMultNoShift4D m ε) p := by
            have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Momentum => (1 : ℂ)) p = 0 := by
              rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
            have h2 := iteratedFDeriv_sub_apply (f := regMultNoShift4D m ε) (g := fun _ => (1 : ℂ))
              (((contDiff_exp_timeSum m ε).mul (contDiff_regMult4D hε)).contDiffAt.of_le (by exact_mod_cast le_top))
              (contDiffAt_const (c := (1 : ℂ))) (x := p) (i := i)
            change iteratedFDeriv ℝ i (regMultNoShift4D m ε - fun _ => (1 : ℂ)) p = _
            rw [h2, h1, sub_zero]
          have hi_bd := norm_iteratedFDeriv_regMultNoShift4D_halfSpace_le hε i hp
          rw [mul_pow] at hi_bd
          have hε_pow : ε ^ i ≤ ε :=
            (pow_le_pow_of_le_one hε.le he1 (Nat.one_le_iff_ne_zero.mpr hi0)).trans_eq (pow_one ε)
          have hψ_bd := hM_ψ k (N - i) p
          have hpk : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k := pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
          rw [hsub_d]
          calc ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (regMultNoShift4D m ε) p‖ * ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖)
              ≤ ‖p‖ ^ k * ((N.choose i : ℝ) *
                  ((6 * (m : ℝ)) ^ i * ε ^ i * Real.exp (4 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hi_bd (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
            _ ≤ ‖p‖ ^ k * ((N.choose i : ℝ) *
                  ((6 * (m : ℝ)) ^ i * ε * Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
                have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hε_pow (by positivity : (0 : ℝ) ≤ (6 * (m : ℝ)) ^ i))
                  h4le6 (Real.exp_pos _).le (by positivity)
                exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = ε * (N.choose i : ℝ) * (6 * (m : ℝ)) ^ i *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  (‖p‖ ^ k * ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) := by ring
            _ ≤ ε * (N.choose i : ℝ) * (6 * (m : ℝ)) ^ i *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0)) *
                  (M_ψ k (N - i) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) :=
                mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpk (norm_nonneg _)).trans hψ_bd) (by positivity)
            _ = ε * (N.choose i : ℝ) * (6 * (m : ℝ)) ^ i * M_ψ k (N - i) *
                  (Real.exp (6 * (m : ℝ) * ε) * Real.exp (ε * ∑ j : Fin m, p j 0) * Real.exp (-(δ / 2) * ∑ j : Fin m, p j 0)) := by ring
            _ ≤ ε * (N.choose i : ℝ) * (6 * (m : ℝ)) ^ i * M_ψ k (N - i) * Real.exp (6 * (m : ℝ) + δ * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg (by positivity) (hM_ψ_nn _ _))
            _ = _ := by ring
      · push Not at hp; obtain ⟨j₀, hj₀⟩ := hp
        have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
          isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
        have hev : (⇑(χ ⟨ε, hε⟩ - ψ₀) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
            rw [Set.mem_ofPred_eq] at hq
            rw [hχ_pt q]; dsimp only [ψ₀]
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m), smul_eq_mul,
              halfSpaceCutoff_eq_zero_of_le (j₀ := j₀) (by linarith), zero_mul, mul_zero]
        rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg hε.le hC_nn
    calc SchwartzMap.seminorm ℂ k N (χ ⟨ε, hε⟩ - ψ₀) ≤ ε * C_bnd := hle
      _ < (r / (C_bnd + 1)) * (C_bnd + 1) := by nlinarith
      _ = r := div_mul_cancel₀ r (by linarith)
  have hlim2 : Tendsto f_LHS lF (𝓝 (osMomDist4D E m ψG)) := by
    rw [← hψ₀_eq]
    refine ((osMomDist4D E m).continuous.tendsto ψ₀ |>.comp hχ_tendsto).congr' ?_
    refine Filter.mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsGT hε₀_pos)) fun ⟨ε, hε⟩ hε_mem => ?_
    have he₀ : ε ≤ ε₀ := hε_mem.2.le
    rw [Set.mem_ofPred_eq]; dsimp only [Function.comp_apply, χ]
    rw [dif_pos he₀, ← (hχ_def ⟨ε, hε⟩ he₀).choose_spec.1]
  have _ : NeBot lF := hne
  exact tendsto_nhds_unique hlim1 hlim2

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
