/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNGenusContinuumLimit

/-!
# Uniform-in-`λ` Near-Identity Character Band for All-`N` (`N ≥ 2`) `SU(N)`

Refines the third-order torus Taylor expansion of `SUNCharQuadraticApprox` with explicit `λ`-free
constants so that on a uniform neighborhood `D(U) ≤ suNUniformBandRadius N / κ`, every irreducible
representation with `suNCasimir N lam.val ≤ 2 * (N² - 1) * κ` satisfies
`(C₂(λ) / (N² - 1)) * D(U) ≤ 1 - Re χ_λ(U) / d_λ ≤ 1 / 2`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology LieAlgebra LieModule
open SymmetryPhysics.Lie SymmetryPhysics.Lie.SUNRepBridge
open SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.FierzIdentities
open SymmetryPhysics.YangMills2D.LieGroupHeatEquation
open SymmetryPhysics.YangMills2D.GrossWittenWadia

noncomputable section


/-- Explicit `λ`-free generator-diagonal norm constant `∑_a 2 ∑_j ‖suNGen N a j j‖`. -/
def suNDiagGenNormConst (N : ℕ) : ℝ :=
  ∑ a : SUNGenIdx N, 2 * ∑ j : Fin N, ‖suNGen N a j j‖

private lemma suNDiagGenNormConst_nonneg (N : ℕ) : 0 ≤ suNDiagGenNormConst N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Explicit `λ`-free small-ball radius `r₀(N) > 0` for the uniform quadratic character band. -/
def suNUniformBandRadius (N : ℕ) : ℝ :=
  min (1 / (N : ℝ) ^ 2)
    (min (1 / 12)
      (min ((12 / Real.pi ^ 4) ^ 2)
        (1 / (1 + 32 * ((N : ℝ) ^ 2 - 1) ^ 3 *
          ((suNDiagGenNormConst N + 1) ^ 3 * (Real.pi / Real.sqrt 2) ^ 3 / 6) ^ 2))))

theorem suNUniformBandRadius_pos {N : ℕ} (hN : 2 ≤ N) : 0 < suNUniformBandRadius N := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hA : 0 ≤ suNDiagGenNormConst N := suNDiagGenNormConst_nonneg N
  unfold suNUniformBandRadius
  refine lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) ?_))
  have h1 : 0 ≤ ((N : ℝ) ^ 2 - 1) ^ 3 := pow_nonneg (by nlinarith) 3
  have h2 : 0 ≤ ((suNDiagGenNormConst N + 1) ^ 3 * (Real.pi / Real.sqrt 2) ^ 3 / 6) ^ 2 := sq_nonneg _
  positivity

private lemma suN_char_re_quadratic_approx_explicit {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    (U : CompactSU N) (hsmall : (N : ℝ) - (U.1.trace).re ≤ 1 / (N : ℝ) ^ 2) :
    |(1 - ((suNYM2DSystem N hN).char lam U).re / suNWeylDimReal N lam.val) -
      (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * ((N : ℝ) - (U.1.trace).re)| ≤
    (((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
        (Real.pi / Real.sqrt 2) ^ 3 +
      (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * (Real.pi ^ 4 / 48)) *
      (((N : ℝ) - (U.1.trace).re) * Real.sqrt ((N : ℝ) - (U.1.trace).re)) := by
  let d := suNWeylDimReal N lam.val
  have hd_pos : 0 < d := suNWeylDimReal_pos lam.antitone
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hC_nn : 0 ≤ suNCasimir N lam.val := suNCasimir_nonneg hN lam
  set D := (N : ℝ) - (U.1.trace).re
  have hD_nn : 0 ≤ D := sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N U)).2)
  have hD_le1 : D ≤ 1 := hsmall.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  let q_unit : ℝ := 2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)
  have hqu_nn : 0 ≤ q_unit := div_nonneg (by positivity) (by nlinarith)
  obtain ⟨V, α, hsum_α_zero, hγ1, hD_eq, hsum_α_sq⟩ := suN_small_eigenangle_decomp hN U hsmall
  let γ : ℝ → CompactSU N := suNDiagOneParam N α
  have hγ_val (t : ℝ) : (γ t).1 = Matrix.diagonal (fun j => Complex.exp ((t * α j : ℝ) * Complex.I)) := by
    have havg : suNAngleAvg N (fun j => t * α j) = 0 := by
      unfold suNAngleAvg; rw [← Finset.mul_sum, hsum_α_zero, mul_zero, zero_div]
    ext r c; change (suNTorus N (suNTorusProjAngles N (fun j => t * α j))).1 r c = _
    by_cases hrc : r = c
    · subst hrc
      simp only [suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, suNAngle_suNTorusProjAngles (by omega : 1 ≤ N),
        havg, sub_zero]
    · simp [suNTorus, hrc]
  have hγ0 : γ 0 = 1 := by apply Subtype.ext; rw [hγ_val 0]; ext r c; by_cases hrc : r = c <;> simp [hrc]
  have hγ_add (s t : ℝ) : γ (s + t) = γ s * γ t := by
    apply Subtype.ext; change (γ (s + t)).1 = (γ s).1 * (γ t).1
    rw [hγ_val, hγ_val, hγ_val, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; rw [← Complex.exp_add]; congr 1; push_cast; ring
  let Y : SL N := suNDiagSL N α hsum_α_zero
  let X : SL N := Complex.I • Y
  have hd0 (r c : Fin N) : HasDerivAt (fun t : ℝ => (γ t).1 r c) (X.1 r c) 0 := by
    simp_rw [hγ_val]
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.diagonal_apply_eq, X, Y, suNDiagSL, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      have hlin : HasDerivAt (fun t : ℝ => ((t * α r : ℝ) : ℂ) * Complex.I) (Complex.I * (α r : ℂ)) 0 :=
        (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (α r : ℂ)).mul_const Complex.I).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by push_cast; rfl) |>.congr_deriv (by simp [mul_comm])
      simpa [mul_comm] using hlin.cexp
    · simp only [Matrix.diagonal_apply_ne _ hrc, X, Y, suNDiagSL, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, mul_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
  let ρ := suNGroupIrrep N hN lam.val (lam.dom hN)
  let f : ℝ → ℝ := fun t => ((suNYM2DSystem N hN).char lam (γ t)).re
  let f1 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (γ t) * dρ X)).re
  let f2 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (γ t) * (dρ X * dρ X))).re
  let f3 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (γ t) * (dρ X * (dρ X * dρ X)))).re
  have htr_deriv (T : Module.End ℂ (SUNIrrepSpace N lam.val)) (s : ℝ) :
      HasDerivAt (fun t => (LinearMap.trace ℂ _ (ρ (γ t) * T)).re)
        (LinearMap.trace ℂ _ (ρ (γ s) * (dρ X * T))).re s := by
    let trT : (SUNIrrepSpace N lam.val →L[ℂ] SUNIrrepSpace N lam.val) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (L.toLinearMap * T)
          map_add' := fun L₁ L₂ => by
            change LinearMap.trace ℂ _ ((L₁.toLinearMap + L₂.toLinearMap) * T) = _; rw [add_mul, map_add]
          map_smul' := fun c L => by
            change LinearMap.trace ℂ _ ((c • L.toLinearMap) * T) = _; rw [Algebra.smul_mul_assoc, map_smul]; rfl }
    have h := (Complex.reCLM.comp (trT.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_suNGroupIrrep_oneParam hN (lam.dom hN) hγ0 hγ_add hd0 1 s)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [trT, ρ])).congr_deriv
      (by change (LinearMap.trace ℂ _ (ρ (1 * γ s) * dρ X * T)).re = _; rw [one_mul, mul_assoc])
  have hf1_d (t : ℝ) : HasDerivAt f (f1 t) t :=
    (htr_deriv 1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [f, ρ, suNYM2DSystem])
      |>.congr_deriv (by simp [f1])
  have hf1_zero : f1 0 = 0 := by
    have hf_even (t : ℝ) : f (-t) = f t := by
      have hinv : γ (-t) = (γ t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hγ_add, neg_add_cancel, hγ0])
      simp only [f, hinv, (suNYM2DSystem N hN).char_inv, Complex.star_def, Complex.conj_re]
    have hneg : HasDerivAt (fun t => f (-t)) (-f1 0) 0 := by
      have h0 : HasDerivAt f (f1 0) (-(0 : ℝ)) := by rw [neg_zero]; exact hf1_d 0
      exact (h0.comp 0 (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        |>.congr_deriv (by ring)
    simp_rw [hf_even] at hneg; linarith [hneg.unique (hf1_d 0)]
  have hf0_val : f 0 = d := by
    simp only [f, hγ0, (suNYM2DSystem N hN).char_one lam, Complex.natCast_re, suNYM2DSystem_dim_cast hN lam, d]
  have hf1_val : f 1 = ((suNYM2DSystem N hN).char lam U).re := by
    simp only [f, γ, hγ1, (suNYM2DSystem N hN).char_conj]
  have hf2_zero : f2 0 = -(d * q_unit * ∑ j : Fin N, α j ^ 2) := by
    have hq := suNCharQuadForm_eq hN lam α hsum_α_zero
    simp only [f2, hγ0, map_one, one_mul, X, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Complex.neg_re]
    have hY_eq : (LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (dρ Y * dρ Y)).re =
        suNCharQuadForm hN lam α hsum_α_zero := rfl
    rw [hY_eq, hq]; simp only [d, q_unit]; ring
  set r := Real.sqrt (∑ j : Fin N, α j ^ 2)
  set M_gen := suNDiagGenNormConst N * Real.sqrt (suNCasimir N lam.val)
  have hMg_nn : 0 ≤ M_gen := mul_nonneg (suNDiagGenNormConst_nonneg N) (Real.sqrt_nonneg _)
  have hMr_nn : 0 ≤ M_gen * r := mul_nonneg hMg_nn (Real.sqrt_nonneg _)
  have hop (v : SUNIrrepSpace N lam.val) : ‖(dρ X v).1‖ ≤ (M_gen * r) * ‖v.1‖ :=
    suN_dρ_diag_op_bound hN lam α hsum_α_zero v
  have hf3_bound (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : |f3 t| ≤ d * (M_gen * r) ^ 3 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have htr := suN_trace_mul_norm_le hN lam (γ t) (dρ X * (dρ X * dρ X)) (C := (M_gen * r) ^ 3) fun v => by
      change ‖(dρ X (dρ X (dρ X v))).1‖ ≤ _
      calc ‖(dρ X (dρ X (dρ X v))).1‖ ≤ (M_gen * r) * ‖(dρ X (dρ X v)).1‖ := hop _
        _ ≤ (M_gen * r) * ((M_gen * r) * ‖(dρ X v).1‖) := mul_le_mul_of_nonneg_left (hop _) hMr_nn
        _ ≤ (M_gen * r) * ((M_gen * r) * ((M_gen * r) * ‖v.1‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hop v) hMr_nn) hMr_nn
        _ = (M_gen * r) ^ 3 * ‖v.1‖ := by ring
    rw [suNYM2DSystem_dim_cast hN lam] at htr; exact htr
  have htay : |f 1 - f 0 - f2 0 / 2| ≤ d * (M_gen * r) ^ 3 / 6 :=
    taylor_cubic_bound hf1_d (htr_deriv (dρ X)) (htr_deriv (dρ X * dρ X)) hf1_zero hf3_bound
  rw [hf1_val, hf0_val, hf2_zero] at htay
  clear hf3_bound hop hf2_zero hf1_val hf0_val hf1_zero hf1_d htr_deriv f3 f2 f1 f ρ dρ hd0 X Y hγ_add hγ0 hγ_val hγ1 V
  have hcos_err : |(∑ j : Fin N, α j ^ 2) / 2 - D| ≤ (Real.pi ^ 4 / 48) * (D * Real.sqrt D) := by
    rw [show (∑ j : Fin N, α j ^ 2) / 2 - D = ∑ j : Fin N, (α j ^ 2 / 2 - (1 - Real.cos (α j))) by
      dsimp only [D]; rw [hD_eq, Finset.sum_div, ← Finset.sum_sub_distrib]]
    calc |∑ j : Fin N, (α j ^ 2 / 2 - (1 - Real.cos (α j)))|
        ≤ ∑ j : Fin N, |α j ^ 2 / 2 - (1 - Real.cos (α j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |α j| ^ 4 / 24 := Finset.sum_le_sum fun j _ => one_sub_cos_approx (α j)
      _ ≤ (∑ j : Fin N, α j ^ 2) ^ 2 / 24 := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          simp_rw [show ∀ j : Fin N, |α j| ^ 4 = α j ^ 2 * α j ^ 2 from fun j => by
            rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq_abs]]
          exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)).trans_eq
              (by rw [← Finset.sum_mul, sq])
      _ ≤ ((Real.pi ^ 2 / 2) * D) ^ 2 / 24 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_α_sq 2) (by positivity)
      _ = (Real.pi ^ 4 / 96) * D ^ 2 := by ring
      _ ≤ (Real.pi ^ 4 / 48) * (D * Real.sqrt D) := by
          have hD_le_sq : D ≤ Real.sqrt D := by
            have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hD_le1) (Real.sqrt_nonneg D)
            rwa [one_mul, Real.mul_self_sqrt hD_nn] at h
          have hD2 : D ^ 2 ≤ D * Real.sqrt D := by rw [sq]; exact mul_le_mul_of_nonneg_left hD_le_sq hD_nn
          nlinarith [pow_pos Real.pi_pos 4]
  have hr_le : r ≤ (Real.pi / Real.sqrt 2) * Real.sqrt D := by
    have h1 : (Real.pi / Real.sqrt 2 * Real.sqrt D) ^ 2 = (Real.pi ^ 2 / 2) * D := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hD_nn]
    rw [← h1] at hsum_α_sq; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_α_sq⟩
  have hr3 : (M_gen * r) ^ 3 / 6 ≤
      ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
        (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) := by
    have hcube := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 3
    rw [mul_pow, show (Real.sqrt D) ^ 3 = D * Real.sqrt D by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hD_nn]] at hcube
    have hMg3 : M_gen ^ 3 = (suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) := by
      simp only [M_gen, mul_pow, show (Real.sqrt (suNCasimir N lam.val)) ^ 3 =
        suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hC_nn]]
    calc (M_gen * r) ^ 3 / 6 = (M_gen ^ 3 / 6) * r ^ 3 := by rw [mul_pow]; ring
      _ ≤ (M_gen ^ 3 / 6) * ((Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D)) :=
          mul_le_mul_of_nonneg_left hcube (div_nonneg (pow_nonneg hMg_nn 3) (by norm_num))
      _ = ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
            (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) := by rw [hMg3]; ring
  have hdiv : |((suNYM2DSystem N hN).char lam U).re / d - 1 + q_unit * (∑ j : Fin N, α j ^ 2) / 2| ≤ (M_gen * r) ^ 3 / 6 := by
    have heq : ((suNYM2DSystem N hN).char lam U).re / d - 1 + q_unit * (∑ j : Fin N, α j ^ 2) / 2 =
        (((suNYM2DSystem N hN).char lam U).re - d - -(d * q_unit * ∑ j : Fin N, α j ^ 2) / 2) / d := by
      field_simp [hd_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hd_pos]
    exact (div_le_div_of_nonneg_right htay hd_pos.le).trans_eq (by field_simp [hd_pos.ne'])
  have htri : |(1 - ((suNYM2DSystem N hN).char lam U).re / d) - q_unit * D| ≤
      |((suNYM2DSystem N hN).char lam U).re / d - 1 + q_unit * (∑ j : Fin N, α j ^ 2) / 2| +
        q_unit * |(∑ j : Fin N, α j ^ 2) / 2 - D| := by
    rw [show (1 - ((suNYM2DSystem N hN).char lam U).re / d) - q_unit * D =
      -(((suNYM2DSystem N hN).char lam U).re / d - 1 + q_unit * (∑ j : Fin N, α j ^ 2) / 2) +
        q_unit * ((∑ j : Fin N, α j ^ 2) / 2 - D) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg hqu_nn])
  calc |(1 - ((suNYM2DSystem N hN).char lam U).re / d) - q_unit * D|
      ≤ (M_gen * r) ^ 3 / 6 + q_unit * |(∑ j : Fin N, α j ^ 2) / 2 - D| :=
        htri.trans (add_le_add hdiv le_rfl)
    _ ≤ ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
          (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) +
        q_unit * ((Real.pi ^ 4 / 48) * (D * Real.sqrt D)) :=
        add_le_add hr3 (mul_le_mul_of_nonneg_left hcos_err hqu_nn)
    _ = _ := by ring

/-- **Uniform-in-`λ` Near-Identity Character Band (`N ≥ 2`):**
whenever `κ ≥ 1`, `suNCasimir N lam.val ≤ 2 * (N² - 1) * κ`, and
`D(U) = N - Re Tr U ≤ suNUniformBandRadius N / κ`, we have simultaneously
`(C₂(λ) / (N² - 1)) * D(U) ≤ 1 - Re χ_λ(U) / d_λ ≤ 1 / 2`. -/
theorem suN_char_re_uniform_band {N : ℕ} (hN : 2 ≤ N) {lam : SUNDomPart N}
    {κ : ℝ} (hκ : 1 ≤ κ) (hcas : suNCasimir N lam.val ≤ 2 * ((N : ℝ) ^ 2 - 1) * κ)
    {U : CompactSU N} (hU : (N : ℝ) - (U.1.trace).re ≤ suNUniformBandRadius N / κ) :
    (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * ((N : ℝ) - (U.1.trace).re) ≤
        1 - ((suNYM2DSystem N hN).char lam U).re / suNWeylDimReal N lam.val ∧
      1 - ((suNYM2DSystem N hN).char lam U).re / suNWeylDimReal N lam.val ≤ 1 / 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hC_nn : 0 ≤ suNCasimir N lam.val := suNCasimir_nonneg hN lam
  set r₀ := suNUniformBandRadius N
  have hr0_pos : 0 < r₀ := suNUniformBandRadius_pos hN
  set D := (N : ℝ) - (U.1.trace).re
  have hD_nn : 0 ≤ D := sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N U)).2)
  have hD_le_r0 : D ≤ r₀ := hU.trans (div_le_self hr0_pos.le hκ)
  have hr0_le_N : r₀ ≤ 1 / (N : ℝ) ^ 2 := min_le_left _ _
  have hr0_le_12 : r₀ ≤ 1 / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_le_pi : r₀ ≤ (12 / Real.pi ^ 4) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  set B : ℝ := (suNDiagGenNormConst N + 1) ^ 3 * (Real.pi / Real.sqrt 2) ^ 3 / 6
  have hB_pos : 0 < B := by
    have hA := suNDiagGenNormConst_nonneg N; positivity
  have hr0_le_B : r₀ ≤ 1 / (1 + 32 * ((N : ℝ) ^ 2 - 1) ^ 3 * B ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hexp := suN_char_re_quadratic_approx_explicit hN lam U (hD_le_r0.trans hr0_le_N)
  have hCD_le : suNCasimir N lam.val * D ≤ 2 * ((N : ℝ) ^ 2 - 1) * r₀ := by
    calc suNCasimir N lam.val * D ≤ (2 * ((N : ℝ) ^ 2 - 1) * κ) * (r₀ / κ) :=
          mul_le_mul hcas hU hD_nn (by positivity)
      _ = 2 * ((N : ℝ) ^ 2 - 1) * r₀ := by field_simp [(show (0 : ℝ) < κ by linarith).ne']
  have hterm1 : ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
      (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) ≤
      (1 / 2 : ℝ) * (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D := by
    have hA_le : (suNDiagGenNormConst N) ^ 3 ≤ (suNDiagGenNormConst N + 1) ^ 3 :=
      pow_le_pow_left₀ (suNDiagGenNormConst_nonneg N) (by linarith) 3
    have hsqrt_CD : Real.sqrt (suNCasimir N lam.val) * Real.sqrt D ≤
        1 / (4 * ((N : ℝ) ^ 2 - 1) * B) := by
      rw [← Real.sqrt_mul hC_nn]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hden_pos : 0 < 1 + 32 * ((N : ℝ) ^ 2 - 1) ^ 3 * B ^ 2 := by positivity
      have hr0_mul : 2 * ((N : ℝ) ^ 2 - 1) * r₀ ≤ 1 / (16 * ((N : ℝ) ^ 2 - 1) ^ 2 * B ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hr0_le_B (show 0 ≤ 2 * ((N : ℝ) ^ 2 - 1) by positivity)
        refine h1.trans ?_
        rw [mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
      refine hCD_le.trans (hr0_mul.trans_eq ?_)
      rw [one_div_pow]; congr 1; ring
    have h1B : (suNDiagGenNormConst N) ^ 3 * (Real.pi / Real.sqrt 2) ^ 3 / 6 ≤ B := by
      dsimp only [B]; gcongr
    have h1 : ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
          (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) ≤
        B * (Real.sqrt (suNCasimir N lam.val) * Real.sqrt D) * (suNCasimir N lam.val * D) := by
      calc ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
            (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D)
          = ((suNDiagGenNormConst N) ^ 3 * (Real.pi / Real.sqrt 2) ^ 3 / 6) *
              (Real.sqrt (suNCasimir N lam.val) * Real.sqrt D) * (suNCasimir N lam.val * D) := by ring
        _ ≤ B * (Real.sqrt (suNCasimir N lam.val) * Real.sqrt D) * (suNCasimir N lam.val * D) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1B (by positivity)) (by positivity)
    have h2 : B * (Real.sqrt (suNCasimir N lam.val) * Real.sqrt D) ≤
        (1 / 2 : ℝ) / ((N : ℝ) ^ 2 - 1) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_CD hB_pos.le
      have heq : B * (1 / (4 * ((N : ℝ) ^ 2 - 1) * B)) = (1 / 4 : ℝ) / ((N : ℝ) ^ 2 - 1) := by
        field_simp [hB_pos.ne', hNm.ne']
      rw [heq] at hm
      exact hm.trans (div_le_div_of_nonneg_right (by norm_num) hNm.le)
    calc ((suNDiagGenNormConst N) ^ 3 * (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6) *
          (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D)
        ≤ B * (Real.sqrt (suNCasimir N lam.val) * Real.sqrt D) * (suNCasimir N lam.val * D) := h1
      _ ≤ ((1 / 2 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (suNCasimir N lam.val * D) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hC_nn hD_nn)
      _ = (1 / 2 : ℝ) * (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D := by ring
  have hterm2 : (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * (Real.pi ^ 4 / 48) * (D * Real.sqrt D) ≤
      (1 / 2 : ℝ) * (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D := by
    have hsqrt_D : Real.sqrt D ≤ 12 / Real.pi ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 / Real.pi ^ 4)]
      exact Real.sqrt_le_sqrt (hD_le_r0.trans hr0_le_pi)
    have hfac : (Real.pi ^ 4 / 48) * Real.sqrt D ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_D (by positivity : 0 ≤ Real.pi ^ 4 / 48)
      refine hm.trans_eq ?_; field_simp [pow_ne_zero 4 Real.pi_ne_zero]; norm_num
    calc (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * (Real.pi ^ 4 / 48) * (D * Real.sqrt D)
        = (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1) * D) * ((Real.pi ^ 4 / 48) * Real.sqrt D) := by ring
      _ ≤ (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1) * D) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (1 / 2 : ℝ) * (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D := by ring
  have herr_le : |(1 - ((suNYM2DSystem N hN).char lam U).re / suNWeylDimReal N lam.val) -
      (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D| ≤
      (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D := by
    refine hexp.trans ?_; linarith [add_mul ((suNDiagGenNormConst N) ^ 3 *
      (suNCasimir N lam.val * Real.sqrt (suNCasimir N lam.val)) / 6 * (Real.pi / Real.sqrt 2) ^ 3)
      ((2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * (Real.pi ^ 4 / 48)) (D * Real.sqrt D)]
  have habs := abs_le.mp herr_le
  refine ⟨by linarith [show (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D =
      2 * ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D) by ring], ?_⟩
  have hup : 1 - ((suNYM2DSystem N hN).char lam U).re / suNWeylDimReal N lam.val ≤
      3 * ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D) := by
    linarith [show (2 * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D =
      2 * ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D) by ring]
  have h3_le : 3 * ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D) ≤ 1 / 2 := by
    have hdiv := div_le_div_of_nonneg_right hCD_le hNm.le
    rw [show 2 * ((N : ℝ) ^ 2 - 1) * r₀ / ((N : ℝ) ^ 2 - 1) = 2 * r₀ by field_simp [hNm.ne'],
      show suNCasimir N lam.val * D / ((N : ℝ) ^ 2 - 1) =
        (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * D by ring] at hdiv
    linarith
  exact hup.trans h3_le

/-! ### 3. Weyl-Integration Small-Ball Boltzmann Lower Bound -/

end
end SymmetryPhysics.YangMills2D.SUN
