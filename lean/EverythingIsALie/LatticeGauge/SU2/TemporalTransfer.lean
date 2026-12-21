/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Temporal-Plaquette Transfer for Non-Abelian `SU(2)` Lattice Gauge Theory

Constructs the single-link and multi-link temporal-gauge Wilson transfer operator for compact
`SU(2)` with Haar probability measure at spatial plaquette coupling zero. Proves exact
diagonalization on all spin-`n/2` characters, exact Bessel-integral eigenvalues with
integration-by-parts recurrence and strict positivity at `β > 0`, volume-uniform contraction on
every nonconstant product-character sector, preservation of residual 3D gauge invariance on any
finite graph, and exact eigenfunction, mean-zero, and gauge-invariance benchmarks for 4-link
square Wilson loops.
-/

namespace EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal
open EverythingIsALie.Lie MeasureTheory
noncomputable section

/-! ### 1. Single-Link `SU(2)` Temporal Wilson Kernel and Character Eigenvalues -/

private lemma su2_haar_weyl_real (f : CompactSU 2 → ℝ) (hc : Continuous f) (hcl : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂su2HaarMeasure = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 := by
  have hC := su2_haar_weyl_integration_zero_pi su2HaarMeasure (fun g => (f g : ℂ)) (Complex.continuous_ofReal.comp hc) (fun g h => by simp [hcl])
  have h1 : ∫ g, (f g : ℂ) ∂su2HaarMeasure = ((∫ g, f g ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, (f (su2Torus θ) : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) = ((∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal
  rw [h1, h2, ← Complex.ofReal_mul] at hC; exact Complex.ofReal_injective hC
private lemma ii_exp_cos (β : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable (fun θ => Real.exp (β * Real.cos θ) * g θ) volume 0 Real.pi :=
  ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul hg).intervalIntegrable 0 Real.pi
private lemma su2_trace_conj (g h : CompactSU 2) : (h * g * h⁻¹).1.trace = g.1.trace := by
  change (h.1 * g.1 * h⁻¹.1).trace = g.1.trace; rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]
private lemma su2Torus_trace_re (θ : ℝ) : ((su2Torus θ).1.trace).re = 2 * Real.cos θ := by
  simp only [su2Torus, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re]
  rw [Complex.exp_ofReal_mul_I_re, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
/-- Temporal Wilson Boltzmann weight `exp((β / 2) Re Tr U)` on `CompactSU 2`. -/
def linkWeight (β : ℝ) (U : CompactSU 2) : ℝ := Real.exp ((β / 2) * (U.1.trace).re)
lemma linkWeight_pos (β : ℝ) (U : CompactSU 2) : 0 < linkWeight β U := Real.exp_pos _
lemma continuous_linkWeight (β : ℝ) : Continuous (linkWeight β) :=
  Real.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_re.comp <|
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
lemma linkWeight_conj (β : ℝ) (g h : CompactSU 2) : linkWeight β (h * g * h⁻¹) = linkWeight β g := by unfold linkWeight; rw [su2_trace_conj]
lemma linkWeight_inv (β : ℝ) (U : CompactSU 2) : linkWeight β U⁻¹ = linkWeight β U := by
  unfold linkWeight; rw [show (U⁻¹.1.trace).re = (U.1.trace).re by
    change ((star U.1).trace).re = (U.1.trace).re; rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]; exact Complex.conj_re _]
lemma linkWeight_torus (β θ : ℝ) : linkWeight β (su2Torus θ) = Real.exp (β * Real.cos θ) := by unfold linkWeight; rw [su2Torus_trace_re]; congr 1; ring
/-- Single-link temporal Wilson partition function `Z(β) = ∫ exp((β / 2) Re Tr U) dμ(U)`. -/
def linkPartition (β : ℝ) : ℝ := ∫ g, linkWeight β g ∂su2HaarMeasure
theorem linkPartition_eq_integral (β : ℝ) :
    linkPartition β = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
  rw [linkPartition, su2_haar_weyl_real (linkWeight β) (continuous_linkWeight β) (linkWeight_conj β)]; simp_rw [linkWeight_torus]
theorem linkPartition_pos (β : ℝ) : 0 < linkPartition β := by
  rw [linkPartition_eq_integral]
  exact mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on (ii_exp_cos β (fun θ => Real.sin θ ^ 2) (by fun_prop))
    (fun θ hθ => mul_pos (Real.exp_pos _) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))) Real.pi_pos)
/-- Normalized single-link temporal transfer kernel `K_β(U, V) = w_β(U V⁻¹) / Z(β)`. -/
def linkKernel (β : ℝ) (U V : CompactSU 2) : ℝ := linkWeight β (U * V⁻¹) / linkPartition β
theorem linkKernel_pos (β : ℝ) (U V : CompactSU 2) : 0 < linkKernel β U V := div_pos (linkWeight_pos β _) (linkPartition_pos β)
theorem linkKernel_symm (β : ℝ) (U V : CompactSU 2) : linkKernel β U V = linkKernel β V U := by
  unfold linkKernel; rw [← linkWeight_inv β (U * V⁻¹), mul_inv_rev, inv_inv]
theorem linkKernel_biinv (β : ℝ) (L R U V : CompactSU 2) : linkKernel β (L * U * R) (L * V * R) = linkKernel β U V := by
  unfold linkKernel; rw [show (L * U * R) * (L * V * R)⁻¹ = L * (U * V⁻¹) * L⁻¹ by group, linkWeight_conj]
theorem linkKernel_integral (β : ℝ) (U : CompactSU 2) : ∫ V, linkKernel β U V ∂su2HaarMeasure = 1 := by
  rw [show (fun V => linkKernel β U V) = fun V => linkWeight β (V * U⁻¹) / linkPartition β from funext fun V => by rw [linkKernel_symm, linkKernel],
    integral_div, integral_mul_right_eq_self (μ := su2HaarMeasure) (fun V => linkWeight β V) U⁻¹, ← linkPartition, div_self (linkPartition_pos β).ne']
lemma continuous_linkKernel_right (β : ℝ) (U : CompactSU 2) : Continuous (fun V => linkKernel β U V) :=
  ((continuous_linkWeight β).comp (continuous_const.mul continuous_inv)).div_const _
/-- Cosine Fourier integral `∫_0^π exp(β cos θ) cos(n θ) dθ = π I_n(β)` and character eigenvalue `λ_n(β)`. -/
def besselInt (n : ℕ) (β : ℝ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)
def linkEigenvalue (n : ℕ) (β : ℝ) : ℝ :=
  (∫ g, linkWeight β g * (su2SpinGroupChar n g).re ∂su2HaarMeasure) / ((n + 1 : ℝ) * linkPartition β)
private lemma su2SpinGroupChar_eq_ofReal_re (n : ℕ) (U : CompactSU 2) : ((su2SpinGroupChar n U).re : ℂ) = su2SpinGroupChar n U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U; rw [← su2SpinGroupChar_conj n U h, hh, su2SpinGroupChar, ← su2SpinCharReal_coe, Complex.ofReal_re]
private lemma su2SpinGroupChar_zero (U : CompactSU 2) : su2SpinGroupChar 0 U = 1 := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U; rw [← su2SpinGroupChar_conj 0 U h, hh, su2SpinGroupChar, su2SpinGroupRep_char_torus]; simp
theorem linkEigenvalue_zero (β : ℝ) : linkEigenvalue 0 β = 1 := by
  unfold linkEigenvalue; simp only [su2SpinGroupChar_zero, Complex.one_re, mul_one, Nat.cast_zero, zero_add, one_mul]; exact div_self (linkPartition_pos β).ne'

/-! ### 2. Integration-by-Parts Bessel Recurrence, Positivity, and Contraction Bounds -/

theorem integral_exp_cos_sin_mul_sin (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin ((n + 1 : ℝ) * θ) * Real.sin θ =
      ((n + 1 : ℝ) / β) * besselInt (n + 1) β := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ => -(Real.exp (β * Real.cos θ) / β)) (u' := fun θ => Real.exp (β * Real.cos θ) * Real.sin θ)
    (v := fun θ => Real.sin ((n + 1 : ℝ) * θ)) (v' := fun θ => (n + 1 : ℝ) * Real.cos ((n + 1 : ℝ) * θ))
    (fun θ _ => ((((Real.hasDerivAt_cos θ).const_mul β).exp).div_const β).neg.congr_deriv (by field_simp [hβ]))
    (fun θ _ => ((Real.hasDerivAt_sin ((n + 1 : ℝ) * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (n + 1 : ℝ))).congr_deriv (by ring))
    (ii_exp_cos β Real.sin Real.continuous_sin) ((by fun_prop : Continuous fun θ => (n + 1 : ℝ) * Real.cos ((n + 1 : ℝ) * θ)).intervalIntegrable 0 Real.pi)
  have hvpi : Real.sin ((n + 1 : ℝ) * Real.pi) = 0 := by
    rw [show (n + 1 : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; rfl]; exact Real.sin_nat_mul_pi (n + 1)
  simp only [hvpi, mul_zero, Real.sin_zero, sub_zero, zero_sub] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, -(Real.exp (β * Real.cos θ) / β) * ((n + 1 : ℝ) * Real.cos ((n + 1 : ℝ) * θ)) =
      -(((n + 1 : ℝ) / β) * besselInt (n + 1) β) := by
    rw [besselInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ => by simp only [Nat.cast_add, Nat.cast_one]; ring
  rw [hlhs, intervalIntegral.integral_congr (g := fun θ => Real.exp (β * Real.cos θ) * Real.sin ((n + 1 : ℝ) * θ) * Real.sin θ) fun _ _ => by ring] at hibp
  linarith

theorem besselInt_sub_add_two (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    besselInt n β - besselInt (n + 2) β = (2 * (n + 1 : ℝ) / β) * besselInt (n + 1) β := by
  rw [besselInt, besselInt, ← intervalIntegral.integral_sub
    (ii_exp_cos β (fun θ => Real.cos ((n : ℝ) * θ)) (by fun_prop))
    (ii_exp_cos β (fun θ => Real.cos (((n + 2 : ℕ) : ℝ) * θ)) (by fun_prop))]
  simp_rw [show ∀ θ : ℝ, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ) - Real.exp (β * Real.cos θ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
      2 * (Real.exp (β * Real.cos θ) * Real.sin ((n + 1 : ℝ) * θ) * Real.sin θ) from fun θ => by
    rw [show (n : ℝ) * θ = (n + 1 : ℝ) * θ - θ by ring, show ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℝ) * θ + θ by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring, intervalIntegral.integral_const_mul, integral_exp_cos_sin_mul_sin n hβ]; ring

theorem linkEigenvalue_eq_besselRatio (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    linkEigenvalue n β = besselInt (n + 1) β / besselInt 1 β := by
  have hnum : ∫ g, linkWeight β g * (su2SpinGroupChar n g).re ∂su2HaarMeasure = (2 / Real.pi) * (((n + 1 : ℝ) / β) * besselInt (n + 1) β) := by
    rw [su2_haar_weyl_real (fun g => linkWeight β g * (su2SpinGroupChar n g).re)
      ((continuous_linkWeight β).mul (Complex.continuous_re.comp (continuous_su2SpinGroupChar n)))
      (fun g h => by simp [linkWeight_conj, su2SpinGroupChar_conj])]
    congr 1; rw [← integral_exp_cos_sin_mul_sin n hβ]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [linkWeight_torus]; have hweyl := su2_weyl_character_formula_real n θ; push_cast at hweyl
    change Real.exp (β * Real.cos θ) * su2SpinCharReal n θ * Real.sin θ ^ 2 = _
    rw [show Real.exp (β * Real.cos θ) * su2SpinCharReal n θ * Real.sin θ ^ 2 =
      Real.exp (β * Real.cos θ) * (Real.sin θ * su2SpinCharReal n θ) * Real.sin θ by ring, hweyl]
  have hden : linkPartition β = (2 / Real.pi) * ((1 / β) * besselInt 1 β) := by
    rw [linkPartition_eq_integral]; congr 1; simpa [pow_two, mul_assoc] using integral_exp_cos_sin_mul_sin 0 hβ
  rw [linkEigenvalue, hnum, hden]
  have hpi : (2 / Real.pi) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hn1, hβ]

private def cosPowCosInt (k n : ℕ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.cos ((n : ℝ) * θ)
private lemma cosPowCosInt_zero (n : ℕ) : cosPowCosInt 0 n = if n = 0 then Real.pi else 0 := by
  unfold cosPowCosInt; simp only [pow_zero, one_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, intervalIntegral.integral_comp_mul_left (f := Real.cos) (Nat.cast_ne_zero.mpr hn),
      integral_cos, mul_zero, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, smul_zero]
private lemma cosPowCosInt_succ_succ (k m : ℕ) : cosPowCosInt (k + 1) (m + 1) = (cosPowCosInt k (m + 2) + cosPowCosInt k m) / 2 := by
  unfold cosPowCosInt
  rw [← intervalIntegral.integral_add ((by fun_prop : Continuous fun θ => Real.cos θ ^ k * Real.cos (((m + 2 : ℕ) : ℝ) * θ)).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun θ => Real.cos θ ^ k * Real.cos ((m : ℝ) * θ)).intervalIntegrable 0 Real.pi), ← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun θ _ => by
    rw [show ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      show (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring, Real.cos_add, Real.cos_sub, pow_succ]; ring
private lemma cosPowCosInt_nonneg (k n : ℕ) : 0 ≤ cosPowCosInt k n := by
  induction k generalizing n with
  | zero => rw [cosPowCosInt_zero]; split_ifs <;> linarith [Real.pi_pos]
  | succ k ih =>
    cases n with
    | zero => rw [show cosPowCosInt (k + 1) 0 = cosPowCosInt k 1 from intervalIntegral.integral_congr fun _ _ => by simp [pow_succ]]; exact ih 1
    | succ m => rw [cosPowCosInt_succ_succ]; linarith [ih (m + 2), ih m]
private lemma cosPowCosInt_diag_pos (n : ℕ) : 0 < cosPowCosInt n n := by
  induction n with
  | zero => rw [cosPowCosInt_zero]; simp [Real.pi_pos]
  | succ m ih => rw [cosPowCosInt_succ_succ]; linarith [cosPowCosInt_nonneg m (m + 2)]

theorem besselInt_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < besselInt n β := by
  let F : ℕ → ℝ → ℝ := fun k θ => (β ^ k / (k.factorial : ℝ)) * (Real.cos θ ^ k * Real.cos ((n : ℝ) * θ))
  have hF_int : ∀ k, Integrable (F k) (volume.restrict (Set.Ioc 0 Real.pi)) := fun k =>
    (by fun_prop : Continuous (F k)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => by
      have hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, ‖F k θ‖ ≤ β ^ k / (k.factorial : ℝ) := fun θ _ => by
        have hc : 0 < β ^ k / (k.factorial : ℝ) := div_pos (pow_pos hβ k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
        simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hc]
        have hp : |Real.cos θ| ^ k * |Real.cos ((n : ℝ) * θ)| ≤ 1 :=
          mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)) (abs_nonneg _) (Real.abs_cos_le_one _)
        nlinarith
      simpa [setIntegral_const, Real.volume_real_Ioc_of_le Real.pi_pos.le, smul_eq_mul, mul_comm] using
        setIntegral_mono_on (hF_int k).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hbound)
      ((NormedSpace.expSeries_div_hasSum_exp β).summable.mul_right Real.pi)
  rw [show (∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∑' k : ℕ, F k θ) = besselInt n β by
    rw [besselInt, intervalIntegral.integral_of_le Real.pi_pos.le]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have h1 : HasSum (fun k : ℕ => (β * Real.cos θ) ^ k / (k.factorial : ℝ)) (Real.exp (β * Real.cos θ)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (β * Real.cos θ)
    exact ((h1.mul_right (Real.cos ((n : ℝ) * θ))).congr_fun fun k => by simp only [F, mul_pow]; ring).tsum_eq] at hhasSum
  have hhasSum' : HasSum (fun k : ℕ => (β ^ k / (k.factorial : ℝ)) * cosPowCosInt k n) (besselInt n β) :=
    hhasSum.congr_fun fun k => by rw [← intervalIntegral.integral_of_le Real.pi_pos.le]; simp only [F, cosPowCosInt, intervalIntegral.integral_const_mul]
  rw [← hhasSum'.tsum_eq]
  exact lt_of_lt_of_le (mul_pos (by positivity) (cosPowCosInt_diag_pos n)) (hhasSum'.summable.le_tsum n fun k _ => mul_nonneg (by positivity) (cosPowCosInt_nonneg k n))
theorem linkEigenvalue_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < linkEigenvalue n β := by
  rw [linkEigenvalue_eq_besselRatio n hβ.ne']; exact div_pos (besselInt_pos (n + 1) hβ) (besselInt_pos 1 hβ)
theorem besselInt_add_two_lt (n : ℕ) {β : ℝ} (hβ : 0 < β) : besselInt (n + 2) β < besselInt n β := by
  have h := besselInt_sub_add_two n hβ.ne'; have hp : 0 < (2 * (n + 1 : ℝ) / β) * besselInt (n + 1) β := mul_pos (by positivity) (besselInt_pos (n + 1) hβ); linarith
theorem linkEigenvalue_add_two_lt (n : ℕ) {β : ℝ} (hβ : 0 < β) : linkEigenvalue (n + 2) β < linkEigenvalue n β := by
  rw [linkEigenvalue_eq_besselRatio (n + 2) hβ.ne', linkEigenvalue_eq_besselRatio n hβ.ne']
  exact div_lt_div_of_pos_right (besselInt_add_two_lt (n + 1) hβ) (besselInt_pos 1 hβ)
theorem linkEigenvalue_one_lt_one (β : ℝ) : linkEigenvalue 1 β < 1 := by
  have hZ : 0 < linkPartition β := linkPartition_pos β
  rw [linkEigenvalue, div_lt_one (by positivity : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) * linkPartition β)]
  have hnum : ∫ g, linkWeight β g * (su2SpinGroupChar 1 g).re ∂su2HaarMeasure =
      (2 / Real.pi) * (2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.cos θ * Real.sin θ ^ 2)) := by
    rw [su2_haar_weyl_real (fun g => linkWeight β g * (su2SpinGroupChar 1 g).re)
      ((continuous_linkWeight β).mul (Complex.continuous_re.comp (continuous_su2SpinGroupChar 1))) (fun g h => by simp [linkWeight_conj, su2SpinGroupChar_conj])]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by rw [linkWeight_torus, ← char_suFundGroupRep_two_eq_spin1, char_suFundGroupRep, su2Torus_trace_re]; ring
  have hdiff : 0 < (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.cos θ * Real.sin θ ^ 2)) := by
    rw [← intervalIntegral.integral_sub (ii_exp_cos β (fun θ => Real.sin θ ^ 2) (by fun_prop)) (ii_exp_cos β (fun θ => Real.cos θ * Real.sin θ ^ 2) (by fun_prop)),
      intervalIntegral.integral_congr (g := fun θ => Real.exp (β * Real.cos θ) * ((1 - Real.cos θ) * Real.sin θ ^ 2)) fun _ _ => by ring]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (ii_exp_cos β (fun θ => (1 - Real.cos θ) * Real.sin θ ^ 2) (by fun_prop))
      (fun θ hθ => mul_pos (Real.exp_pos _) (mul_pos (sub_pos.mpr <| by simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1)
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))) Real.pi_pos
  rw [hnum, linkPartition_eq_integral]; have hpi : 0 < 2 / Real.pi := by positivity
  norm_num; nlinarith
theorem linkEigenvalue_two_lt_one {β : ℝ} (hβ : 0 < β) : linkEigenvalue 2 β < 1 := by simpa [linkEigenvalue_zero] using linkEigenvalue_add_two_lt 0 hβ
/-- Uniform-in-spin contraction bound for every spin `n ≥ 1` at `β > 0`. -/
theorem linkEigenvalue_le_max_one_two {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) :
    0 < linkEigenvalue n β ∧ linkEigenvalue n β ≤ max (linkEigenvalue 1 β) (linkEigenvalue 2 β) ∧ max (linkEigenvalue 1 β) (linkEigenvalue 2 β) < 1 := by
  refine ⟨linkEigenvalue_pos n hβ, ?_, max_lt (linkEigenvalue_one_lt_one β) (linkEigenvalue_two_lt_one hβ)⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact (linkEigenvalue_add_two_lt (m + 1) hβ).le.trans (ih (m + 1) (by omega) (by omega))

/-! ### 3. Matrix Realization, Schur's Lemma, and Single-Link Character Diagonalization -/

/-- Matrix of `su2SpinGroupRep n U` in the monomial weight basis `su2SpinBasis n`. -/
abbrev spinMat (n : ℕ) (U : CompactSU 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  LinearMap.toMatrix (su2SpinBasis n) (su2SpinBasis n) (su2SpinGroupRep n U)
private lemma spinMat_one (n : ℕ) : spinMat n 1 = 1 := by simp [spinMat]
private lemma spinMat_mul (n : ℕ) (U V : CompactSU 2) : spinMat n (U * V) = spinMat n U * spinMat n V := by
  rw [spinMat, map_mul, LinearMap.toMatrix_mul]
private lemma spinMat_trace (n : ℕ) (U : CompactSU 2) : (spinMat n U).trace = su2SpinGroupChar n U := by
  rw [spinMat, ← LinearMap.trace_eq_matrix_trace ℂ (su2SpinBasis n)]; rfl
private def polyAct (U : CompactSU 2) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 => ∑ j : Fin 2, MvPolynomial.C (U.1 j i) * MvPolynomial.X j
private lemma su2SpinBasis_repr_apply (n : ℕ) (p : SU2SpinSpace n) (i : Fin (n + 1)) :
    (su2SpinBasis n).repr p i = MvPolynomial.coeff (Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1) p.1 := by
  simp only [su2SpinBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]; rfl
private lemma su2SpinBasis_val_eq (n : ℕ) (k : Fin (n + 1)) : (su2SpinBasis n k).1 = MvPolynomial.X 0 ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
  simp only [su2SpinBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (∑ j : Fin (n + 1), (Pi.single (M := fun _ => ℂ) k (1 : ℂ) j) •
    MvPolynomial.monomial (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1) (1 : ℂ)) = _
  rw [Finset.sum_eq_single k (fun _ _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim),
    Pi.single_eq_same, one_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]; simp
private lemma spinMat_apply_coeff (n : ℕ) (U : CompactSU 2) (i j : Fin (n + 1)) :
    spinMat n U i j = MvPolynomial.coeff (Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1) (polyAct U (su2SpinBasis n j).1) := by
  rw [spinMat, LinearMap.toMatrix_apply, su2SpinBasis_repr_apply]; rfl
private lemma continuous_poly_coeff_act (p : MvPolynomial (Fin 2) ℂ) :
    ∀ d : Fin 2 →₀ ℕ, Continuous (fun U : CompactSU 2 => MvPolynomial.coeff d (polyAct U p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => intro d; simp only [polyAct, MvPolynomial.aeval_C]; exact continuous_const
  | add p q ihp ihq => intro d; simp only [map_add, MvPolynomial.coeff_add]; exact (ihp d).add (ihq d)
  | mul_X p i ih =>
    intro d
    have hterm : ∀ j : Fin 2, Continuous (fun U : CompactSU 2 =>
        MvPolynomial.coeff d (polyAct U p * (MvPolynomial.C (U.1 j i) * MvPolynomial.X j))) := fun j => by
      rw [show (fun U : CompactSU 2 => MvPolynomial.coeff d (polyAct U p * (MvPolynomial.C (U.1 j i) * MvPolynomial.X j))) =
          fun U => U.1 j i * (if j ∈ d.support then MvPolynomial.coeff (d - Finsupp.single j 1) (polyAct U p) else 0) from
        funext fun U => by rw [show polyAct U p * (MvPolynomial.C (U.1 j i) * MvPolynomial.X j) =
          MvPolynomial.C (U.1 j i) * (polyAct U p * MvPolynomial.X j) by ring, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']]
      have he : Continuous (fun U : CompactSU 2 => U.1 j i) := (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
      by_cases hj : j ∈ d.support
      · simp only [hj, ite_true]; exact he.mul (ih (d - Finsupp.single j 1))
      · simp only [hj, ite_false, mul_zero]; exact continuous_const
    convert (hterm 0).add (hterm 1) using 1
    ext U; simp only [map_mul, polyAct, MvPolynomial.aeval_X, Fin.sum_univ_two, mul_add, MvPolynomial.coeff_add, Pi.add_apply]
private lemma continuous_spinMat_entry (n : ℕ) (i j : Fin (n + 1)) : Continuous (fun U : CompactSU 2 => spinMat n U i j) := by
  simp_rw [spinMat_apply_coeff]; exact continuous_poly_coeff_act (su2SpinBasis n j).1 _

private def su2Rot45 : CompactSU 2 :=
  ⟨Matrix.of ![![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)], ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]], by
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
    change _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ; rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_ofReal, hinv] <;> ring,
      by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination 2 * hsq⟩⟩

private lemma su2Spin_schur {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hcomm : ∀ h : CompactSU 2, spinMat n h * M = M * spinMat n h) :
    M = (M.trace / (n + 1 : ℂ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  let θ : ℝ := Real.pi / (2 * (n + 1 : ℝ))
  have hdiag : ∀ i j : Fin (n + 1), spinMat n (su2Torus θ) i j =
      if i = j then Complex.exp (((n : ℤ) - 2 * (j : ℤ)) * (θ : ℂ) * Complex.I) else 0 := fun i j => by
    simp only [spinMat, LinearMap.toMatrix_apply, su2SpinGroupRep_torus_diag, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  have hM_off : ∀ i j : Fin (n + 1), i ≠ j → M i j = 0 := fun i j hij => by
    have h := congrFun (congrFun (hcomm (su2Torus θ)) i) j
    simp only [Matrix.mul_apply, hdiag, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine (mul_eq_zero.mp (show (Complex.exp (((n : ℤ) - 2 * (i : ℤ)) * (θ : ℂ) * Complex.I) -
        Complex.exp (((n : ℤ) - 2 * (j : ℤ)) * (θ : ℂ) * Complex.I)) * M i j = 0 by linear_combination h)).resolve_left
      (sub_ne_zero.mpr fun heq => ?_)
    rw [Complex.exp_eq_exp_iff_exists_int] at heq; obtain ⟨m, hm⟩ := heq
    have hI := congrArg (fun z : ℂ => (z / Complex.I).re) hm
    simp only [add_div, mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.add_re] at hI
    have h1 : (((n : ℝ) - 2 * (i : ℝ)) * θ) = (((n : ℝ) - 2 * (j : ℝ)) * θ) + (m : ℝ) * (2 * Real.pi) := by simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hI
    have hre : 2 * ((j : ℝ) - (i : ℝ)) * (Real.pi / (2 * (n + 1 : ℝ))) = (m : ℝ) * (2 * Real.pi) := by simpa [θ] using (by linarith : 2 * ((j : ℝ) - (i : ℝ)) * θ = (m : ℝ) * (2 * Real.pi))
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmul : (j : ℝ) - (i : ℝ) = 2 * (m : ℝ) * (n + 1 : ℝ) := by field_simp [hn1] at hre; nlinarith [Real.pi_pos]
    have hlt : |(j : ℝ) - (i : ℝ)| < (n + 1 : ℝ) := abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.1, (by exact_mod_cast i.isLt : (i : ℝ) < n + 1)], by linarith [Nat.cast_nonneg (α := ℝ) i.1, (by exact_mod_cast j.isLt : (j : ℝ) < n + 1)]⟩
    have hm0 : m = 0 := by
      by_contra hm0; have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h2 : 2 * (n + 1 : ℝ) ≤ |2 * (m : ℝ) * (n + 1 : ℝ)| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < n + 1)]; nlinarith
      rw [← hmul] at h2; linarith
    rw [hm0] at hmul; simp only [Int.cast_zero, mul_zero, zero_mul] at hmul; exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp hmul).symm))
  have hcol0_ne : ∀ k : Fin (n + 1), spinMat n su2Rot45 k 0 ≠ 0 := fun k => by
    rw [show spinMat n su2Rot45 k 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n * (Nat.choose n k.1 : ℂ) by
      rw [spinMat_apply_coeff, su2SpinBasis_val_eq]
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, map_pow, polyAct, MvPolynomial.aeval_X, Fin.sum_univ_two]
      rw [show su2Rot45.1 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) from rfl, show su2Rot45.1 1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) from rfl,
        ← mul_add, mul_pow, ← map_pow, MvPolynomial.coeff_C_mul, add_pow, MvPolynomial.coeff_sum]; congr 1
      rw [Finset.sum_congr rfl fun j _ => show MvPolynomial.coeff (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1)
            (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (n - j) * (Nat.choose n j : MvPolynomial (Fin 2) ℂ)) =
          if j = n - k.1 then (Nat.choose n k.1 : ℂ) else 0 by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
          ← map_natCast MvPolynomial.C (Nat.choose n j), mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hkle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
        by_cases hjk : j = n - k.1
        · subst hjk; rw [show n - (n - k.1) = k.1 by omega, if_pos rfl, if_pos rfl, mul_one, Nat.choose_symm hkle]
        · rw [if_neg hjk, if_neg (fun heq => hjk (by have h0 := congrFun (congrArg DFunLike.coe heq) 0; simp at h0; exact h0)), mul_zero],
        Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]]
    exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by positivity))) (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)).ne')
  have hdiag_eq : ∀ k : Fin (n + 1), M k k = M 0 0 := fun k => by
    have h := congrFun (congrFun (hcomm su2Rot45) k) 0; simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hM_off j 0 hj, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single k (fun j _ hj => by rw [hM_off k j (Ne.symm hj), zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)] at h
    exact mul_left_cancel₀ (hcol0_ne k) (by linear_combination h.symm)
  have htr : M.trace = (n + 1 : ℂ) * M 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htr, hdiag_eq i]; field_simp [hn1]
  · simp [hij, hM_off i j hij]

private lemma linkWeight_spinMat_integral (n : ℕ) (β : ℝ) :
    Matrix.of (fun i j : Fin (n + 1) => ∫ g, (linkWeight β g : ℂ) * spinMat n g i j ∂su2HaarMeasure) =
    ((linkEigenvalue n β * linkPartition β : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => ∫ g, (linkWeight β g : ℂ) * spinMat n g i j ∂su2HaarMeasure
  have hint : ∀ a b : Fin (n + 1), Integrable (fun g => (linkWeight β g : ℂ) * spinMat n g a b) su2HaarMeasure := fun a b =>
    ((Complex.continuous_ofReal.comp (continuous_linkWeight β)).mul (continuous_spinMat_entry n a b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm : ∀ h : CompactSU 2, spinMat n h * M = M * spinMat n h := fun h => by
    have hconj : spinMat n h * M * spinMat n h⁻¹ = M := by
      ext i j; simp only [Matrix.mul_apply, M, Matrix.of_apply]
      simp_rw [show ∀ a : Fin (n + 1), (∑ b, spinMat n h i b * ∫ g, (linkWeight β g : ℂ) * spinMat n g b a ∂su2HaarMeasure) * spinMat n h⁻¹ a j =
          ∫ g, (∑ b, spinMat n h i b * ((linkWeight β g : ℂ) * spinMat n g b a) * spinMat n h⁻¹ a j) ∂su2HaarMeasure from fun a => by
        rw [Finset.sum_mul, integral_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]; exact Finset.sum_congr rfl fun b _ => by rw [← integral_const_mul, ← integral_mul_const]]
      rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]
      simp_rw [show ∀ g : CompactSU 2, (∑ a, ∑ b, spinMat n h i b * ((linkWeight β g : ℂ) * spinMat n g b a) * spinMat n h⁻¹ a j) =
          (linkWeight β (h * (g * h⁻¹)) : ℂ) * spinMat n (h * (g * h⁻¹)) i j from fun g => by
        rw [← mul_assoc, linkWeight_conj, spinMat_mul, spinMat_mul]; simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring]
      rw [integral_mul_right_eq_self (μ := su2HaarMeasure) (fun g => (linkWeight β (h * g) : ℂ) * spinMat n (h * g) i j) h⁻¹,
          integral_mul_left_eq_self (μ := su2HaarMeasure) (fun g => (linkWeight β g : ℂ) * spinMat n g i j) h]
    calc spinMat n h * M = (spinMat n h * M) * (spinMat n h⁻¹ * spinMat n h) := by rw [← spinMat_mul, inv_mul_cancel, spinMat_one, Matrix.mul_one]
      _ = (spinMat n h * M * spinMat n h⁻¹) * spinMat n h := by simp only [Matrix.mul_assoc]
      _ = M * spinMat n h := by rw [hconj]
  have htr : M.trace = ((∫ g, linkWeight β g * (su2SpinGroupChar n g).re ∂su2HaarMeasure : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply]
    rw [← integral_finsetSum _ fun i _ => hint i i, show (fun g => ∑ i : Fin (n + 1), (linkWeight β g : ℂ) * spinMat n g i i) =
      fun g => ((linkWeight β g * (su2SpinGroupChar n g).re : ℝ) : ℂ) from funext fun g => by
        rw [← Finset.mul_sum, show (∑ i, spinMat n g i i) = (spinMat n g).trace from rfl, spinMat_trace, Complex.ofReal_mul, su2SpinGroupChar_eq_ofReal_re]]
    exact integral_ofReal
  change M = _; rw [su2Spin_schur M hcomm, htr]; congr 1; rw [linkEigenvalue]
  have hZ : linkPartition β ≠ 0 := (linkPartition_pos β).ne'
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hZ, hn1]
private lemma linkTransfer_spinMat_entry (n : ℕ) (β : ℝ) (U : CompactSU 2) (i j : Fin (n + 1)) :
    ∫ V, (linkKernel β U V : ℂ) * spinMat n V i j ∂su2HaarMeasure = (linkEigenvalue n β : ℂ) * spinMat n U i j := by
  rw [← integral_mul_right_eq_self (μ := su2HaarMeasure) (fun V => (linkKernel β U V : ℂ) * spinMat n V i j) U]
  have hint : ∀ k : Fin (n + 1), Integrable (fun g => ((linkWeight β g : ℂ) * spinMat n g i k) * spinMat n U k j) su2HaarMeasure := fun k =>
    (((Complex.continuous_ofReal.comp (continuous_linkWeight β)).mul (continuous_spinMat_entry n i k)).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun g : CompactSU 2 => (linkKernel β U (g * U) : ℂ) * spinMat n (g * U) i j) =
      fun g => ((linkPartition β : ℂ)⁻¹) * ∑ k : Fin (n + 1), ((linkWeight β g : ℂ) * spinMat n g i k) * spinMat n U k j from funext fun g => by
      rw [linkKernel, show U * (g * U)⁻¹ = g⁻¹ by group, linkWeight_inv, Complex.ofReal_div, div_eq_inv_mul, mul_assoc, spinMat_mul]
      congr 1; simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, integral_const_mul, integral_finsetSum _ fun k _ => hint k]
  simp_rw [integral_mul_const, show ∀ k : Fin (n + 1), ∫ g, (linkWeight β g : ℂ) * spinMat n g i k ∂su2HaarMeasure =
      if i = k then ((linkEigenvalue n β * linkPartition β : ℝ) : ℂ) else 0 from fun k => by
    simpa [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun (linkWeight_spinMat_integral n β) i) k,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.ofReal_mul]
  have hZ : (linkPartition β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (linkPartition_pos β).ne'; field_simp [hZ]
/-- Exact single-link character diagonalization on every spin-`n/2` character `su2SpinGroupChar n`. -/
theorem linkTransfer_char (n : ℕ) (β : ℝ) (U : CompactSU 2) :
    ∫ V, ((linkKernel β U V : ℂ) * su2SpinGroupChar n V) ∂su2HaarMeasure = (linkEigenvalue n β : ℂ) * su2SpinGroupChar n U := by
  have hint : ∀ i : Fin (n + 1), Integrable (fun V => (linkKernel β U V : ℂ) * spinMat n V i i) su2HaarMeasure := fun i =>
    ((Complex.continuous_ofReal.comp (continuous_linkKernel_right β U)).mul (continuous_spinMat_entry n i i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun V => (linkKernel β U V : ℂ) * su2SpinGroupChar n V) = fun V => ∑ i : Fin (n + 1), (linkKernel β U V : ℂ) * spinMat n V i i from
      funext fun V => by rw [← spinMat_trace, Matrix.trace, Finset.mul_sum]; rfl, integral_finsetSum _ fun i _ => hint i]
  simp_rw [linkTransfer_spinMat_entry, ← Finset.mul_sum]; rw [show (∑ i, spinMat n U i i) = (spinMat n U).trace from rfl, spinMat_trace]

/-! ### 4. Multi-Link `SU(2)^E` Transfer Operator, Volume-Uniform Contraction, and Gauge Invariance -/

/-- Time-slice configuration space, product Haar probability measure, transfer kernel, operator, and product characters. -/
abbrev Config (E : Type*) := E → CompactSU 2
def haarProd (E : Type*) [Fintype E] : Measure (Config E) := Measure.pi (fun _ : E => su2HaarMeasure)
instance haarProd_isProbability (E : Type*) [Fintype E] : IsProbabilityMeasure (haarProd E) := by unfold haarProd; infer_instance
def prodKernel {E : Type*} [Fintype E] (β : ℝ) (U V : Config E) : ℝ := ∏ e, linkKernel β (U e) (V e)
def transfer {E : Type*} [Fintype E] (β : ℝ) (f : Config E → ℂ) (U : Config E) : ℂ := ∫ V, (prodKernel β U V : ℂ) * f V ∂(haarProd E)
def prodChar {E : Type*} [Fintype E] (s : E → ℕ) (U : Config E) : ℂ := ∏ e, su2SpinGroupChar (s e) (U e)

/-- Exact product-character diagonalization on any finite link set `E`. -/
theorem transfer_prodChar {E : Type*} [Fintype E] (β : ℝ) (s : E → ℕ) :
    transfer β (prodChar s) = (∏ e, (linkEigenvalue (s e) β : ℂ)) • prodChar s := by
  ext U; simp only [transfer, prodKernel, prodChar, Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [haarProd, integral_fintype_prod_eq_prod (μ := fun _ : E => su2HaarMeasure)
    (fun e V => (linkKernel β (U e) V : ℂ) * su2SpinGroupChar (s e) V)]; simp_rw [linkTransfer_char]

/-- Volume-uniform contraction on every nonconstant product-character sector (`s ≠ 0`),
with contraction factor `max (linkEigenvalue 1 β) (linkEigenvalue 2 β) < 1` independent of `|E|`. -/
theorem prodEigenvalue_bounds {E : Type*} [Fintype E] [DecidableEq E] {β : ℝ} (hβ : 0 < β) {s : E → ℕ} (hs : s ≠ 0) :
    0 < (∏ e, linkEigenvalue (s e) β) ∧ (∏ e, linkEigenvalue (s e) β) ≤ max (linkEigenvalue 1 β) (linkEigenvalue 2 β) ∧
      max (linkEigenvalue 1 β) (linkEigenvalue 2 β) < 1 := by
  have hpos : ∀ e, 0 < linkEigenvalue (s e) β := fun e => linkEigenvalue_pos (s e) hβ
  have hle1 : ∀ e, linkEigenvalue (s e) β ≤ 1 := fun e => by
    cases hse : s e with
    | zero => simp [linkEigenvalue_zero]
    | succ m => have hb := linkEigenvalue_le_max_one_two (n := m + 1) (by omega) hβ; exact hb.2.1.trans hb.2.2.le
  have hex : ∃ e₀ : E, s e₀ ≠ 0 := by by_contra h; push Not at h; exact hs (funext h)
  obtain ⟨e₀, he₀⟩ := hex; have hb0 := linkEigenvalue_le_max_one_two (n := s e₀) (Nat.pos_of_ne_zero he₀) hβ
  refine ⟨Finset.prod_pos fun e _ => hpos e, ?_, hb0.2.2⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  nlinarith [hb0.1, hb0.2.1, Finset.prod_le_one (s := Finset.univ.erase e₀) (fun e _ => (hpos e).le) (fun e _ => hle1 e)]

/-- Residual 3D vertex gauge transformation `U e ↦ g (source e) * U e * (g (target e))⁻¹` and invariance predicate. -/
def gaugeAct {V E : Type*} (source target : E → V) (g : V → CompactSU 2) (U : Config E) : Config E :=
  fun e => g (source e) * U e * (g (target e))⁻¹
def GaugeInvariant {V E : Type*} (source target : E → V) (f : Config E → ℂ) : Prop := ∀ g U, f (gaugeAct source target g U) = f U
theorem prodKernel_gaugeAct {V E : Type*} [Fintype E] (source target : E → V) (β : ℝ) (g : V → CompactSU 2) (U W : Config E) :
    prodKernel β (gaugeAct source target g U) (gaugeAct source target g W) = prodKernel β U W :=
  Finset.prod_congr rfl fun e _ => linkKernel_biinv β _ _ (U e) (W e)
/-- The temporal transfer operator preserves gauge invariance on any finite graph `(V, E)`. -/
theorem transfer_gaugeInvariant {V E : Type*} [Fintype E] (source target : E → V)
    (β : ℝ) {f : Config E → ℂ} (hf : GaugeInvariant source target f) : GaugeInvariant source target (transfer β f) := by
  intro g U
  let e_meas : Config E ≃ᵐ Config E :=
    { toFun := gaugeAct source target g, invFun := gaugeAct source target (fun v => (g v)⁻¹)
      left_inv := fun W => funext fun e => by simp [gaugeAct, mul_assoc]
      right_inv := fun W => funext fun e => by simp [gaugeAct, mul_assoc]
      measurable_toFun := measurable_pi_lambda _ fun e => (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e)
      measurable_invFun := measurable_pi_lambda _ fun e => (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e) }
  have hmp : MeasurePreserving e_meas (haarProd E) (haarProd E) := measurePreserving_pi _ _ fun e =>
    (measurePreserving_mul_right su2HaarMeasure (g (target e))⁻¹).comp (measurePreserving_mul_left su2HaarMeasure (g (source e)))
  unfold transfer; rw [← hmp.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
    change (prodKernel β (gaugeAct source target g U) (gaugeAct source target g W) : ℂ) * f (gaugeAct source target g W) = (prodKernel β U W : ℂ) * f W
    rw [prodKernel_gaugeAct, hf g W])

/-! ### 5. Four-Link Square Wilson-Loop Benchmark -/

private lemma spinMat_one_eq_val (U : CompactSU 2) : spinMat 1 U = U.1 := by
  ext i j; rw [spinMat_apply_coeff, su2SpinBasis_val_eq,
    show MvPolynomial.X 0 ^ (1 - j.1) * MvPolynomial.X 1 ^ j.1 = (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) by fin_cases j <;> simp,
    polyAct, MvPolynomial.aeval_X, Fin.sum_univ_two, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
  fin_cases i <;> simp [h01, h01.symm]
private lemma linkTransfer_fund_entry (β : ℝ) (U : CompactSU 2) (i j : Fin 2) :
    ∫ V, (linkKernel β U V : ℂ) * V.1 i j ∂su2HaarMeasure = (linkEigenvalue 1 β : ℂ) * U.1 i j := by
  simpa [spinMat_one_eq_val] using linkTransfer_spinMat_entry 1 β U i j
private lemma linkTransfer_fund_inv_entry (β : ℝ) (U : CompactSU 2) (i j : Fin 2) :
    ∫ V, (linkKernel β U V : ℂ) * V⁻¹.1 i j ∂su2HaarMeasure = (linkEigenvalue 1 β : ℂ) * U⁻¹.1 i j := by
  have hconj := congrArg (starRingEnd ℂ) (linkTransfer_fund_entry β U j i); rw [← integral_conj] at hconj
  simpa [map_mul, Complex.conj_ofReal, show ∀ W : CompactSU 2, W⁻¹.1 i j = (starRingEnd ℂ) (W.1 j i) from fun _ => rfl] using hconj
private lemma integral_fund_entry_zero (i j : Fin 2) : ∫ g : CompactSU 2, g.1 i j ∂su2HaarMeasure = 0 := by
  have h := integral_mul_left_eq_self (μ := su2HaarMeasure) (fun g : CompactSU 2 => g.1 i j) su2NegOne
  simp_rw [show ∀ g : CompactSU 2, (su2NegOne * g).1 i j = -(g.1 i j) from fun g => by
    change ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * g.1) i j = -(g.1 i j); simp, integral_neg] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination -h)).resolve_left two_ne_zero
private abbrev Idx4 := Fin 2 × Fin 2 × Fin 2 × Fin 2
private lemma trace_prod4_idx (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B * C * D).trace = ∑ t : Idx4, A t.1 t.2.2.2 * B t.2.2.2 t.2.2.1 * C t.2.2.1 t.2.1 * D t.2.1 t.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]

private lemma loop4_mean_zero_and_transfer (β : ℝ) (φ : Fin 4 → CompactSU 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hcont : ∀ e i j, Continuous (fun x => φ e x i j)) (hzero0 : ∀ i j, ∫ x, φ 0 x i j ∂su2HaarMeasure = 0)
    (heig : ∀ e U i j, ∫ V, (linkKernel β U V : ℂ) * φ e V i j ∂su2HaarMeasure = (linkEigenvalue 1 β : ℂ) * φ e U i j) :
    let W : Config (Fin 4) → ℂ := fun U => (φ 0 (U 0) * φ 1 (U 1) * φ 2 (U 2) * φ 3 (U 3)).trace
    (∫ U, W U ∂(haarProd (Fin 4)) = 0) ∧ transfer β W = ((linkEigenvalue 1 β : ℂ) ^ 4) • W := by
  intro W
  let f0 (t : Idx4) : Fin 4 → CompactSU 2 → ℂ :=
    ![fun x => φ 0 x t.1 t.2.2.2, fun x => φ 1 x t.2.2.2 t.2.2.1, fun x => φ 2 x t.2.2.1 t.2.1, fun x => φ 3 x t.2.1 t.1]
  have hInt : ∀ g : Fin 4 → CompactSU 2 → ℂ, (∀ e, Continuous (g e)) →
      Integrable (fun V : Config (Fin 4) => g 0 (V 0) * g 1 (V 1) * g 2 (V 2) * g 3 (V 3)) (haarProd (Fin 4)) := fun g hg => by
    simpa [haarProd, Fin.prod_univ_four, mul_assoc] using Integrable.fintype_prod (μ := fun _ : Fin 4 => su2HaarMeasure) (f := g)
      fun e => (hg e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEval : ∀ g : Fin 4 → CompactSU 2 → ℂ,
      ∫ V : Config (Fin 4), (g 0 (V 0) * g 1 (V 1) * g 2 (V 2) * g 3 (V 3)) ∂(haarProd (Fin 4)) =
      (∫ x, g 0 x ∂su2HaarMeasure) * (∫ x, g 1 x ∂su2HaarMeasure) * (∫ x, g 2 x ∂su2HaarMeasure) * (∫ x, g 3 x ∂su2HaarMeasure) :=
    fun g => by simpa [haarProd, Fin.prod_univ_four, mul_assoc] using integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => su2HaarMeasure) g
  refine ⟨by simp_rw [W, trace_prod4_idx]
             change ∫ U, ∑ t : Idx4, f0 t 0 (U 0) * f0 t 1 (U 1) * f0 t 2 (U 2) * f0 t 3 (U 3) ∂(haarProd (Fin 4)) = 0
             rw [integral_finsetSum _ fun t _ => hInt (f0 t) fun e => by fin_cases e <;> exact hcont _ _ _]
             exact Finset.sum_eq_zero fun t _ => by simpa [f0, hzero0] using hEval (f0 t), funext fun U => ?_⟩
  simp only [transfer, Pi.smul_apply, smul_eq_mul, W, trace_prod4_idx, Finset.mul_sum]
  let fK (t : Idx4) : Fin 4 → CompactSU 2 → ℂ := fun e x => (linkKernel β (U e) x : ℂ) * f0 t e x
  change ∫ V, ∑ t : Idx4, (prodKernel β U V : ℂ) * (f0 t 0 (V 0) * f0 t 1 (V 1) * f0 t 2 (V 2) * f0 t 3 (V 3)) ∂(haarProd (Fin 4)) = _
  rw [show (fun V : Config (Fin 4) => ∑ t : Idx4, (prodKernel β U V : ℂ) * (f0 t 0 (V 0) * f0 t 1 (V 1) * f0 t 2 (V 2) * f0 t 3 (V 3))) =
        fun V => ∑ t : Idx4, fK t 0 (V 0) * fK t 1 (V 1) * fK t 2 (V 2) * fK t 3 (V 3) from funext fun V =>
          Finset.sum_congr rfl fun t _ => by simp only [fK, prodKernel, Fin.prod_univ_four, Complex.ofReal_mul]; ring,
    integral_finsetSum _ fun t _ => hInt (fK t) fun e =>
      (Complex.continuous_ofReal.comp (continuous_linkKernel_right β _)).mul (by fin_cases e <;> exact hcont _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hEval (fK t)]; simp only [fK, f0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heig]; ring

/-- Standard plaquette endpoints (`0→1`, `1→2`, `3→2`, `0→3`) and 4-link square Wilson loops. -/
def squareSource : Fin 4 → Fin 4 := ![0, 1, 3, 0]
def squareTarget : Fin 4 → Fin 4 := ![1, 2, 2, 3]
def squareWilsonLoop (U : Config (Fin 4)) : ℂ := (U 0 * U 1 * (U 2)⁻¹ * (U 3)⁻¹).1.trace
def cyclicSquareWilsonLoop (U : Config (Fin 4)) : ℂ := (U 0 * U 1 * U 2 * U 3).1.trace
/-- Square Wilson-loop benchmark: `squareWilsonLoop U = Tr(U₀ U₁ U₂⁻¹ U₃⁻¹)` is gauge-invariant
under plaquette vertex shifts, has Haar mean zero, and has transfer eigenvalue `(linkEigenvalue 1 β) ^ 4`. -/
theorem transfer_square_wilson_loop (β : ℝ) :
    GaugeInvariant squareSource squareTarget squareWilsonLoop ∧ (∫ U, squareWilsonLoop U ∂(haarProd (Fin 4)) = 0) ∧
      transfer β squareWilsonLoop = ((linkEigenvalue 1 β : ℂ) ^ 4) • squareWilsonLoop := by
  have hc0 : ∀ i j : Fin 2, Continuous (fun x : CompactSU 2 => x.1 i j) := fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨fun g U => ?_, loop4_mean_zero_and_transfer β ![fun x => x.1, fun x => x.1, fun x => x⁻¹.1, fun x => x⁻¹.1]
    (fun e i j => by fin_cases e <;> first | exact hc0 i j | exact (hc0 i j).comp continuous_inv) integral_fund_entry_zero
    (fun e U i j => by fin_cases e <;> first | exact linkTransfer_fund_entry β U i j | exact linkTransfer_fund_inv_entry β U i j)⟩
  unfold squareWilsonLoop
  rw [show gaugeAct squareSource squareTarget g U 0 * gaugeAct squareSource squareTarget g U 1 * (gaugeAct squareSource squareTarget g U 2)⁻¹ * (gaugeAct squareSource squareTarget g U 3)⁻¹ =
      g 0 * (U 0 * U 1 * (U 2)⁻¹ * (U 3)⁻¹) * (g 0)⁻¹ by simp only [gaugeAct, squareSource, squareTarget, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; group, su2_trace_conj]
/-- Cyclically oriented square Wilson-loop benchmark: `cyclicSquareWilsonLoop U = Tr(U₀ U₁ U₂ U₃)`
is gauge-invariant under `source = id`, `target = (· + 1)`, has Haar mean zero, and has transfer eigenvalue `(linkEigenvalue 1 β) ^ 4`. -/
theorem transfer_cyclic_square_wilson_loop (β : ℝ) :
    GaugeInvariant id (fun e : Fin 4 => e + 1) cyclicSquareWilsonLoop ∧ (∫ U, cyclicSquareWilsonLoop U ∂(haarProd (Fin 4)) = 0) ∧
      transfer β cyclicSquareWilsonLoop = ((linkEigenvalue 1 β : ℂ) ^ 4) • cyclicSquareWilsonLoop := by
  refine ⟨fun g U => ?_, loop4_mean_zero_and_transfer β (fun _ x => x.1) (fun _ i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
    integral_fund_entry_zero (fun _ U i j => linkTransfer_fund_entry β U i j)⟩
  unfold cyclicSquareWilsonLoop
  rw [show gaugeAct id (fun e : Fin 4 => e + 1) g U 0 * gaugeAct id (fun e : Fin 4 => e + 1) g U 1 * gaugeAct id (fun e : Fin 4 => e + 1) g U 2 * gaugeAct id (fun e : Fin 4 => e + 1) g U 3 =
      g 0 * (U 0 * U 1 * U 2 * U 3) * (g 0)⁻¹ by simp only [gaugeAct, id_eq, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]; group, su2_trace_conj]

end
end EverythingIsALie.LatticeGauge.SU2Temporal
