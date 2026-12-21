/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.BesselCoefficients

/-!
# Single-Plaquette `SU(2)` Character Expansion and Convolution Bridge

Builds on `LatticeSU2BesselCoefficients` to prove the normalized single-plaquette perturbation
decomposition, exact Peter–Weyl character series, and Haar-measure character convolution calculus
on compact `SU(2)`:

1. **Plaquette perturbation decomposition `w_β(U) = 1 + δ_β(U)`:** Haar normalization, mean-zero
   property, uniform bound `|δ_β(U)| ≤ 2(e^β - 1) ≤ e^{2β} - 1` with explicit strong-coupling
   threshold `β₀ = log(1 + ε) / 2`, and the exact Peter–Weyl character series
   `w_β(U) = 1 + ∑_{n ≥ 1} (n + 1) a_n(β) χ_n(U)` with absolute convergence.
2. **`SU(2)` Haar character convolution and 2-plaquette glue integration:** generalized convolution
   `∫ χ_m(A U) χ_n(U⁻¹ B) dμ(U) = (δ_{mn} / (n + 1)) χ_n(A B)`, single-link vanishing corollaries,
   the 2-plaquette perturbation glue identity
   `∫ δ_β(A U) δ_β(U⁻¹ B) dμ(U) = ∑_{n ≥ 1} (n + 1) a_n(β)² χ_n(A B)` with uniform bound
   `∑_{n ≥ 1} (n + 1)² a_n(β)²`, and exact `1 × 1` and `1 × 2` Wilson-loop benchmarks.
3. **Master summary theorem** `lattice_su2_character_expansion_master`.
-/

namespace EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal MeasureTheory
noncomputable section

/-! ### 3. Plaquette Perturbation Decomposition `w_β(U) = 1 + δ_β(U)` and Peter–Weyl Series -/

/-- Normalized single-plaquette Boltzmann weight `w_β(U) = exp((β/2) Re Tr U) / c_0(β)`. -/
def plaqWeight (β : ℝ) (U : CompactSU 2) : ℝ := linkWeight β U / plaqCharCoeff 0 β

/-- Mean-zero single-plaquette perturbation `δ_β(U) = w_β(U) - 1`. -/
def plaqPerturb (β : ℝ) (U : CompactSU 2) : ℝ := plaqWeight β U - 1

lemma continuous_plaqWeight (β : ℝ) : Continuous (plaqWeight β) := (continuous_linkWeight β).div_const _
lemma continuous_plaqPerturb (β : ℝ) : Continuous (plaqPerturb β) := (continuous_plaqWeight β).sub continuous_const

theorem integral_plaqWeight (β : ℝ) : ∫ U, plaqWeight β U ∂su2HaarMeasure = 1 := by
  unfold plaqWeight; rw [integral_div, plaqCharCoeff_zero]; exact div_self (linkPartition_pos β).ne'

theorem integral_plaqPerturb (β : ℝ) : ∫ U, plaqPerturb β U ∂su2HaarMeasure = 0 := by
  unfold plaqPerturb
  rw [integral_sub ((continuous_plaqWeight β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const 1), integral_plaqWeight, integral_const]; simp

private lemma linkWeight_bounds {β : ℝ} (hβ : 0 ≤ β) (U : CompactSU 2) :
    Real.exp (-β) ≤ linkWeight β U ∧ linkWeight β U ≤ Real.exp β := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  rw [← linkWeight_conj β U h, hh, linkWeight_torus]
  have hc := abs_le.mp (Real.abs_cos_le_one (Real.arccos (U.1 0 0).re))
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩

private lemma plaqCharCoeff_zero_le_exp {β : ℝ} (hβ : 0 ≤ β) : plaqCharCoeff 0 β ≤ Real.exp β := by
  rw [plaqCharCoeff_zero, linkPartition]
  calc ∫ g, linkWeight β g ∂su2HaarMeasure ≤ ∫ _g, Real.exp β ∂su2HaarMeasure :=
        integral_mono ((continuous_linkWeight β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun g => (linkWeight_bounds hβ g).2)
    _ = Real.exp β := by simp

/-- Sharp uniform pointwise bound `|δ_β(U)| ≤ 2(e^β - 1)` for all `β ≥ 0` and `U ∈ SU(2)`. -/
theorem abs_plaqPerturb_le_two_mul_exp_sub_one {β : ℝ} (hβ : 0 ≤ β) (U : CompactSU 2) :
    |plaqPerturb β U| ≤ 2 * (Real.exp β - 1) := by
  have hc0_ge := plaqCharCoeff_zero_ge_one β
  have hc0_pos : 0 < plaqCharCoeff 0 β := lt_of_lt_of_le zero_lt_one hc0_ge
  have hc0_le := plaqCharCoeff_zero_le_exp hβ; obtain ⟨hw_ge, hw_le⟩ := linkWeight_bounds hβ U
  have h1 : 1 - Real.exp (-β) ≤ Real.exp β - 1 := by
    have hprod : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp β - 1), Real.exp_pos β]
  rw [plaqPerturb, plaqWeight, show linkWeight β U / plaqCharCoeff 0 β - 1 =
      (linkWeight β U - plaqCharCoeff 0 β) / plaqCharCoeff 0 β by field_simp [hc0_pos.ne'], abs_div, abs_of_pos hc0_pos]
  exact (div_le_self (abs_nonneg _) hc0_ge).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Uniform pointwise bound `|δ_β(U)| ≤ e^{2β} - 1` for all `β ≥ 0` and `U ∈ SU(2)`. -/
theorem abs_plaqPerturb_le_exp_two_mul_sub_one {β : ℝ} (hβ : 0 ≤ β) (U : CompactSU 2) :
    |plaqPerturb β U| ≤ Real.exp (2 * β) - 1 :=
  (abs_plaqPerturb_le_two_mul_exp_sub_one hβ U).trans <| by
    rw [show 2 * β = β + β by ring, Real.exp_add]; nlinarith [sq_nonneg (Real.exp β - 1)]

/-- Explicit strong-coupling threshold `β₀ = log(1 + ε) / 2` guaranteeing `|δ_β(U)| < ε`. -/
theorem abs_plaqPerturb_lt_of_lt_threshold {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β < Real.log (1 + ε) / 2) (U : CompactSU 2) : |plaqPerturb β U| < ε := by
  have hexp : Real.exp (2 * β) < 1 + ε :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
  linarith [abs_plaqPerturb_le_exp_two_mul_sub_one hβ0 U]

/-- Exact Peter–Weyl character series `exp((β/2) Re Tr U) = ∑_{n=0}^∞ c_n(β) χ_n(U)`. -/
theorem hasSum_linkWeight_char (β : ℝ) (U : CompactSU 2) :
    HasSum (fun n : ℕ => plaqCharCoeff n β * su2CharOnGroup n U) (linkWeight β U) := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U; set θ := Real.arccos (U.1 0 0).re
  rw [← linkWeight_conj β U h, hh, linkWeight_torus]
  simp_rw [← su2CharOnGroup_conj _ U h, hh, su2CharOnGroup_torus]
  have hsum_abs : Summable (fun n : ℕ => plaqCharCoeff n β * su2SpinCharReal n θ) :=
    Summable.of_norm_bounded ((summable_sq_weight_abs_charRatio β).mul_right (plaqCharCoeff 0 β)) fun n => by
      rw [Real.norm_eq_abs, abs_mul]
      have hpos : 0 < ((n : ℝ) + 1) * plaqCharCoeff 0 β := mul_pos (by positivity) (plaqCharCoeff_zero_pos β)
      have hc0 : plaqCharCoeff 0 β ≠ 0 := (plaqCharCoeff_zero_pos β).ne'
      have hc : |plaqCharCoeff n β| = (((n : ℝ) + 1) * plaqCharCoeff 0 β) * |charRatio n β| := by
        rw [charRatio, abs_div, abs_of_pos hpos]; field_simp [hpos.ne', hc0]
      rw [hc]; calc (((n : ℝ) + 1) * plaqCharCoeff 0 β * |charRatio n β|) * |su2SpinCharReal n θ|
          ≤ (((n : ℝ) + 1) * plaqCharCoeff 0 β * |charRatio n β|) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (abs_su2SpinCharReal_le n θ) (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 * |charRatio n β| * plaqCharCoeff 0 β := by ring
  rw [hsum_abs.hasSum_iff_tendsto_nat, ← Filter.tendsto_add_atTop_iff_nat 2]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), plaqCharCoeff n β * su2SpinCharReal n θ =
      (∑ n ∈ Finset.range (N + 2), (if n = 0 then besselI 0 β else 2 * besselI n β * Real.cos ((n : ℝ) * θ))) -
      besselI (N + 2) β * su2SpinCharReal N θ - besselI (N + 3) β * su2SpinCharReal (N + 1) θ := by
    intro N; induction N with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true, one_ne_zero, ite_false,
        plaqCharCoeff_eq_besselI_sub]
      have h0 : su2SpinCharReal 0 θ = 1 := su2CharOnGroup_zero (su2Torus θ)
      have h1 : su2SpinCharReal 1 θ = 2 * Real.cos θ := by
        rw [← su2CharOnGroup_torus, su2CharOnGroup_one]
        have htr : (su2Torus θ).1.trace = Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
          simp [su2Torus, Matrix.trace, Fin.sum_univ_two]
        rw [htr, Complex.add_re, Complex.exp_ofReal_mul_I_re,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
      rw [h0, h1]; simp; ring
    | succ N ih =>
      rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (n := N + 2), if_neg (by omega : N + 2 ≠ 0), plaqCharCoeff_eq_besselI_sub (N + 2)]
      linear_combination besselI (N + 2) β * su2SpinCharReal_add_two_sub N θ
  simp_rw [hpart]
  have hmain := (Filter.tendsto_add_atTop_iff_nat 2).mpr (hasSum_exp_cos_bessel β θ).tendsto_sum_nat
  have hrem : ∀ k : ℕ, Filter.Tendsto (fun N : ℕ => besselI (N + k + 2) β * su2SpinCharReal (N + k) θ)
      Filter.atTop (nhds 0) := fun k => by
    have hts : Summable (fun N : ℕ => (|β| / 2) ^ (N + k + 2) / ((N + k + 1).factorial : ℝ) * Real.exp (β ^ 2 / 4)) :=
      (((hasSum_real_exp (|β| / 2)).summable.mul_left (|β| / 2)).mul_right (Real.exp (β ^ 2 / 4))).comp_injective
        (i := fun N : ℕ => N + k + 1) (fun _ _ h => by dsimp at h; omega) |>.congr fun N => by
          dsimp only [Function.comp_apply]
          rw [show N + k + 2 = (N + k + 1) + 1 by omega, pow_succ]; ring
    refine squeeze_zero_norm (fun N => ?_) hts.tendsto_atTop_zero
    rw [Real.norm_eq_abs, abs_mul]
    have hfac : ((N + k + 2).factorial : ℝ) = ((N + k + 2 : ℕ) : ℝ) * ((N + k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : |su2SpinCharReal (N + k) θ| ≤ ((N + k + 2 : ℕ) : ℝ) := by
      have hle := abs_su2SpinCharReal_le (N + k) θ; push_cast at hle ⊢; linarith
    exact (mul_le_mul (abs_besselI_le (N + k + 2) β) h2 (abs_nonneg _) (by positivity)).trans_eq <| by
      rw [hfac]; have hn : ((N + k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnf : ((N + k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hn, hnf]
  simpa using (hmain.sub (hrem 0)).sub (hrem 1)

/-- Exact normalized Peter–Weyl character series `w_β(U) = ∑_{n=0}^∞ (n + 1) a_n(β) χ_n(U)`. -/
theorem hasSum_plaqWeight_char (β : ℝ) (U : CompactSU 2) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * charRatio n β * su2CharOnGroup n U) (plaqWeight β U) :=
  ((hasSum_linkWeight_char β U).div_const (plaqCharCoeff 0 β)).congr_fun fun n => by
    have hc0 := (plaqCharCoeff_zero_pos β).ne'; have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [charRatio]; field_simp [hc0, hn1]

/-- Exact Peter–Weyl character series `δ_β(U) = ∑_{n=0}^∞ (n + 2) a_{n+1}(β) χ_{n+1}(U)`. -/
theorem hasSum_plaqPerturb_char (β : ℝ) (U : CompactSU 2) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β * su2CharOnGroup (n + 1) U)
      (plaqPerturb β U) := by
  simpa [Finset.sum_range_one, charRatio_zero, su2CharOnGroup_zero, plaqPerturb] using
    (hasSum_nat_add_iff' 1).mpr (hasSum_plaqWeight_char β U)

theorem plaqWeight_eq_one_add_tsum (β : ℝ) (U : CompactSU 2) :
    plaqWeight β U = 1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β * su2CharOnGroup (n + 1) U := by
  rw [(hasSum_plaqPerturb_char β U).tsum_eq, plaqPerturb]; ring

/-! ### 4. Character Convolution, Two-Plaquette Glue Step, and `1 × 1` / `1 × 2` Wilson Loops -/

private lemma integral_linkWeight_mul_char_right (β : ℝ) (n : ℕ) (C : CompactSU 2) :
    ∫ U, linkWeight β U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure =
      plaqCharCoeff n β / ((n : ℝ) + 1) * su2CharOnGroup n C := by
  have hC : ∫ U, (linkWeight β (C * U⁻¹) : ℂ) * su2SpinGroupChar n U ∂su2HaarMeasure =
      ((plaqCharCoeff n β / ((n : ℝ) + 1) : ℝ) : ℂ) * su2SpinGroupChar n C := by
    have hZ : (linkPartition β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (linkPartition_pos β).ne'
    have hmul := congrArg ((linkPartition β : ℂ) * ·) (linkTransfer_char n β C)
    rw [← integral_const_mul] at hmul
    have hlhs : (fun V => (linkPartition β : ℂ) * ((linkKernel β C V : ℂ) * su2SpinGroupChar n V)) =
        fun V => (linkWeight β (C * V⁻¹) : ℂ) * su2SpinGroupChar n V := funext fun V => by
      simp only [linkKernel, Complex.ofReal_div]; field_simp [hZ]
    have hrhs : (linkPartition β : ℂ) * ((linkEigenvalue n β : ℂ) * su2SpinGroupChar n C) =
        ((plaqCharCoeff n β / ((n : ℝ) + 1) : ℝ) : ℂ) * su2SpinGroupChar n C := by
      rw [← charRatio_eq_linkEigenvalue, charRatio, plaqCharCoeff_zero]
      have hn1 : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
      push_cast; field_simp [hZ, hn1]
    rwa [hlhs, hrhs] at hmul
  have hR : ∫ U, linkWeight β (C * U⁻¹) * su2CharOnGroup n U ∂su2HaarMeasure =
      plaqCharCoeff n β / ((n : ℝ) + 1) * su2CharOnGroup n C := by
    apply Complex.ofReal_injective
    rw [← integral_ofReal_su2, Complex.ofReal_mul, su2CharOnGroup_coe]
    simpa [← su2CharOnGroup_coe, Complex.ofReal_mul] using hC
  rw [← hR, ← integral_mul_right_eq_self (μ := su2HaarMeasure)
      (fun U => linkWeight β (C * U⁻¹) * su2CharOnGroup n U) C,
    ← integral_su2_inv (fun U => linkWeight β (C * (U * C)⁻¹) * su2CharOnGroup n (U * C))
      (((continuous_linkWeight β).comp (continuous_const.mul (continuous_id.mul continuous_const).inv)).mul
        ((continuous_su2CharOnGroup n).comp (continuous_id.mul continuous_const)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; rw [show C * (U⁻¹ * C)⁻¹ = U by group]

/-- **Generalized `SU(2)` Haar character convolution identity:**
`∫_{SU(2)} χ_m(A U) χ_n(U⁻¹ B) dμ(U) = (δ_{mn} / (n + 1)) χ_n(A B)` for all `m, n : ℕ`, `A, B ∈ SU(2)`. -/
theorem integral_su2CharOnGroup_conv (m n : ℕ) (A B : CompactSU 2) :
    ∫ U, su2CharOnGroup m (A * U) * su2CharOnGroup n (U⁻¹ * B) ∂su2HaarMeasure =
      if m = n then su2CharOnGroup n (A * B) / ((n : ℝ) + 1) else 0 := by
  have hshift : ∫ U, su2CharOnGroup m (A * U) * su2CharOnGroup n (U⁻¹ * B) ∂su2HaarMeasure =
      ∫ U, su2CharOnGroup m U * su2CharOnGroup n (U⁻¹ * (A * B)) ∂su2HaarMeasure := by
    rw [← integral_mul_left_eq_self (μ := su2HaarMeasure)
      (fun U => su2CharOnGroup m (A * U) * su2CharOnGroup n (U⁻¹ * B)) A⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [show A * (A⁻¹ * U) = U by group, show (A⁻¹ * U)⁻¹ * B = U⁻¹ * (A * B) by group]
  rw [hshift]; set C := A * B
  let f : ℕ → ℝ := fun k => (∫ U, su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure) -
    (if k = n then su2CharOnGroup n C / ((n : ℝ) + 1) else 0)
  suffices hzero : ∀ k : ℕ, f k = 0 by simpa [f, sub_eq_zero] using hzero m
  have hf_bound : ∀ k : ℕ, |f k| ≤ ((k : ℝ) + 2) * ((n : ℝ) + 1) := fun k => by
    have h1 : |∫ U, su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure| ≤ ((k : ℝ) + 1) * ((n : ℝ) + 1) := by
      calc |∫ U, su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure|
          = ‖∫ U, su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ U, ‖su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C)‖ ∂su2HaarMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ _U, ((k : ℝ) + 1) * ((n : ℝ) + 1) ∂su2HaarMeasure :=
            integral_mono (((continuous_su2CharOnGroup k).mul ((continuous_su2CharOnGroup n).comp
              (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
              (integrable_const _) fun U => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (abs_su2CharOnGroup_le k U) (abs_su2CharOnGroup_le n _) (abs_nonneg _) (by positivity)
        _ = ((k : ℝ) + 1) * ((n : ℝ) + 1) := by simp
    have h2 : |if k = n then su2CharOnGroup n C / ((n : ℝ) + 1) else 0| ≤ 1 := by
      split_ifs; · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
                   exact (div_le_one (by positivity)).mpr (abs_su2CharOnGroup_le n C)
      · norm_num
    nlinarith [abs_sub (∫ U, su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C) ∂su2HaarMeasure)
      (if k = n then su2CharOnGroup n C / ((n : ℝ) + 1) else 0), Nat.cast_nonneg (α := ℝ) n]
  have hsum_zero : ∀ β : ℝ, 0 < β → HasSum (fun k : ℕ => plaqCharCoeff k β * f k) 0 := fun β _ => by
    let F : ℕ → CompactSU 2 → ℝ := fun k U => plaqCharCoeff k β * su2CharOnGroup k U * su2CharOnGroup n (U⁻¹ * C)
    have hF_int : ∀ k, Integrable (F k) su2HaarMeasure := fun k =>
      ((continuous_const.mul (continuous_su2CharOnGroup k)).mul
        ((continuous_su2CharOnGroup n).comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => by
        calc ∫ U, ‖F k U‖ ∂su2HaarMeasure
            ≤ ∫ _U, (((k : ℝ) + 1) ^ 2 * |charRatio k β|) * (plaqCharCoeff 0 β * ((n : ℝ) + 1)) ∂su2HaarMeasure :=
              integral_mono (hF_int k).norm (integrable_const _) fun U => by
                simp only [F, Real.norm_eq_abs, abs_mul]
                have hpos : 0 < ((k : ℝ) + 1) * plaqCharCoeff 0 β := mul_pos (by positivity) (plaqCharCoeff_zero_pos β)
                have hc0 : plaqCharCoeff 0 β ≠ 0 := (plaqCharCoeff_zero_pos β).ne'
                have hc : |plaqCharCoeff k β| = (((k : ℝ) + 1) * plaqCharCoeff 0 β) * |charRatio k β| := by
                  rw [charRatio, abs_div, abs_of_pos hpos]; field_simp [hpos.ne', hc0]
                rw [hc]
                calc (((k : ℝ) + 1) * plaqCharCoeff 0 β * |charRatio k β|) * |su2CharOnGroup k U| * |su2CharOnGroup n (U⁻¹ * C)|
                    = (((k : ℝ) + 1) * plaqCharCoeff 0 β * |charRatio k β|) * (|su2CharOnGroup k U| * |su2CharOnGroup n (U⁻¹ * C)|) := by ring
                  _ ≤ (((k : ℝ) + 1) * plaqCharCoeff 0 β * |charRatio k β|) * (((k : ℝ) + 1) * ((n : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul (abs_su2CharOnGroup_le k U) (abs_su2CharOnGroup_le n _)
                        (abs_nonneg _) (by positivity)) (by positivity)
                  _ = (((k : ℝ) + 1) ^ 2 * |charRatio k β|) * (plaqCharCoeff 0 β * ((n : ℝ) + 1)) := by ring
          _ = (((k : ℝ) + 1) ^ 2 * |charRatio k β|) * (plaqCharCoeff 0 β * ((n : ℝ) + 1)) := by simp)
        ((summable_sq_weight_abs_charRatio β).mul_right _)
    rw [show (∫ U, ∑' k : ℕ, F k U ∂su2HaarMeasure) = plaqCharCoeff n β / ((n : ℝ) + 1) * su2CharOnGroup n C by
      rw [← integral_linkWeight_mul_char_right β n C]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
        ((hasSum_linkWeight_char β U).mul_right (su2CharOnGroup n (U⁻¹ * C))).tsum_eq)] at hhi
    have hite : HasSum (fun k : ℕ => plaqCharCoeff k β * (if k = n then su2CharOnGroup n C / ((n : ℝ) + 1) else 0))
        (plaqCharCoeff n β / ((n : ℝ) + 1) * su2CharOnGroup n C) :=
      (hasSum_ite_eq n _).congr_fun fun k => by
        by_cases hkn : k = n
        · subst hkn; simp; ring
        · simp [hkn]
    simpa [f, mul_sub] using (hhi.congr_fun fun k => by simp only [F, mul_assoc, integral_const_mul]).sub hite
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hbeta : ∀ β : ℝ, 0 < β → β ≤ 1 → |f k| ≤ β * (3 * Real.exp 1 * ((n : ℝ) + 1)) := fun β hβ0 hβ1 => by
      have htail := (hasSum_nat_add_iff' (k + 1)).mpr (hsum_zero β hβ0)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi), mul_zero]),
        zero_add, zero_sub] at htail
      have hck_pos := plaqCharCoeff_pos k hβ0; have hck_ge := plaqCharCoeff_ge_leading k hβ0
      have hgeom : HasSum (fun j : ℕ => (β / 2) * (3 * Real.exp 1 * ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j)
          (β * (3 * Real.exp 1 * ((n : ℝ) + 1))) := by
        have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          ((β / 2) * (3 * Real.exp 1 * ((n : ℝ) + 1)))
        have hval : ((β / 2) * (3 * Real.exp 1 * ((n : ℝ) + 1))) * (1 - 1 / 2 : ℝ)⁻¹ =
            β * (3 * Real.exp 1 * ((n : ℝ) + 1)) := by norm_num; ring
        rwa [hval] at hg
      have hterm_le : ∀ j : ℕ, |plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1))| / plaqCharCoeff k β ≤
          (β / 2) * (3 * Real.exp 1 * ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j := fun j => by
        have hc_le := abs_plaqCharCoeff_le (j + (k + 1)) β; rw [abs_of_pos hβ0] at hc_le
        have hfac_ge : (k.factorial : ℝ) * ((j + (k + 1) : ℕ) : ℝ) ≤ ((j + (k + 1)).factorial : ℝ) := by
          have h1 : k.factorial ≤ (j + k).factorial := Nat.factorial_le (by omega)
          have h2 : (j + (k + 1)).factorial = (j + (k + 1)) * (j + k).factorial := by
            rw [show j + (k + 1) = (j + k) + 1 by omega, Nat.factorial_succ]
          exact_mod_cast (by rw [h2, mul_comm]; exact Nat.mul_le_mul_left _ h1)
        have hpow_le : (β / 2) ^ (j + (k + 1)) ≤ (β / 2) ^ k * (β / 2) * (1 / 2 : ℝ) ^ j := by
          rw [show j + (k + 1) = k + 1 + j by omega, pow_add, pow_succ]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
        have h3 : (((j + (k + 1) : ℕ) : ℝ) + 2) ≤ 3 * ((j + (k + 1) : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + (k + 1))
          linarith
        have hfkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hjkpos : (0 : ℝ) < ((j + (k + 1) : ℕ) : ℝ) := by positivity
        rw [abs_mul]
        calc |plaqCharCoeff (j + (k + 1)) β| * |f (j + (k + 1))| / plaqCharCoeff k β
            ≤ (((β / 2) ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ) * Real.exp 1) *
                ((((j + (k + 1) : ℕ) : ℝ) + 2) * ((n : ℝ) + 1))) / ((β / 2) ^ k / (k.factorial : ℝ)) :=
              div_le_div₀ (by positivity) (mul_le_mul (hc_le.trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))) (hf_bound _) (abs_nonneg _) (by positivity))
                (by positivity) hck_ge
          _ ≤ (((β / 2) ^ k * (β / 2) * (1 / 2 : ℝ) ^ j) / ((k.factorial : ℝ) * ((j + (k + 1) : ℕ) : ℝ)) *
                Real.exp 1 * (3 * ((j + (k + 1) : ℕ) : ℝ) * ((n : ℝ) + 1))) / ((β / 2) ^ k / (k.factorial : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
                (div_le_div₀ (by positivity) hpow_le (mul_pos hfkpos hjkpos) hfac_ge) (Real.exp_pos 1).le)
                (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity) (by positivity)) (by positivity)
          _ = (β / 2) * (3 * Real.exp 1 * ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j := by
              have hbk : (β / 2) ^ k ≠ 0 := pow_ne_zero k (by positivity); field_simp [hbk, hfkpos.ne', hjkpos.ne']
      have htail_div : HasSum (fun j : ℕ => plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1)) / plaqCharCoeff k β) (-f k) := by
        simpa [neg_div, mul_div_cancel_left₀ _ hck_pos.ne'] using htail.div_const (plaqCharCoeff k β)
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hgeom.summable
      have hnorm_eq : Summable (fun j : ℕ => ‖plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1)) / plaqCharCoeff k β‖) :=
        hnorm_sum.congr fun j => (by rw [Real.norm_eq_abs, abs_div, abs_of_pos hck_pos] :
          ‖plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1)) / plaqCharCoeff k β‖ =
          |plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1))| / plaqCharCoeff k β).symm
      calc |f k| = ‖∑' j : ℕ, plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1)) / plaqCharCoeff k β‖ := by
            rw [Real.norm_eq_abs, htail_div.tsum_eq, abs_neg]
        _ ≤ ∑' j : ℕ, ‖plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1)) / plaqCharCoeff k β‖ :=
            norm_tsum_le_tsum_norm hnorm_eq
        _ = ∑' j : ℕ, |plaqCharCoeff (j + (k + 1)) β * f (j + (k + 1))| / plaqCharCoeff k β :=
            tsum_congr fun j => by rw [Real.norm_eq_abs, abs_div, abs_of_pos hck_pos]
        _ ≤ β * (3 * Real.exp 1 * ((n : ℝ) + 1)) := (hnorm_sum.tsum_le_tsum hterm_le hgeom.summable).trans_eq hgeom.tsum_eq
    by_contra hne; have hpos := abs_pos.mpr hne; set M := 3 * Real.exp 1 * ((n : ℝ) + 1); have hM : 0 < M := by positivity
    set β := min 1 (|f k| / (2 * M))
    have hle := hbeta β (lt_min zero_lt_one (by positivity)) (min_le_left _ _)
    have hβM : β * M ≤ |f k| / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
    linarith

theorem integral_su2CharOnGroup_mul_left (n : ℕ) (A : CompactSU 2) :
    ∫ U, su2CharOnGroup n (A * U) ∂su2HaarMeasure = if n = 0 then 1 else 0 := by
  simpa [su2CharOnGroup_zero] using integral_su2CharOnGroup_conv n 0 A 1

theorem integral_plaqPerturb_mul_left (β : ℝ) (A : CompactSU 2) :
    ∫ U, plaqPerturb β (A * U) ∂su2HaarMeasure = 0 := by
  rw [integral_mul_left_eq_self (μ := su2HaarMeasure) (plaqPerturb β) A, integral_plaqPerturb]

/-- Contraction of a plaquette perturbation against a non-trivial character:
`∫ δ_β(A U) χ_{n+1}(U⁻¹ B) dμ(U) = a_{n+1}(β) χ_{n+1}(A B)`. -/
theorem integral_plaqPerturb_mul_char (β : ℝ) (n : ℕ) (A B : CompactSU 2) :
    ∫ U, plaqPerturb β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B) ∂su2HaarMeasure =
      charRatio (n + 1) β * su2CharOnGroup (n + 1) (A * B) := by
  have hi1 : Integrable (fun U => plaqWeight β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B)) su2HaarMeasure :=
    (((continuous_plaqWeight β).comp (continuous_const.mul continuous_id)).mul
      ((continuous_su2CharOnGroup (n + 1)).comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U => su2CharOnGroup (n + 1) (U⁻¹ * B)) su2HaarMeasure :=
    ((continuous_su2CharOnGroup (n + 1)).comp (continuous_inv.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun U => plaqPerturb β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B)) =
      fun U => plaqWeight β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B) - su2CharOnGroup (n + 1) (U⁻¹ * B) from
      funext fun U => by simp [plaqPerturb, sub_mul], integral_sub hi1 hi2]
  have h1 : ∫ U, su2CharOnGroup (n + 1) (U⁻¹ * B) ∂su2HaarMeasure = 0 := by
    rw [integral_su2_inv (fun U => su2CharOnGroup (n + 1) (U * B))
        ((continuous_su2CharOnGroup (n + 1)).comp (continuous_id.mul continuous_const)),
      integral_mul_right_eq_self (μ := su2HaarMeasure) (su2CharOnGroup (n + 1)) B]
    simpa [one_mul] using integral_su2CharOnGroup_mul_left (n + 1) 1
  have h2 : ∫ U, plaqWeight β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B) ∂su2HaarMeasure =
      charRatio (n + 1) β * su2CharOnGroup (n + 1) (A * B) := by
    rw [← integral_mul_left_eq_self (μ := su2HaarMeasure)
      (fun U => plaqWeight β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B)) A⁻¹]
    simp_rw [show ∀ U, plaqWeight β (A * (A⁻¹ * U)) * su2CharOnGroup (n + 1) ((A⁻¹ * U)⁻¹ * B) =
        (plaqCharCoeff 0 β)⁻¹ * (linkWeight β U * su2CharOnGroup (n + 1) (U⁻¹ * (A * B))) from fun U => by
      rw [show A * (A⁻¹ * U) = U by group, show (A⁻¹ * U)⁻¹ * B = U⁻¹ * (A * B) by group, plaqWeight]; ring,
      integral_const_mul, integral_linkWeight_mul_char_right]
    simp only [charRatio]
    have hc0 : plaqCharCoeff 0 β ≠ 0 := (plaqCharCoeff_zero_pos β).ne'
    have hn : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hc0, hn]
  rw [h1, h2, sub_zero]

/-- **Two-plaquette perturbation glue identity:**
`∫_{SU(2)} δ_β(A U) δ_β(U⁻¹ B) dμ(U) = ∑_{n ≥ 1} (n + 1) a_n(β)² χ_n(A B)`. -/
theorem hasSum_integral_plaqPerturb_glue (β : ℝ) (A B : CompactSU 2) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B))
      (∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure) := by
  let F : ℕ → CompactSU 2 → ℝ := fun n U =>
    plaqPerturb β (A * U) * ((((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β * su2CharOnGroup (n + 1) (U⁻¹ * B))
  have hF_int : ∀ n, Integrable (F n) su2HaarMeasure := fun n =>
    (((continuous_plaqPerturb β).comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul ((continuous_su2CharOnGroup (n + 1)).comp (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_plaqPerturb β).continuousOn
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (Set.mem_univ _))
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ U, ‖F n U‖ ∂su2HaarMeasure
          ≤ ∫ _U, M * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * |charRatio (n + 1) β|) ∂su2HaarMeasure :=
            integral_mono (hF_int n).norm (integrable_const _) fun U => by
              simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)]
              have h1 : |plaqPerturb β (A * U)| ≤ M := by simpa [Real.norm_eq_abs] using hM (A * U) (Set.mem_univ _)
              exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le (n + 1) _) (by positivity))
                (by positivity) hMnn).trans_eq (by ring)
        _ = M * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * |charRatio (n + 1) β|) := by simp)
      (((summable_sq_weight_abs_charRatio β).comp_injective Nat.succ_injective).mul_left M)
  rw [show (∫ U, ∑' n : ℕ, F n U ∂su2HaarMeasure) = ∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure from
    integral_congr_ae (Filter.Eventually.of_forall fun U => ((hasSum_plaqPerturb_char β (U⁻¹ * B)).mul_left _).tsum_eq)] at hhi
  refine hhi.congr_fun fun n => ?_
  rw [show F n = fun U => ((((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β) *
      (plaqPerturb β (A * U) * su2CharOnGroup (n + 1) (U⁻¹ * B)) from funext fun U => by simp only [F]; ring,
    integral_const_mul, integral_plaqPerturb_mul_char]; ring

lemma summable_sq_weight_charRatio_sq (β : ℝ) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ 2) := by
  have h1 := (summable_sq_weight_abs_charRatio β).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (h1.mul_right (Real.exp (β ^ 2 / 4) * Real.exp (|β| / 2)))
  have hb : |charRatio (n + 1) β| ≤ Real.exp (β ^ 2 / 4) * Real.exp (|β| / 2) := by
    have hge := (hasSum_real_exp (|β| / 2)).summable.le_tsum (n + 1) (fun _ _ => by positivity)
    rw [(hasSum_real_exp (|β| / 2)).tsum_eq] at hge
    have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hpow := (div_le_div_of_nonneg_left (a := (|β| / 2) ^ (n + 1)) (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac).trans hge
    exact (abs_charRatio_le (n + 1) β).trans (by nlinarith [Real.exp_pos (β ^ 2 / 4)])
  calc (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ 2
      = ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * |charRatio (n + 1) β|) * |charRatio (n + 1) β| := by
        rw [← sq_abs (charRatio (n + 1) β)]; ring
    _ ≤ ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * |charRatio (n + 1) β|) * (Real.exp (β ^ 2 / 4) * Real.exp (|β| / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)

/-- Uniform bound `|∫ δ_β(A U) δ_β(U⁻¹ B) dμ(U)| ≤ ∑_{n ≥ 1} (n + 1)² a_n(β)²`. -/
theorem abs_integral_plaqPerturb_glue_le (β : ℝ) (A B : CompactSU 2) :
    |∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure| ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ 2 := by
  have hterm : ∀ n : ℕ, |(((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B)| ≤
      (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ 2 := fun n => by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1), abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le (n + 1) (A * B)) (by positivity)).trans_eq (by ring)
  have hnorm : Summable (fun n : ℕ => ‖(((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hterm n)
      (summable_sq_weight_charRatio_sq β)
  rw [← (hasSum_integral_plaqPerturb_glue β A B).tsum_eq]
  have h1 : |∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B)| ≤
      ∑' n : ℕ, |(((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B)| := by
    rw [← Real.norm_eq_abs]; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  exact h1.trans ((hnorm.congr fun _ => Real.norm_eq_abs _).tsum_le_tsum hterm (summable_sq_weight_charRatio_sq β))

/-! ### 5. Sanity Checks: Exact `1 × 1` and `1 × 2` Glued-Plaquette Wilson Loops -/

/-- Exact `1 × 1` single-plaquette spin-`n/2` normalized Wilson loop `⟨χ_n / (n + 1)⟩ = a_n(β)`. -/
theorem wilsonLoop_1x1_char (β : ℝ) (n : ℕ) :
    (1 / ((n : ℝ) + 1)) * ∫ U, su2CharOnGroup n U * plaqWeight β U ∂su2HaarMeasure = charRatio n β := by
  simp_rw [plaqWeight, mul_div_assoc', mul_comm (su2CharOnGroup n _), integral_div]
  change (1 / ((n : ℝ) + 1)) * (plaqCharCoeff n β / plaqCharCoeff 0 β) = _
  rw [charRatio]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc0 : plaqCharCoeff 0 β ≠ 0 := (plaqCharCoeff_zero_pos β).ne'
  field_simp [hn, hc0]

/-- Exact `1 × 1` fundamental Wilson loop expectation `⟨(1/2) Re Tr U⟩ = a_1(β)`. -/
theorem wilsonLoop_1x1_fund (β : ℝ) :
    ∫ U, ((U.1.trace).re / 2) * plaqWeight β U ∂su2HaarMeasure = charRatio 1 β := by
  have h := wilsonLoop_1x1_char β 1; simp_rw [su2CharOnGroup_one] at h
  rw [← h, ← integral_const_mul]; congr 1; funext U; norm_num; ring

/-- Effective 2-plaquette glued Boltzmann weight `w_β^{(2)}(A, B) = ∫ w_β(A U) w_β(U⁻¹ B) dμ(U)`. -/
def gluedPlaqWeight (β : ℝ) (A B : CompactSU 2) : ℝ :=
  ∫ U, plaqWeight β (A * U) * plaqWeight β (U⁻¹ * B) ∂su2HaarMeasure

/-- Exact decomposition `w_β^{(2)}(A, B) = 1 + ∫ δ_β(A U) δ_β(U⁻¹ B) dμ(U)`. -/
theorem gluedPlaqWeight_eq_one_add_glue (β : ℝ) (A B : CompactSU 2) :
    gluedPlaqWeight β A B = 1 + ∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure := by
  unfold gluedPlaqWeight
  have hi1 : Integrable (fun U => plaqPerturb β (A * U)) su2HaarMeasure :=
    ((continuous_plaqPerturb β).comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U => plaqPerturb β (U⁻¹ * B)) su2HaarMeasure :=
    ((continuous_plaqPerturb β).comp (continuous_inv.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi12 : Integrable (fun U => plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B)) su2HaarMeasure :=
    (((continuous_plaqPerturb β).comp (continuous_const.mul continuous_id)).mul
      ((continuous_plaqPerturb β).comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0B : ∫ U, plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure = 0 := by
    rw [integral_su2_inv (fun U => plaqPerturb β (U * B))
      ((continuous_plaqPerturb β).comp (continuous_id.mul continuous_const)),
      integral_mul_right_eq_self (μ := su2HaarMeasure) (plaqPerturb β) B, integral_plaqPerturb]
  rw [show (fun U => plaqWeight β (A * U) * plaqWeight β (U⁻¹ * B)) =
      fun U => (1 + plaqPerturb β (A * U)) + (plaqPerturb β (U⁻¹ * B) + plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B)) from
      funext fun U => by simp only [plaqPerturb]; ring,
    integral_add (f := fun U => 1 + plaqPerturb β (A * U))
      (g := fun U => plaqPerturb β (U⁻¹ * B) + plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B))
      ((integrable_const 1).add hi1) (hi2.add hi12),
    integral_add (f := fun _ => (1 : ℝ)) (g := fun U => plaqPerturb β (A * U)) (integrable_const 1) hi1,
    integral_add (f := fun U => plaqPerturb β (U⁻¹ * B)) (g := fun U => plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B)) hi2 hi12,
    integral_const, integral_plaqPerturb_mul_left, h0B]; simp

/-- Exact `1 × 2` glued-plaquette spin-`n/2` normalized Wilson loop `⟨χ_n(A B) / (n + 1)⟩_{1×2} = a_n(β)²`. -/
theorem wilsonLoop_1x2_char (β : ℝ) (n : ℕ) (A : CompactSU 2) :
    (1 / ((n : ℝ) + 1)) * ∫ B, su2CharOnGroup n (A * B) * gluedPlaqWeight β A B ∂su2HaarMeasure =
      (charRatio n β) ^ 2 := by
  let G : ℕ → CompactSU 2 → ℝ := fun k B =>
    (((k : ℝ) + 1) * (charRatio k β) ^ 2) * (su2CharOnGroup n (A * B) * su2CharOnGroup k (A * B))
  have hG_int : ∀ k, Integrable (G k) su2HaarMeasure := fun k =>
    (continuous_const.mul (((continuous_su2CharOnGroup n).comp (continuous_const.mul continuous_id)).mul
      ((continuous_su2CharOnGroup k).comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdom : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2 * (charRatio k β) ^ 2) * ((n : ℝ) + 1)) := by
    have hshift : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (charRatio k β) ^ 2) :=
      (summable_nat_add_iff 1).mp (by simpa using summable_sq_weight_charRatio_sq β)
    exact hshift.mul_right _
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => by
      calc ∫ B, ‖G k B‖ ∂su2HaarMeasure
          ≤ ∫ _B, (((k : ℝ) + 1) ^ 2 * (charRatio k β) ^ 2) * ((n : ℝ) + 1) ∂su2HaarMeasure :=
            integral_mono (hG_int k).norm (integrable_const _) fun B => by
              simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
                abs_of_nonneg (sq_nonneg (charRatio k β))]
              exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_su2CharOnGroup_le n _) (abs_su2CharOnGroup_le k _)
                (abs_nonneg _) (by positivity)) (by positivity)).trans_eq (by ring)
        _ = (((k : ℝ) + 1) ^ 2 * (charRatio k β) ^ 2) * ((n : ℝ) + 1) := by simp) hdom
  have hglue_full : ∀ B : CompactSU 2, HasSum (fun k : ℕ => ((k : ℝ) + 1) * (charRatio k β) ^ 2 * su2CharOnGroup k (A * B))
      (gluedPlaqWeight β A B) := fun B => by
    rw [gluedPlaqWeight_eq_one_add_glue, ← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, charRatio_zero, su2CharOnGroup_zero] using hasSum_integral_plaqPerturb_glue β A B
  rw [show (∫ B, ∑' k : ℕ, G k B ∂su2HaarMeasure) = ∫ B, su2CharOnGroup n (A * B) * gluedPlaqWeight β A B ∂su2HaarMeasure from
    integral_congr_ae (Filter.Eventually.of_forall fun B =>
      ((hglue_full B).mul_left (su2CharOnGroup n (A * B)) |>.congr_fun fun k => by simp only [G]; ring).tsum_eq)] at hhi
  have heval : ∀ k : ℕ, (if k = n then ((n : ℝ) + 1) * (charRatio n β) ^ 2 else 0) = ∫ B, G k B ∂su2HaarMeasure := fun k => by
    symm; simp only [G, integral_const_mul,
      integral_mul_left_eq_self (μ := su2HaarMeasure) (fun B => su2CharOnGroup n B * su2CharOnGroup k B) A,
      integral_su2CharOnGroup_mul]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  have hval : ∫ B, su2CharOnGroup n (A * B) * gluedPlaqWeight β A B ∂su2HaarMeasure = ((n : ℝ) + 1) * (charRatio n β) ^ 2 :=
    (hhi.congr_fun heval).unique (hasSum_ite_eq n _)
  rw [hval]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

/-- Exact `1 × 2` fundamental glued-plaquette Wilson loop `⟨(1/2) Re Tr(A B)⟩_{1×2} = a_1(β)²`. -/
theorem wilsonLoop_1x2_fund (β : ℝ) (A : CompactSU 2) :
    ∫ B, (((A * B).1.trace).re / 2) * gluedPlaqWeight β A B ∂su2HaarMeasure = (charRatio 1 β) ^ 2 := by
  have h := wilsonLoop_1x2_char β 1 A; simp_rw [su2CharOnGroup_one] at h
  rw [← h, ← integral_const_mul]; congr 1; funext B; norm_num; ring

/-! ### 6. Master Summary Theorem -/

/-- Master summary of the single-plaquette `SU(2)` character expansion, uniform strong-coupling
bounds, Peter–Weyl series, Haar character convolution, two-plaquette glue integration, and
`1 × 1` / `1 × 2` Wilson-loop benchmarks. -/
theorem lattice_su2_character_expansion_master :
    (∀ β : ℝ, 0 < plaqCharCoeff 0 β ∧ 1 ≤ plaqCharCoeff 0 β) ∧
    (∀ (n : ℕ) (β : ℝ), 0 < β → 0 < plaqCharCoeff n β ∧ 0 < charRatio n β) ∧
    (∀ (n : ℕ) (β : ℝ), |charRatio n β| ≤ (|β| / 2) ^ n / ((n + 1).factorial : ℝ) * Real.exp (β ^ 2 / 4)) ∧
    (∀ β : ℝ, 0 < β → Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * charRatio n β) ∧
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β ≤ Real.exp (β ^ 2 / 4) * (Real.exp (β / 2) - 1)) ∧
    (∀ β : ℝ, ∫ U, plaqWeight β U ∂su2HaarMeasure = 1 ∧ ∫ U, plaqPerturb β U ∂su2HaarMeasure = 0) ∧
    (∀ β : ℝ, 0 ≤ β → ∀ U : CompactSU 2, |plaqPerturb β U| ≤ Real.exp (2 * β) - 1) ∧
    (∀ (β : ℝ) (U : CompactSU 2),
      HasSum (fun n : ℕ => ((n : ℝ) + 1) * charRatio n β * su2CharOnGroup n U) (plaqWeight β U) ∧
      plaqWeight β U = 1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β * su2CharOnGroup (n + 1) U) ∧
    (∀ (m n : ℕ) (A B : CompactSU 2),
      ∫ U, su2CharOnGroup m (A * U) * su2CharOnGroup n (U⁻¹ * B) ∂su2HaarMeasure =
        if m = n then su2CharOnGroup n (A * B) / ((n : ℝ) + 1) else 0) ∧
    (∀ (β : ℝ) (A B : CompactSU 2),
      HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ 2 * su2CharOnGroup (n + 1) (A * B))
        (∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure) ∧
      |∫ U, plaqPerturb β (A * U) * plaqPerturb β (U⁻¹ * B) ∂su2HaarMeasure| ≤
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ 2) ∧
    (∀ (β : ℝ) (A : CompactSU 2),
      (∫ U, ((U.1.trace).re / 2) * plaqWeight β U ∂su2HaarMeasure = charRatio 1 β) ∧
      (∫ B, (((A * B).1.trace).re / 2) * gluedPlaqWeight β A B ∂su2HaarMeasure = (charRatio 1 β) ^ 2)) :=
  ⟨fun β => ⟨plaqCharCoeff_zero_pos β, plaqCharCoeff_zero_ge_one β⟩,
    fun n _ hβ => ⟨plaqCharCoeff_pos n hβ, charRatio_pos n hβ⟩, abs_charRatio_le,
    fun _ hβ => ⟨summable_sq_weight_charRatio hβ, tsum_weight_charRatio_le hβ⟩,
    fun β => ⟨integral_plaqWeight β, integral_plaqPerturb β⟩,
    fun _ hβ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ,
    fun β U => ⟨hasSum_plaqWeight_char β U, plaqWeight_eq_one_add_tsum β U⟩,
    integral_su2CharOnGroup_conv,
    fun β A B => ⟨hasSum_integral_plaqPerturb_glue β A B, abs_integral_plaqPerturb_glue_le β A B⟩,
    fun β A => ⟨wilsonLoop_1x1_fund β, wilsonLoop_1x2_fund β A⟩⟩

end
end EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
