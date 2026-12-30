/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauLadderPDE
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Continuum Chiral Magnetic PDE Zero-Mode Classification on `T²`

Proves the complete continuum classification of `C¹` scalar magnetic-quasiperiodic solutions of
`(∂₀ + σ i ∂₁ + 2π σ Q x₀) f = 0` (`σ = ±1`, `Q ∈ ℤ \ {0}`) on the unit torus `T²`:
- `eq_zero_of_fourier_x1_eq_zero`: `T¹`-Fourier uniqueness via `AddCircle 1`;
- `magnetic_chiral_pde_classification`: for `σ Q < 0` (wrong chirality), `f ≡ 0` everywhere;
  for `σ Q > 0` (matching chirality), `f` is a unique linear combination of the `|Q|` lowest
  Landau-level modes `landauZeroMode Q j`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-- Magnetic `T²`-quasiperiodicity of a 2-component spinor in constant-curvature flux sector `Q`:
`1`-periodic in `x₁` and `fluxTransitionCocycle Q (x 1)`-twisted in `x₀`. -/
def IsMagneticQuasiperiodic (Q : ℤ) (Ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) : Prop :=
  (∀ x : Fin 2 → ℝ, Ψ (x + eBasis2D 1) = Ψ x) ∧
  (∀ x : Fin 2 → ℝ, Ψ (x + eBasis2D 0) = fluxTransitionCocycle (Q : ℝ) (x 1) • Ψ x)

/-- Scalar magnetic `T²`-quasiperiodicity in flux sector `Q`. -/
def IsScalarMagneticQuasiperiodic (Q : ℤ) (f : (Fin 2 → ℝ) → ℂ) : Prop :=
  (∀ x : Fin 2 → ℝ, f (x + eBasis2D 1) = f x) ∧
  (∀ x : Fin 2 → ℝ, f (x + eBasis2D 0) = fluxTransitionCocycle (Q : ℝ) (x 1) * f x)

/-! ### 1. Fourier Uniqueness on `T¹` & `x₁`-Fourier Coefficient of `landauZeroMode` -/

/-- If `g : ℝ → ℂ` is continuous, `1`-periodic, and all integer Fourier coefficients vanish, then
`g ≡ 0` everywhere on `ℝ`. -/
theorem eq_zero_of_fourier_x1_eq_zero {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1)
    (hzero : ∀ m : ℤ, ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t = 0) :
    ∀ t : ℝ, g t = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨hg_per.lift, continuous_coinduced_dom.mpr hg_cont⟩
  have hfc : ∀ m : ℤ, fourierCoeff G m = 0 := fun m => by
    rw [fourierCoeff_eq_intervalIntegral G m 0, zero_add, div_one, one_smul]
    have hrew : (fun t : ℝ => fourier (-m) (t : AddCircle (1 : ℝ)) • G (t : AddCircle (1 : ℝ))) =
        fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t := funext fun t => by
      simp only [G, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul, fourier_coe_apply]
      congr 2; push_cast; ring
    rw [hrew]; exact hzero m
  have hsum : Summable (fourierCoeff G) := by
    rw [show fourierCoeff G = fun _ => 0 from funext hfc]; exact summable_zero
  intro t
  have hs := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (1 : ℝ))
  have hs0 : HasSum (fun i : ℤ => fourierCoeff G i • fourier i (t : AddCircle (1 : ℝ))) 0 := by
    simp only [hfc, zero_smul]; exact hasSum_zero
  have hGt : G (t : AddCircle (1 : ℝ)) = 0 := hs.unique hs0
  simp only [G, ContinuousMap.coe_mk, Function.Periodic.lift_coe] at hGt; exact hGt

private lemma integral_cexp_int_freq_idx (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp c = 1 := by
      dsimp [c]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

private lemma continuous_landauZeroTerm_x1 (Q : ℤ) (j : Fin Q.natAbs) (n : ℤ) (x₀ : ℝ) :
    Continuous (fun t : ℝ => landauZeroTerm Q j n ![x₀, t]) := by
  unfold landauZeroTerm; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

/-- Exact `x₁`-Fourier coefficient of `landauZeroMode Q j ![x₀, ·]`. -/
private lemma fourier_x1_landauZeroMode {Q : ℤ} (hQ : Q ≠ 0) (j : Fin Q.natAbs) (m : ℤ) (x₀ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroMode Q j ![x₀, t]) =
    if m % (Q.natAbs : ℤ) = (-(if 0 < Q then (1 : ℤ) else -1) * (j.1 : ℤ)) % (Q.natAbs : ℤ) then
      ((Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ - (m : ℝ) / (Q : ℝ)) ^ 2) : ℝ) : ℂ)
    else 0 := by
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hQ_ne : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hsum_norm : Summable (fun n : ℤ => ‖landauZeroTerm Q j n ![x₀, 0]‖) :=
    (summable_landauZeroTerm hQ j ![x₀, 0]).norm
  have hrew_int : (∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroMode Q j ![x₀, t]) =
      ∑' n : ℤ, ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t] := by
    have hmul_sum : ∀ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroMode Q j ![x₀, t] =
        ∑' n : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t] := fun t => by
      unfold landauZeroMode; rw [← tsum_mul_left]
    simp_rw [hmul_sum, intervalIntegral.integral_of_le zero_le_one]
    refine integral_tsum (fun n => ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_landauZeroTerm_x1 Q j n x₀)).aestronglyMeasurable) ?_
    have hpt : ∀ n : ℤ, (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t]‖ₑ) =
        ENNReal.ofReal ‖landauZeroTerm Q j n ![x₀, 0]‖ := fun n => by
      have hc : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t]‖ₑ =
          ENNReal.ofReal ‖landauZeroTerm Q j n ![x₀, 0]‖ := fun t => by
        rw [← ofReal_norm, norm_mul,
          show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
            ((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_landauZeroTerm, norm_landauZeroTerm]; rfl
      simp_rw [hc, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  rw [hrew_int]
  let s_int : ℤ := if 0 < Q then 1 else -1
  have hs_mul : s_int * (Q.natAbs : ℤ) = Q := by dsimp [s_int]; split_ifs <;> omega
  have hs_sq : s_int * s_int = 1 := by dsimp [s_int]; split_ifs <;> norm_num
  have hterm : ∀ n : ℤ,
      (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t]) =
      if m = -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ)) then
        ((Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) : ℝ) : ℂ)
      else 0 := fun n => by
    let freq : ℤ := -m - s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ))
    have hrew : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroTerm Q j n ![x₀, t]) =
        fun t : ℝ => ((Real.exp (-Real.pi * (Q.natAbs : ℝ) * (x₀ + (n : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ)) ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (freq : ℂ) * (t : ℂ)) := funext fun t => by
      unfold landauZeroTerm; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp only [freq, s_int, fluxSign]
      split_ifs <;> simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg,
        Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] <;> ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cexp_int_freq_idx freq]
    have hiff : freq = 0 ↔ m = -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ)) := by
      dsimp [freq]; constructor <;> intro h <;> linarith
    by_cases h : m = -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ))
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  simp_rw [hterm]
  by_cases hmod : m % (Q.natAbs : ℤ) = (-s_int * (j.1 : ℤ)) % (Q.natAbs : ℤ)
  · rw [if_pos hmod]
    have hdvd : ((Q.natAbs : ℤ)) ∣ (m + s_int * (j.1 : ℤ)) := by
      have h1 : (m + s_int * (j.1 : ℤ)) % (Q.natAbs : ℤ) = 0 := by
        rw [Int.add_emod, hmod, ← Int.add_emod]; simp
      exact Int.dvd_of_emod_eq_zero h1
    obtain ⟨r, hr⟩ := hdvd
    let n₀ : ℤ := -s_int * r
    have hn₀ : m = -s_int * ((Q.natAbs : ℤ) * n₀ + (j.1 : ℤ)) := by
      have h1 : -s_int * ((Q.natAbs : ℤ) * (-s_int * r)) = (Q.natAbs : ℤ) * r := by
        calc _ = (s_int * s_int) * ((Q.natAbs : ℤ) * r) := by ring
          _ = (Q.natAbs : ℤ) * r := by rw [hs_sq, one_mul]
      dsimp [n₀]; linarith
    have huniq : ∀ n : ℤ, n ≠ n₀ → ¬ (m = -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ))) := fun n hne h => by
      have h1 : -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ)) = -s_int * ((Q.natAbs : ℤ) * n₀ + (j.1 : ℤ)) :=
        h.symm.trans hn₀
      have hsne : -s_int ≠ 0 := by dsimp [s_int]; split_ifs <;> norm_num
      have h2 := mul_left_cancel₀ hsne h1
      have h3 : (Q.natAbs : ℤ) * n = (Q.natAbs : ℤ) * n₀ := by linarith
      exact hne (mul_left_cancel₀ (by exact_mod_cast Int.natAbs_ne_zero.mpr hQ) h3)
    rw [tsum_eq_single n₀ (fun n hne => if_neg (huniq n hne)), if_pos hn₀]
    congr 3
    have hm_real : (m : ℝ) = -(fluxSign Q) * ((Q.natAbs : ℝ) * (n₀ : ℝ) + (j.1 : ℝ)) := by
      have hcast := congrArg (Int.cast (R := ℝ)) hn₀
      have hsf : (s_int : ℝ) = fluxSign Q := by dsimp [s_int, fluxSign]; split_ifs <;> norm_num
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, hsf] at hcast
      exact hcast
    have hq_eq : (Q : ℝ) = fluxSign Q * (Q.natAbs : ℝ) := (fluxSign_mul_natAbs Q).symm
    have hdiv : -(m : ℝ) / (Q : ℝ) = (n₀ : ℝ) + (j.1 : ℝ) / (Q.natAbs : ℝ) := by
      rw [hm_real, hq_eq]
      have hfs_ne : fluxSign Q ≠ 0 := by unfold fluxSign; split_ifs <;> norm_num
      field_simp [hfs_ne, hq.ne']
    rw [neg_div] at hdiv; congr 1; linarith [hdiv]
  · rw [if_neg hmod]
    refine (tsum_congr fun n => if_neg fun h => hmod ?_).trans tsum_zero
    rw [h, show -s_int * ((Q.natAbs : ℤ) * n + (j.1 : ℤ)) = -s_int * (j.1 : ℤ) + (Q.natAbs : ℤ) * (-s_int * n) by ring,
      Int.add_mul_emod_self_left]

/-! ### 2. Magnetic Chiral PDE Classification via 1D `x₁`-Fourier ODEs -/

/-- **Exact Scalar Magnetic Chiral PDE Classification on `T²`:**
for any `Q ≠ 0`, `σ ∈ {+1, -1}`, and any `C¹` scalar magnetic-quasiperiodic function
`f : (Fin 2 → ℝ) → ℂ` solving `(∂₀ + σ i ∂₁ + 2π σ Q x₀) f = 0` on `ℝ²`:
1. If `σ * (Q : ℝ) < 0` (wrong chirality), then `f x = 0` for ALL `x ∈ ℝ²`;
2. If `σ * (Q : ℝ) > 0` (matching chirality), then there exist **unique** coefficients
   `c : Fin |Q| → ℂ` such that `f x = ∑ j : Fin |Q|, c j * landauZeroMode Q j x` for ALL `x ∈ ℝ²`. -/
theorem magnetic_chiral_pde_classification {Q : ℤ} (hQ : Q ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : (Fin 2 → ℝ) → ℂ} (hf_c1 : ContDiff ℝ 1 f) (hf_mag : IsScalarMagneticQuasiperiodic Q f)
    (hpde : ∀ x : Fin 2 → ℝ,
      pderiv2D 0 f x + (σ : ℂ) * Complex.I * pderiv2D 1 f x +
        ((2 * Real.pi * σ * (Q : ℝ) * x 0 : ℝ) : ℂ) * f x = 0) :
    (σ * (Q : ℝ) < 0 → ∀ x : Fin 2 → ℝ, f x = 0) ∧
    (0 < σ * (Q : ℝ) → ∃! c : Fin Q.natAbs → ℂ, ∀ x : Fin 2 → ℝ,
      f x = ∑ j : Fin Q.natAbs, c j * landauZeroMode Q j x) := by
  have hQ_ne : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hq : (0 : ℝ) < (Q.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hQ)
  have hf_cont : Continuous f := hf_c1.continuous
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x => (hf_c1.differentiable one_ne_zero).differentiableAt
  let c : ℤ → ℝ → ℂ := fun m x₀ =>
    ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * f ![x₀, t]
  -- Step 1: Differentiate `c m` under the interval integral sign
  have hc_deriv0 : ∀ (m : ℤ) (x₀ : ℝ), HasDerivAt (c m)
      (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * pderiv2D 0 f ![x₀, t]) x₀ := fun m x₀ => by
    let F : ℝ → ℝ → ℂ := fun s t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * f ![s, t]
    let F' : ℝ → ℝ → ℂ := fun s t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * pderiv2D 0 f ![s, t]
    have hpd0_cont : Continuous (fun p : ℝ × ℝ => pderiv2D 0 f ![p.1, p.2]) := by
      have hfd_cont : Continuous (fderiv ℝ f) := hf_c1.continuous_fderiv one_ne_zero
      have hmk : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      exact (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 0)).continuous.comp (hfd_cont.comp hmk)
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hpd0_cont.continuousOn
    have hF_deriv : ∀ (s t : ℝ), HasDerivAt (fun u => F u t) (F' s t) s := fun s t => by
      have hmk : HasDerivAt (fun u : ℝ => (![u, t] : Fin 2 → ℝ)) (eBasis2D 0) s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [eBasis2D] using hasDerivAt_id' s
        · simpa [eBasis2D] using hasDerivAt_const s t
      have hcomp : HasDerivAt (fun u : ℝ => f ![u, t]) (pderiv2D 0 f ![s, t]) s :=
        (hf_diff ![s, t]).hasFDerivAt.comp_hasDerivAt s hmk
      simpa [F, F'] using hcomp.const_mul (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := (0 : ℝ)) (b := 1)
      (s := Metric.ball x₀ 1) (F := F) (F' := F') (bound := fun _ => M)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun s => ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))).aestronglyMeasurable)
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))).intervalIntegrable 0 1)
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hpd0_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t ht s hs => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hs_mem : s ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
          have := Metric.mem_ball.mp hs; rw [Real.dist_eq, abs_lt] at this; exact ⟨by linarith, by linarith⟩
        dsimp [F']; rw [norm_mul,
          show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
            ((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hM (s, t) ⟨hs_mem, ⟨ht.1.le, ht.2⟩⟩)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t _ s _ => hF_deriv s t)
    exact hdom.2
  -- Step 2: Integration by parts in `x₁` using `f ![x₀, 1] = f ![x₀, 0]`
  have h_ibp : ∀ (m : ℤ) (x₀ : ℝ),
      (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * pderiv2D 1 f ![x₀, t]) =
      (2 * Real.pi * Complex.I * (m : ℂ)) * c m x₀ := fun m x₀ => by
    let e_m : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => e_m u * f ![x₀, u])
          ((-2 * Real.pi * Complex.I * (m : ℂ)) * e_m t * f ![x₀, t] + e_m t * pderiv2D 1 f ![x₀, t]) t := fun t _ => by
      have he : HasDerivAt e_m ((-2 * Real.pi * Complex.I * (m : ℂ)) * e_m t) t := by
        have h1 : HasDerivAt (fun u : ℝ => (-2 * Real.pi * Complex.I * (m : ℂ)) * (u : ℂ))
            (-2 * Real.pi * Complex.I * (m : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * Real.pi * Complex.I * (m : ℂ))
        simpa [e_m, mul_comm] using h1.cexp
      have hf1 : HasDerivAt (fun u : ℝ => f ![x₀, u]) (pderiv2D 1 f ![x₀, t]) t := by
        have hmk : HasDerivAt (fun u : ℝ => (![x₀, u] : Fin 2 → ℝ)) (eBasis2D 1) t := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · simpa [eBasis2D] using hasDerivAt_const t x₀
          · simpa [eBasis2D] using hasDerivAt_id' t
        exact (hf_diff ![x₀, t]).hasFDerivAt.comp_hasDerivAt t hmk
      exact he.mul hf1
    have hpd1_cont : Continuous (fun t : ℝ => pderiv2D 1 f ![x₀, t]) :=
      (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).continuous.comp
        ((hf_c1.continuous_fderiv one_ne_zero).comp
          (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    have he_cont : Continuous e_m := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hf_t_cont : Continuous (fun t : ℝ => f ![x₀, t]) :=
      hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])
    have hint1 : IntervalIntegrable (fun t => (-2 * Real.pi * Complex.I * (m : ℂ)) * e_m t * f ![x₀, t]) volume 0 1 :=
      ((continuous_const.mul he_cont).mul hf_t_cont).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t => e_m t * pderiv2D 1 f ![x₀, t]) volume 0 1 :=
      (he_cont.mul hpd1_cont).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    have hper1 : (![x₀, (1 : ℝ)] : Fin 2 → ℝ) = ![x₀, 0] + eBasis2D 1 := by ext i; fin_cases i <;> simp [eBasis2D]
    have hbdry : e_m 1 * f ![x₀, 1] - e_m 0 * f ![x₀, 0] = 0 := by
      rw [hper1, hf_mag.1]
      have he1 : e_m 1 = 1 := by
        dsimp [e_m]; rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (1 : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-m)
      have he0 : e_m 0 = 1 := by simp [e_m]
      rw [he1, he0, one_mul, sub_self]
    rw [hbdry, intervalIntegral.integral_add hint1 hint2] at hftc
    have hpull : (∫ t in (0 : ℝ)..1, (-2 * Real.pi * Complex.I * (m : ℂ)) * e_m t * f ![x₀, t]) =
        (-2 * Real.pi * Complex.I * (m : ℂ)) * c m x₀ := by
      rw [show (fun t => (-2 * Real.pi * Complex.I * (m : ℂ)) * e_m t * f ![x₀, t]) =
        fun t => (-2 * Real.pi * Complex.I * (m : ℂ)) * (e_m t * f ![x₀, t]) from funext fun _ => mul_assoc _ _ _]
      exact intervalIntegral.integral_const_mul _ _
    rw [hpull] at hftc; linear_combination hftc
  -- Step 3: Exact first-order ODE and explicit Gaussian solution for `c m`
  have hc_ode : ∀ (m : ℤ) (x₀ : ℝ),
      HasDerivAt (c m) (((2 * Real.pi * σ * ((m : ℝ) - (Q : ℝ) * x₀) : ℝ) : ℂ) * c m x₀) x₀ := fun m x₀ => by
    have h1 := hc_deriv0 m x₀
    have hsub : ∀ t : ℝ, pderiv2D 0 f ![x₀, t] =
        -((σ : ℂ) * Complex.I * pderiv2D 1 f ![x₀, t]) -
          ((2 * Real.pi * σ * (Q : ℝ) * x₀ : ℝ) : ℂ) * f ![x₀, t] := fun t => by
      have h := hpde ![x₀, t]; simp only [Matrix.cons_val_zero] at h; linear_combination h
    have hpd1_cont : Continuous (fun t : ℝ => pderiv2D 1 f ![x₀, t]) :=
      (ContinuousLinearMap.apply ℝ ℂ (eBasis2D 1)).continuous.comp
        ((hf_c1.continuous_fderiv one_ne_zero).comp
          (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    have he_cont : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hf_t_cont : Continuous (fun t : ℝ => f ![x₀, t]) :=
      hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])
    have heval : (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * pderiv2D 0 f ![x₀, t]) =
        ((2 * Real.pi * σ * ((m : ℝ) - (Q : ℝ) * x₀) : ℝ) : ℂ) * c m x₀ := by
      simp_rw [hsub, mul_sub, mul_neg]
      have hi1 : IntervalIntegrable (fun t => -(Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
          ((σ : ℂ) * Complex.I * pderiv2D 1 f ![x₀, t]))) volume 0 1 :=
        (he_cont.mul (continuous_const.mul hpd1_cont)).neg.intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
          (((2 * Real.pi * σ * (Q : ℝ) * x₀ : ℝ) : ℂ) * f ![x₀, t])) volume 0 1 :=
        (he_cont.mul (continuous_const.mul hf_t_cont)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg]
      have hA : (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
          ((σ : ℂ) * Complex.I * pderiv2D 1 f ![x₀, t])) =
          (σ : ℂ) * Complex.I * ((2 * Real.pi * Complex.I * (m : ℂ)) * c m x₀) := by
        rw [← h_ibp m x₀, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by ring
      have hB : (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
          (((2 * Real.pi * σ * (Q : ℝ) * x₀ : ℝ) : ℂ) * f ![x₀, t])) =
          ((2 * Real.pi * σ * (Q : ℝ) * x₀ : ℝ) : ℂ) * c m x₀ := by
        dsimp [c]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hA, hB]; push_cast
      linear_combination -(2 * (Real.pi : ℂ) * (σ : ℂ) * (m : ℂ) * c m x₀) * Complex.I_mul_I
    rwa [heval] at h1
  let a : ℤ → ℂ := fun m =>
    Complex.exp (((Real.pi * σ * (Q : ℝ) * ((0 : ℝ) - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)) * c m 0
  have hc_formula : ∀ (m : ℤ) (x₀ : ℝ),
      c m x₀ = a m * ((Real.exp (-Real.pi * σ * (Q : ℝ) * (x₀ - (m : ℝ) / (Q : ℝ)) ^ 2) : ℝ) : ℂ) := fun m x₀ => by
    let h : ℝ → ℂ := fun s => Complex.exp (((Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)) * c m s
    have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s => by
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (((Real.pi * σ * (Q : ℝ) * (u - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)))
          ((((2 * Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (((Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ))) s := by
        have h1 : HasDerivAt (fun u : ℝ => Real.pi * σ * (Q : ℝ) * (u - (m : ℝ) / (Q : ℝ)) ^ 2)
            (2 * Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ))) s := by
          have hb : HasDerivAt (fun u : ℝ => u - (m : ℝ) / (Q : ℝ)) 1 s := (hasDerivAt_id' s).sub_const _
          have hp := (hb.pow 2).const_mul (Real.pi * σ * (Q : ℝ))
          exact hp.congr_deriv (by simp only [Nat.add_one_sub_one, pow_one, mul_one]; ring)
        have h2 : HasDerivAt (fun u : ℝ => ((Real.pi * σ * (Q : ℝ) * (u - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ))
            (((2 * Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) : ℝ) : ℂ)) s := h1.ofReal_comp
        exact h2.cexp.congr_deriv (mul_comm _ _)
      have hprod := hexp.mul (hc_ode m s)
      refine hprod.congr_deriv ?_
      have hcancel : 2 * Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) +
          2 * Real.pi * σ * ((m : ℝ) - (Q : ℝ) * s) = 0 := by field_simp [hQ_ne]; ring
      have hcancelC : ((2 * Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) : ℝ) : ℂ) +
          ((2 * Real.pi * σ * ((m : ℝ) - (Q : ℝ) * s) : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_add, hcancel, Complex.ofReal_zero]
      linear_combination (Complex.exp (((Real.pi * σ * (Q : ℝ) * (s - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)) * c m s) * hcancelC
    have hconst : h x₀ = h 0 := is_const_of_deriv_eq_zero (fun s => (hh_deriv s).differentiableAt)
      (fun s => (hh_deriv s).deriv) x₀ 0
    have hmul := congrArg (· * Complex.exp (((-Real.pi * σ * (Q : ℝ) * (x₀ - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ))) hconst
    dsimp only [h] at hmul
    rw [mul_right_comm, ← Complex.exp_add,
      show (((Real.pi * σ * (Q : ℝ) * (x₀ - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)) +
          (((-Real.pi * σ * (Q : ℝ) * (x₀ - (m : ℝ) / (Q : ℝ)) ^ 2 : ℝ) : ℂ)) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul] at hmul
    simpa only [a, Complex.ofReal_exp] using hmul
  -- Step 4: Magnetic `x₀`-shift periodicity `a (m + k * Q) = a m`
  have ha_shift : ∀ m : ℤ, a m = a (m - Q) := fun m => by
    have hsh : c m 1 = c (m - Q) 0 := by
      dsimp only [c]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hx : (![(1 : ℝ), t] : Fin 2 → ℝ) = ![(0 : ℝ), t] + eBasis2D 0 := by ext i; fin_cases i <;> simp [eBasis2D]
      rw [hx, hf_mag.2, fluxTransitionCocycle]; simp only [Matrix.cons_val_one]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have h1 := hc_formula m 1
    have h2 := hc_formula (m - Q) 0
    rw [hsh] at h1
    have heq_arg : (1 : ℝ) - (m : ℝ) / (Q : ℝ) = (0 : ℝ) - ((m - Q : ℤ) : ℝ) / (Q : ℝ) := by
      push_cast; field_simp [hQ_ne]; ring
    rw [heq_arg] at h1
    have hexp_ne : (((Real.exp (-Real.pi * σ * (Q : ℝ) * ((0 : ℝ) - ((m - Q : ℤ) : ℝ) / (Q : ℝ)) ^ 2) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact mul_right_cancel₀ hexp_ne (h1.symm.trans h2)
  have ha_periodic : ∀ (m k : ℤ), a (m + k * Q) = a m := fun m k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 := ha_shift (m + ((n : ℤ) + 1) * Q)
      rw [show m + ((n : ℤ) + 1) * Q - Q = m + (n : ℤ) * Q by ring] at h1
      exact h1.trans ih
    | pred n ih =>
      have h1 := ha_shift (m - (n : ℤ) * Q)
      rw [show m - (n : ℤ) * Q - Q = m + (-(n : ℤ) - 1) * Q by ring] at h1
      exact h1.symm.trans (by simpa [sub_eq_add_neg, neg_mul] using ih)
  -- Step 5: Split into wrong chirality (`σ Q < 0`) and matching chirality (`σ Q > 0`)
  constructor
  · intro hneg x
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t : ℝ => f ![0, t])
      (hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])).continuousOn
    have ha_zero : ∀ m : ℤ, a m = 0 := fun m => by
      by_contra hne
      have hpos_a : 0 < ‖a m‖ := norm_pos_iff.mpr hne
      have hpos_coef : 0 < -Real.pi * σ * (Q : ℝ) := by nlinarith [Real.pi_pos, hneg]
      have hbd_k : ∀ k : ℕ, ‖a m‖ * Real.exp ((-Real.pi * σ * (Q : ℝ)) * ((m : ℝ) / (Q : ℝ) + (k : ℝ)) ^ 2) ≤ max M 0 := fun k => by
        have h1 : ‖c (m + (k : ℤ) * Q) 0‖ ≤ max M 0 := by
          dsimp [c]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (f := fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((m + (k : ℤ) * Q : ℤ) : ℂ) * (t : ℂ)) * f ![0, t])
            (C := max M 0) fun t ht => by
              rw [Set.uIoc_of_le zero_le_one] at ht
              rw [norm_mul,
                show -2 * (Real.pi : ℂ) * Complex.I * ((m + (k : ℤ) * Q : ℤ) : ℂ) * (t : ℂ) =
                  ((-(2 * Real.pi * ((m + (k : ℤ) * Q : ℤ) : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]
              exact (hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left M 0)
          simpa using hnorm
        rw [hc_formula (m + (k : ℤ) * Q) 0, ha_periodic m (k : ℤ), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
        have hsq : ((0 : ℝ) - ((m + (k : ℤ) * Q : ℤ) : ℝ) / (Q : ℝ)) ^ 2 = ((m : ℝ) / (Q : ℝ) + (k : ℝ)) ^ 2 := by
          push_cast; field_simp [hQ_ne]; ring
        rw [hsq] at h1; exact h1
      have hinf : Tendsto (fun k : ℕ => ‖a m‖ * Real.exp ((-Real.pi * σ * (Q : ℝ)) * ((m : ℝ) / (Q : ℝ) + (k : ℝ)) ^ 2))
          atTop atTop :=
        Tendsto.const_mul_atTop hpos_a (Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop hpos_coef ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_atTop_add_const_left atTop ((m : ℝ) / (Q : ℝ)) tendsto_natCast_atTop_atTop))))
      obtain ⟨k, hk⟩ := (hinf.eventually (eventually_gt_atTop (max M 0))).exists
      linarith [hbd_k k]
    have hg : ∀ t : ℝ, f ![x 0, t] = 0 := eq_zero_of_fourier_x1_eq_zero
      (hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
      (fun t => by
        have h1 : (![x 0, t + 1] : Fin 2 → ℝ) = ![x 0, t] + eBasis2D 1 := by ext i; fin_cases i <;> simp [eBasis2D]
        rw [h1, hf_mag.1])
      (fun m => by change c m (x 0) = 0; rw [hc_formula m (x 0), ha_zero m, zero_mul])
    have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx_eq]; exact hg (x 1)
  · intro hpos
    have hσ_eq : σ = fluxSign Q := by
      unfold fluxSign; rcases hσ with rfl | rfl <;> split_ifs with hQpos
      · rfl
      · exfalso; have hle : Q ≤ 0 := not_lt.mp hQpos; have hQr : (Q : ℝ) ≤ 0 := (by exact_mod_cast hle); linarith
      · exfalso; have hQr : (0 : ℝ) < (Q : ℝ) := (by exact_mod_cast hQpos); linarith
      · rfl
    have hσQ : σ * (Q : ℝ) = (Q.natAbs : ℝ) := by
      rw [hσ_eq]
      have h1 := fluxSign_mul_natAbs Q
      have h2 : fluxSign Q * fluxSign Q = 1 := by unfold fluxSign; split_ifs <;> norm_num
      linear_combination -fluxSign Q * h1 + (Q.natAbs : ℝ) * h2
    let s_int : ℤ := if 0 < Q then 1 else -1
    let coef : Fin Q.natAbs → ℂ := fun j => a (-s_int * (j.1 : ℤ))
    have hcont_zm : ∀ j : Fin Q.natAbs, Continuous (landauZeroMode Q j) := fun j => by
      have hc0 : Continuous (landauMode Q 0 j) := Differentiable.continuous (differentiableAt_landauMode hQ 0 j)
      have hne : (((2 * (Q.natAbs : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hrew : landauZeroMode Q j = fun y => ((((2 * (Q.natAbs : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ))⁻¹ * landauMode Q 0 j y :=
        funext fun y => by rw [landauMode_zero_eq, inv_mul_cancel_left₀ hne]
      rw [hrew]; exact continuous_const.mul hc0
    have hrepr : ∀ x : Fin 2 → ℝ, f x = ∑ j : Fin Q.natAbs, coef j * landauZeroMode Q j x := fun x => by
      have hcont_z : ∀ j : Fin Q.natAbs, Continuous (fun t : ℝ => landauZeroMode Q j ![x 0, t]) := fun j =>
        (hcont_zm j).comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])
      have hg_zero : ∀ t : ℝ, f ![x 0, t] - ∑ j : Fin Q.natAbs, coef j * landauZeroMode Q j ![x 0, t] = 0 :=
        eq_zero_of_fourier_x1_eq_zero
          ((hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])).sub
            (continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_z j)))
          (fun t => by
            have h1 : (![x 0, t + 1] : Fin 2 → ℝ) = ![x 0, t] + eBasis2D 1 := by ext i; fin_cases i <;> simp [eBasis2D]
            rw [h1, hf_mag.1]; congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [landauZeroMode_periodic_x1])
          (fun m => by
            simp_rw [mul_sub, Finset.mul_sum]
            have hi_f : IntervalIntegrable (fun t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * f ![x 0, t]) volume 0 1 :=
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                (hf_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))).intervalIntegrable 0 1
            have hi_j : ∀ j ∈ (Finset.univ : Finset (Fin Q.natAbs)),
                IntervalIntegrable (fun t => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
                  (coef j * landauZeroMode Q j ![x 0, t])) volume 0 1 := fun j _ =>
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                (continuous_const.mul (hcont_z j))).intervalIntegrable 0 1
            have hi_sum : IntervalIntegrable (fun t => ∑ j : Fin Q.natAbs,
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
                  (coef j * landauZeroMode Q j ![x 0, t])) volume 0 1 :=
              (continuous_finsetSum _ fun j _ =>
                (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                  (continuous_const.mul (hcont_z j))).intervalIntegrable 0 1
            rw [intervalIntegral.integral_sub hi_f hi_sum, intervalIntegral.integral_finsetSum hi_j]
            have hpull : ∀ j : Fin Q.natAbs,
                (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
                  (coef j * landauZeroMode Q j ![x 0, t])) =
                coef j * ∫ t in (0 : ℝ)..1,
                  Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * landauZeroMode Q j ![x 0, t] := fun j => by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun t _ => by ring
            simp_rw [hpull, fourier_x1_landauZeroMode hQ _ m (x 0)]
            let r_nat : ℕ := ((-s_int * m) % (Q.natAbs : ℤ)).toNat
            have hr_lt : r_nat < Q.natAbs := by
              have hq_pos : (0 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
              have h1 := Int.emod_lt_of_pos (-s_int * m) hq_pos
              have h0 := Int.emod_nonneg (-s_int * m) hq_pos.ne'
              omega
            let j₀ : Fin Q.natAbs := ⟨r_nat, hr_lt⟩
            have hs_sq : s_int * s_int = 1 := by dsimp [s_int]; split_ifs <;> norm_num
            have hs_mul : s_int * (Q.natAbs : ℤ) = Q := by dsimp [s_int]; split_ifs <;> omega
            have hj₀_match : m % (Q.natAbs : ℤ) = (-s_int * (j₀.1 : ℤ)) % (Q.natAbs : ℤ) := by
              have hq_pos : (0 : ℤ) < (Q.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hQ
              have hj0_eq : (j₀.1 : ℤ) = (-s_int * m) % (Q.natAbs : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg _ hq_pos.ne')
              rw [hj0_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← mul_assoc,
                show -s_int * -s_int = 1 by linear_combination hs_sq, one_mul]
            have hj₀_uniq : ∀ j : Fin Q.natAbs, j ≠ j₀ →
                m % (Q.natAbs : ℤ) ≠ (-s_int * (j.1 : ℤ)) % (Q.natAbs : ℤ) := fun j hne heq => by
              have h1 : (-s_int * (j.1 : ℤ)) % (Q.natAbs : ℤ) = (-s_int * (j₀.1 : ℤ)) % (Q.natAbs : ℤ) :=
                heq.symm.trans hj₀_match
              have h2 : (j.1 : ℤ) % (Q.natAbs : ℤ) = (j₀.1 : ℤ) % (Q.natAbs : ℤ) := by
                have hm1 := congrArg (fun z => (-s_int * z) % (Q.natAbs : ℤ)) h1
                have hred : ∀ z : ℤ, (-s_int * ((-s_int * z) % (Q.natAbs : ℤ))) % (Q.natAbs : ℤ) = z % (Q.natAbs : ℤ) := fun z => by
                  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← mul_assoc,
                    show -s_int * -s_int = 1 by linear_combination hs_sq, one_mul]
                rwa [hred, hred] at hm1
              rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.2),
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j₀.2)] at h2
              exact hne (Fin.ext (by exact_mod_cast h2))
            rw [Finset.sum_eq_single j₀ (fun j _ hne => by rw [if_neg (hj₀_uniq j hne), mul_zero])
                (fun h => (h (Finset.mem_univ j₀)).elim), if_pos hj₀_match]
            have ha_eq : a m = coef j₀ := by
              dsimp only [coef]
              have hdvd : (Q.natAbs : ℤ) ∣ (m - (-s_int * (j₀.1 : ℤ))) :=
                Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hj₀_match, sub_self, Int.zero_emod])
              obtain ⟨k, hk⟩ := hdvd
              have hm_eq : m = -s_int * (j₀.1 : ℤ) + (s_int * k) * Q := by
                linear_combination hk + (s_int * k) * hs_mul - (k * (Q.natAbs : ℤ)) * hs_sq
              rw [hm_eq]; exact ha_periodic (-s_int * (j₀.1 : ℤ)) (s_int * k)
            change c m (x 0) - _ = 0
            rw [hc_formula m (x 0), ha_eq, show -Real.pi * σ * (Q : ℝ) = -Real.pi * (Q.natAbs : ℝ) by
              linear_combination -Real.pi * hσQ, sub_self])
      have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx_eq]; exact sub_eq_zero.mp (hg_zero (x 1))
    refine ⟨coef, hrepr, fun coef' hcoef' => ?_⟩
    funext l
    have hdiff_zero : ∀ x : Fin 2 → ℝ, ∑ j : Fin Q.natAbs, (coef' j - coef j) * landauZeroMode Q j x = 0 := fun x => by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← hcoef' x, ← hrepr x, sub_self]
    have hcont_z : ∀ j : Fin Q.natAbs, Continuous (fun p : ℝ × ℝ => landauZeroMode Q j ![p.1, p.2]) := fun j =>
      (hcont_zm j).comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    have hint_zero : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        conj (landauZeroMode Q l ![x₀, x₁]) * ∑ j : Fin Q.natAbs, (coef' j - coef j) * landauZeroMode Q j ![x₀, x₁]) = 0 := by
      simp [hdiff_zero]
    have hint_eval : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        conj (landauZeroMode Q l ![x₀, x₁]) * ∑ j : Fin Q.natAbs, (coef' j - coef j) * landauZeroMode Q j ![x₀, x₁]) =
        (coef' l - coef l) * ((1 / Real.sqrt (2 * (Q.natAbs : ℝ)) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum]
      have hswap1 : ∀ x₀ : ℝ,
          (∫ x₁ in (0 : ℝ)..1, ∑ j : Fin Q.natAbs,
            conj (landauZeroMode Q l ![x₀, x₁]) * ((coef' j - coef j) * landauZeroMode Q j ![x₀, x₁])) =
          ∑ j : Fin Q.natAbs, (coef' j - coef j) *
            ∫ x₁ in (0 : ℝ)..1, conj (landauZeroMode Q l ![x₀, x₁]) * landauZeroMode Q j ![x₀, x₁] := fun x₀ => by
        have hij : ∀ j ∈ (Finset.univ : Finset (Fin Q.natAbs)),
            IntervalIntegrable (fun x₁ => conj (landauZeroMode Q l ![x₀, x₁]) *
              ((coef' j - coef j) * landauZeroMode Q j ![x₀, x₁])) volume 0 1 := fun j _ =>
          ((Complex.continuous_conj.comp ((hcont_z l).comp (continuous_const.prodMk continuous_id))).mul
            (continuous_const.mul ((hcont_z j).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
        rw [intervalIntegral.integral_finsetSum hij]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ => by ring
      simp_rw [hswap1]
      rw [intervalIntegral.integral_finsetSum fun j _ => by
        have hc : Continuous (fun x₀ : ℝ => ∫ x₁ in (0 : ℝ)..1,
            conj (landauZeroMode Q l ![x₀, x₁]) * landauZeroMode Q j ![x₀, x₁]) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            ((Complex.continuous_conj.comp (hcont_z l)).mul (hcont_z j)) 0 1
        exact (continuous_const.mul hc).intervalIntegrable 0 1]
      simp_rw [intervalIntegral.integral_const_mul, landauZeroMode_inner_L2 hQ l]
      rw [Finset.sum_eq_single l (fun j _ hne => by rw [if_neg hne.symm, mul_zero])
        (fun h => (h (Finset.mem_univ l)).elim), if_pos rfl, one_div]
    rw [hint_eval] at hint_zero
    have hne0 : (((1 / Real.sqrt (2 * (Q.natAbs : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hint_zero).resolve_right hne0)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
