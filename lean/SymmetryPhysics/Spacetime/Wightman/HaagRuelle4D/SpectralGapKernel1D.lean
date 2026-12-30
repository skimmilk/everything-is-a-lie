/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.SpectralFilter4D

/-!
# 1D Spectral-Gap Kernel for Araki–Hepp–Ruelle Rapid Spacelike Decay

Constructs the smooth even real Schwartz kernel `φ = Re(η̌)` associated to a mass gap `m > 0`
and proves all analytical estimates needed for the unconditional Araki–Hepp–Ruelle commutator
decay theorem (`SpectralGapCommutator4D.lean`):

1. **`sin_div_integral_bound`:** `|∫_{Ioc 0 A} (sin u / u) du| ≤ 4` for all `A ≥ 0`.
2. **`exists_even_real_bump_1d` & `etaCheck1D`:** Even real `η ∈ C_c^∞(-m/2, m/2)` with `∫ η = 1`
   and its 1D Schwartz inverse Fourier transform `η̌`, with rapid tail decay
   `schwartz1D_tail_integral_bound`.
3. **`exists_spectralGap_kernel_1d`:** Packages `φ : ℝ → ℝ` (smooth, even, integrable, rapid
   tail decay `O((R')^{-M})` for every `M`) such that the truncated kernel
   `J δ ω = (1 / π) ∫_{|t| ≥ δ} (φ t / t) sin(ω t) dt` satisfies:
   - uniform boundedness `|J δ ω| ≤ C_J` for all `0 < δ ≤ 1` and `ω ≥ m / 2`, and
   - pointwise convergence `J δ ω → 1` as `δ → 0⁺` for every `ω ≥ m / 2`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal FourierTransform

noncomputable section

/-! ### Section 1: Uniform Sine-Integral Bound `|∫_0^A (sin u / u) du| ≤ 4` -/

lemma sin_div_integral_bound {A : ℝ} (hA : 0 ≤ A) :
    |∫ u in Set.Ioc (0 : ℝ) A, Real.sin u / u| ≤ 4 := by
  have h1_le {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
      |∫ u in Set.Ioc (0 : ℝ) B, Real.sin u / u| ≤ 1 := by
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) B, ‖Real.sin u / u‖ ≤ 1 := fun u hu => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_one hu.1]
      exact (Real.abs_sin_le_abs).trans_eq (abs_of_pos hu.1)
    have hint : IntegrableOn (fun u : ℝ => Real.sin u / u) (Set.Ioc 0 B) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
    calc |∫ u in Set.Ioc (0 : ℝ) B, Real.sin u / u|
        = ‖∫ u in Set.Ioc (0 : ℝ) B, Real.sin u / u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) B, ‖Real.sin u / u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _u in Set.Ioc (0 : ℝ) B, (1 : ℝ) :=
          setIntegral_mono_on hint.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
      _ = B := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hB0]
      _ ≤ 1 := hB1
  by_cases hA1 : A ≤ 1
  · exact (h1_le hA hA1).trans (by norm_num)
  push Not at hA1
  have hcont_on : ContinuousOn (fun u : ℝ => Real.sin u / u) (Set.Icc 1 A) :=
    Real.continuous_sin.continuousOn.div continuous_id.continuousOn fun u hu => by linarith [hu.1]
  have hcont_cos2 : ContinuousOn (fun u : ℝ => Real.cos u / u ^ 2) (Set.Icc 1 A) :=
    Real.continuous_cos.continuousOn.div (continuous_id.pow 2).continuousOn fun u hu =>
      pow_ne_zero 2 (by linarith [hu.1])
  have hcont_inv2 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.Icc 1 A) :=
    ((continuousOn_const (c := (1 : ℝ))).div (continuous_id.pow 2).continuousOn fun u hu =>
      pow_ne_zero 2 (by change u ≠ 0; linarith [hu.1])).congr fun u _ => (one_div (u ^ 2)).symm
  have hderiv (u : ℝ) (hu : u ∈ Set.uIcc 1 A) :
      HasDerivAt (fun x => -Real.cos x / x) (Real.sin u / u + Real.cos u / u ^ 2) u := by
    rw [Set.uIcc_of_le hA1.le] at hu
    have hu_ne : u ≠ 0 := by linarith [hu.1]
    have h1 := ((Real.hasDerivAt_cos u).neg).div (hasDerivAt_id u) hu_ne
    exact h1.congr_deriv (by simp only [Pi.neg_apply, id_eq]; field_simp [hu_ne]; ring)
  have hftc : ∫ u in (1 : ℝ)..A, (Real.sin u / u + Real.cos u / u ^ 2) =
      (-Real.cos A / A) - (-Real.cos 1 / 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_on.add hcont_cos2).intervalIntegrable_of_Icc hA1.le)
  have hsplit_int : ∫ u in (1 : ℝ)..A, Real.sin u / u =
      (-Real.cos A / A + Real.cos 1) - ∫ u in (1 : ℝ)..A, Real.cos u / u ^ 2 := by
    have hadd := intervalIntegral.integral_add (hcont_on.intervalIntegrable_of_Icc (μ := volume) hA1.le)
      (hcont_cos2.intervalIntegrable_of_Icc (μ := volume) hA1.le)
    linarith [hftc, hadd]
  have hcos_bd : |∫ u in (1 : ℝ)..A, Real.cos u / u ^ 2| ≤ 1 := by
    have hinv_ftc : ∫ u in (1 : ℝ)..A, (u ^ 2)⁻¹ = (-A⁻¹) - (-(1 : ℝ)⁻¹) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => by
        rw [Set.uIcc_of_le hA1.le] at hu
        simpa using (hasDerivAt_inv (by linarith [hu.1] : u ≠ 0)).neg)
        (hcont_inv2.intervalIntegrable_of_Icc hA1.le)
    calc |∫ u in (1 : ℝ)..A, Real.cos u / u ^ 2|
        = ‖∫ u in (1 : ℝ)..A, Real.cos u / u ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in (1 : ℝ)..A, ‖Real.cos u / u ^ 2‖ :=
          intervalIntegral.norm_integral_le_integral_norm hA1.le
      _ ≤ ∫ u in (1 : ℝ)..A, (u ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hA1.le (hcont_cos2.norm.intervalIntegrable_of_Icc hA1.le)
            (hcont_inv2.intervalIntegrable_of_Icc hA1.le) fun u hu => by
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hu.1)), div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u)
      _ = 1 - A⁻¹ := by rw [hinv_ftc]; ring
      _ ≤ 1 := by linarith [inv_pos.mpr (lt_trans zero_lt_one hA1)]
  have hbd_1A : |∫ u in Set.Ioc (1 : ℝ) A, Real.sin u / u| ≤ 3 := by
    rw [← intervalIntegral.integral_of_le hA1.le, hsplit_int]
    have hbd_end : |-Real.cos A / A + Real.cos 1| ≤ 2 := by
      calc |-Real.cos A / A + Real.cos 1|
          ≤ |-Real.cos A / A| + |Real.cos 1| := abs_add_le _ _
        _ = |Real.cos A| / A + |Real.cos 1| := by rw [abs_div, abs_neg, abs_of_pos (lt_trans zero_lt_one hA1)]
        _ ≤ 1 / 1 + 1 := add_le_add (div_le_div₀ zero_le_one (Real.abs_cos_le_one A) zero_lt_one hA1.le) (Real.abs_cos_le_one 1)
        _ = 2 := by norm_num
    exact (abs_sub _ _).trans (by linarith)
  have hunion : Set.Ioc (0 : ℝ) A = Set.Ioc 0 1 ∪ Set.Ioc 1 A := (Set.Ioc_union_Ioc_eq_Ioc zero_le_one hA1.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc 1 A) :=
    Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
  have hint01 : IntegrableOn (fun u : ℝ => Real.sin u / u) (Set.Ioc 0 1) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_one hu.1]
        exact (Real.abs_sin_le_abs).trans_eq (abs_of_pos hu.1))
  have hint1A : IntegrableOn (fun u : ℝ => Real.sin u / u) (Set.Ioc 1 A) volume :=
    (hcont_on.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint01 hint1A]
  exact (abs_add_le _ _).trans (by linarith [h1_le zero_le_one le_rfl, hbd_1A])

/-! ### Section 2: Smooth Even 1D Spectral Bump & Schwartz Inverse Fourier Transform -/

/-- Even real smooth compactly supported bump `η : SchwartzMap ℝ ℂ` supported in `(-m/2, m/2)`
with `∫ η = 1`. -/
lemma exists_even_real_bump_1d {m : ℝ} (hm : 0 < m) :
    ∃ η : SchwartzMap ℝ ℂ,
      (∀ ω : ℝ, (η ω).im = 0) ∧
      (∀ ω : ℝ, η (-ω) = η ω) ∧
      (∀ ω : ℝ, m / 2 ≤ |ω| → η ω = 0) ∧
      (∫ ω : ℝ, (η ω).re = 1) := by
  let φ : ℝ → ℝ := fun ω => Real.smoothTransition (2 - 16 * ω ^ 2 / m ^ 2)
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const _))
  have hφ_zero : ∀ ω : ℝ, m / 2 ≤ |ω| → φ ω = 0 := fun ω hω => by
    have hsq : (m / 2) ^ 2 ≤ ω ^ 2 := by rw [← sq_abs ω]; exact pow_le_pow_left₀ (by positivity) hω 2
    exact Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hm)]; nlinarith)
  have hφ_one : ∀ ω ∈ Set.Icc (-(m / 4)) (m / 4), φ ω = 1 := fun ω hω => by
    have hsq : ω ^ 2 ≤ (m / 4) ^ 2 := by nlinarith [hω.1, hω.2]
    exact Real.smoothTransition.one_of_one_le (by
      have hdiv : 16 * ω ^ 2 / m ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hm)).mpr (by nlinarith)
      linarith)
  have hφ_comp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(m / 2)) (b := m / 2)) fun ω hω => by
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hge : m / 2 ≤ |ω| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hω (hφ_zero ω hge)
  have hφ_int : Integrable φ volume := hφ_sm.continuous.integrable_of_hasCompactSupport hφ_comp
  have hI_pos : 0 < ∫ ω : ℝ, φ ω := by
    have hge : m / 2 ≤ ∫ ω : ℝ, φ ω := by
      have hmono : ∫ ω in Set.Icc (-(m / 4)) (m / 4), (1 : ℝ) ≤ ∫ ω : ℝ, φ ω := by
        calc ∫ ω in Set.Icc (-(m / 4)) (m / 4), (1 : ℝ)
            = ∫ ω in Set.Icc (-(m / 4)) (m / 4), φ ω :=
              setIntegral_congr_fun measurableSet_Icc fun ω hω => (hφ_one ω hω).symm
          _ ≤ ∫ ω : ℝ, φ ω := setIntegral_le_integral hφ_int (ae_of_all _ fun ω => Real.smoothTransition.nonneg _)
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        show m / 4 - -(m / 4) = m / 2 by ring, ENNReal.toReal_ofReal (by positivity)] at hmono
      exact hmono
    linarith
  set c : ℝ := (∫ ω : ℝ, φ ω)⁻¹
  have hsm_C : ContDiff ℝ (⊤ : ℕ∞) (fun ω : ℝ => ((c * φ ω : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ_sm)
  have hcomp_C : HasCompactSupport (fun ω : ℝ => ((c * φ ω : ℝ) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact hφ_comp fun ω hω =>
      subset_tsupport φ (fun h0 => hω (by simp [h0]))
  let η : SchwartzMap ℝ ℂ := hcomp_C.toSchwartzMap hsm_C
  refine ⟨η, fun ω => rfl, fun ω => ?_, fun ω hω => ?_, ?_⟩
  · change ((c * φ (-ω) : ℝ) : ℂ) = ((c * φ ω : ℝ) : ℂ); simp [φ]
  · change ((c * φ ω : ℝ) : ℂ) = 0; rw [hφ_zero ω hω]; simp
  · change ∫ ω : ℝ, c * φ ω = 1
    rw [integral_const_mul]; exact inv_mul_cancel₀ hI_pos.ne'

/-- Scaling `t ↦ (2 π)⁻¹ * t` as a continuous linear equivalence `ℝ ≃L[ℝ] ℝ`. -/
private def invTwoPiCLE : ℝ ≃L[ℝ] ℝ :=
  { toFun := fun t => (2 * Real.pi)⁻¹ * t
    invFun := fun s => (2 * Real.pi) * s
    map_add' := fun x y => by ring
    map_smul' := fun c x => by simp [smul_eq_mul]; ring
    left_inv := fun t => by field_simp [Real.pi_pos.ne']
    right_inv := fun s => by field_simp [Real.pi_pos.ne']
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

/-- 1D Schwartz inverse Fourier transform `(η̌)(t) = ∫ ω, η ω * exp(-i ω t)`. -/
def etaCheck1D (η : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invTwoPiCLE (SchwartzMap.fourierTransformCLM ℂ η)

lemma etaCheck1D_apply (η : SchwartzMap ℝ ℂ) (t : ℝ) :
    etaCheck1D η t = ∫ ω : ℝ, Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * η ω := by
  have h1 : etaCheck1D η t = (𝓕 η) ((2 * Real.pi)⁻¹ * t) := rfl
  rw [h1, SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 1; congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  field_simp [hpi]

lemma etaCheck1D_fourier_inv (η : SchwartzMap ℝ ℂ) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) * etaCheck1D η t = (2 * Real.pi : ℂ) * η ω := by
  have hinv : (𝓕⁻ (𝓕 η : SchwartzMap ℝ ℂ)) ω = η ω :=
    congr_fun (congr_arg DFunLike.coe (FourierTransform.fourierInv_fourier_eq η)) ω
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  have hscale := Measure.integral_comp_mul_left (g := fun s : ℝ =>
    Complex.exp (I * (ω : ℂ) * (2 * Real.pi * s : ℝ)) * (𝓕 η) s) (a := (2 * Real.pi)⁻¹)
  have hrew : ∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) * etaCheck1D η t =
      (2 * Real.pi : ℂ) * ∫ s : ℝ, Real.fourierChar ⟪s, ω⟫_ℝ • (𝓕 η) s := by
    have h1 : (fun t : ℝ => Complex.exp (I * (ω : ℂ) * (t : ℂ)) * etaCheck1D η t) =
        fun t => (fun s : ℝ => Complex.exp (I * (ω : ℂ) * ((2 * Real.pi : ℝ) * s : ℝ)) * (𝓕 η) s) ((2 * Real.pi)⁻¹ * t) :=
      funext fun t => by
        change Complex.exp (I * (ω : ℂ) * (t : ℂ)) * (𝓕 η) ((2 * Real.pi)⁻¹ * t) = _
        congr 2; rw [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_mul]
    rw [h1, hscale, inv_inv, abs_of_pos (mul_pos two_pos Real.pi_pos),
      Complex.real_smul (x := 2 * Real.pi), Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]
    congr 1; congr 1; push_cast; ring
  rw [hrew, hinv]

/-- Rapid tail integrability of any 1D Schwartz function: `∫_{|t| ≥ R'} ‖f t‖ ≤ C * (R')⁻¹ ^ M`. -/
lemma schwartz1D_tail_integral_bound (f : SchwartzMap ℝ ℂ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R' : ℝ, 1 ≤ R' →
      ∫ t in {t : ℝ | R' ≤ |t|}, ‖f t‖ ≤ C * R'⁻¹ ^ M := by
  obtain ⟨C₀, hC₀⟩ := f.decay' (M + 2) 0
  have hC₀' (t : ℝ) : |t| ^ (M + 2) * ‖f t‖ ≤ max C₀ 0 := by
    have h := hC₀ t; rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  refine ⟨2 * max C₀ 0, mul_nonneg (by norm_num) (le_max_right _ _), fun R' hR' => ?_⟩
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one hR'
  have hset : {t : ℝ | R' ≤ |t|} = Set.Ici R' ∪ Set.Iic (-R') := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdom (t : ℝ) (ht : R' ≤ |t|) : ‖f t‖ ≤ max C₀ 0 * R'⁻¹ ^ M * (t ^ 2)⁻¹ := by
    have ht_pos : 0 < |t| := lt_of_lt_of_le hR'_pos ht
    have hpow_ge : R' ^ M * t ^ 2 ≤ |t| ^ (M + 2) := by
      rw [pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR'_pos.le ht M) (sq_nonneg t)
    have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs]; exact pow_pos ht_pos 2
    rw [inv_pow]
    calc ‖f t‖ = |t| ^ (M + 2) * ‖f t‖ * (|t| ^ (M + 2))⁻¹ := by
          rw [mul_comm (|t| ^ (M + 2)), mul_assoc, mul_inv_cancel₀ (pow_pos ht_pos _).ne', mul_one]
      _ ≤ max C₀ 0 * (R' ^ M * t ^ 2)⁻¹ :=
          mul_le_mul (hC₀' t) (inv_anti₀ (mul_pos (pow_pos hR'_pos M) ht2_pos) hpow_ge)
            (inv_nonneg.mpr (pow_nonneg ht_pos.le _)) (le_max_right _ _)
      _ = max C₀ 0 * (R' ^ M)⁻¹ * (t ^ 2)⁻¹ := by rw [mul_inv]; ring
  have hint_t2 : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) {t : ℝ | R' ≤ |t|} volume ∧
      ∫ t in {t : ℝ | R' ≤ |t|}, (t ^ 2)⁻¹ = 2 * R'⁻¹ := by
    have hIoi : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ioi R') volume ∧
        ∫ s in Set.Ioi R', (s ^ 2)⁻¹ = R'⁻¹ := by
      have h1 : IntegrableOn (fun s : ℝ => s ^ ((-2 : ℝ))) (Set.Ioi R') volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR'_pos
      have heq : Set.EqOn (fun s : ℝ => s ^ ((-2 : ℝ))) (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ioi R') := fun s hs => by
        dsimp only; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (lt_trans hR'_pos hs).le, Real.rpow_natCast]
      refine ⟨h1.congr_fun heq measurableSet_Ioi, ?_⟩
      rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR'_pos]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    have hIci_int : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ici R') volume :=
      hIoi.1.congr_set_ae Ioi_ae_eq_Ici.symm
    have hIci_val : ∫ s in Set.Ici R', (s ^ 2)⁻¹ = R'⁻¹ := by rw [integral_Ici_eq_integral_Ioi, hIoi.2]
    have hpre : Neg.neg ⁻¹' Set.Iic (-R') = Set.Ici R' := by ext s; simp
    have hIic_int : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.Iic (-R')) volume := by
      have h1 : IntegrableOn (fun s : ℝ => ((-s) ^ 2)⁻¹) (Neg.neg ⁻¹' Set.Iic (-R')) volume := by
        rw [hpre]; simpa [neg_sq] using hIci_int
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1
    have hIic_val : ∫ s in Set.Iic (-R'), (s ^ 2)⁻¹ = R'⁻¹ := by
      have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ => (s ^ 2)⁻¹) (Set.Iic (-R'))
      rw [hpre] at h1; simpa [neg_sq, hIci_val] using h1.symm
    have hdisj : Disjoint (Set.Ici R') (Set.Iic (-R')) := Set.disjoint_left.mpr fun t h1 h2 => by
      simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2; linarith
    rw [hset]
    exact ⟨hIci_int.union hIic_int, by rw [setIntegral_union hdisj measurableSet_Iic hIci_int hIic_int, hIci_val, hIic_val]; ring⟩
  have hmeas : MeasurableSet {t : ℝ | R' ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
  calc ∫ t in {t : ℝ | R' ≤ |t|}, ‖f t‖
      ≤ ∫ t in {t : ℝ | R' ≤ |t|}, max C₀ 0 * R'⁻¹ ^ M * (t ^ 2)⁻¹ :=
        setIntegral_mono_on f.integrable.norm.integrableOn (hint_t2.1.const_mul _) hmeas hdom
    _ = max C₀ 0 * R'⁻¹ ^ M * (2 * R'⁻¹) := by rw [integral_const_mul, hint_t2.2]
    _ ≤ 2 * max C₀ 0 * R'⁻¹ ^ M := by
        have hR'inv : R'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR'
        have hnn : 0 ≤ 2 * max C₀ 0 * R'⁻¹ ^ M := mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)
        calc max C₀ 0 * R'⁻¹ ^ M * (2 * R'⁻¹)
            = (2 * max C₀ 0 * R'⁻¹ ^ M) * R'⁻¹ := by ring
          _ ≤ (2 * max C₀ 0 * R'⁻¹ ^ M) * 1 := mul_le_mul_of_nonneg_left hR'inv hnn
          _ = 2 * max C₀ 0 * R'⁻¹ ^ M := mul_one _

/-! ### Section 3: Master 1D Spectral-Gap Kernel Package -/

/-- **Existence of the 1D Araki–Hepp–Ruelle Spectral-Gap Kernel:**
For every `m > 0`, there exists a smooth even integrable real function `φ : ℝ → ℝ` with rapid
tail decay such that the truncated sine-transform
`J δ ω = (1 / π) ∫_{|t| ≥ δ} (φ t / t) sin(ω t) dt` is uniformly bounded for `0 < δ ≤ 1`,
`ω ≥ m / 2`, and converges pointwise to `1` as `δ → 0⁺` for every `ω ≥ m / 2`. -/
theorem exists_spectralGap_kernel_1d {m : ℝ} (hm : 0 < m) :
    ∃ (φ : ℝ → ℝ) (C_J : ℝ),
      Continuous φ ∧ Integrable φ volume ∧ (∀ t : ℝ, φ (-t) = φ t) ∧ 0 ≤ C_J ∧
      (∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R' : ℝ, 1 ≤ R' → ∫ t in {t : ℝ | R' ≤ |t|}, |φ t| ≤ C * R'⁻¹ ^ M) ∧
      (∀ {δ ω : ℝ}, 0 < δ → δ ≤ 1 → m / 2 ≤ ω →
        |(1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t)| ≤ C_J) ∧
      (∀ {ω : ℝ}, m / 2 ≤ ω →
        Tendsto (fun δ : ℝ => (1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t))
          (𝓝[>] 0) (𝓝 1)) := by
  obtain ⟨η, hη_re, hη_even, hη_supp, hη_int⟩ := exists_even_real_bump_1d hm
  let ηc : SchwartzMap ℝ ℂ := etaCheck1D η
  have hηc_re (t : ℝ) : (ηc t).im = 0 := by
    rw [show ηc t = etaCheck1D η t from rfl, etaCheck1D_apply]
    have hconj : star (∫ ω : ℝ, Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * η ω) =
        ∫ ω : ℝ, Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * η ω := by
      rw [Complex.star_def, ← integral_conj,
        ← integral_neg_eq_self (fun ω : ℝ => Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * η ω) volume]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, hη_even ω]
      have hre : (starRingEnd ℂ) (η ω) = η ω := Complex.ext (by simp) (by simp [hη_re ω])
      rw [hre]; congr 2; push_cast; ring
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hηc_even (t : ℝ) : ηc (-t) = ηc t := by
    rw [show ηc (-t) = etaCheck1D η (-t) from rfl, show ηc t = etaCheck1D η t from rfl,
      etaCheck1D_apply, etaCheck1D_apply,
      ← integral_neg_eq_self (fun ω : ℝ => Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * η ω) volume]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only; rw [hη_even ω]; congr 2; push_cast; ring
  have hηc_zero : (ηc 0).re = 1 := by
    rw [show ηc 0 = etaCheck1D η 0 from rfl, etaCheck1D_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hre_int := Complex.reCLM.integral_comp_comm (η.integrable (μ := volume))
    change ∫ ω : ℝ, (η ω).re = (∫ ω : ℝ, η ω).re at hre_int
    rw [← hre_int, hη_int]
  let φ : ℝ → ℝ := fun t => (ηc t).re
  have hφ_even (t : ℝ) : φ (-t) = φ t := congr_arg Complex.re (hηc_even t)
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.reCLM.contDiff.comp (ηc.smooth ⊤)
  have hφ_int : Integrable φ volume := ηc.integrable.re
  obtain ⟨M_φ, hM_φ⟩ := ηc.decay' 0 0
  have hφ_bdd (t : ℝ) : |φ t| ≤ max M_φ 0 := by
    have h := hM_φ t; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact (Complex.abs_re_le_norm (ηc t)).trans (h.trans (le_max_left _ _))
  obtain ⟨L_φ, hL_φ⟩ := ηc.decay' 0 1
  have hφ_lip (t : ℝ) : |φ t - 1| ≤ max L_φ 0 * |t| := by
    have hbd (s : ℝ) : ‖fderiv ℝ φ s‖ ≤ max L_φ 0 := by
      have h1 := hL_φ s; rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
      have hcomp : φ = Complex.reCLM ∘ (⇑ηc) := rfl
      rw [hcomp, (Complex.reCLM.hasFDerivAt.comp s ηc.differentiableAt.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Complex.abs_re_le_norm])).trans (h1.trans (le_max_left _ _)))
    have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun s _ => hφ_sm.differentiable (by simp) s) (fun s _ => hbd s) (Set.mem_univ 0) (Set.mem_univ t)
    simpa [φ, hηc_zero, Real.norm_eq_abs] using hmv
  let g : ℝ → ℝ := fun ω => ∫ t : ℝ, (φ t / t) * Real.sin (ω * t)
  have hF_int_all (ω : ℝ) : Integrable (fun t : ℝ => (φ t / t) * Real.sin (ω * t)) volume :=
    (hφ_int.abs.const_mul |ω|).mono'
      (((hφ_sm.continuous.measurable.div measurable_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_div]
        by_cases ht : t = 0
        · simp [ht]; positivity
        · have hsin : |Real.sin (ω * t)| ≤ |ω| * |t| := by simpa [abs_mul] using Real.abs_sin_le_abs (x := ω * t)
          calc |φ t| / |t| * |Real.sin (ω * t)| ≤ |φ t| / |t| * (|ω| * |t|) := mul_le_mul_of_nonneg_left hsin (by positivity)
            _ = |ω| * |φ t| := by field_simp [abs_ne_zero.mpr ht])
  have hg_deriv (ω : ℝ) : HasDerivAt g (2 * Real.pi * (η ω).re) ω := by
    have hF_meas (ω' : ℝ) : AEStronglyMeasurable (fun t : ℝ => (φ t / t) * Real.sin (ω' * t)) volume :=
      (hF_int_all ω').aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (fun t : ℝ => φ t * Real.cos (ω * t)) volume :=
      (hφ_sm.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    have hderiv_ae : ∀ᵐ t ∂volume, ∀ ω' ∈ Metric.ball ω 1,
        HasDerivAt (fun x => (φ t / t) * Real.sin (x * t)) (φ t * Real.cos (ω' * t)) ω' := by
      filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {t : ℝ | ¬ (t ≠ 0)} = 0 by
        simp [measure_singleton])] with t ht ω' _
      have h1 := ((hasDerivAt_id ω').mul_const t).sin.const_mul (φ t / t)
      refine h1.congr_deriv ?_
      change φ t / t * (Real.cos (ω' * t) * (1 * t)) = φ t * Real.cos (ω' * t)
      field_simp [ht]
    have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ω zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) (hF_int_all ω) hF'_meas
      (ae_of_all _ fun t ω' _ => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      hφ_int.abs hderiv_ae).2
    have hval : ∫ t : ℝ, φ t * Real.cos (ω * t) = 2 * Real.pi * (η ω).re := by
      have hinv := congr_arg Complex.re (etaCheck1D_fourier_inv η ω)
      have hint_exp : Integrable (fun t : ℝ => Complex.exp (I * (ω : ℂ) * (t : ℂ)) * ηc t) volume :=
        ηc.integrable.norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul ηc.continuous).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [norm_mul, show I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul])
      have hre_int := Complex.reCLM.integral_comp_comm hint_exp
      change ∫ t : ℝ, (Complex.exp (I * (ω : ℂ) * (t : ℂ)) * ηc t).re =
        (∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) * ηc t).re at hre_int
      rw [← hre_int] at hinv
      have hre_pt (t : ℝ) : (Complex.exp (I * (ω : ℂ) * (t : ℂ)) * ηc t).re = φ t * Real.cos (ω * t) := by
        rw [Complex.mul_re, hηc_re t, mul_zero, sub_zero,
          show I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]; ring
      simpa [hre_pt, Complex.mul_re] using hinv
    rwa [hval] at hder
  have hg_val {ω : ℝ} (hω : m / 2 ≤ ω) : g ω = Real.pi := by
    have hftc : ∫ u in (0 : ℝ)..ω, 2 * Real.pi * (η u).re = g ω - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg_deriv u)
        ((continuous_const.mul (Complex.continuous_re.comp η.continuous)).intervalIntegrable 0 ω)
    have hg0 : g 0 = 0 := by simp [g]
    have hint_half : ∫ u in (0 : ℝ)..ω, (η u).re = (1 : ℝ) / 2 := by
      have h0ω : 0 ≤ ω := by linarith
      rw [intervalIntegral.integral_of_le h0ω]
      have hIoc_eq : ∫ u in Set.Ioc 0 ω, (η u).re = ∫ u in Set.Ioi (0 : ℝ), (η u).re := by
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          Set.Ioc_subset_Ioi_self ?_).symm
        refine ae_of_all _ fun u ⟨hu_pos, hu_not⟩ => ?_
        have hu_gt : ω < u := lt_of_not_ge fun h => hu_not ⟨hu_pos, h⟩
        have hge : m / 2 ≤ |u| := by rw [abs_of_pos hu_pos]; linarith
        simp [hη_supp u hge]
      rw [hIoc_eq]
      have hsplit_0 : (∫ u in Set.Ioi (0 : ℝ), (η u).re) + (∫ u in Set.Iic (0 : ℝ), (η u).re) = 1 := by
        have h1 := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (η.integrable (μ := volume)).re
        rw [Set.compl_Ioi] at h1; exact h1.trans hη_int
      have hsym : ∫ u in Set.Iic (0 : ℝ), (η u).re = ∫ u in Set.Ioi (0 : ℝ), (η u).re := by
        rw [integral_Iic_eq_integral_Iio]
        have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext u; simp
        have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u => (η u).re) (Set.Iio 0)
        rw [hpre] at h1; simpa [hη_even] using h1.symm
      linarith
    rw [intervalIntegral.integral_const_mul, hint_half, hg0, sub_zero] at hftc
    linarith
  have hJ_split {δ ω : ℝ} (hδ0 : 0 < δ) (hω : m / 2 ≤ ω) :
      (1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t) =
        1 - (1 / Real.pi) * ∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t) := by
    have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hcompl : {t : ℝ | δ ≤ |t|}ᶜ = Set.Ioo (-δ) δ := by ext t; simp [Set.mem_Ioo, not_le, abs_lt]
    have hsplit_g := MeasureTheory.integral_add_compl hmeas (hF_int_all ω)
    rw [hcompl] at hsplit_g
    have hg := hg_val hω; change _ = g ω at hsplit_g
    rw [hg] at hsplit_g
    have hsub_eq : ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t) =
        Real.pi - ∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t) := by linarith
    rw [hsub_eq, mul_sub, one_div_mul_cancel Real.pi_pos.ne']
  let C_J : ℝ := 1 + (8 + 2 * max L_φ 0) / Real.pi
  refine ⟨φ, C_J, hφ_sm.continuous, hφ_int, hφ_even, by dsimp only [C_J]; positivity, ?_, ?_, ?_⟩
  · intro M
    obtain ⟨C, hC_nn, hC⟩ := schwartz1D_tail_integral_bound ηc M
    refine ⟨C, hC_nn, fun R' hR' => ?_⟩
    have hmeas : MeasurableSet {t : ℝ | R' ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    refine (setIntegral_mono_on hφ_int.abs.integrableOn ηc.integrable.norm.integrableOn hmeas
      fun t _ => Complex.abs_re_le_norm (ηc t)).trans (hC R' hR')
  · intro δ ω hδ0 hδ1 hω
    have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω
    rw [hJ_split hδ0 hω]
    have hInt_sin : IntegrableOn (fun t : ℝ => Real.sin (ω * t) / t) (Set.Ioo (-δ) δ) volume :=
      (integrableOn_const (C := ω) (hs := measure_Ioo_lt_top.ne)).mono'
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div measurable_id).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_div]
          by_cases ht : t = 0
          · simp [ht]; exact hω_pos.le
          · rw [div_le_iff₀ (abs_pos.mpr ht)]
            simpa [abs_mul, abs_of_pos hω_pos] using Real.abs_sin_le_abs (x := ω * t))
    have hInt_rem : IntegrableOn (fun t : ℝ => ((φ t - 1) / t) * Real.sin (ω * t)) (Set.Ioo (-δ) δ) volume :=
      (integrableOn_const (C := max L_φ 0) (hs := measure_Ioo_lt_top.ne)).mono'
        (((hφ_sm.continuous.sub continuous_const).measurable.div measurable_id).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_div]
          by_cases ht : t = 0
          · simp [ht]
          · calc |φ t - 1| / |t| * |Real.sin (ω * t)|
                ≤ (max L_φ 0 * |t|) / |t| * 1 :=
                  mul_le_mul (div_le_div_of_nonneg_right (hφ_lip t) (abs_nonneg t)) (Real.abs_sin_le_one _)
                    (abs_nonneg _) (by positivity)
              _ = max L_φ 0 := by field_simp [abs_ne_zero.mpr ht])
    have h1 : |∫ t in Set.Ioo (-δ) δ, Real.sin (ω * t) / t| ≤ 8 := by
      have hIoc_eq : ∫ t in Set.Ioo (-δ) δ, Real.sin (ω * t) / t =
          2 * ∫ u in Set.Ioc 0 (ω * δ), Real.sin u / u := by
        have hsym : ∫ t in Set.Ioc (-δ) 0, Real.sin (ω * t) / t = ∫ t in Set.Ioc 0 δ, Real.sin (ω * t) / t := by
          have hpre : Neg.neg ⁻¹' Set.Ioc (-δ) 0 = Set.Ico 0 δ := by ext t; simp [Set.mem_Ico]
          have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => Real.sin (ω * t) / t) (Set.Ioc (-δ) 0)
          rw [hpre, setIntegral_congr_set Ico_ae_eq_Ioc] at h1
          have heven (t : ℝ) : Real.sin (ω * (-t)) / (-t) = Real.sin (ω * t) / t := by
            rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
          simpa [heven] using h1.symm
        have hsplit_Ioo : ∫ t in Set.Ioo (-δ) δ, Real.sin (ω * t) / t =
            (∫ t in Set.Ioc (-δ) 0, Real.sin (ω * t) / t) + ∫ t in Set.Ioc 0 δ, Real.sin (ω * t) / t := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc (by linarith : -δ ≤ 0) hδ0.le]
          exact setIntegral_union (Set.disjoint_left.mpr fun t a b => by linarith [a.2, b.1]) measurableSet_Ioc
            ((hInt_sin.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_right hδ0.le))
            ((hInt_sin.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_left (by linarith)))
        have hchg : ∫ t in Set.Ioc 0 δ, Real.sin (ω * t) / t = ∫ u in Set.Ioc 0 (ω * δ), Real.sin u / u := by
          rw [← intervalIntegral.integral_of_le hδ0.le, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ ω * δ)]
          have heq : ∫ t in (0 : ℝ)..δ, Real.sin (ω * t) / t =
              ω * ∫ t in (0 : ℝ)..δ, Real.sin (ω * t) / (ω * t) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ => ?_
            by_cases ht : t = 0
            · simp [ht]
            · field_simp [hω_pos.ne', ht]
          rw [heq, intervalIntegral.integral_comp_mul_left (fun u => Real.sin u / u) hω_pos.ne']
          simp [smul_eq_mul, mul_inv_cancel_left₀ hω_pos.ne']
        rw [hsplit_Ioo, hsym, hchg]; ring
      rw [hIoc_eq, abs_mul, abs_of_pos two_pos]
      linarith [sin_div_integral_bound (A := ω * δ) (by positivity)]
    have h2 : |∫ t in Set.Ioo (-δ) δ, ((φ t - 1) / t) * Real.sin (ω * t)| ≤ 2 * max L_φ 0 := by
      calc |∫ t in Set.Ioo (-δ) δ, ((φ t - 1) / t) * Real.sin (ω * t)|
          = ‖∫ t in Set.Ioo (-δ) δ, ((φ t - 1) / t) * Real.sin (ω * t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in Set.Ioo (-δ) δ, ‖((φ t - 1) / t) * Real.sin (ω * t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Set.Ioo (-δ) δ, max L_φ 0 := setIntegral_mono_on hInt_rem.norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun t _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_div]
              by_cases ht : t = 0
              · simp [ht]
              · calc |φ t - 1| / |t| * |Real.sin (ω * t)|
                    ≤ (max L_φ 0 * |t|) / |t| * 1 :=
                      mul_le_mul (div_le_div_of_nonneg_right (hφ_lip t) (abs_nonneg t)) (Real.abs_sin_le_one _)
                        (abs_nonneg _) (by positivity)
                  _ = max L_φ 0 := by field_simp [abs_ne_zero.mpr ht]
        _ = 2 * δ * max L_φ 0 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              show δ - -δ = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity)]
        _ ≤ 2 * max L_φ 0 := by nlinarith [le_max_right L_φ 0]
    have hsmall : |∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t)| ≤ 8 + 2 * max L_φ 0 := by
      have hdecomp : Set.EqOn (fun t : ℝ => (φ t / t) * Real.sin (ω * t))
          (fun t => Real.sin (ω * t) / t + ((φ t - 1) / t) * Real.sin (ω * t)) (Set.Ioo (-δ) δ) := fun t _ => by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hdecomp, integral_add hInt_sin hInt_rem]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), one_div_mul_eq_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hsmall Real.pi_pos.le)
  · intro ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : ℝ := (2 * ω * max M_φ 0) / Real.pi + 1
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε hK_pos)] with δ ⟨hδ0, hδ_lt⟩
    rw [Real.dist_eq, hJ_split hδ0 hω, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hbd_int : |∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t)| ≤ 2 * δ * (ω * max M_φ 0) := by
      calc |∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t)|
          = ‖∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in Set.Ioo (-δ) δ, ‖(φ t / t) * Real.sin (ω * t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Set.Ioo (-δ) δ, ω * max M_φ 0 :=
            setIntegral_mono_on (hF_int_all ω).integrableOn.norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun t _ => by
                rw [Real.norm_eq_abs, abs_mul, abs_div]
                by_cases ht : t = 0
                · simp [ht]; positivity
                · have hsin : |Real.sin (ω * t)| ≤ ω * |t| := by
                    simpa [abs_mul, abs_of_pos hω_pos] using Real.abs_sin_le_abs (x := ω * t)
                  calc |φ t| / |t| * |Real.sin (ω * t)| ≤ max M_φ 0 / |t| * (ω * |t|) :=
                        mul_le_mul (div_le_div_of_nonneg_right (hφ_bdd t) (abs_nonneg t)) hsin (abs_nonneg _) (by positivity)
                    _ = ω * max M_φ 0 := by field_simp [abs_ne_zero.mpr ht]
        _ = 2 * δ * (ω * max M_φ 0) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              show δ - -δ = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity)]
    calc (1 / Real.pi) * |∫ t in Set.Ioo (-δ) δ, (φ t / t) * Real.sin (ω * t)|
        ≤ (1 / Real.pi) * (2 * δ * (ω * max M_φ 0)) := mul_le_mul_of_nonneg_left hbd_int (by positivity)
      _ = δ * ((2 * ω * max M_φ 0) / Real.pi) := by ring
      _ < (ε / K) * K := mul_lt_mul' hδ_lt.le (by dsimp only [K]; linarith) (by positivity) (div_pos hε hK_pos)
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
