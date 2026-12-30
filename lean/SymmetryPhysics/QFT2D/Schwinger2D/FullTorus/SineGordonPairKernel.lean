/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonGaussianBound

/-!
# Smoothed 2D Singular Pair Kernel `sgPairKernel` & Uniform Subcritical `L¹` Bound

Establishes the analytic properties of the heat-kernel smoothed singular pair kernel
`sgPairKernel δ α x y = ∫_{ℝ²} gauss2D δ w · ‖zOfPt (x - w) - zOfPt y‖^{-2α} dw`
for every `δ > 0` and every subcritical exponent `0 ≤ α < 1` (`α = β² / (4π)`):

1. **1D Power Integral Bound (`integral_Icc_abs_sub_rpow_le`):** proves
   `∫_{t ∈ [-1/8, 1/8]} |t - c|^{-α} dt ≤ 2 (1/2)^{1 - α} / (1 - α)` uniformly in `c ∈ ℝ`.
2. **Convolution Integrability (`integrable_gauss2D_mul_rpow_norm`,
   `integrable_gauss2D_mul_masslessGreen2D`):** proves `L¹` integrability of both
   `‖zOfPt (x - w) - zOfPt y‖^{-2α}` and `masslessGreen2D (x - w) y` against `gauss2D δ w`.
3. **Continuity (`continuous_sgPairKernel`):** proves continuity of `sgPairKernel δ α` on
   `ℝ² × ℝ²` at every fixed `δ > 0` and `0 ≤ α < 1`.
4. **Uniform 2D Quarter-Square Integral Bound (`integral_quarterSquare_sgPairKernel_le`):**
   uses `u² + v² ≥ |u| |v|` and Tonelli to prove
   `∫_{Q₀ × Q₀} sgPairKernel δ α x y dx dy ≤ sgPairIntBound α` uniformly for ALL `δ > 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Heat-kernel smoothed 2D singular pair kernel `∫_{ℝ²} gauss2D δ w · ‖z(x - w) - z(y)‖^{-2α} dw`. -/
def sgPairKernel (δ α : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ w : ℝ × ℝ, gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * α))

/-- Uniform `δ`-independent upper bound on `∫_{Q₀ × Q₀} sgPairKernel δ α x y dx dy` for `0 ≤ α < 1`. -/
def sgPairIntBound (α : ℝ) : ℝ :=
  (1 / 16) * (2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α)) ^ 2

theorem sgPairKernel_nonneg (δ α : ℝ) (x y : ℝ × ℝ) : 0 ≤ sgPairKernel δ α x y :=
  integral_nonneg fun w => mul_nonneg (gauss2D_nonneg δ w) (Real.rpow_nonneg (norm_nonneg _) _)

theorem sgPairIntBound_pos {α : ℝ} (hα1 : α < 1) : 0 < sgPairIntBound α := by
  unfold sgPairIntBound
  have h1 : 0 < 1 - α := by linarith
  exact mul_pos (by norm_num) (sq_pos_of_pos (div_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _)) h1))

theorem norm_zOfPt_sq (u : ℝ × ℝ) : ‖zOfPt u‖ ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
  simp only [zOfPt, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im, sub_zero,
    Complex.add_im, Complex.mul_im, one_mul, zero_add]; ring

/-- AM-GM separation bound: for `0 ≤ α` and `u₁ ≠ 0, u₂ ≠ 0`,
`‖zOfPt u‖^{-2α} ≤ |u₁|^{-α} |u₂|^{-α}`. -/
theorem rpow_neg_two_mul_norm_zOfPt_le {α : ℝ} (hα : 0 ≤ α) {u : ℝ × ℝ}
    (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    ‖zOfPt u‖ ^ (-(2 * α)) ≤ |u.1| ^ (-α) * |u.2| ^ (-α) := by
  have h1 : 0 < |u.1| := abs_pos.mpr hu1
  have h2 : 0 < |u.2| := abs_pos.mpr hu2
  have hprod : 0 < |u.1| * |u.2| := mul_pos h1 h2
  have ham : |u.1| * |u.2| ≤ ‖zOfPt u‖ ^ 2 := by
    rw [norm_zOfPt_sq]; nlinarith [sq_nonneg (|u.1| - |u.2|), sq_abs u.1, sq_abs u.2]
  have hn_pos : 0 < ‖zOfPt u‖ := by nlinarith [norm_nonneg (zOfPt u), lt_of_lt_of_le hprod ham]
  have hrew : ‖zOfPt u‖ ^ (-(2 * α)) = (‖zOfPt u‖ ^ 2) ^ (-α) := by
    rw [← Real.rpow_natCast ‖zOfPt u‖ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
  rw [hrew, ← Real.mul_rpow h1.le h2.le]
  exact Real.rpow_le_rpow_of_nonpos hprod ham (neg_nonpos.mpr hα)

/-! ### 1. 1D Uniform Subcritical `L¹` Integrability Bounds -/

private lemma integrableOn_abs_rpow_Icc {α : ℝ} (hα1 : α < 1) (a b : ℝ) :
    IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Icc a b) volume := by
  have hi : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Icc (-R) R) volume := fun R hR => by
    have hpos : IntegrableOn (fun s : ℝ => s ^ (-α)) (Set.Ioc 0 R) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hneg : IntegrableOn (fun s : ℝ => (-s) ^ (-α)) (Set.Ico (-R) 0) volume := by
      have h1 := hpos.comp_neg
      have hpre : (fun s : ℝ => -s) ⁻¹' Set.Ioc 0 R = Set.Ico (-R) 0 := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
      simpa [hpre] using h1
    have h1 : IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Ioc 0 R) volume :=
      hpos.congr_fun (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
    have h2 : IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Ico (-R) 0) volume :=
      hneg.congr_fun (fun s hs => by rw [abs_of_neg hs.2]) measurableSet_Ico
    have hunion : Set.Ico (-R) 0 ∪ Set.Ioc 0 R ∪ ({0} : Set ℝ) = Set.Icc (-R) R := by
      ext s; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Icc]
      refine ⟨by rintro ((⟨p, q⟩ | ⟨p, q⟩) | rfl) <;> constructor <;> linarith, fun ⟨hl, hr⟩ => ?_⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact Or.inl (Or.inl ⟨hl, h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨h, hr⟩)
    rw [← hunion]
    have h0 : (volume.restrict ({0} : Set ℝ)) = 0 := Measure.restrict_eq_zero.mpr Real.volume_singleton
    exact (h2.union h1).union (by unfold IntegrableOn; rw [h0]; exact integrable_zero_measure)
  let R : ℝ := max (|a|) (|b|)
  refine (hi R (le_trans (abs_nonneg a) (le_max_left _ _))).mono_set fun s hs => ?_
  exact ⟨le_trans (by linarith [neg_le_abs a, le_max_left (|a|) (|b|)]) hs.1,
    le_trans hs.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩

private lemma integral_Icc_abs_rpow_symm {α : ℝ} (hα1 : α < 1) {R : ℝ} (hR : 0 < R) :
    ∫ s in Set.Icc (-R) R, |s| ^ (-α) = 2 * R ^ (1 - α) / (1 - α) := by
  have hi_Icc := integrableOn_abs_rpow_Icc hα1 (-R) R
  have hi_neg : IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Ico (-R) 0) volume :=
    hi_Icc.mono_set fun s ⟨h1, h2⟩ => ⟨h1, h2.le.trans hR.le⟩
  have hi_pos : IntegrableOn (fun s : ℝ => |s| ^ (-α)) (Set.Ioc 0 R) volume :=
    hi_Icc.mono_set fun s ⟨h1, h2⟩ => ⟨(neg_lt_zero.mpr hR).le.trans h1.le, h2⟩
  have hunion : Set.Ico (-R) 0 ∪ Set.Ioc 0 R ∪ ({0} : Set ℝ) = Set.Icc (-R) R := by
    ext s; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨by rintro ((⟨p, q⟩ | ⟨p, q⟩) | rfl) <;> constructor <;> linarith, fun ⟨hl, hr⟩ => ?_⟩
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact Or.inl (Or.inl ⟨hl, h⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨h, hr⟩)
  have hdisj1 : Disjoint (Set.Ico (-R) 0) (Set.Ioc 0 R) :=
    Set.disjoint_left.mpr fun s ⟨_, h1⟩ ⟨h2, _⟩ => by linarith
  have hdisj2 : Disjoint (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) ({0} : Set ℝ) :=
    Set.disjoint_left.mpr fun s hs h0 => by
      rw [Set.mem_singleton_iff] at h0; subst h0; rcases hs with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  have h0 : (volume.restrict ({0} : Set ℝ)) = 0 := Measure.restrict_eq_zero.mpr Real.volume_singleton
  rw [← hunion, setIntegral_union hdisj2 (measurableSet_singleton 0) (hi_neg.union hi_pos)
      (by unfold IntegrableOn; rw [h0]; exact integrable_zero_measure),
    setIntegral_union hdisj1 measurableSet_Ioc hi_neg hi_pos,
    h0, integral_zero_measure, add_zero]
  have hpos_val : ∫ s in Set.Ioc 0 R, |s| ^ (-α) = R ^ (1 - α) / (1 - α) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [abs_of_pos hs.1],
      ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith : -1 < -α))]
    rw [show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith : 1 - α ≠ 0), sub_zero]
  have hneg_val : ∫ s in Set.Ico (-R) 0, |s| ^ (-α) = ∫ s in Set.Ioc 0 R, |s| ^ (-α) := by
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1; ext s
    by_cases hs : s ∈ Set.Ioc 0 R
    · have hns : -s ∈ Set.Ico (-R) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hns, abs_neg]
    · have hns : -s ∉ Set.Ico (-R) 0 := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem hns]
  rw [hneg_val, hpos_val]; ring

private lemma setIntegral_sub_right_Icc (f : ℝ → ℝ) (a b c : ℝ) :
    ∫ t in Set.Icc a b, f (t - c) = ∫ s in Set.Icc (a - c) (b - c), f s := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_sub_right_eq_self ((Set.Icc (a - c) (b - c)).indicator f) c]
  congr 1; ext t
  by_cases ht : t ∈ Set.Icc a b
  · have htc : t - c ∈ Set.Icc (a - c) (b - c) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem htc]
  · have htc : t - c ∉ Set.Icc (a - c) (b - c) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htc]

/-- Uniform 1D power integral bound over `[-1/8, 1/8]` for all `0 ≤ α < 1` and all shifts `c ∈ ℝ`. -/
theorem integral_Icc_abs_sub_rpow_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (c : ℝ) :
    ∫ t in Set.Icc (-1 / 8 : ℝ) (1 / 8), |t - c| ^ (-α) ≤
      2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α) := by
  rw [setIntegral_sub_right_Icc (fun s => |s| ^ (-α)) (-1 / 8) (1 / 8) c]
  by_cases hc : |c| < 3 / 8
  · have hsub : Set.Icc (-1 / 8 - c) (1 / 8 - c) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      intro s ⟨h1, h2⟩; rw [abs_lt] at hc; exact ⟨by linarith, by linarith⟩
    calc ∫ s in Set.Icc (-1 / 8 - c) (1 / 8 - c), |s| ^ (-α)
        ≤ ∫ s in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |s| ^ (-α) :=
          setIntegral_mono_set (integrableOn_abs_rpow_Icc hα1 (-(1 / 2)) (1 / 2))
            (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall hsub)
      _ = 2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α) :=
          integral_Icc_abs_rpow_symm hα1 (R := 1 / 2) (by norm_num)
  · push Not at hc
    have hpt : ∀ s ∈ Set.Icc (-1 / 8 - c) (1 / 8 - c), |s| ^ (-α) ≤ (1 / 4 : ℝ) ^ (-α) := by
      intro s ⟨h1, h2⟩
      have hs_ge : (1 / 4 : ℝ) ≤ |s| := by
        rcases le_abs.mp hc with hc_pos | hc_neg
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (neg_nonpos.mpr hα)
    have h1 := setIntegral_mono_on (integrableOn_abs_rpow_Icc hα1 _ _) (integrableOn_const (by simp))
      measurableSet_Icc hpt
    have hvol : ∫ _s in Set.Icc (-1 / 8 - c) (1 / 8 - c), (1 / 4 : ℝ) ^ (-α) = (1 / 4 : ℝ) ^ (1 - α) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show (1 / 8 - c) - (-1 / 8 - c) = (1 / 4 : ℝ) by ring, ENNReal.toReal_ofReal (by norm_num)]
      conv_lhs => arg 1; rw [← Real.rpow_one (1 / 4 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), sub_eq_add_neg]
    have h1a : 0 < 1 - α := by linarith
    have h2 : (1 / 4 : ℝ) ^ (1 - α) ≤ (1 / 2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) h1a.le
    have h3 : (1 / 2 : ℝ) ^ (1 - α) ≤ 2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α) := by
      rw [le_div_iff₀ h1a]; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - α)]
    exact (h1.trans_eq hvol).trans (h2.trans h3)

/-! ### 2. Gaussian Convolution Integrability & Continuity of `sgPairKernel` -/

private lemma inv_sqrt_four_pi_double {δ : ℝ} (hδ : 0 < δ) :
    (Real.sqrt (4 * Real.pi * δ))⁻¹ = Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ := by
  have hsqrt : Real.sqrt (4 * Real.pi * (2 * δ)) = Real.sqrt 2 * Real.sqrt (4 * Real.pi * δ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  rw [hsqrt]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs4 : Real.sqrt (4 * Real.pi * δ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Shifted 1D Gaussian comparison: `gauss1D δ (a - b) ≤ √2 · exp(a² / (4δ)) · gauss1D (2δ) b`. -/
theorem gauss1D_sub_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    gauss1D δ (a - b) ≤ Real.sqrt 2 * Real.exp (a ^ 2 / (4 * δ)) * gauss1D (2 * δ) b := by
  unfold gauss1D
  have hexp : -(a - b) ^ 2 / (4 * δ) ≤ a ^ 2 / (4 * δ) + -(b ^ 2) / (4 * (2 * δ)) := by
    have hsq : 0 ≤ (b - 2 * a) ^ 2 / (8 * δ) := by positivity
    have hid : a ^ 2 / (4 * δ) + -(b ^ 2) / (4 * (2 * δ)) - (-(a - b) ^ 2 / (4 * δ)) =
        (b - 2 * a) ^ 2 / (8 * δ) := by field_simp; ring
    linarith
  have h1 : Real.exp (-(a - b) ^ 2 / (4 * δ)) ≤
      Real.exp (a ^ 2 / (4 * δ)) * Real.exp (-(b ^ 2) / (4 * (2 * δ))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
  rw [inv_sqrt_four_pi_double hδ]
  have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ := by positivity
  calc _ ≤ Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ *
          (Real.exp (a ^ 2 / (4 * δ)) * Real.exp (-(b ^ 2) / (4 * (2 * δ)))) := mul_le_mul_of_nonneg_left h1 hnn
    _ = _ := by ring

/-- Shifted 2D Gaussian comparison: `gauss2D δ (c - u) ≤ 2 · exp((c₁² + c₂²) / (4δ)) · gauss2D (2δ) u`. -/
theorem gauss2D_sub_le {δ : ℝ} (hδ : 0 < δ) (c u : ℝ × ℝ) :
    gauss2D δ (c - u) ≤ 2 * Real.exp ((c.1 ^ 2 + c.2 ^ 2) / (4 * δ)) * gauss2D (2 * δ) u := by
  have h1 := gauss1D_sub_le hδ c.1 u.1
  have h2 := gauss1D_sub_le hδ c.2 u.2
  have hprod := mul_le_mul h1 h2 (gauss1D_nonneg δ _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (gauss1D_nonneg _ _))
  have hmul : (Real.sqrt 2 * Real.exp (c.1 ^ 2 / (4 * δ)) * gauss1D (2 * δ) u.1) *
      (Real.sqrt 2 * Real.exp (c.2 ^ 2 / (4 * δ)) * gauss1D (2 * δ) u.2) =
      2 * Real.exp ((c.1 ^ 2 + c.2 ^ 2) / (4 * δ)) * gauss2D (2 * δ) u := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have he : Real.exp (c.1 ^ 2 / (4 * δ)) * Real.exp (c.2 ^ 2 / (4 * δ)) =
        Real.exp ((c.1 ^ 2 + c.2 ^ 2) / (4 * δ)) := by rw [← Real.exp_add]; congr 1; ring
    unfold gauss2D
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.exp (c.1 ^ 2 / (4 * δ)) * Real.exp (c.2 ^ 2 / (4 * δ))) *
              (gauss1D (2 * δ) u.1 * gauss1D (2 * δ) u.2) := by ring
      _ = _ := by rw [hs, he]
  simpa [gauss2D, Prod.fst_sub, Prod.snd_sub, hmul] using hprod

private lemma integrable_gauss1D_mul_abs_sub_rpow {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α)
    (hα1 : α < 1) (c : ℝ) :
    Integrable (fun w : ℝ => gauss1D δ w * |w - c| ^ (-α)) volume := by
  have hind : Integrable ((Set.Icc (c - 1) (c + 1)).indicator (fun w : ℝ => |w - c| ^ (-α))) volume := by
    have h0 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ => |s| ^ (-α))) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_abs_rpow_Icc hα1 (-1) 1)
    have hsh := h0.comp_sub_right c
    refine hsh.congr (Eventually.of_forall fun w => ?_)
    by_cases hw : w - c ∈ Set.Icc (-1 : ℝ) 1
    · have hw' : w ∈ Set.Icc (c - 1) (c + 1) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : w ∉ Set.Icc (c - 1) (c + 1) := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  have hdom : Integrable (fun w : ℝ =>
      (Real.sqrt (4 * Real.pi * δ))⁻¹ *
        (Set.Icc (c - 1) (c + 1)).indicator (fun w => |w - c| ^ (-α)) w + gauss1D δ w) volume :=
    (hind.const_mul _).add (integrable_gauss1D hδ)
  refine hdom.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact ((Continuous.measurable (by unfold gauss1D; fun_prop)).mul
      (((continuous_id.sub continuous_const).abs.measurable).pow_const (-α))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss1D_nonneg δ w) (Real.rpow_nonneg (abs_nonneg _) _))]
    by_cases hw : |w - c| ≤ 1
    · have hmem : w ∈ Set.Icc (c - 1) (c + 1) := by rw [abs_le] at hw; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hmem]
      have hg : gauss1D δ w ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ := by
        unfold gauss1D
        have hle : Real.exp (-(w ^ 2) / (4 * δ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity))
        have hpos : 0 ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (abs_nonneg (w - c)) (-α)), gauss1D_nonneg δ w]
    · push Not at hw
      have hrp : |w - c| ^ (-α) ≤ 1 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one hw.le (neg_nonpos.mpr hα)).trans_eq (Real.one_rpow (-α))
      have h1 : gauss1D δ w * |w - c| ^ (-α) ≤ gauss1D δ w := by
        simpa using mul_le_mul_of_nonneg_left hrp (gauss1D_nonneg δ w)
      have h2 : 0 ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ *
          (Set.Icc (c - 1) (c + 1)).indicator (fun w => |w - c| ^ (-α)) w :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) w)
      linarith

/-- For `δ > 0` and `0 ≤ α < 1`, `w ↦ gauss2D δ w · ‖zOfPt (x - w) - zOfPt y‖^{-2α}` is integrable. -/
theorem integrable_gauss2D_mul_rpow_norm {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hα1 : α < 1)
    (x y : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ => gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * α))) volume := by
  let c : ℝ × ℝ := x - y
  have hdom : Integrable (fun w : ℝ × ℝ =>
      (gauss1D δ w.1 * |w.1 - c.1| ^ (-α)) * (gauss1D δ w.2 * |w.2 - c.2| ^ (-α))) volume :=
    (integrable_gauss1D_mul_abs_sub_rpow hδ hα hα1 c.1).mul_prod
      (integrable_gauss1D_mul_abs_sub_rpow hδ hα hα1 c.2)
  have hae1 : ∀ᵐ w : ℝ × ℝ ∂volume, w.1 ≠ c.1 := by
    have h0 : volume ({p : ℝ × ℝ | p.1 = c.1}) = 0 := by
      have heq : {p : ℝ × ℝ | p.1 = c.1} = ({c.1} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [ae_iff]; simpa using h0
  have hae2 : ∀ᵐ w : ℝ × ℝ ∂volume, w.2 ≠ c.2 := by
    have h0 : volume ({p : ℝ × ℝ | p.2 = c.2}) = 0 := by
      have heq : {p : ℝ × ℝ | p.2 = c.2} = (Set.univ : Set ℝ) ×ˢ ({c.2} : Set ℝ) := by ext p; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    rw [ae_iff]; simpa using h0
  have hmeas : Measurable (fun w : ℝ × ℝ => gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * α))) :=
    (by unfold gauss2D gauss1D; fun_prop : Continuous _).measurable.mul
      ((by unfold zOfPt; fun_prop : Continuous _).measurable.pow_const _)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hae1, hae2] with w hw1 hw2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss2D_nonneg δ w) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hsub : zOfPt (x - w) - zOfPt y = zOfPt (c - w) := by
    unfold zOfPt; simp only [c, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  rw [hsub]
  have hrp := rpow_neg_two_mul_norm_zOfPt_le (u := c - w) hα (sub_ne_zero.mpr hw1.symm) (sub_ne_zero.mpr hw2.symm)
  simp only [Prod.fst_sub, Prod.snd_sub, abs_sub_comm c.1, abs_sub_comm c.2] at hrp
  calc gauss2D δ w * ‖zOfPt (c - w)‖ ^ (-(2 * α))
      ≤ gauss2D δ w * (|w.1 - c.1| ^ (-α) * |w.2 - c.2| ^ (-α)) :=
        mul_le_mul_of_nonneg_left hrp (gauss2D_nonneg δ w)
    _ = (gauss1D δ w.1 * |w.1 - c.1| ^ (-α)) * (gauss1D δ w.2 * |w.2 - c.2| ^ (-α)) := by
        unfold gauss2D; ring

/-- Shifted-variable formula: `sgPairKernel δ α x y = ∫ u, gauss2D δ (x - y - u) · ‖zOfPt u‖^{-2α}`. -/
theorem sgPairKernel_eq_shift (δ α : ℝ) (x y : ℝ × ℝ) :
    sgPairKernel δ α x y = ∫ u : ℝ × ℝ, gauss2D δ (x - y - u) * ‖zOfPt u‖ ^ (-(2 * α)) := by
  unfold sgPairKernel
  simp_rw [show ∀ w : ℝ × ℝ, ‖zOfPt (x - w) - zOfPt y‖ = ‖zOfPt (x - y - w)‖ from fun w => by
    congr 1; unfold zOfPt; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring]
  have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure (ℝ × ℝ)))
    (fun u => gauss2D δ (x - y - u) * ‖zOfPt u‖ ^ (-(2 * α)))
  have hadd := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure (ℝ × ℝ)))
    (fun w => gauss2D δ (x - y + w) * ‖zOfPt (-w)‖ ^ (-(2 * α))) (-(x - y))
  rw [← hneg]
  simp_rw [sub_neg_eq_add]
  rw [← hadd]
  congr 1; ext w
  rw [show x - y + (-(x - y) + w) = w by abel, show -(-(x - y) + w) = x - y - w by abel]

/-- Continuity of `sgPairKernel δ α` on `ℝ² × ℝ²` for every fixed `δ > 0` and `0 ≤ α < 1`. -/
theorem continuous_sgPairKernel {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hα1 : α < 1) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sgPairKernel δ α p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  let R : ℝ := ‖x₀ - y₀‖ + 2
  let bound : ℝ × ℝ → ℝ := fun u =>
    2 * Real.exp ((2 * R ^ 2) / (4 * δ)) * (gauss2D (2 * δ) u * ‖zOfPt u‖ ^ (-(2 * α)))
  have hbound_int : Integrable bound volume := by
    have h0 := integrable_gauss2D_mul_rpow_norm (δ := 2 * δ) (by positivity) hα hα1 0 0
    have heq : (fun u : ℝ × ℝ => gauss2D (2 * δ) u * ‖zOfPt u‖ ^ (-(2 * α))) =
        fun u : ℝ × ℝ => gauss2D (2 * δ) u * ‖zOfPt (0 - u) - zOfPt 0‖ ^ (-(2 * α)) := by
      ext u; congr 2
      have : zOfPt (0 - u) - zOfPt 0 = -zOfPt u := by unfold zOfPt; simp; ring
      rw [this, norm_neg]
    have h0' : Integrable (fun u : ℝ × ℝ => gauss2D (2 * δ) u * ‖zOfPt u‖ ^ (-(2 * α))) volume := by
      rw [heq]; exact h0
    exact h0'.const_mul _
  rw [show (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sgPairKernel δ α p.1 p.2) =
      fun p => ∫ u : ℝ × ℝ, gauss2D δ (p.1 - p.2 - u) * ‖zOfPt u‖ ^ (-(2 * α)) from
      funext fun p => sgPairKernel_eq_shift δ α p.1 p.2]
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun p =>
      ((by unfold gauss2D gauss1D; fun_prop : Continuous _).measurable.mul
        ((by unfold zOfPt; fun_prop : Continuous _).measurable.pow_const _)).aestronglyMeasurable
  · have hnhds : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (x₀, y₀), ‖p.1 - p.2‖ ≤ R := by
      have hc : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖p.1 - p.2‖) := by fun_prop
      exact (hc.continuousAt.eventually (Iio_mem_nhds (by dsimp [R]; linarith))).mono fun _ h => h.le
    filter_upwards [hnhds] with p hp
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss2D_nonneg δ _) (Real.rpow_nonneg (norm_nonneg _) _))]
    have hsq : (p.1 - p.2).1 ^ 2 + (p.1 - p.2).2 ^ 2 ≤ 2 * R ^ 2 := by
      have h1 : |(p.1 - p.2).1| ≤ R := le_trans (le_max_left _ _) hp
      have h2 : |(p.1 - p.2).2| ≤ R := le_trans (le_max_right _ _) hp
      have hs1 : (p.1 - p.2).1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 - p.2).1]) h1
      have hs2 : (p.1 - p.2).2 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 - p.2).2]) h2
      linarith
    have hg_le : gauss2D δ (p.1 - p.2 - u) ≤ 2 * Real.exp (2 * R ^ 2 / (4 * δ)) * gauss2D (2 * δ) u :=
      (gauss2D_sub_le hδ (p.1 - p.2) u).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsq (by positivity))) (by norm_num)) (gauss2D_nonneg _ _))
    calc gauss2D δ (p.1 - p.2 - u) * ‖zOfPt u‖ ^ (-(2 * α))
        ≤ (2 * Real.exp (2 * R ^ 2 / (4 * δ)) * gauss2D (2 * δ) u) * ‖zOfPt u‖ ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg (norm_nonneg _) _)
      _ = bound u := by dsimp [bound]; ring
  · exact Eventually.of_forall fun u =>
      (by unfold gauss2D gauss1D; fun_prop : Continuous _).continuousAt

/-- Polynomial Gaussian integrability: `w ↦ gauss2D δ w · ((c₁ - w₁)² + (c₂ - w₂)²)` is integrable. -/
private lemma integrable_gauss2D_mul_sq {δ : ℝ} (hδ : 0 < δ) (c : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ => gauss2D δ w * ((c.1 - w.1) ^ 2 + (c.2 - w.2) ^ 2)) volume := by
  have h1d : ∀ a : ℝ, Integrable (fun t : ℝ => gauss1D δ t * (a - t) ^ 2) volume := fun a => by
    have hdom := ((integrable_gauss1D hδ).const_mul (2 * a ^ 2)).add
      ((integrable_gauss1D (by positivity : 0 < 2 * δ)).const_mul (16 * δ * Real.sqrt 2))
    refine hdom.mono' ((by unfold gauss1D; fun_prop : Continuous _).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss1D_nonneg δ t) (sq_nonneg _))]
    have hsq : (a - t) ^ 2 ≤ 2 * a ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (a + t)]
    have ht2 : gauss1D δ t * t ^ 2 ≤ 8 * δ * Real.sqrt 2 * gauss1D (2 * δ) t := by
      have hexp_le : t ^ 2 / (8 * δ) ≤ Real.exp (t ^ 2 / (8 * δ)) := by
        linarith [Real.add_one_le_exp (t ^ 2 / (8 * δ))]
      have h1 : t ^ 2 * Real.exp (-(t ^ 2) / (4 * δ)) ≤ 8 * δ * Real.exp (-(t ^ 2) / (4 * (2 * δ))) := by
        have hmul8 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-(t ^ 2) / (4 * δ))).le)
          (by positivity : (0 : ℝ) ≤ 8 * δ)
        have hl : 8 * δ * (t ^ 2 / (8 * δ) * Real.exp (-(t ^ 2) / (4 * δ))) = t ^ 2 * Real.exp (-(t ^ 2) / (4 * δ)) := by field_simp
        have hr : 8 * δ * (Real.exp (t ^ 2 / (8 * δ)) * Real.exp (-(t ^ 2) / (4 * δ))) =
            8 * δ * Real.exp (-(t ^ 2) / (4 * (2 * δ))) := by rw [← Real.exp_add]; congr 2; ring
        linarith
      unfold gauss1D; rw [inv_sqrt_four_pi_double hδ]
      have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ := by positivity
      calc Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ * Real.exp (-(t ^ 2) / (4 * δ)) * t ^ 2
          = Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ * (t ^ 2 * Real.exp (-(t ^ 2) / (4 * δ))) := by ring
        _ ≤ Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ * (8 * δ * Real.exp (-(t ^ 2) / (4 * (2 * δ)))) :=
          mul_le_mul_of_nonneg_left h1 hnn
        _ = 8 * δ * Real.sqrt 2 * ((Real.sqrt (4 * Real.pi * (2 * δ)))⁻¹ * Real.exp (-(t ^ 2) / (4 * (2 * δ)))) := by ring
    calc gauss1D δ t * (a - t) ^ 2
        ≤ gauss1D δ t * (2 * a ^ 2 + 2 * t ^ 2) := mul_le_mul_of_nonneg_left hsq (gauss1D_nonneg δ t)
      _ = 2 * a ^ 2 * gauss1D δ t + 2 * (gauss1D δ t * t ^ 2) := by ring
      _ ≤ 2 * a ^ 2 * gauss1D δ t + 16 * δ * Real.sqrt 2 * gauss1D (2 * δ) t := by linarith
  have hA := (h1d c.1).mul_prod (integrable_gauss1D hδ)
  have hB := (integrable_gauss1D hδ).mul_prod (h1d c.2)
  rw [Measure.volume_eq_prod]
  exact (hA.add hB).congr (Eventually.of_forall fun w => by dsimp [gauss2D]; ring)

/-- For `δ > 0`, `w ↦ gauss2D δ w · masslessGreen2D (x - w) y` is integrable on `ℝ²`. -/
theorem integrable_gauss2D_mul_masslessGreen2D {δ : ℝ} (hδ : 0 < δ) (x y : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ => gauss2D δ w * masslessGreen2D (x - w) y) volume := by
  have hlog_le : ∀ r : ℝ, 0 < r → |Real.log r| ≤ 2 * r ^ (-(1 / 2 : ℝ)) + r ^ 2 := fun r hr => by
    by_cases h1 : r ≤ 1
    · rw [abs_of_nonpos (Real.log_nonpos hr.le h1)]
      have h2 : -(Real.log r) = 2 * Real.log (r ^ (-(1 / 2 : ℝ))) := by rw [Real.log_rpow hr]; ring
      nlinarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-(1 / 2 : ℝ))), sq_nonneg r]
    · push Not at h1; rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      nlinarith [Real.log_le_sub_one_of_pos hr, Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))]
  have hdom : Integrable (fun w : ℝ × ℝ =>
      (1 / (2 * Real.pi)) * (2 * (gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * (1 / 4 : ℝ)))) +
        gauss2D δ w * (((x - y).1 - w.1) ^ 2 + ((x - y).2 - w.2) ^ 2))) volume :=
    (((integrable_gauss2D_mul_rpow_norm hδ (by norm_num) (by norm_num) x y).const_mul 2).add
      (integrable_gauss2D_mul_sq hδ (x - y))).const_mul _
  have hae : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ x - y := by rw [ae_iff]; simp
  have hmeas : Measurable (fun w : ℝ × ℝ => gauss2D δ w * masslessGreen2D (x - w) y) :=
    (by unfold gauss2D gauss1D; fun_prop : Continuous _).measurable.mul
      (measurable_const.mul (Real.measurable_log.comp (by unfold zOfPt; fun_prop : Continuous _).measurable))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hae] with w hw
  have hsub : zOfPt (x - w) - zOfPt y = zOfPt (x - y - w) := by
    unfold zOfPt; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have hr_pos : 0 < ‖zOfPt (x - w) - zOfPt y‖ := by
    rw [hsub, norm_pos_iff]; intro hz
    have hsq : ‖zOfPt (x - y - w)‖ ^ 2 = 0 := by rw [hz, norm_zero, zero_pow two_ne_zero]
    rw [norm_zOfPt_sq] at hsq
    have h1 : (x - y - w).1 = 0 := by nlinarith [sq_nonneg (x - y - w).1, sq_nonneg (x - y - w).2]
    have h2 : (x - y - w).2 = 0 := by nlinarith [sq_nonneg (x - y - w).1, sq_nonneg (x - y - w).2]
    exact hw (Prod.ext (by simp only [Prod.fst_sub] at h1 ⊢; linarith) (by simp only [Prod.snd_sub] at h2 ⊢; linarith))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss2D_nonneg δ w)]
  unfold masslessGreen2D
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hnorm_sq : ‖zOfPt (x - w) - zOfPt y‖ ^ 2 = ((x - y).1 - w.1) ^ 2 + ((x - y).2 - w.2) ^ 2 := by
    rw [hsub, norm_zOfPt_sq]; simp
  rw [show (-(2 * (1 / 4 : ℝ)) : ℝ) = -(1 / 2 : ℝ) by norm_num, ← hnorm_sq]
  calc gauss2D δ w * (1 / (2 * Real.pi) * |Real.log ‖zOfPt (x - w) - zOfPt y‖|)
      ≤ gauss2D δ w * (1 / (2 * Real.pi) * (2 * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(1 / 2 : ℝ)) + ‖zOfPt (x - w) - zOfPt y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog_le _ hr_pos) (by positivity)) (gauss2D_nonneg δ w)
    _ = 1 / (2 * Real.pi) * (2 * (gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ (-(1 / 2 : ℝ))) +
          gauss2D δ w * ‖zOfPt (x - w) - zOfPt y‖ ^ 2) := by ring

/-! ### 3. Uniform `δ`-Independent Quarter-Square Integral Bound -/

private lemma continuous_gauss2D_fn (δ : ℝ) : Continuous (gauss2D δ) := by
  unfold gauss2D gauss1D; fun_prop

private lemma continuous_zOfPt_fn : Continuous zOfPt := by
  unfold zOfPt; fun_prop

private lemma lintegral_quarterSquare_rpow_norm_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (c : ℝ × ℝ) :
    ∫⁻ x in quarterSquare, ENNReal.ofReal (‖zOfPt (x - c)‖ ^ (-(2 * α))) ≤
      ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α)) ^ 2) := by
  let I : Set ℝ := Set.Icc (-1 / 8 : ℝ) (1 / 8)
  let B : ℝ := 2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α)
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (by linarith)
  have hQ_prod : (volume.restrict quarterSquare : Measure (ℝ × ℝ)) =
      (volume.restrict I).prod (volume.restrict I) := by
    unfold quarterSquare; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hae1 : ∀ᵐ x : ℝ × ℝ ∂volume.restrict quarterSquare, x.1 ≠ c.1 := by
    have h0 : volume ({x : ℝ × ℝ | x.1 = c.1}) = 0 := by
      rw [show {x : ℝ × ℝ | x.1 = c.1} = ({c.1} : Set ℝ) ×ˢ Set.univ by ext x; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact ae_restrict_of_ae (by rw [ae_iff]; simpa using h0)
  have hae2 : ∀ᵐ x : ℝ × ℝ ∂volume.restrict quarterSquare, x.2 ≠ c.2 := by
    have h0 : volume ({x : ℝ × ℝ | x.2 = c.2}) = 0 := by
      rw [show {x : ℝ × ℝ | x.2 = c.2} = Set.univ ×ˢ ({c.2} : Set ℝ) by ext x; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact ae_restrict_of_ae (by rw [ae_iff]; simpa using h0)
  have hstep1 : ∫⁻ x in quarterSquare, ENNReal.ofReal (‖zOfPt (x - c)‖ ^ (-(2 * α))) ≤
      ∫⁻ x in quarterSquare, ENNReal.ofReal (|x.1 - c.1| ^ (-α)) * ENNReal.ofReal (|x.2 - c.2| ^ (-α)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae1, hae2] with x hx1 hx2
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal
      (rpow_neg_two_mul_norm_zOfPt_le (u := x - c) hα (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2))
  refine hstep1.trans ?_
  have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (|t - c.1| ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).abs.measurable.pow_const _)
  have hm2 : Measurable (fun t : ℝ => ENNReal.ofReal (|t - c.2| ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).abs.measurable.pow_const _)
  rw [hQ_prod, lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
  have h1d : ∀ a : ℝ, ∫⁻ t in I, ENNReal.ofReal (|t - a| ^ (-α)) ≤ ENNReal.ofReal B := fun a => by
    have hi : IntegrableOn (fun t : ℝ => |t - a| ^ (-α)) I volume := by
      rw [← integrable_indicator_iff measurableSet_Icc]
      have h0 := ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_abs_rpow_Icc hα1 (-1 / 8 - a) (1 / 8 - a))).comp_sub_right a
      refine h0.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t - a ∈ Set.Icc (-1 / 8 - a) (1 / 8 - a)
      · have ht' : t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
      · have ht' : t ∉ Set.Icc (-1 / 8 : ℝ) (1 / 8) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (integral_Icc_abs_sub_rpow_le hα hα1 a)
  exact (mul_le_mul' (h1d c.1) (h1d c.2)).trans_eq (by rw [← ENNReal.ofReal_mul hB_nn, sq])

private lemma lintegral_quarterSquare_sq_slice_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (w : ℝ × ℝ) :
    ∫⁻ p in quarterSquare ×ˢ quarterSquare,
      ENNReal.ofReal (‖zOfPt (p.1 - w) - zOfPt p.2‖ ^ (-(2 * α))) ≤
      ENNReal.ofReal (sgPairIntBound α) := by
  let B : ℝ := 2 * (1 / 2 : ℝ) ^ (1 - α) / (1 - α)
  have hprod_eq : (volume.restrict (quarterSquare ×ˢ quarterSquare) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) =
      (volume.restrict quarterSquare).prod (volume.restrict quarterSquare) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hmeas_w : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (‖zOfPt (p.1 - w) - zOfPt p.2‖ ^ (-(2 * α)))) :=
    ENNReal.measurable_ofReal.comp
      ((((continuous_zOfPt_fn.comp (continuous_fst.sub continuous_const)).sub
          (continuous_zOfPt_fn.comp continuous_snd)).norm.measurable).pow_const _)
  rw [hprod_eq, lintegral_prod_symm _ hmeas_w.aemeasurable]
  have hy_bound : ∀ y : ℝ × ℝ,
      ∫⁻ x in quarterSquare, ENNReal.ofReal (‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * α))) ≤
        ENNReal.ofReal (B ^ 2) := fun y => by
    have hrew : ∀ x : ℝ × ℝ, ‖zOfPt (x - w) - zOfPt y‖ = ‖zOfPt (x - (w + y))‖ := fun x => by
      congr 1; unfold zOfPt; simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; push_cast; ring
    simp_rw [hrew]; exact lintegral_quarterSquare_rpow_norm_le hα hα1 (w + y)
  have hvQ : volume quarterSquare = ENNReal.ofReal (1 / 16 : ℝ) := by
    unfold quarterSquare
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show (1 / 8 : ℝ) - (-1 / 8) = 1 / 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  calc ∫⁻ y in quarterSquare, ∫⁻ x in quarterSquare,
          ENNReal.ofReal (‖zOfPt (x - w) - zOfPt y‖ ^ (-(2 * α)))
      ≤ ∫⁻ _y in quarterSquare, ENNReal.ofReal (B ^ 2) := lintegral_mono hy_bound
    _ = ENNReal.ofReal (B ^ 2) * volume quarterSquare := by rw [setLIntegral_const]
    _ = ENNReal.ofReal (sgPairIntBound α) := by
        rw [hvQ, ← ENNReal.ofReal_mul (sq_nonneg B), mul_comm (B ^ 2)]; rfl

/-- Uniform 2D quarter-square integral bound: for ALL `δ > 0` and ALL `0 ≤ α < 1`,
`∫_{Q₀ × Q₀} sgPairKernel δ α x y dx dy ≤ sgPairIntBound α`. -/
theorem integral_quarterSquare_sgPairKernel_le {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hα1 : α < 1) :
    ∫ p in quarterSquare ×ˢ quarterSquare, sgPairKernel δ α p.1 p.2 ≤ sgPairIntBound α := by
  have hint_Q : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sgPairKernel δ α p.1 p.2)
      (quarterSquare ×ˢ quarterSquare) volume :=
    (continuous_sgPairKernel hδ hα hα1).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hlin_le : ∫⁻ p in quarterSquare ×ˢ quarterSquare, ENNReal.ofReal (sgPairKernel δ α p.1 p.2) ≤
      ENNReal.ofReal (sgPairIntBound α) := by
    let F : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ≥0∞ := fun p w =>
      ENNReal.ofReal (gauss2D δ w * ‖zOfPt (p.1 - w) - zOfPt p.2‖ ^ (-(2 * α)))
    have hinner : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ENNReal.ofReal (sgPairKernel δ α p.1 p.2) =
        ∫⁻ w : ℝ × ℝ, F p w := fun p =>
      ofReal_integral_eq_lintegral_ofReal (integrable_gauss2D_mul_rpow_norm hδ hα hα1 p.1 p.2)
        (Eventually.of_forall fun w => mul_nonneg (gauss2D_nonneg δ w) (Real.rpow_nonneg (norm_nonneg _) _))
    have hmeas_j : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => F q.1 q.2) := by
      have hc1 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => gauss2D δ q.2) :=
        (continuous_gauss2D_fn δ).comp continuous_snd
      have hc2 : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => ‖zOfPt (q.1.1 - q.2) - zOfPt q.1.2‖) :=
        ((continuous_zOfPt_fn.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).sub
          (continuous_zOfPt_fn.comp (continuous_snd.comp continuous_fst))).norm
      exact ENNReal.measurable_ofReal.comp (hc1.measurable.mul (hc2.measurable.pow_const (-(2 * α))))
    have hswap : ∫⁻ p in quarterSquare ×ˢ quarterSquare, ∫⁻ w : ℝ × ℝ, F p w =
        ∫⁻ w : ℝ × ℝ, ∫⁻ p in quarterSquare ×ˢ quarterSquare, F p w :=
      (MeasureTheory.lintegral_prod (μ := volume.restrict (quarterSquare ×ˢ quarterSquare))
        (ν := volume) (fun q => F q.1 q.2) hmeas_j.aemeasurable).symm.trans
      (MeasureTheory.lintegral_prod_symm (μ := volume.restrict (quarterSquare ×ˢ quarterSquare))
        (ν := volume) (fun q => F q.1 q.2) hmeas_j.aemeasurable)
    have hslice : ∀ w : ℝ × ℝ,
        ∫⁻ p in quarterSquare ×ˢ quarterSquare, F p w ≤
        ENNReal.ofReal (gauss2D δ w) * ENNReal.ofReal (sgPairIntBound α) := fun w =>
      (lintegral_congr fun p => ENNReal.ofReal_mul (gauss2D_nonneg δ w)).le.trans
        ((lintegral_const_mul' (ENNReal.ofReal (gauss2D δ w))
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (‖zOfPt (p.1 - w) - zOfPt p.2‖ ^ (-(2 * α))))
          ENNReal.ofReal_ne_top).le.trans
        (mul_le_mul' le_rfl (lintegral_quarterSquare_sq_slice_le hα hα1 w)))
    have hgauss_one : ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (gauss2D δ w) = 1 :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_gauss2D hδ)
        (Eventually.of_forall fun w => gauss2D_nonneg δ w)).symm.trans
        (by rw [integral_gauss2D hδ, ENNReal.ofReal_one])
    refine (lintegral_congr hinner).le.trans (hswap.le.trans ?_)
    exact (lintegral_mono hslice).trans
      ((lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).le.trans_eq
        ((congrArg (· * ENNReal.ofReal (sgPairIntBound α)) hgauss_one).trans (one_mul _)))
  have hof : ENNReal.ofReal (∫ p in quarterSquare ×ˢ quarterSquare, sgPairKernel δ α p.1 p.2) =
      ∫⁻ p in quarterSquare ×ˢ quarterSquare, ENNReal.ofReal (sgPairKernel δ α p.1 p.2) :=
    ofReal_integral_eq_lintegral_ofReal hint_Q
      (Eventually.of_forall fun p => sgPairKernel_nonneg δ α p.1 p.2)
  exact (ENNReal.ofReal_le_ofReal_iff (sgPairIntBound_pos hα1).le).mp (hof.le.trans hlin_le)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
