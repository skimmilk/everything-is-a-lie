/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.BesselK0SmallArg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# 2D Polar-Coordinate Reduction & Universal Dimensionless Adam Constant `I_{K₀}`

Provides the 2D radial polar-coordinate integration lemmas on `ℝ × ℝ` and establishes global
integrability and certified rational bounds for the universal dimensionless constant appearing
in the `O(m_f²)` `θ`-dependent chiral susceptibility difference of the massive 2D Schwinger model
(Adam 1997, `hep-ph/9507331`):

1. **2D Polar-Coordinate Reduction (`integrable_radial_of_Ioi`, `integral_radial_eq_two_pi_mul`,
   `setIntegral_radial_ge_eq_two_pi_mul`):**
   reduces 2D Lebesgue integrals of radial functions `x ↦ g(|x|)` on `ℝ²` and `{|x| ≥ ε}` to
   `2π ∫ r g(r) dr` via `Mathlib.Analysis.SpecialFunctions.PolarCoord`.
2. **Universal Dimensionless Integrals & Certified Rational Bounds (`adamUniversalIntegral`,
   `adamRadialIntegral`, `adamUniversalIntegral_bounds`, `adamRadialIntegral_bounds`,
   `adamPrefactor_mul_bounds`):**
   - 2D planar integral `adamUniversalIntegral := ∫_{ℝ²} (1 - e^{-2 K₀(|y|)}) d²y` (numerical
     value `≈ 8.9139`): proved globally integrable with `2 < adamUniversalIntegral < 12`.
   - 1D radial integral `adamRadialIntegral := ∫₀^∞ r (1 - e^{-2 K₀(r)}) dr = I_{K₀} / (2π)`
     (numerical value `≈ 1.4187`): proved `3 / 10 < adamRadialIntegral < 2`.
   - Overall `e`-independent prefactor product `(e^{2γ} / (4π²)) * I_{K₀}` (numerical value
     `≈ 0.7163`): proved `1 / 10 < (e^{2γ} / (4π²)) * adamUniversalIntegral < 3 / 2`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. 2D Radial Polar-Coordinate Integration Lemmas -/

lemma euclidDist2D_polarCoord_symm {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    euclidDist2D (polarCoord.symm p) = p.1 := by
  have hr : 0 < p.1 := hp.1
  unfold euclidDist2D
  simp only [polarCoord_symm_apply]
  have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = p.1 ^ 2 := mul_one _
  rw [htrig, Real.sqrt_sq hr.le]

/-- **2D Polar-Coordinate Integrability Criterion for Radial Functions:**
if `x ↦ g(|x|)` is `AEStronglyMeasurable` on `ℝ²` and `r ↦ r * g r` is integrable on `(0, ∞)`,
then `x ↦ g(|x|)` is globally integrable on `ℝ²`. -/
theorem integrable_radial_of_Ioi {g : ℝ → ℝ}
    (hm : AEStronglyMeasurable (fun x : ℝ × ℝ => g (euclidDist2D x)) volume)
    (hint : IntegrableOn (fun r : ℝ => r * g r) (Set.Ioi (0 : ℝ)) volume) :
    Integrable (fun x : ℝ × ℝ => g (euclidDist2D x)) volume := by
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hpol := lintegral_comp_polarCoord_symm (fun x : ℝ × ℝ => ‖g (euclidDist2D x)‖ₑ)
  rw [← hpol]
  have hcongr : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖g (euclidDist2D (polarCoord.symm p))‖ₑ) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, ‖p.1 * g p.1‖ₑ := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [euclidDist2D_polarCoord_symm hp, smul_eq_mul, enorm_mul, Real.enorm_of_nonneg hp.1.le]
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.lintegral_prod (f := fun p : ℝ × ℝ => ‖p.1 * g p.1‖ₑ)
      (hint.aestronglyMeasurable.comp_fst.enorm)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top hint.2 ENNReal.ofReal_lt_top

/-- **2D Polar-Coordinate Integral Formula for Radial Functions on `ℝ²`:**
`∫ x : ℝ × ℝ, g (euclidDist2D x) = 2π * ∫ r in Set.Ioi 0, r * g r`. -/
theorem integral_radial_eq_two_pi_mul (g : ℝ → ℝ) :
    ∫ x : ℝ × ℝ, g (euclidDist2D x) =
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * g r := by
  rw [← integral_comp_polarCoord_symm]
  have hcongr : (∫ p in polarCoord.target, p.1 • g (euclidDist2D (polarCoord.symm p))) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (p.1 * g p.1) * (1 : ℝ) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [euclidDist2D_polarCoord_symm hp, smul_eq_mul, mul_one]
  rw [hcongr, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ => r * g r) (g := fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- **2D Polar-Coordinate Integral Formula on `{x ∈ ℝ² | ε ≤ |x|}` (`ε > 0`):**
`∫ x in {x | ε ≤ |x|}, g (euclidDist2D x) = 2π * ∫ r in Set.Ioi ε, r * g r`. -/
theorem setIntegral_radial_ge_eq_two_pi_mul {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) :
    (∫ x in {x : ℝ × ℝ | ε ≤ euclidDist2D x}, g (euclidDist2D x)) =
      2 * Real.pi * ∫ r in Set.Ioi ε, r * g r := by
  have hmeas : MeasurableSet {x : ℝ × ℝ | ε ≤ euclidDist2D x} :=
    measurableSet_le measurable_const (by unfold euclidDist2D; fun_prop)
  rw [← integral_indicator hmeas]
  have hfun : Set.indicator {x : ℝ × ℝ | ε ≤ euclidDist2D x} (fun x => g (euclidDist2D x)) =
      fun x => (if ε ≤ euclidDist2D x then g (euclidDist2D x) else 0) :=
    funext fun x => by simp [Set.indicator]
  rw [hfun, integral_radial_eq_two_pi_mul (fun r => if ε ≤ r then g r else 0)]
  congr 1
  have hsub : (∫ r in Set.Ioi (0 : ℝ), r * (if ε ≤ r then g r else 0)) =
      ∫ r in Set.Ioi (0 : ℝ), Set.indicator (Set.Ici ε) (fun r => r * g r) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    by_cases h : ε ≤ r <;> simp [h]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici ε = Set.Ici ε :=
    Set.inter_eq_right.mpr fun r hr => lt_of_lt_of_le hε hr
  rw [hsub, setIntegral_indicator measurableSet_Ici, hinter, integral_Ici_eq_integral_Ioi]

/-! ### 2. Universal Dimensionless Adam Integrals `I_{K₀}` & Certified Rational Bounds -/

/-- 1D radial Adam integral `∫₀^∞ r (1 - e^{-2 K₀(r)}) dr = I_{K₀} / (2π)` (numerical value `≈ 1.4187`). -/
def adamRadialIntegral : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 r))

/-- 2D planar universal dimensionless Adam integral
`I_{K₀} := ∫_{ℝ²} (1 - e^{-2 K₀(|y|)}) d²y = 2π ∫₀^∞ r (1 - e^{-2 K₀(r)}) dr` (numerical value `≈ 8.9139`). -/
def adamUniversalIntegral : ℝ :=
  ∫ y : ℝ × ℝ, (1 - Real.exp (-2 * besselK0 (euclidDist2D y)))

private lemma integrableOn_r_add_one_mul_exp_neg_Ioi :
    IntegrableOn (fun r : ℝ => (r + 1) * Real.exp (-r)) (Set.Ioi (1 : ℝ)) volume := by
  have h1 : IntegrableOn (fun r : ℝ => r * Real.exp (-r)) (Set.Ioi (1 : ℝ)) volume := by
    have h := (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) zero_lt_one).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 ≤ r := (lt_trans zero_lt_one hr).le
    simp [Real.rpow_one]
  have h2 : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Set.Ioi (1 : ℝ)) volume := by
    simpa [neg_mul, one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
  exact (h1.add h2).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
    dsimp only [Pi.add_apply]; ring)

/-- Radial integrability of `r ↦ r * (1 - e^{-2 K₀(r)})` on `(0, ∞)`. -/
theorem integrableOn_radial_one_sub_exp_neg_two_besselK0 :
    IntegrableOn (fun r : ℝ => r * (1 - Real.exp (-2 * besselK0 r))) (Set.Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r * (1 - Real.exp (-2 * besselK0 r)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ContinuousOn.mul continuousOn_id (continuousOn_const.sub
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_besselK0)))).aestronglyMeasurable
      measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hK := besselK0_pos hr.1
    have h1 : 0 ≤ 1 - Real.exp (-2 * besselK0 r) := by
      linarith [Real.exp_le_one_iff.mpr (show -2 * besselK0 r ≤ 0 by linarith)]
    have h2 : 1 - Real.exp (-2 * besselK0 r) ≤ 1 := by linarith [Real.exp_pos (-2 * besselK0 r)]
    rw [Real.norm_of_nonneg (mul_nonneg hr.1.le h1)]
    nlinarith [hr.2]
  · have hdom : IntegrableOn (fun r : ℝ => (Real.sqrt (2 * Real.pi) / 2) * ((r + 1) * Real.exp (-r)))
        (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_r_add_one_mul_exp_neg_Ioi.const_mul _
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hK := besselK0_pos hr0
    have hnn : 0 ≤ 1 - Real.exp (-2 * besselK0 r) := by
      linarith [Real.exp_le_one_iff.mpr (show -2 * besselK0 r ≤ 0 by linarith)]
    have hle1 : 1 - Real.exp (-2 * besselK0 r) ≤ 2 * besselK0 r := by
      linarith [Real.add_one_le_exp (-2 * besselK0 r)]
    have hbd := two_besselK0_le_exp_div_sqrt hr0
    have hamgm : Real.sqrt r ≤ (r + 1) / 2 := by
      have hsq : 0 ≤ (Real.sqrt r - 1) ^ 2 := sq_nonneg _
      have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg hr0.le hnn)]
    calc r * (1 - Real.exp (-2 * besselK0 r))
        ≤ r * (2 * besselK0 r) := mul_le_mul_of_nonneg_left hle1 hr0.le
      _ ≤ r * (Real.sqrt (2 * Real.pi / r) * Real.exp (-r)) := mul_le_mul_of_nonneg_left hbd hr0.le
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt r * Real.exp (-r) := by
          rw [Real.sqrt_div (by positivity)]
          have hsq : r / Real.sqrt r = Real.sqrt r := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hr0).ne', Real.mul_self_sqrt hr0.le]
          calc r * (Real.sqrt (2 * Real.pi) / Real.sqrt r * Real.exp (-r))
              = Real.sqrt (2 * Real.pi) * (r / Real.sqrt r) * Real.exp (-r) := by ring
            _ = Real.sqrt (2 * Real.pi) * Real.sqrt r * Real.exp (-r) := by rw [hsq]
      _ ≤ Real.sqrt (2 * Real.pi) * ((r + 1) / 2) * Real.exp (-r) := by gcongr
      _ = (Real.sqrt (2 * Real.pi) / 2) * ((r + 1) * Real.exp (-r)) := by ring

/-- Global `ℝ²` integrability of `y ↦ 1 - e^{-2 K₀(|y|)}`. -/
theorem integrable_one_sub_exp_neg_two_besselK0 :
    Integrable (fun y : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (euclidDist2D y))) volume := by
  have hm : AEStronglyMeasurable (fun y : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (euclidDist2D y))) volume := by
    have hcont : ContinuousOn (fun y : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (euclidDist2D y)))
        ({(0, 0)}ᶜ) := by
      refine continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_besselK0.comp ?_ fun y hy => euclidDist2D_pos hy)))
      unfold euclidDist2D; fun_prop
    have hae : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_univ, compl_compl]; simp
    have hm_res : AEStronglyMeasurable
        (fun y : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (euclidDist2D y)))
        (volume.restrict {(0, 0)}ᶜ) :=
      hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    rwa [Measure.restrict_congr_set hae, Measure.restrict_univ] at hm_res
  exact integrable_radial_of_Ioi hm integrableOn_radial_one_sub_exp_neg_two_besselK0

/-- Exact polar-coordinate identity `adamUniversalIntegral = 2π * adamRadialIntegral`. -/
theorem adamUniversalIntegral_eq_two_pi_mul_radial :
    adamUniversalIntegral = 2 * Real.pi * adamRadialIntegral :=
  integral_radial_eq_two_pi_mul (fun r => 1 - Real.exp (-2 * besselK0 r))

private lemma one_sub_exp_neg_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - Real.exp (-x) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  have hinv : (Real.exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ := inv_anti₀ hpos (by linarith)
  linarith

private lemma cosh_le_of_mem_Icc {u b : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b) :
    Real.cosh u ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp b := Real.exp_le_exp.mpr hub
  have h2 : Real.exp (-u) - Real.exp (-b) ≤ Real.exp b - Real.exp u := by
    have hprod : 0 ≤ (Real.exp b - Real.exp u) * (1 - Real.exp (-(u + b))) :=
      mul_nonneg (by linarith) (by linarith [Real.exp_le_one_iff.mpr (show -(u + b) ≤ 0 by linarith)])
    have he1 : Real.exp b * Real.exp (-(u + b)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp u * Real.exp (-(u + b)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  linarith

private lemma exp_one_bounds : (271 / 100 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 11 / 4 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma exp_half_bounds : (8 / 5 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 5 / 3 := by
  have he := exp_one_bounds
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  constructor <;> nlinarith [Real.exp_pos (1 / 2)]

private lemma cosh_half_le : Real.cosh (1 / 2) ≤ 5 / 4 := by
  have h := exp_half_bounds
  rw [Real.cosh_eq, Real.exp_neg]
  have hinv : (Real.exp (1 / 2))⁻¹ < 5 / 8 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

private lemma cosh_one_le : Real.cosh 1 ≤ 7 / 4 := by
  have h := exp_one_bounds
  rw [Real.cosh_eq, Real.exp_neg]
  have hinv : (Real.exp 1)⁻¹ < 100 / 271 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

private lemma cosh_three_halves_le : Real.cosh (3 / 2) ≤ 5 / 2 := by
  have h1 := exp_one_bounds
  have h2 := exp_half_bounds
  have h32 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [Real.cosh_eq, Real.exp_neg, h32]
  have hprod_hi : Real.exp 1 * Real.exp (1 / 2) < 55 / 12 := by nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
  have hprod_lo : 4 < Real.exp 1 * Real.exp (1 / 2) := by nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
  have hinv : (Real.exp 1 * Real.exp (1 / 2))⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma setIntegral_exp_neg_mul_cosh_ge {r a b M : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hab : a ≤ b) (hM : Real.cosh b ≤ M) :
    (b - a) * Real.exp (-r * M) ≤ ∫ u in Set.Ioc a b, Real.exp (-r * Real.cosh u) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-r * Real.cosh u)) (Set.Ioc a b) volume :=
    (integrable_exp_neg_mul_cosh hr).integrableOn
  have hle := setIntegral_mono_on (integrableOn_const (C := Real.exp (-r * M)) (hs := measure_Ioc_lt_top.ne))
    hint measurableSet_Ioc fun u hu =>
      Real.exp_le_exp.mpr (by nlinarith [(cosh_le_of_mem_Icc (ha.trans hu.1.le) hu.2).trans hM])
  simpa [Measure.real_def, Real.volume_Ioc, hab] using hle

private lemma besselK0_one_ge : (1 / 4 : ℝ) ≤ besselK0 1 := by
  have he := exp_one_bounds
  have hh := exp_half_bounds
  have hinv1 : (4 / 11 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
  have hinv2 : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hinv4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have h4 : Real.exp (1 / 4) < 4 / 3 := by
      have hsq : Real.exp (1 / 4) ^ 2 = Real.exp (1 / 2) := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 4)]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have h1 := setIntegral_exp_neg_mul_cosh_ge zero_lt_one le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) cosh_half_le
  have h2 := setIntegral_exp_neg_mul_cosh_ge zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) cosh_one_le
  have h3 := setIntegral_exp_neg_mul_cosh_ge zero_lt_one zero_le_one
    (by norm_num : (1 : ℝ) ≤ 3 / 2) cosh_three_halves_le
  have hint := (integrable_exp_neg_mul_cosh zero_lt_one).integrableOn (s := Set.Ioi 0)
  have hunion : (∫ u in Set.Ioc (0 : ℝ) (3 / 2), Real.exp (-1 * Real.cosh u)) =
      (∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-1 * Real.cosh u)) +
      (∫ u in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-1 * Real.cosh u)) +
      (∫ u in Set.Ioc (1 : ℝ) (3 / 2), Real.exp (-1 * Real.cosh u)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num : (1 : ℝ) ≤ 3 / 2),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (fun u hu => hu.1)) (hint.mono_set (fun u hu => lt_trans zero_lt_one hu.1)),
      ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (fun u hu => hu.1)) (hint.mono_set (fun u hu => lt_trans (by norm_num) hu.1))]
  have hle_K : (∫ u in Set.Ioc (0 : ℝ) (3 / 2), Real.exp (-1 * Real.cosh u)) ≤ besselK0 1 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun u hu => hu.1)
  have he54 : (3 / 11 : ℝ) ≤ Real.exp (-1 * (5 / 4)) := by
    rw [show (-1 : ℝ) * (5 / 4) = -1 + -(1 / 4) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (-1), Real.exp_pos (-(1 / 4))]
  have he74 : (9 / 55 : ℝ) ≤ Real.exp (-1 * (7 / 4)) := by
    rw [show (-1 : ℝ) * (7 / 4) = (-1 * (5 / 4)) + -(1 / 2) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (-1 * (5 / 4)), Real.exp_pos (-(1 / 2))]
  have he2 : (16 / 121 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]; nlinarith
  have he52 : (48 / 605 : ℝ) ≤ Real.exp (-1 * (5 / 2)) := by
    rw [show (-1 : ℝ) * (5 / 2) = -2 + -(1 / 2) by norm_num, Real.exp_add]; nlinarith
  linarith

private lemma besselK0_two_ge : (1 / 20 : ℝ) ≤ besselK0 2 := by
  have he := exp_one_bounds
  have hh := exp_half_bounds
  have hinv1 : (4 / 11 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
  have hinv2 : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have he2 : (16 / 121 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]; nlinarith
  have he52 : (48 / 605 : ℝ) ≤ Real.exp (-2 * (5 / 4)) := by
    rw [show (-2 : ℝ) * (5 / 4) = -2 + -(1 / 2) by norm_num, Real.exp_add]; nlinarith
  have he72 : (192 / 6655 : ℝ) ≤ Real.exp (-2 * (7 / 4)) := by
    rw [show (-2 : ℝ) * (7 / 4) = (-2 * (5 / 4)) + -1 by norm_num, Real.exp_add]; nlinarith
  have h1 := setIntegral_exp_neg_mul_cosh_ge two_pos le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) cosh_half_le
  have h2 := setIntegral_exp_neg_mul_cosh_ge two_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) cosh_one_le
  have hint := (integrable_exp_neg_mul_cosh two_pos).integrableOn (s := Set.Ioi 0)
  have hunion : (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-2 * Real.cosh u)) =
      (∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-2 * Real.cosh u)) +
      (∫ u in Set.Ioc (1 / 2 : ℝ) 1, Real.exp (-2 * Real.cosh u)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (fun u hu => hu.1)) (hint.mono_set (fun u hu => lt_trans (by norm_num) hu.1))]
  have hle_K : (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-2 * Real.cosh u)) ≤ besselK0 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun u hu => hu.1)
  linarith

/-- **Explicit Rational Bounds on the 2D Planar Universal Adam Integral `I_{K₀}`:**
`2 < adamUniversalIntegral < 12` (true value `≈ 8.9139`), in particular `0 < adamUniversalIntegral`. -/
theorem adamUniversalIntegral_bounds :
    (2 : ℝ) < adamUniversalIntegral ∧ adamUniversalIntegral < 12 := by
  rw [adamUniversalIntegral_eq_two_pi_mul_radial]
  unfold adamRadialIntegral
  have hint := integrableOn_radial_one_sub_exp_neg_two_besselK0
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * (1 - Real.exp (-2 * besselK0 r)) := fun r hr =>
    mul_nonneg hr.le (by linarith [Real.exp_le_one_iff.mpr (show -2 * besselK0 r ≤ 0 by linarith [besselK0_pos hr])])
  constructor
  · have hsplit : (∫ r in Set.Ioc (0 : ℝ) 2, r * (1 - Real.exp (-2 * besselK0 r))) =
        (∫ r in Set.Ioc (0 : ℝ) 1, r * (1 - Real.exp (-2 * besselK0 r))) +
        (∫ r in Set.Ioc (1 : ℝ) 2, r * (1 - Real.exp (-2 * besselK0 r))) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint.mono_set Set.Ioc_subset_Ioi_self)
          (hint.mono_set (fun r hr => lt_trans zero_lt_one hr.1))]
    have hle_all : (∫ r in Set.Ioc (0 : ℝ) 2, r * (1 - Real.exp (-2 * besselK0 r))) ≤
        ∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 r)) :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hI1 : (5 / 13 : ℝ) * (1 / 2) ≤ ∫ r in Set.Ioc (0 : ℝ) 1, r * (1 - Real.exp (-2 * besselK0 r)) := by
      have hconst : (∫ r in Set.Ioc (0 : ℝ) 1, r * (5 / 13 : ℝ)) = (5 / 13 : ℝ) * (1 / 2) := by
        rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, integral_id]; ring
      rw [← hconst]
      refine setIntegral_mono_on ((continuous_id.mul continuous_const).integrableOn_Ioc)
        (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr => ?_
      have hK : (1 / 4 : ℝ) ≤ besselK0 r := besselK0_one_ge.trans (besselK0_anti hr.1 hr.2)
      have h1 : (5 / 13 : ℝ) ≤ 1 - Real.exp (-(1 / 2)) := by
        have := one_sub_exp_neg_ge_quad (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
      have h2 : 1 - Real.exp (-(1 / 2)) ≤ 1 - Real.exp (-2 * besselK0 r) := by
        linarith [Real.exp_le_exp.mpr (show -2 * besselK0 r ≤ -(1 / 2) by linarith)]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hr.1.le
    have hI2 : (21 / 221 : ℝ) * (3 / 2) ≤ ∫ r in Set.Ioc (1 : ℝ) 2, r * (1 - Real.exp (-2 * besselK0 r)) := by
      have hconst : (∫ r in Set.Ioc (1 : ℝ) 2, r * (21 / 221 : ℝ)) = (21 / 221 : ℝ) * (3 / 2) := by
        rw [integral_mul_const, ← intervalIntegral.integral_of_le one_le_two, integral_id]; norm_num
      rw [← hconst]
      refine setIntegral_mono_on ((continuous_id.mul continuous_const).integrableOn_Ioc)
        (hint.mono_set (fun r hr => lt_trans zero_lt_one hr.1)) measurableSet_Ioc fun r hr => ?_
      have hr0 : 0 < r := lt_trans zero_lt_one hr.1
      have hK : (1 / 20 : ℝ) ≤ besselK0 r := besselK0_two_ge.trans (besselK0_anti hr0 hr.2)
      have h1 : (21 / 221 : ℝ) ≤ 1 - Real.exp (-(1 / 10)) := by
        have := one_sub_exp_neg_ge_quad (by norm_num : (0 : ℝ) ≤ 1 / 10); linarith
      have h2 : 1 - Real.exp (-(1 / 10)) ≤ 1 - Real.exp (-2 * besselK0 r) := by
        linarith [Real.exp_le_exp.mpr (show -2 * besselK0 r ≤ -(1 / 10) by linarith)]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hr0.le
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    nlinarith [hsplit, hle_all, hI1, hI2]
  · have hsplit : (∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 r))) =
        (∫ r in Set.Ioc (0 : ℝ) 1, r * (1 - Real.exp (-2 * besselK0 r))) +
        (∫ r in Set.Ioi (1 : ℝ), r * (1 - Real.exp (-2 * besselK0 r))) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have hU1 : (∫ r in Set.Ioc (0 : ℝ) 1, r * (1 - Real.exp (-2 * besselK0 r))) ≤ 1 / 2 := by
      have hval : (∫ r in Set.Ioc (0 : ℝ) 1, r) = 1 / 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
      rw [← hval]
      refine setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
        continuous_id.integrableOn_Ioc measurableSet_Ioc fun r hr => ?_
      have hle : 1 - Real.exp (-2 * besselK0 r) ≤ 1 := by linarith [Real.exp_pos (-2 * besselK0 r)]
      nlinarith [hr.1]
    have hU2 : (∫ r in Set.Ioi (1 : ℝ), r * (1 - Real.exp (-2 * besselK0 r))) ≤
        (3 / 2) * Real.sqrt (2 * Real.pi) * Real.exp (-1) := by
      have htail_int : IntegrableOn (fun r : ℝ => (Real.sqrt (2 * Real.pi) / 2) * ((r + 1) * Real.exp (-r)))
          (Set.Ioi (1 : ℝ)) volume :=
        integrableOn_r_add_one_mul_exp_neg_Ioi.const_mul _
      have hle := setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        htail_int measurableSet_Ioi fun r hr => by
          have hr0 : 0 < r := lt_trans zero_lt_one hr
          have hle1 : 1 - Real.exp (-2 * besselK0 r) ≤ 2 * besselK0 r := by
            linarith [Real.add_one_le_exp (-2 * besselK0 r)]
          have hbd := two_besselK0_le_exp_div_sqrt hr0
          have hamgm : Real.sqrt r ≤ (r + 1) / 2 := by
            have : 0 ≤ (Real.sqrt r - 1) ^ 2 := sq_nonneg _
            have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
            nlinarith
          calc r * (1 - Real.exp (-2 * besselK0 r))
              ≤ r * (2 * besselK0 r) := mul_le_mul_of_nonneg_left hle1 hr0.le
            _ ≤ r * (Real.sqrt (2 * Real.pi / r) * Real.exp (-r)) := mul_le_mul_of_nonneg_left hbd hr0.le
            _ = Real.sqrt (2 * Real.pi) * Real.sqrt r * Real.exp (-r) := by
                rw [Real.sqrt_div (by positivity)]
                have hsq : r / Real.sqrt r = Real.sqrt r := by
                  rw [div_eq_iff (Real.sqrt_pos.mpr hr0).ne', Real.mul_self_sqrt hr0.le]
                calc r * (Real.sqrt (2 * Real.pi) / Real.sqrt r * Real.exp (-r))
                    = Real.sqrt (2 * Real.pi) * (r / Real.sqrt r) * Real.exp (-r) := by ring
                  _ = Real.sqrt (2 * Real.pi) * Real.sqrt r * Real.exp (-r) := by rw [hsq]
            _ ≤ Real.sqrt (2 * Real.pi) * ((r + 1) / 2) * Real.exp (-r) := by gcongr
            _ = (Real.sqrt (2 * Real.pi) / 2) * ((r + 1) * Real.exp (-r)) := by ring
      have hval : (∫ r in Set.Ioi (1 : ℝ), (r + 1) * Real.exp (-r)) = 3 * Real.exp (-1) := by
        have hderiv : ∀ r ∈ Set.Ici (1 : ℝ),
            HasDerivAt (fun x : ℝ => (-x - 2) * Real.exp (-x)) ((r + 1) * Real.exp (-r)) r := fun r _ => by
          have h1 : HasDerivAt (fun x : ℝ => -x - 2) (-1) r :=
            ((hasDerivAt_id r).neg.sub_const (2 : ℝ))
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-r)) r := by
            simpa [Function.comp_def] using (hasDerivAt_id r).neg.exp
          exact (h1.mul h2).congr_deriv (by ring)
        have hlim : Tendsto (fun x : ℝ => (-x - 2) * Real.exp (-x)) atTop (nhds 0) := by
          have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (nhds 0) := by
            simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h2 : Tendsto (fun x : ℝ => 2 * Real.exp (-x)) atTop (nhds 0) := by
            simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 : ℝ)
          have h3 := (h1.add h2).neg
          simpa using h3.congr fun x => by ring
        have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
          integrableOn_r_add_one_mul_exp_neg_Ioi hlim
        simpa [show (-(1 : ℝ) - 2) = -3 by norm_num] using hev
      rw [integral_const_mul, hval] at hle
      linarith
    have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    have hsqrt : Real.sqrt (2 * Real.pi) < 251 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hexp_inv : Real.exp (-1) < 368 / 1000 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hprod : 3 * Real.pi * Real.sqrt (2 * Real.pi) * Real.exp (-1) < 88 / 10 := by
      have h1 : 3 * Real.pi * Real.sqrt (2 * Real.pi) < 3 * (31416 / 10000) * (251 / 100) := by
        nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 * Real.pi)]
      nlinarith [Real.exp_pos (-1)]
    have hcomb : 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 r)) ≤
        Real.pi + 3 * Real.pi * Real.sqrt (2 * Real.pi) * Real.exp (-1) := by
      rw [hsplit]
      nlinarith [Real.pi_pos, hU1, hU2]
    linarith

/-- **Explicit Rational Bounds on the 1D Radial Adam Integral `∫₀^∞ r (1 - e^{-2 K₀(r)}) dr = I_{K₀} / (2π)`:**
`3 / 10 < adamRadialIntegral < 2` (true value `≈ 1.4187`). -/
theorem adamRadialIntegral_bounds :
    (3 / 10 : ℝ) < adamRadialIntegral ∧ adamRadialIntegral < 2 := by
  have hI := adamUniversalIntegral_bounds
  rw [adamUniversalIntegral_eq_two_pi_mul_radial] at hI
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  constructor <;> nlinarith

/-- **Explicit Rational Bounds on the Universal Adam Prefactor Product `(e^{2γ} / (4π²)) I_{K₀}`:**
`1 / 10 < (e^{2γ} / (4π²)) * adamUniversalIntegral < 3 / 2` (true value `≈ 0.7163`). -/
theorem adamPrefactor_mul_bounds :
    (1 / 10 : ℝ) < (Real.exp (2 * Real.eulerMascheroniConstant) / (4 * Real.pi ^ 2)) *
      adamUniversalIntegral ∧
    (Real.exp (2 * Real.eulerMascheroniConstant) / (4 * Real.pi ^ 2)) *
      adamUniversalIntegral < 3 / 2 := by
  have hI := adamUniversalIntegral_bounds
  have hg1 : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hg2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have he_lo : (271 / 100 : ℝ) < Real.exp (2 * Real.eulerMascheroniConstant) :=
    exp_one_bounds.1.trans (Real.exp_lt_exp.mpr (by linarith))
  have he_hi : Real.exp (2 * Real.eulerMascheroniConstant) < 19 / 4 := by
    have h1 : Real.exp (2 * Real.eulerMascheroniConstant) < Real.exp (3 / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    have h3 := exp_one_bounds.2
    have h4 := exp_half_bounds.2
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have h4pi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  have h4pi2_lo : 39 < 4 * Real.pi ^ 2 := by nlinarith
  have h4pi2_hi : 4 * Real.pi ^ 2 < 40 := by nlinarith
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ h4pi2_pos]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h4pi2_pos]
    nlinarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
