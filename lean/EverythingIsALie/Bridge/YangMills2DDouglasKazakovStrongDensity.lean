/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovElliptic
import EverythingIsALie.Bridge.YangMills2DDouglasKazakovStrongKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Douglas–Kazakov Strong-Coupling Saddle Density and Moments

This module constructs the explicit strong-coupling Douglas–Kazakov elliptic row
density `dkStrongDensity m` for modulus `m ∈ (0, 1)` (corresponding to area
`A = dkArea m > π²`), and proves that it is admissible (`0 ≤ ρ ≤ 1`, `∫ ρ = 1`)
with exact second moment `∫ h² ρ(h) dh = dkSecondMomentStrong m`.

## Main results

- `dkA`, `dkB`, `dkStrongDensity`: explicit strong-coupling density supported on
  `[-dkA m, dkA m]` with saturated plateau `1` on `[-dkB m, dkB m]`.
- `dkStrongDensity_nonneg`, `dkStrongDensity_le_one`, `dkStrongDensity_csb`:
  pointwise bounds and compact support.
- `integral_dkStrongDensity`, `integral_sq_mul_dkStrongDensity`,
  `dkStrongDensity_admissible`: exact unit mass, exact second moment
  `dkSecondMomentStrong m`, and admissibility for every `m ∈ (0, 1)`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.GrossWittenWadia
open scoped Real

/-- Outer support endpoint `a(m) = 1 / D(m)` of the strong-coupling saddle density. -/
noncomputable def dkA (m : ℝ) : ℝ :=
  1 / dkDenom m

/-- Saturated plateau endpoint `b(m) = √m / D(m)` of the strong-coupling saddle density. -/
noncomputable def dkB (m : ℝ) : ℝ :=
  Real.sqrt m / dkDenom m

/-- Tail profile of the strong-coupling density on `dkB m < |h| < dkA m`. -/
noncomputable def dkStrongTail (m h : ℝ) : ℝ :=
  (2 * |h| / Real.pi) * Real.sqrt ((dkA m ^ 2 - h ^ 2) * (h ^ 2 - dkB m ^ 2)) *
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))

/-- Explicit Douglas–Kazakov strong-coupling saddle density for modulus `m ∈ (0, 1)`. -/
noncomputable def dkStrongDensity (m h : ℝ) : ℝ :=
  if |h| ≤ dkB m then 1 else if |h| < dkA m then dkStrongTail m h else 0

/-! ### Section 1: Geometry, Pointwise Bounds, and Compact Support -/

lemma dkA_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < dkA m :=
  div_pos one_pos (dkDenom_pos (by linarith) hm1)

lemma dkB_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < dkB m :=
  div_pos (Real.sqrt_pos.mpr hm0) (dkDenom_pos (by linarith) hm1)

lemma dkB_lt_dkA {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : dkB m < dkA m := by
  unfold dkA dkB
  exact div_lt_div_of_pos_right (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hm0.le hm1)
    (dkDenom_pos (by linarith) hm1)

lemma dkB_sq_eq {m : ℝ} (hm0 : 0 < m) : dkB m ^ 2 = m * dkA m ^ 2 := by
  unfold dkA dkB; rw [div_pow, div_pow, Real.sq_sqrt hm0.le]; ring

lemma dkA_sq_sub_dkB_sin_sq {m : ℝ} (hm0 : 0 < m) (φ : ℝ) :
    dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2 = dkA m ^ 2 * (1 - m * Real.sin φ ^ 2) := by
  rw [mul_pow, dkB_sq_eq hm0]; ring

lemma sqrt_dkA_sq_sub_dkB_sin_sq {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (φ : ℝ) :
    Real.sqrt (dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2) =
      dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) := by
  rw [dkA_sq_sub_dkB_sin_sq hm0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (dkA_pos hm0 hm1).le]

lemma dkStrongTail_even (m h : ℝ) : dkStrongTail m (-h) = dkStrongTail m h := by
  simp [dkStrongTail, abs_neg]

lemma dkStrongDensity_even (m h : ℝ) : dkStrongDensity m (-h) = dkStrongDensity m h := by
  simp [dkStrongDensity, abs_neg, dkStrongTail_even]

lemma dkStrongDensity_eq_zero_of_ge {m h : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hge : dkA m ≤ |h|) :
    dkStrongDensity m h = 0 := by
  unfold dkStrongDensity
  rw [if_neg (not_le.mpr (lt_of_lt_of_le (dkB_lt_dkA hm0 hm1) hge)), if_neg (not_lt.mpr hge)]

lemma dkStrongTail_nonneg {m h : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hb : dkB m < |h|) :
    0 ≤ dkStrongTail m h := by
  have hA := dkA_pos hm0 hm1
  unfold dkStrongTail
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun φ _ => ?_)
  have h1 : 0 < h ^ 2 - (dkB m * Real.sin φ) ^ 2 := by
    have hsq : dkB m ^ 2 < h ^ 2 := by
      rw [← sq_abs h]; exact pow_lt_pow_left₀ hb (dkB_pos hm0 hm1).le two_ne_zero
    rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
  have h2 : 0 < Real.sqrt (1 - m * Real.sin φ ^ 2) := Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)
  positivity

lemma dkStrongDensity_nonneg {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (h : ℝ) :
    0 ≤ dkStrongDensity m h := by
  unfold dkStrongDensity
  split_ifs with h1 h2
  · exact zero_le_one
  · exact dkStrongTail_nonneg hm0 hm1 (lt_of_not_ge h1)
  · exact le_rfl

/-- Pointwise upper bound `dkStrongTail m h ≤ 1` on `dkB m < |h| < dkA m`. -/
lemma dkStrongTail_le_one {m h : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hb : dkB m < |h|) (ha : |h| < dkA m) : dkStrongTail m h ≤ 1 := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1
  have hbh : dkB m ^ 2 < h ^ 2 := by rw [← sq_abs h]; exact pow_lt_pow_left₀ hb hB.le two_ne_zero
  have hha : h ^ 2 < dkA m ^ 2 := by rw [← sq_abs h]; exact pow_lt_pow_left₀ ha (abs_nonneg h) two_ne_zero
  have hden_pos : ∀ φ : ℝ, 0 < h ^ 2 - (dkB m * Real.sin φ) ^ 2 := fun φ => by
    rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
  have hrad_ge : ∀ φ : ℝ, Real.sqrt (dkA m ^ 2 - h ^ 2) ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) := fun φ => by
    rw [← sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ]; exact Real.sqrt_le_sqrt (by linarith [hden_pos φ])
  have hc1 : Continuous (fun φ : ℝ =>
      1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) :=
    continuous_const.div (by fun_prop) fun φ =>
      mul_ne_zero (mul_ne_zero (hden_pos φ).ne' hA.ne') (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne'
  have hc2 : Continuous (fun φ : ℝ => 1 / Real.sqrt (dkA m ^ 2 - h ^ 2) * (1 / (h ^ 2 - dkB m ^ 2 * Real.sin φ ^ 2))) :=
    continuous_const.mul (continuous_const.div (by fun_prop) fun φ => by rw [← mul_pow]; exact (hden_pos φ).ne')
  have hs1 : 0 < Real.sqrt (dkA m ^ 2 - h ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hha)
  have hint_le : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) ≤
      (1 / Real.sqrt (dkA m ^ 2 - h ^ 2)) *
        ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / (h ^ 2 - dkB m ^ 2 * Real.sin φ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity) (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun φ _ => ?_
    have heq : 1 / Real.sqrt (dkA m ^ 2 - h ^ 2) * (1 / (h ^ 2 - dkB m ^ 2 * Real.sin φ ^ 2)) =
        1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * Real.sqrt (dkA m ^ 2 - h ^ 2)) := by
      rw [mul_pow]; field_simp [hs1.ne', (by rw [← mul_pow]; exact (hden_pos φ).ne' : h ^ 2 - dkB m ^ 2 * Real.sin φ ^ 2 ≠ 0)]
    rw [heq, mul_assoc]
    exact one_div_le_one_div_of_le (mul_pos (hden_pos φ) hs1)
      (mul_le_mul_of_nonneg_left (hrad_ge φ) (hden_pos φ).le)
  have heval := integral_one_div_sub_mul_sin_sq (sq_nonneg (dkB m)) hbh
  unfold dkStrongTail
  calc (2 * |h| / Real.pi) * Real.sqrt ((dkA m ^ 2 - h ^ 2) * (h ^ 2 - dkB m ^ 2)) *
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))
      ≤ (2 * |h| / Real.pi) * Real.sqrt ((dkA m ^ 2 - h ^ 2) * (h ^ 2 - dkB m ^ 2)) *
          ((1 / Real.sqrt (dkA m ^ 2 - h ^ 2)) * (Real.pi / (2 * Real.sqrt (h ^ 2 * (h ^ 2 - dkB m ^ 2))))) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 1 := by
        rw [Real.sqrt_mul (sub_pos.mpr hha).le, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs]
        have hs2 : 0 < Real.sqrt (h ^ 2 - dkB m ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hbh)
        have habs : 0 < |h| := lt_trans hB hb
        field_simp [Real.pi_ne_zero, hs1.ne', hs2.ne', habs.ne']

lemma dkStrongDensity_le_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (h : ℝ) :
    dkStrongDensity m h ≤ 1 := by
  unfold dkStrongDensity
  split_ifs with h1 h2
  · exact le_rfl
  · exact dkStrongTail_le_one hm0 hm1 (lt_of_not_ge h1) h2
  · exact zero_le_one

private lemma continuousOn_dkStrongTail {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ContinuousOn (dkStrongTail m) {h : ℝ | dkB m < |h|} := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1
  have h1m : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (sub_pos.mpr hm1)
  refine ContinuousOn.mul (by fun_prop) fun h₀ hh₀ => ?_
  have hh₀' : dkB m < |h₀| := hh₀
  let δ : ℝ := (|h₀| - dkB m) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let c₀ : ℝ := (|h₀| - δ) ^ 2 - dkB m ^ 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀, δ]; nlinarith [hB]
  let B : ℝ := 1 / (c₀ * dkA m * Real.sqrt (1 - m))
  have hcontAt : ContinuousAt (fun h : ℝ => ∫ φ in Ioc (0 : ℝ) (Real.pi / 2),
      1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) h₀ := by
    refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Metric.ball_mem_nhds h₀ hδ] with h hh
      have hlo : |h₀| - δ < |h| := by
        have := abs_sub_abs_le_abs_sub h₀ h; rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hh; linarith
      have hpos : ∀ φ : ℝ, 0 < h ^ 2 - (dkB m * Real.sin φ) ^ 2 := fun φ => by
        have hdb : dkB m < |h| := by dsimp only [δ] at hlo; linarith
        have hsq : dkB m ^ 2 < h ^ 2 := by rw [← sq_abs h]; exact pow_lt_pow_left₀ hdb hB.le two_ne_zero
        rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
      exact (continuous_const.div (by fun_prop) fun φ =>
        mul_ne_zero (mul_ne_zero (hpos φ).ne' hA.ne') (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds h₀ hδ] with h hh
      have hlo : |h₀| - δ < |h| := by
        have := abs_sub_abs_le_abs_sub h₀ h; rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hh; linarith
      refine ae_of_all _ fun φ => ?_
      have h1 : c₀ ≤ h ^ 2 - (dkB m * Real.sin φ) ^ 2 := by
        have hpos_lo : 0 ≤ |h₀| - δ := by dsimp only [δ]; linarith
        have hsq : (|h₀| - δ) ^ 2 ≤ h ^ 2 := by rw [← sq_abs h]; exact pow_le_pow_left₀ hpos_lo hlo.le 2
        rw [mul_pow]; dsimp only [c₀]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
      have h2 : Real.sqrt (1 - m) ≤ Real.sqrt (1 - m * Real.sin φ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one φ])
      have hd_pos : 0 < (h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) :=
        mul_pos (mul_pos (lt_of_lt_of_le hc₀ h1) hA) (lt_of_lt_of_le h1m h2)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd_pos)]
      exact one_div_le_one_div_of_le (mul_pos (mul_pos hc₀ hA) h1m)
        (mul_le_mul (mul_le_mul_of_nonneg_right h1 hA.le) h2 h1m.le (mul_nonneg (lt_of_lt_of_le hc₀ h1).le hA.le))
    · refine ae_of_all _ fun φ => ?_
      have hden0 : 0 < h₀ ^ 2 - (dkB m * Real.sin φ) ^ 2 := by
        have hsq : dkB m ^ 2 < h₀ ^ 2 := by rw [← sq_abs h₀]; exact pow_lt_pow_left₀ hh₀' hB.le two_ne_zero
        rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
      exact continuousAt_const.div
        (((((continuous_pow 2).continuousAt).sub continuousAt_const).mul continuousAt_const).mul continuousAt_const)
        (mul_ne_zero (mul_ne_zero hden0.ne' hA.ne') (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne')
  rw [show (fun h : ℝ => ∫ φ in (0 : ℝ)..(Real.pi / 2),
      1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) =
      fun h => ∫ φ in Ioc (0 : ℝ) (Real.pi / 2),
        1 / ((h ^ 2 - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))
    from funext fun _ => intervalIntegral.integral_of_le (by positivity)]
  exact hcontAt.continuousWithinAt

lemma dkStrongDensity_csb {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    CompactlySupportedBounded (dkStrongDensity m) := by
  have hmeas1 : MeasurableSet {h : ℝ | |h| ≤ dkB m} := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hmeas2 : MeasurableSet {h : ℝ | dkB m < |h| ∧ |h| < dkA m} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter (isOpen_lt continuous_abs continuous_const).measurableSet
  have hrew : dkStrongDensity m =
      ({h : ℝ | |h| ≤ dkB m}.indicator (fun _ => (1 : ℝ))) +
        ({h : ℝ | dkB m < |h| ∧ |h| < dkA m}.indicator (dkStrongTail m)) := funext fun h => by
    unfold dkStrongDensity; simp only [Pi.add_apply, indicator, Set.mem_ofPred_eq]
    by_cases h1 : |h| ≤ dkB m
    · rw [if_pos h1, if_pos h1, if_neg (by intro hc; linarith [hc.1]), add_zero]
    · by_cases h2 : |h| < dkA m
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos ⟨lt_of_not_ge h1, h2⟩, zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg (fun hc => h2 hc.2), add_zero]
  have haes2 : AEStronglyMeasurable ({h : ℝ | dkB m < |h| ∧ |h| < dkA m}.indicator (dkStrongTail m)) volume :=
    (aestronglyMeasurable_indicator_iff hmeas2).mpr
      (((continuousOn_dkStrongTail hm0 hm1).mono fun _ hx => hx.1).aestronglyMeasurable hmeas2)
  refine ⟨hrew ▸ (aestronglyMeasurable_const.indicator hmeas1).add haes2,
    ⟨dkA m, dkA_pos hm0 hm1, fun h hh => dkStrongDensity_eq_zero_of_ge hm0 hm1 hh.le⟩,
    ⟨1, zero_le_one, fun h => by
      rw [abs_of_nonneg (dkStrongDensity_nonneg hm0 hm1 h)]; exact dkStrongDensity_le_one hm0 hm1 h⟩⟩

/-! ### Section 2: Master Fubini Reduction, Exact Unit Mass, and Second Moment -/

/-- Master Fubini swap and outer integrability for integrals of `g (h²)` against `dkStrongTail m`. -/
lemma integral_comp_sq_mul_dkStrongTail_and_int {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (dkB m ^ 2) (dkA m ^ 2)) volume) :
    (∫ h in Ioo (dkB m) (dkA m), g (h ^ 2) * dkStrongTail m h =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
          ((1 / Real.pi) * ∫ u in (dkB m ^ 2)..(dkA m ^ 2),
            g u * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2)) / (u - (dkB m * Real.sin φ) ^ 2))) ∧
    IntervalIntegrable (fun φ =>
      (1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
        ((1 / Real.pi) * ∫ u in (dkB m ^ 2)..(dkA m ^ 2),
          g u * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2)) / (u - (dkB m * Real.sin φ) ^ 2)))
      volume 0 (Real.pi / 2) := by
  let a := dkA m; let b := dkB m
  have hA : 0 < a := dkA_pos hm0 hm1; have hB : 0 < b := dkB_pos hm0 hm1
  have hBA : b < a := dkB_lt_dkA hm0 hm1; have hBA2 : b ^ 2 < a ^ 2 := by nlinarith
  let K : ℝ × ℝ → ℝ := fun p =>
    (1 / Real.pi) * Real.sqrt ((a ^ 2 - p.1) * (p.1 - b ^ 2)) /
      ((p.1 - (b * Real.sin p.2) ^ 2) * a * Real.sqrt (1 - m * Real.sin p.2 ^ 2))
  let μ := volume.restrict (Ioo (b ^ 2) (a ^ 2))
  let ν := volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))
  have himg : (fun h : ℝ => h ^ 2) '' Ioo b a = Ioo (b ^ 2) (a ^ 2) := by
    ext u; constructor
    · rintro ⟨h, ⟨hb, ha⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨Real.sqrt u, ?_, Real.sq_sqrt (by nlinarith)⟩
      constructor
      · rw [← Real.sqrt_sq hB.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo
      · rw [← Real.sqrt_sq hA.le]; exact Real.sqrt_lt_sqrt (by nlinarith) hhi
  have hderiv : ∀ h ∈ Ioo b a, HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * h) (Ioo b a) h := fun h _ =>
    (show HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h by simpa using hasDerivAt_pow 2 h).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioo b a) := fun x hx y hy hxy => by nlinarith [hx.1, hy.1]
  have hchg : (∫ h in Ioo b a, g (h ^ 2) * dkStrongTail m h) =
      ∫ u in Ioo (b ^ 2) (a ^ 2), ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), g u * K (u, φ) := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun u => ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), g u * K (u, φ))
    rw [himg] at h1; rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
    have hh0 : 0 < h := lt_trans hB hh.1
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * h)]
    have hpull : (∫ φ in Ioo (0 : ℝ) (Real.pi / 2), g (h ^ 2) * K (h ^ 2, φ)) =
        g (h ^ 2) * ((1 / Real.pi) * Real.sqrt ((a ^ 2 - h ^ 2) * (h ^ 2 - b ^ 2)) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            1 / ((h ^ 2 - (b * Real.sin φ) ^ 2) * a * Real.sqrt (1 - m * Real.sin φ ^ 2))) := by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_const_mul]
      congr 1; funext φ; dsimp only [K]; ring
    rw [hpull, dkStrongTail, abs_of_pos hh0]; ring
  have hK_cont : ContinuousOn K (Ioo (b ^ 2) (a ^ 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => by
      have hd1 : 0 < p.1 - (b * Real.sin p.2) ^ 2 := by rw [mul_pow]; nlinarith [hp.1.1, Real.sin_sq_le_one p.2, sq_nonneg b]
      exact mul_ne_zero (mul_ne_zero hd1.ne' hA.ne') (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 p.2)).ne'
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * K p) (μ.prod ν) := by
    have hKm : AEStronglyMeasurable K (μ.prod ν) := by
      dsimp only [μ, ν]; rw [Measure.prod_restrict]
      exact hK_cont.aestronglyMeasurable (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    exact hg.aestronglyMeasurable.comp_fst.mul hKm
  have hK_int_bound : ∀ u ∈ Ioo (b ^ 2) (a ^ 2),
      Integrable (fun φ => K (u, φ)) ν ∧ (∀ φ, 0 ≤ K (u, φ)) ∧ ∫ φ, K (u, φ) ∂ν ≤ 1 / (2 * b) := by
    intro u hu
    have hden_pos : ∀ φ : ℝ, 0 < u - (b * Real.sin φ) ^ 2 := fun φ => by
      rw [mul_pow]; nlinarith [hu.1, Real.sin_sq_le_one φ, sq_nonneg b]
    have hKc : Continuous (fun φ => K (u, φ)) := by
      dsimp only [K]
      exact continuous_const.div (by fun_prop) fun φ =>
        mul_ne_zero (mul_ne_zero (hden_pos φ).ne' hA.ne') (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne'
    have hnn : ∀ φ, 0 ≤ K (u, φ) := fun φ => div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hden_pos φ).le hA.le) (Real.sqrt_nonneg _))
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp (hKc.intervalIntegrable _ _), hnn, ?_⟩
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by nlinarith [hu.1])
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by nlinarith [hu.1])
    have hsu_b : b < Real.sqrt u := by rw [← Real.sqrt_sq hB.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hu.1
    have hsu_a : Real.sqrt u < a := by rw [← Real.sqrt_sq hA.le]; exact Real.sqrt_lt_sqrt (by nlinarith [hu.1]) hu.2
    have htail : ∫ φ, K (u, φ) ∂ν = dkStrongTail m (Real.sqrt u) / (2 * Real.sqrt u) := by
      dsimp only [ν]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
        dkStrongTail, abs_of_pos hsu_pos, hsq]
      have hpull : (∫ φ in (0 : ℝ)..(Real.pi / 2), K (u, φ)) =
          ((1 / Real.pi) * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2))) *
            ∫ φ in (0 : ℝ)..(Real.pi / 2),
              1 / ((u - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; dsimp only [K, a, b]; ring
      rw [hpull]
      set I := ∫ φ in (0 : ℝ)..(Real.pi / 2),
        1 / ((u - (dkB m * Real.sin φ) ^ 2) * dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))
      field_simp [hsu_pos.ne', Real.pi_ne_zero]
    rw [htail]
    have hle1 : dkStrongTail m (Real.sqrt u) ≤ 1 := by
      refine dkStrongTail_le_one hm0 hm1 ?_ ?_ <;> rwa [abs_of_pos hsu_pos]
    exact (div_le_div_of_nonneg_right hle1 (by positivity)).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hprod_int : Integrable (fun p : ℝ × ℝ => g p.1 * K p) (μ.prod ν) := by
    rw [integrable_prod_iff hprod_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hK_int_bound u hu).1.const_mul (g u)
    · refine (hg.abs.const_mul (1 / (2 * b))).mono' hprod_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨_, hnn, hle⟩ := hK_int_bound u hu
      have hrew : (∫ φ, ‖g u * K (u, φ)‖ ∂ν) = |g u| * ∫ φ, K (u, φ) ∂ν := by
        rw [← integral_const_mul]; congr 1; funext φ; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn φ)]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hrew, mul_comm]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have houter_eq : ∀ φ : ℝ, (∫ u, g u * K (u, φ) ∂μ) =
      (1 / (a * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
        ((1 / Real.pi) * ∫ u in (b ^ 2)..(a ^ 2),
          g u * Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - (b * Real.sin φ) ^ 2)) := fun φ => by
    dsimp only [μ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hBA2.le,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; dsimp only [K]
    rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  refine ⟨?_, ?_⟩
  · rw [hchg]
    change ∫ u, (∫ φ, g u * K (u, φ) ∂ν) ∂μ = _
    rw [MeasureTheory.integral_integral_swap hprod_int]
    dsimp only [ν]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    exact intervalIntegral.integral_congr fun φ _ => houter_eq φ
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    exact hprod_int.integral_prod_right.congr (ae_of_all _ houter_eq)

private lemma integral_even_continuous_dkStrongDensity {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ h : ℝ, g (h ^ 2) * dkStrongDensity m h =
      2 * (∫ h in (0 : ℝ)..(dkB m), g (h ^ 2)) +
        2 * ∫ h in Ioo (dkB m) (dkA m), g (h ^ 2) * dkStrongTail m h := by
  let a := dkA m; let b := dkB m
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have hsupp : ∀ h : ℝ, a < |h| → g (h ^ 2) * dkStrongDensity m h = 0 := fun h hh => by
    rw [dkStrongDensity_eq_zero_of_ge hm0 hm1 hh.le, mul_zero]
  have hint_all : Integrable (fun h => g (h ^ 2) * dkStrongDensity m h) volume :=
    ((dkStrongDensity_csb hm0 hm1).mul_continuous (hg.comp (continuous_pow 2))).integrable
  have hi_pos : IntervalIntegrable (fun h => g (h ^ 2) * dkStrongDensity m h) volume 0 a :=
    hint_all.intervalIntegrable
  have hi_neg : IntervalIntegrable (fun h => g (h ^ 2) * dkStrongDensity m h) volume (-a) 0 :=
    hint_all.intervalIntegrable
  have heven : ∀ h, g ((-h) ^ 2) * dkStrongDensity m (-h) = g (h ^ 2) * dkStrongDensity m h := fun h => by
    rw [neg_sq, dkStrongDensity_even]
  rw [integral_eq_setIntegral_Ioo_of_support hsupp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
  have hleft : (∫ h in (-a)..0, g (h ^ 2) * dkStrongDensity m h) = ∫ h in (0 : ℝ)..a, g (h ^ 2) * dkStrongDensity m h := by
    have h := intervalIntegral.integral_comp_neg (fun h => g (h ^ 2) * dkStrongDensity m h) (a := (0 : ℝ)) (b := a)
    simp only [neg_zero, heven] at h; exact h.symm
  rw [hleft, ← two_mul, ← intervalIntegral.integral_add_adjacent_intervals
    hint_all.intervalIntegrable hint_all.intervalIntegrable, mul_add]
  congr 1
  · congr 1; rw [intervalIntegral.integral_of_le hB.le, intervalIntegral.integral_of_le hB.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun h hh => by
      rw [dkStrongDensity, if_pos (by rw [abs_of_pos hh.1]; exact hh.2.le), mul_one]
  · congr 1; rw [intervalIntegral.integral_of_le hBA.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun h hh => by
      rw [dkStrongDensity, if_neg (by rw [abs_of_pos (lt_trans hB hh.1)]; linarith [hh.1]),
        if_pos (by rw [abs_of_pos (lt_trans hB hh.1)]; exact hh.2)]

/-- Exact unit mass `∫ h, dkStrongDensity m h = 1` for all `m ∈ (0, 1)`. -/
theorem integral_dkStrongDensity {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∫ h : ℝ, dkStrongDensity m h = 1 := by
  let a := dkA m; let b := dkB m
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have h1 := integral_even_continuous_dkStrongDensity hm0 hm1 (g := fun _ => (1 : ℝ)) continuous_const
  have hfub := (integral_comp_sq_mul_dkStrongTail_and_int hm0 hm1 (g := fun _ => (1 : ℝ))
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))).1
  rw [hfub] at h1
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
  rw [h1]
  have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      (1 / (a * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
        ((1 / Real.pi) * ∫ u in (b ^ 2)..(a ^ 2), Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - (b * Real.sin φ) ^ 2))) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (a * Real.sqrt (1 - m * Real.sin φ ^ 2) - (a * (1 - m) / 2) * (1 / Real.sqrt (1 - m * Real.sin φ ^ 2)) -
          b * Real.cos φ) := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hw : (b * Real.sin φ) ^ 2 < b ^ 2 := by
      have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
    rw [interval_cauchy_moment_zero hB hBA hw]
    have hrt : Real.sqrt ((a ^ 2 - (b * Real.sin φ) ^ 2) * (b ^ 2 - (b * Real.sin φ) ^ 2)) =
        a * Real.sqrt (1 - m * Real.sin φ ^ 2) * (b * Real.cos φ) := by
      rw [Real.sqrt_mul (by rw [dkA_sq_sub_dkB_sin_sq hm0]; exact mul_nonneg (sq_nonneg _) (one_sub_mul_sin_sq_pos hm1 φ).le),
        sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ]
      congr 1; rw [show b ^ 2 - (b * Real.sin φ) ^ 2 = (b * Real.cos φ) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ],
        Real.sqrt_sq (mul_nonneg hB.le hcos.le)]
    rw [hrt]
    have hsq_rt : Real.sqrt (1 - m * Real.sin φ ^ 2) ^ 2 = 1 - m * Real.sin φ ^ 2 :=
      Real.sq_sqrt (one_sub_mul_sin_sq_pos hm1 φ).le
    have hrt_pos : 0 < Real.sqrt (1 - m * Real.sin φ ^ 2) := Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)
    have hb2 : b ^ 2 = m * a ^ 2 := dkB_sq_eq hm0
    have hA' : a ≠ 0 := hA.ne'
    change 1 / (a * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
        ((a ^ 2 + b ^ 2) / 2 - (b * Real.sin φ) ^ 2 - a * Real.sqrt (1 - m * Real.sin φ ^ 2) * (b * Real.cos φ)) = _
    field_simp [hA', hrt_pos.ne']; nlinarith [hsq_rt, hb2]
  rw [hcongr]
  have hi1 : IntervalIntegrable (fun φ => a * Real.sqrt (1 - m * Real.sin φ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun φ => a * Real.sqrt (1 - m * Real.sin φ ^ 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ => (a * (1 - m) / 2) * (1 / Real.sqrt (1 - m * Real.sin φ ^ 2)))
      volume 0 (Real.pi / 2) := (continuous_const.mul (continuous_ellipK_integrand hm1)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun φ => b * Real.cos φ) volume 0 (Real.pi / 2) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ = 1 by simp]
  change 2 * b + 2 * (a * ellipE m - a * (1 - m) / 2 * ellipK m - b * 1) = 1
  have hD := (dkDenom_pos (by linarith) hm1).ne'
  dsimp only [a, dkA]; unfold dkDenom at hD ⊢; field_simp [hD]; ring

/-- Exact second moment `∫ h², dkStrongDensity m h = dkSecondMomentStrong m` for `m ∈ (0, 1)`. -/
theorem integral_sq_mul_dkStrongDensity {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∫ h : ℝ, h ^ 2 * dkStrongDensity m h = dkSecondMomentStrong m := by
  let a := dkA m; let b := dkB m
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have h1 := integral_even_continuous_dkStrongDensity hm0 hm1 (g := id) continuous_id
  have hfub := (integral_comp_sq_mul_dkStrongTail_and_int hm0 hm1 (g := id)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by nlinarith : b ^ 2 ≤ a ^ 2)).mp
      (continuous_id.intervalIntegrable _ _))).1
  rw [hfub] at h1; simp only [id_eq] at h1; rw [h1]
  have hlo : ∫ h in (0 : ℝ)..b, h ^ 2 = b ^ 3 / 3 := by rw [integral_pow]; norm_num
  have hftc_zero : ∫ φ in (0 : ℝ)..(Real.pi / 2),
      (1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4) / Real.sqrt (1 - m * Real.sin φ ^ 2) = 0 := by
    let q : ℝ → ℝ := fun φ => Real.sin φ * Real.cos φ * Real.sqrt (1 - m * Real.sin φ ^ 2)
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt q
        ((1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4) / Real.sqrt (1 - m * Real.sin φ ^ 2)) φ := fun φ _ => by
      have hpos := one_sub_mul_sin_sq_pos hm1 φ
      have hsc : HasDerivAt (fun t => Real.sin t * Real.cos t) (Real.cos φ ^ 2 - Real.sin φ ^ 2) φ :=
        ((Real.hasDerivAt_sin φ).fun_mul (Real.hasDerivAt_cos φ)).congr_deriv (by ring)
      have hrad : HasDerivAt (fun t => Real.sqrt (1 - m * Real.sin t ^ 2))
          ((-m * Real.sin φ * Real.cos φ) / Real.sqrt (1 - m * Real.sin φ ^ 2)) φ := by
        have hin : HasDerivAt (fun t => 1 - m * Real.sin t ^ 2) (-2 * m * Real.sin φ * Real.cos φ) φ :=
          ((hasDerivAt_const φ (1 : ℝ)).fun_sub (((Real.hasDerivAt_sin φ).fun_pow 2).const_mul m)).congr_deriv (by ring)
        exact (hin.sqrt hpos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
      refine (hsc.fun_mul hrad).congr_deriv ?_
      have hrt_pos := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (1 - Real.sin φ ^ 2 * m) ^ 2 = 1 - Real.sin φ ^ 2 * m := by
        rw [mul_comm]; exact Real.sq_sqrt hpos.le
      field_simp [hrt_pos.ne']; rw [hsq, Real.cos_sq' φ]; ring
    have hint : IntervalIntegrable (fun φ => (1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4) /
        Real.sqrt (1 - m * Real.sin φ ^ 2)) volume 0 (Real.pi / 2) :=
      ((by fun_prop : Continuous fun φ => 1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4).div
        (by fun_prop) fun φ => (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [q]
  have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      (1 / (a * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
        ((1 / Real.pi) * ∫ u in (b ^ 2)..(a ^ 2),
          u * Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - (b * Real.sin φ) ^ 2))) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        ((a ^ 3 / 2) * (((1 + m) / 3 * Real.sqrt (1 - m * Real.sin φ ^ 2) -
            (1 - m) * (1 + 3 * m) / 12 * (1 / Real.sqrt (1 - m * Real.sin φ ^ 2))) -
          (2 * m / 3) * ((1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4) /
            Real.sqrt (1 - m * Real.sin φ ^ 2))) -
          b ^ 3 * Real.sin φ ^ 2 * Real.cos φ) := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hw : (b * Real.sin φ) ^ 2 < b ^ 2 := by
      have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
    rw [interval_cauchy_moment_one hB hBA hw]
    have hrt : Real.sqrt ((a ^ 2 - (b * Real.sin φ) ^ 2) * (b ^ 2 - (b * Real.sin φ) ^ 2)) =
        a * Real.sqrt (1 - m * Real.sin φ ^ 2) * (b * Real.cos φ) := by
      rw [Real.sqrt_mul (by rw [dkA_sq_sub_dkB_sin_sq hm0]; exact mul_nonneg (sq_nonneg _) (one_sub_mul_sin_sq_pos hm1 φ).le),
        sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ]
      congr 1; rw [show b ^ 2 - (b * Real.sin φ) ^ 2 = (b * Real.cos φ) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ],
        Real.sqrt_sq (mul_nonneg hB.le hcos.le)]
    rw [hrt]
    have hsq_rt : Real.sqrt (1 - m * Real.sin φ ^ 2) ^ 2 = 1 - m * Real.sin φ ^ 2 :=
      Real.sq_sqrt (one_sub_mul_sin_sq_pos hm1 φ).le
    have hrt_pos : 0 < Real.sqrt (1 - m * Real.sin φ ^ 2) := Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)
    have hb2 : b ^ 2 = m * a ^ 2 := dkB_sq_eq hm0
    have hb4 : b ^ 4 = m ^ 2 * a ^ 4 := by nlinarith [hb2]
    have hA' : a ≠ 0 := hA.ne'
    change 1 / (a * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
        ((a ^ 2 - b ^ 2) ^ 2 / 8 + (a ^ 2 + b ^ 2) / 2 * (b * Real.sin φ) ^ 2 - ((b * Real.sin φ) ^ 2) ^ 2 -
          (b * Real.sin φ) ^ 2 * (a * Real.sqrt (1 - m * Real.sin φ ^ 2) * (b * Real.cos φ))) = _
    field_simp [hA', hrt_pos.ne']; rw [hsq_rt, hb4, hb2]; ring
  rw [hlo, hcongr]
  have hiE : IntervalIntegrable (fun φ => (1 + m) / 3 * Real.sqrt (1 - m * Real.sin φ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun φ => (1 + m) / 3 * Real.sqrt (1 - m * Real.sin φ ^ 2)).intervalIntegrable _ _
  have hiK : IntervalIntegrable (fun φ => (1 - m) * (1 + 3 * m) / 12 * (1 / Real.sqrt (1 - m * Real.sin φ ^ 2)))
      volume 0 (Real.pi / 2) := (continuous_const.mul (continuous_ellipK_integrand hm1)).intervalIntegrable _ _
  have hiZ : IntervalIntegrable (fun φ => (2 * m / 3) * ((1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4) /
      Real.sqrt (1 - m * Real.sin φ ^ 2))) volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((by fun_prop : Continuous fun φ => 1 - 2 * (1 + m) * Real.sin φ ^ 2 + 3 * m * Real.sin φ ^ 4).div
      (by fun_prop) fun φ => (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne')).intervalIntegrable _ _
  have hiS : IntervalIntegrable (fun φ => b ^ 3 * Real.sin φ ^ 2 * Real.cos φ) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun φ => b ^ 3 * Real.sin φ ^ 2 * Real.cos φ).intervalIntegrable _ _
  have hsin3 : ∫ φ in (0 : ℝ)..(Real.pi / 2), b ^ 3 * Real.sin φ ^ 2 * Real.cos φ = b ^ 3 / 3 := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => b ^ 3 / 3 * Real.sin t ^ 3) (b ^ 3 * Real.sin φ ^ 2 * Real.cos φ) φ := fun φ _ =>
      (((Real.hasDerivAt_sin φ).fun_pow 3).const_mul (b ^ 3 / 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiS]; simp
  rw [intervalIntegral.integral_sub (((hiE.sub hiK).sub hiZ).const_mul _) hiS,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hiE.sub hiK) hiZ,
    intervalIntegral.integral_sub hiE hiK, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc_zero, hsin3]
  change 2 * (b ^ 3 / 3) + 2 * (a ^ 3 / 2 * ((1 + m) / 3 * ellipE m - (1 - m) * (1 + 3 * m) / 12 * ellipK m -
    2 * m / 3 * 0) - b ^ 3 / 3) = dkSecondMomentStrong m
  dsimp only [a, dkA]; unfold dkSecondMomentStrong; rw [div_pow, one_pow]; ring

/-- Admissibility of `dkStrongDensity m` for every modulus `m ∈ (0, 1)`. -/
theorem dkStrongDensity_admissible {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    DKAdmissibleDensity (dkStrongDensity m) :=
  ⟨⟨dkStrongDensity_csb hm0 hm1, dkStrongDensity_nonneg hm0 hm1, integral_dkStrongDensity hm0 hm1⟩,
    dkStrongDensity_le_one hm0 hm1⟩

end EverythingIsALie.Bridge.YangMills2D
