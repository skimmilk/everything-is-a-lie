/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DDouglasKazakov
import EverythingIsALie.Bridge.YangMills2DLevyMaidaUNSphere

/-!
# Empirical Box Densities, Discrete-to-Continuum Log-Energy Comparison, and Weyl Asymptotics

Builds on `YangMills2DLevyMaidaUNSphere` and `YangMills2DDouglasKazakov` to establish the
discrete-to-continuum empirical smoothing bridge for shifted `U(N)` weights `h : Fin N → ℤ`:

1. **Empirical box density `empDensity N h`:**
   pairwise disjoint width-`1/N` half-open boxes `(x_i - 1/(2N), x_i + 1/(2N)]` around
   `x_i = (h_i - (N - 1)/2) / N`, yielding `DKAdmissibleDensity (empDensity N h)` and the
   exact second-moment identity `∫ x² ρ_h(x) dx = (1 / N) ∑ x_i² + 1 / (12 N²)`.
2. **Box-box logarithmic kernel `boxLogPair`:**
   exact value `boxLogPair 0 = -3 / 2`, symmetry `boxLogPair (-d) = boxLogPair d`,
   two-sided bounds `log k - 1 / k² ≤ boxLogPair k ≤ log k` for every `k ≥ 1`, and
   exact expansion of `dkLogEnergy (empDensity N h)`.
3. **Universal discrete-to-continuum log-energy comparison:**
   `(2 / N²) ∑_{i < j} log((h_i - h_j) / N) ≤ dkLogEnergy (empDensity N h) + (log N + 6) / N`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Empirical Box Density `empDensity` and Exact Second Moment -/

/-- Centered scaled row coordinate `x_i = (h_i - (N - 1)/2) / N`. -/
def empCenter (N : ℕ) (h : Fin N → ℤ) (i : Fin N) : ℝ :=
  ((h i : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ)

/-- Width-`1/N` half-open empirical box `(x_i - 1/(2N), x_i + 1/(2N)]`. -/
def empBox (N : ℕ) (h : Fin N → ℤ) (i : Fin N) : Set ℝ :=
  Ioc (empCenter N h i - 1 / (2 * (N : ℝ))) (empCenter N h i + 1 / (2 * (N : ℝ)))

/-- Empirical piecewise-constant box density attached to `h : Fin N → ℤ`. -/
def empDensity (N : ℕ) (h : Fin N → ℤ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (empBox N h i).indicator (fun _ => (1 : ℝ)) x

lemma empBox_disjoint {N : ℕ} (hN : 1 ≤ N) {h : Fin N → ℤ} (hh : StrictAnti h)
    {i j : Fin N} (hne : i ≠ j) : Disjoint (empBox N h i) (empBox N h j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  wlog hij : i < j generalizing i j
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hgap : (h j : ℝ) + 1 ≤ (h i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (hh hij)
  have hsep : empCenter N h j + 1 / (2 * (N : ℝ)) ≤ empCenter N h i - 1 / (2 * (N : ℝ)) := by
    unfold empCenter
    have h1 : ((h j : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
        ((h j : ℝ) - ((N : ℝ) - 1) / 2 + 1 / 2) / (N : ℝ) := by field_simp [hNpos.ne']
    have h2 : ((h i : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) =
        ((h i : ℝ) - ((N : ℝ) - 1) / 2 - 1 / 2) / (N : ℝ) := by field_simp [hNpos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  linarith [hxi.1, hxj.2]

lemma empDensity_nonneg (N : ℕ) (h : Fin N → ℤ) (x : ℝ) : 0 ≤ empDensity N h x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma empDensity_le_one {N : ℕ} (hN : 1 ≤ N) {h : Fin N → ℤ} (hh : StrictAnti h) (x : ℝ) :
    empDensity N h x ≤ 1 := by
  unfold empDensity
  by_cases hex : ∃ i : Fin N, x ∈ empBox N h i
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (empBox_disjoint hN hh hji.symm) hi₀) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · push Not at hex
    have h0 : ∑ i : Fin N, (empBox N h i).indicator (fun _ => (1 : ℝ)) x = 0 :=
      Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
    linarith

lemma empDensity_csb {N : ℕ} (hN : 1 ≤ N) (h : Fin N → ℤ) :
    CompactlySupportedBounded (empDensity N h) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let R : ℝ := (∑ i : Fin N, |empCenter N h i|) + 1 / (2 * (N : ℝ)) + 1
  have hR : 0 < R := by
    have hs : 0 ≤ ∑ i : Fin N, |empCenter N h i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [R]; positivity
  refine ⟨?_, ⟨R, hR, fun x hx => ?_⟩, ⟨(N : ℝ), by positivity, fun x => ?_⟩⟩
  · exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      aestronglyMeasurable_const.indicator measurableSet_Ioc
  · unfold empDensity
    refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hmem => ?_) _
    have hci : |empCenter N h i| ≤ ∑ j : Fin N, |empCenter N h j| :=
      Finset.single_le_sum (f := fun j : Fin N => |empCenter N h j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hax : |x| ≤ |empCenter N h i| + 1 / (2 * (N : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2, le_abs_self (empCenter N h i),
        neg_abs_le (empCenter N h i)]
    linarith
  · rw [abs_of_nonneg (empDensity_nonneg N h x)]
    calc empDensity N h x
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          by_cases hm : x ∈ empBox N h i <;> simp [hm]
      _ = (N : ℝ) := by simp

/-- Every empirical box density of a strictly decreasing shifted `U(N)` weight is admissible. -/
theorem empDensity_admissible {N : ℕ} (hN : 1 ≤ N) {h : Fin N → ℤ} (hh : StrictAnti h) :
    DKAdmissibleDensity (empDensity N h) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine ⟨⟨empDensity_csb hN h, empDensity_nonneg N h, ?_⟩, empDensity_le_one hN hh⟩
  unfold empDensity
  rw [integral_finsetSum _ fun i _ => by
    unfold empBox
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
  have hbox : ∀ i : Fin N, ∫ x : ℝ, (empBox N h i).indicator (fun _ => (1 : ℝ)) x = 1 / (N : ℝ) := by
    intro i; unfold empBox
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity])]
    ring
  simp_rw [hbox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- Exact second-moment identity for the empirical box density. -/
theorem integral_sq_mul_empDensity {N : ℕ} (hN : 1 ≤ N) (h : Fin N → ℤ) :
    ∫ x : ℝ, x ^ 2 * empDensity N h x =
      (1 / (N : ℝ)) * (∑ i : Fin N, empCenter N h i ^ 2) + 1 / (12 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrew : (fun x : ℝ => x ^ 2 * empDensity N h x) =
      fun x => ∑ i : Fin N, (empBox N h i).indicator (fun t => t ^ 2) x := funext fun x => by
    unfold empDensity; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hx : x ∈ empBox N h i <;> simp [hx]
  rw [hrew, integral_finsetSum _ fun i _ => by
    unfold empBox
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  have hbox : ∀ i : Fin N, ∫ x : ℝ, (empBox N h i).indicator (fun t => t ^ 2) x =
      empCenter N h i ^ 2 / (N : ℝ) + 1 / (12 * (N : ℝ) ^ 3) := fun i => by
    have hle : empCenter N h i - 1 / (2 * (N : ℝ)) ≤ empCenter N h i + 1 / (2 * (N : ℝ)) := by
      linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    unfold empBox
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle, integral_pow]
    norm_num; field_simp [hNpos.ne']; ring
  simp_rw [hbox, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  field_simp [hNpos.ne']

/-! ### Section 2: Box-Box Log Kernel `boxLogPair` and Two-Sided Bounds -/

/-- Exact logarithmic interaction between two unit-width boxes separated by distance `d`. -/
def boxLogPair (d : ℝ) : ℝ :=
  ∫ u in (-(1 / 2 : ℝ))..(1 / 2), dkLogPotential dkBoxDensity (d + u)

private lemma continuous_dkLogPotential_dkBoxDensity : Continuous (dkLogPotential dkBoxDensity) := by
  rw [show dkLogPotential dkBoxDensity = fun x : ℝ =>
    (1 / 2 - x) * Real.log (1 / 2 - x) + (1 / 2 + x) * Real.log (1 / 2 + x) - 1 from
    funext dkLogPotential_dkBoxDensity]
  exact ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id))).sub continuous_const

lemma boxLogPair_zero : boxLogPair 0 = -(3 / 2 : ℝ) := by
  have h := dkLogEnergy_dkBoxDensity
  rw [dkLogEnergy, dkCrossLogEnergy,
    integral_eq_setIntegral_Ioo_of_support (fun x hx => by
      rw [dkBoxDensity, if_neg (not_le.mpr hx), zero_mul]),
    setIntegral_congr_fun measurableSet_Ioo fun x hx => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hx.1.le, hx.2.le⟩), one_mul],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)] at h
  simpa [boxLogPair] using h

lemma boxLogPair_neg (d : ℝ) : boxLogPair (-d) = boxLogPair d := by
  unfold boxLogPair
  have heven : ∀ x : ℝ, dkLogPotential dkBoxDensity (-x) = dkLogPotential dkBoxDensity x := fun x => by
    rw [dkLogPotential_dkBoxDensity, dkLogPotential_dkBoxDensity]; ring_nf
  have h := intervalIntegral.integral_comp_neg
    (fun u => dkLogPotential dkBoxDensity (d + u)) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  have hrew : (fun u => dkLogPotential dkBoxDensity (d + -u)) =
      fun u => dkLogPotential dkBoxDensity (-d + u) := funext fun u => by
    rw [← heven (-d + u)]; congr 1; ring
  rw [hrew, neg_neg] at h
  exact h

private lemma dkLogPotential_dkBoxDensity_eq_interval (x : ℝ) :
    dkLogPotential dkBoxDensity x = ∫ v in (-(1 / 2 : ℝ))..(1 / 2), Real.log |x - v| := by
  rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (fun y hy => by
      rw [dkBoxDensity, if_neg (not_le.mpr hy), mul_zero]),
    setIntegral_congr_fun measurableSet_Ioo fun y hy => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hy.1.le, hy.2.le⟩), mul_one],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma intervalIntegrable_log_abs_sub (x a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => Real.log |x - v|) volume a b := by
  have h0 : IntervalIntegrable (fun v : ℝ => Real.log (x - v)) volume a b := by
    have h1 := (intervalIntegral.intervalIntegrable_log' (a := x - b) (b := x - a)).comp_sub_left x
    simpa [sub_sub_cancel] using h1.symm
  simpa [Real.log_abs] using h0

private lemma intervalIntegrable_log_abs_add (c a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => Real.log |c + v|) volume a b := by
  refine (intervalIntegrable_log_abs_sub (-c) a b).congr_ae (ae_of_all _ fun v => ?_)
  dsimp only; rw [show -c - v = -(c + v) by ring, abs_neg]

private lemma boxLogPair_eq_symm (d : ℝ) :
    boxLogPair d =
      ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2),
          (1 / 2 : ℝ) * (Real.log |d + u - v| + Real.log |d - u + v|) := by
  have hneg := intervalIntegral.integral_comp_neg
    (fun u => dkLogPotential dkBoxDensity (d + u)) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  rw [neg_neg] at hneg
  have hc1 : IntervalIntegrable (fun u => dkLogPotential dkBoxDensity (d + u))
      volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun u => dkLogPotential dkBoxDensity (d - u))
      volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have havg : boxLogPair d = ∫ u in (-(1 / 2 : ℝ))..(1 / 2),
      (1 / 2 : ℝ) * (dkLogPotential dkBoxDensity (d + u) + dkLogPotential dkBoxDensity (d - u)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2]
    have hsub : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), dkLogPotential dkBoxDensity (d - u)) = boxLogPair d := by
      simpa [boxLogPair, sub_eq_add_neg] using hneg
    rw [hsub]; change boxLogPair d = (1 / 2 : ℝ) * (boxLogPair d + boxLogPair d); ring
  rw [havg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hflip : dkLogPotential dkBoxDensity (d - u) =
      ∫ v in (-(1 / 2 : ℝ))..(1 / 2), Real.log |d - u + v| := by
    rw [dkLogPotential_dkBoxDensity_eq_interval]
    have h := intervalIntegral.integral_comp_neg
      (fun v => Real.log |(d - u) - v|) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    simpa [neg_neg, sub_neg_eq_add] using h.symm
  rw [dkLogPotential_dkBoxDensity_eq_interval, hflip,
    ← intervalIntegral.integral_add (intervalIntegrable_log_abs_sub _ _ _) (intervalIntegrable_log_abs_add _ _ _),
    ← intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_boxLogPair_symm (d : ℝ) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ v in (-(1 / 2 : ℝ))..(1 / 2),
        (1 / 2 : ℝ) * (Real.log |d + u - v| + Real.log |d - u + v|))
      volume (-(1 / 2 : ℝ)) (1 / 2) := by
  have heq : (fun u : ℝ =>
      ∫ v in (-(1 / 2 : ℝ))..(1 / 2),
        (1 / 2 : ℝ) * (Real.log |d + u - v| + Real.log |d - u + v|)) =
      fun u => (1 / 2 : ℝ) * (dkLogPotential dkBoxDensity (d + u) +
        dkLogPotential dkBoxDensity (d - u)) := funext fun u => by
    have hflip : dkLogPotential dkBoxDensity (d - u) =
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2), Real.log |d - u + v| := by
      rw [dkLogPotential_dkBoxDensity_eq_interval]
      have h := intervalIntegral.integral_comp_neg
        (fun v => Real.log |(d - u) - v|) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      simpa [neg_neg, sub_neg_eq_add] using h.symm
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_log_abs_sub _ _ _) (intervalIntegrable_log_abs_add _ _ _),
      ← dkLogPotential_dkBoxDensity_eq_interval, ← hflip]
  rw [heq]
  exact (((continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.add continuous_id)).add
    (continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.sub continuous_id))).const_mul _).intervalIntegrable _ _

lemma boxLogPair_le_log {k : ℕ} (hk : 1 ≤ k) : boxLogPair (k : ℝ) ≤ Real.log (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [boxLogPair_eq_symm,
    show Real.log (k : ℝ) = ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), Real.log (k : ℝ) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
  refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_boxLogPair_symm _)
    intervalIntegrable_const fun u hu => ?_
  rw [show Real.log (k : ℝ) = ∫ _v in (-(1 / 2 : ℝ))..(1 / 2), Real.log (k : ℝ) by
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
  refine intervalIntegral.integral_mono_ae_restrict (by norm_num)
    (((intervalIntegrable_log_abs_sub _ _ _).add (intervalIntegrable_log_abs_add _ _ _)).const_mul _)
    intervalIntegrable_const ?_
  have h1 : ∀ᵐ v ∂volume, v ≠ -(1 / 2 : ℝ) := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton _
  have h2 : ∀ᵐ v ∂volume, v ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton _
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Icc] with v hvm hvp hv
  have hv_lo : -(1 / 2 : ℝ) < v := lt_of_le_of_ne hv.1 hvm.symm
  have hv_hi : v < 1 / 2 := lt_of_le_of_ne hv.2 hvp
  have hp1 : 0 < (k : ℝ) + u - v := by linarith [hu.1, hu.2]
  have hp2 : 0 < (k : ℝ) - u + v := by linarith [hu.1, hu.2]
  have hprod : ((k : ℝ) + u - v) * ((k : ℝ) - u + v) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  rw [abs_of_pos hp1, abs_of_pos hp2, ← Real.log_mul hp1.ne' hp2.ne']
  have hlog : Real.log (((k : ℝ) + u - v) * ((k : ℝ) - u + v)) ≤ Real.log ((k : ℝ) ^ 2) :=
    Real.log_le_log (mul_pos hp1 hp2) hprod
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

lemma log_sub_inv_sq_le_boxLogPair {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) - 1 / (k : ℝ) ^ 2 ≤ boxLogPair (k : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, Real.log_one, one_pow, div_one, zero_sub]
    unfold boxLogPair
    rw [show (-1 : ℝ) = ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), (-1 : ℝ) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      fun u hu => ?_
    rw [dkLogPotential_dkBoxDensity]
    have h1 : (1 / 2 - (1 + u)) * Real.log (1 / 2 - (1 + u)) =
        -(1 / 2 + u) * Real.log (1 / 2 + u) := by
      rw [show (1 / 2 : ℝ) - (1 + u) = -(1 / 2 + u) by ring, Real.log_neg_eq_log]
    have hlog1 : ((1 / 2 : ℝ) + u) * Real.log ((1 / 2 : ℝ) + u) ≤ 0 := by
      rcases eq_or_lt_of_le (show 0 ≤ (1 / 2 : ℝ) + u by linarith [hu.1]) with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (by linarith [hu.2]))
    have hlog2 : 0 ≤ (1 / 2 + (1 + u)) * Real.log (1 / 2 + (1 + u)) :=
      mul_nonneg (by linarith [hu.1]) (Real.log_nonneg (by linarith [hu.1]))
    rw [h1]; linarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    rw [boxLogPair_eq_symm,
      show Real.log (k : ℝ) - 1 / (k : ℝ) ^ 2 =
        ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), (Real.log (k : ℝ) - 1 / (k : ℝ) ^ 2) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_boxLogPair_symm _) fun u hu => ?_
    rw [show Real.log (k : ℝ) - 1 / (k : ℝ) ^ 2 =
      ∫ _v in (-(1 / 2 : ℝ))..(1 / 2), (Real.log (k : ℝ) - 1 / (k : ℝ) ^ 2) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (((intervalIntegrable_log_abs_sub _ _ _).add (intervalIntegrable_log_abs_add _ _ _)).const_mul _)
      fun v hv => ?_
    have hp1 : 0 < (k : ℝ) + u - v := by linarith [hu.1, hu.2, hv.1, hv.2]
    have hp2 : 0 < (k : ℝ) - u + v := by linarith [hu.1, hu.2, hv.1, hv.2]
    have ht_sq : (u - v) ^ 2 ≤ 1 := by
      have : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs, one_pow] at this
    set s : ℝ := (u - v) ^ 2 / (k : ℝ) ^ 2
    have hs_le : s ≤ 1 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right ht_sq (sq_nonneg _)
    have hs_half : s ≤ 1 / 2 := hs_le.trans (by
      rw [div_le_div_iff₀ (sq_pos_of_pos hk0) two_pos]; nlinarith)
    have h1ms : 0 < 1 - s := by linarith
    have hlog_lb : -2 * s ≤ Real.log (1 - s) := by
      have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1ms)
      rw [Real.log_div one_ne_zero h1ms.ne', Real.log_one, zero_sub] at hinv
      have hfrac : 1 / (1 - s) - 1 ≤ 2 * s := by
        rw [sub_le_iff_le_add, div_le_iff₀ h1ms]; nlinarith [show 0 ≤ s by positivity]
      linarith
    have hfac : ((k : ℝ) + u - v) * ((k : ℝ) - u + v) = (k : ℝ) ^ 2 * (1 - s) := by
      simp only [s]; field_simp [hk0.ne']; ring
    rw [abs_of_pos hp1, abs_of_pos hp2, ← Real.log_mul hp1.ne' hp2.ne', hfac,
      Real.log_mul (sq_pos_of_pos hk0).ne' h1ms.ne', Real.log_pow]
    push_cast; linarith

/-! ### Section 3: Exact `dkLogEnergy (empDensity N h)` and Discrete-to-Continuum Comparison -/

private lemma integral_empBox_rescale {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (f : ℝ → ℝ) :
    (∫ x in (c - 1 / (2 * (N : ℝ)))..(c + 1 / (2 * (N : ℝ))), f x) =
      (1 / (N : ℝ)) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), f (c + u / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsub := intervalIntegral.integral_comp_add_right f c
    (a := -(1 / (2 * (N : ℝ)))) (b := 1 / (2 * (N : ℝ)))
  rw [show -(1 / (2 * (N : ℝ))) + c = c - 1 / (2 * (N : ℝ)) by ring,
    show 1 / (2 * (N : ℝ)) + c = c + 1 / (2 * (N : ℝ)) by ring] at hsub
  rw [← hsub]
  have hscale := intervalIntegral.integral_comp_div (fun t => f (t + c))
    (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := (N : ℝ)) hNpos.ne'
  rw [show -(1 / 2 : ℝ) / (N : ℝ) = -(1 / (2 * (N : ℝ))) by field_simp [hNpos.ne'],
    show (1 / 2 : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) by field_simp [hNpos.ne'], smul_eq_mul] at hscale
  have h1 := congrArg ((1 / (N : ℝ)) * ·) hscale
  rw [one_div, inv_mul_cancel_left₀ hNpos.ne'] at h1
  rw [← h1, ← one_div]; congr 1; congr 1; funext u; rw [add_comm]

private lemma dkLogPotential_empBox {N : ℕ} (hN : 1 ≤ N) (h : Fin N → ℤ) (j : Fin N) (x : ℝ) :
    ∫ y : ℝ, Real.log |x - y| * (empBox N h j).indicator (fun _ => (1 : ℝ)) y =
      (1 / (N : ℝ)) * (dkLogPotential dkBoxDensity ((N : ℝ) * (x - empCenter N h j)) - Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle : empCenter N h j - 1 / (2 * (N : ℝ)) ≤ empCenter N h j + 1 / (2 * (N : ℝ)) := by
    linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  have hrew : (fun y : ℝ => Real.log |x - y| * (empBox N h j).indicator (fun _ => (1 : ℝ)) y) =
      (empBox N h j).indicator (fun y => Real.log |x - y|) := funext fun y => by
    by_cases hy : y ∈ empBox N h j <;> simp [hy]
  rw [hrew]; unfold empBox
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_empBox_rescale hN (empCenter N h j)]
  congr 1
  have hae : ∀ᵐ v ∂volume, v ≠ (N : ℝ) * (x - empCenter N h j) := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton _
  have hcongr : (∫ v in (-(1 / 2 : ℝ))..(1 / 2), Real.log |x - (empCenter N h j + v / (N : ℝ))|) =
      ∫ v in (-(1 / 2 : ℝ))..(1 / 2), (Real.log |(N : ℝ) * (x - empCenter N h j) - v| - Real.log (N : ℝ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with v hv _
    have hne : |(N : ℝ) * (x - empCenter N h j) - v| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hv.symm)
    have hfac : |x - (empCenter N h j + v / (N : ℝ))| =
        |(N : ℝ) * (x - empCenter N h j) - v| / (N : ℝ) := by
      rw [show x - (empCenter N h j + v / (N : ℝ)) =
        ((N : ℝ) * (x - empCenter N h j) - v) / (N : ℝ) by field_simp [hNpos.ne']; ring,
        abs_div, abs_of_pos hNpos]
    rw [hfac, Real.log_div hne hNpos.ne']
  rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_log_abs_sub _ _ _) intervalIntegrable_const,
    dkLogPotential_dkBoxDensity_eq_interval, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact box-pair expansion of `dkLogEnergy (empDensity N h)`. -/
theorem dkLogEnergy_empDensity {N : ℕ} (hN : 1 ≤ N) (h : Fin N → ℤ) :
    dkLogEnergy (empDensity N h) =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
        (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpot : ∀ x : ℝ, dkLogPotential (empDensity N h) x =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        (dkLogPotential dkBoxDensity ((N : ℝ) * (x - empCenter N h j)) - Real.log (N : ℝ)) := fun x => by
    unfold dkLogPotential empDensity
    have hmul : (fun y : ℝ => Real.log |x - y| * ∑ j : Fin N, (empBox N h j).indicator (fun _ => (1 : ℝ)) y) =
        fun y => ∑ j : Fin N, Real.log |x - y| * (empBox N h j).indicator (fun _ => (1 : ℝ)) y :=
      funext fun y => Finset.mul_sum _ _ _
    rw [hmul, integral_finsetSum _ fun j _ => ?_, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => dkLogPotential_empBox hN h j x
    · have hrew : (fun y : ℝ => Real.log |x - y| * (empBox N h j).indicator (fun _ => (1 : ℝ)) y) =
          (empBox N h j).indicator (fun y => Real.log |x - y|) := funext fun y => by
        by_cases hy : y ∈ empBox N h j <;> simp [hy]
      rw [hrew]; unfold empBox; rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by
        linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity])).mp
        (intervalIntegrable_log_abs_sub x _ _)
  rw [dkLogEnergy, dkCrossLogEnergy]
  have hrew : (fun x : ℝ => empDensity N h x * dkLogPotential (empDensity N h) x) =
      fun x => ∑ i : Fin N, (empBox N h i).indicator (fun t => dkLogPotential (empDensity N h) t) x :=
    funext fun x => by
      unfold empDensity; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by by_cases hx : x ∈ empBox N h i <;> simp [hx]
  have hpot_cont : Continuous (dkLogPotential (empDensity N h)) := by
    rw [funext hpot]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
        continuous_const)
  rw [hrew, integral_finsetSum _ fun i _ => by
    unfold empBox
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hpot_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : empCenter N h i - 1 / (2 * (N : ℝ)) ≤ empCenter N h i + 1 / (2 * (N : ℝ)) := by
    linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  unfold empBox
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle]
  simp_rw [hpot, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun (j : Fin N) (x : ℝ) => dkLogPotential dkBoxDensity ((N : ℝ) * (x - empCenter N h j)) - Real.log (N : ℝ))
    fun j _ => ((continuous_dkLogPotential_dkBoxDensity.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).sub continuous_const).intervalIntegrable _ _]
  rw [show (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) =
      (1 / (N : ℝ)) * ∑ j : Fin N, (1 / (N : ℝ)) * (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) by
    rw [← Finset.mul_sum]; ring]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_empBox_rescale hN (empCenter N h i)]
  congr 1
  have hdiff : ∀ u : ℝ, (N : ℝ) * (empCenter N h i + u / (N : ℝ) - empCenter N h j) =
      ((h i - h j : ℤ) : ℝ) + u := fun u => by
    unfold empCenter; push_cast; field_simp [hNpos.ne']; ring
  simp_rw [hdiff]
  have hi_pot : IntervalIntegrable (fun u : ℝ => dkLogPotential dkBoxDensity (((h i - h j : ℤ) : ℝ) + u))
      volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (continuous_dkLogPotential_dkBoxDensity.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi_pot intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  unfold boxLogPair; ring

lemma sum_boxLogPair_split (N : ℕ) (h : Fin N → ℤ) :
    ∑ i : Fin N, ∑ j : Fin N, (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) =
      (N : ℝ) * (-(3 / 2 : ℝ) - Real.log (N : ℝ)) +
        2 * ∑ i : Fin N, ∑ j : Fin N,
          if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0 := by
  have htri : ∀ i j : Fin N,
      (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) =
        (if i = j then (-(3 / 2 : ℝ) - Real.log (N : ℝ)) else 0) +
        (if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) +
        (if j < i then (boxLogPair ((h j - h i : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) := fun i j => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt.mpr hlt.le)]; ring
    · rw [if_pos rfl, if_neg (lt_irrefl i), sub_self, Int.cast_zero, boxLogPair_zero]; ring
    · have hneg : boxLogPair ((h i - h j : ℤ) : ℝ) = boxLogPair ((h j - h i : ℤ) : ℝ) := by
        rw [← boxLogPair_neg]; congr 1; push_cast; ring
      rw [if_neg (ne_of_gt hgt), if_neg (not_lt.mpr hgt.le), if_pos hgt, hneg]; ring
  have hsum_split : (∑ i : Fin N, ∑ j : Fin N, (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ))) =
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (-(3 / 2 : ℝ) - Real.log (N : ℝ)) else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if j < i then (boxLogPair ((h j - h i : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => htri i j
  rw [hsum_split]
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, if i = j then (-(3 / 2 : ℝ) - Real.log (N : ℝ)) else 0) =
      (N : ℝ) * (-(3 / 2 : ℝ) - Real.log (N : ℝ)) := by simp; ring
  have hswap : (∑ i : Fin N, ∑ j : Fin N,
        if j < i then (boxLogPair ((h j - h i : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0 := by
    rw [Finset.sum_comm]
  rw [hdiag, hswap]; ring

private lemma sum_inv_sq_range_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ r =>
    have htel : ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        2 - 1 / ((r + 1 : ℕ) : ℝ) := by
      induction r with
      | zero => norm_num
      | succ s ihs =>
        rw [Finset.sum_range_succ]
        have hstep : (1 : ℝ) / ((s + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((s + 1 : ℕ) : ℝ) - 1 / ((s + 2 : ℕ) : ℝ) := by
          have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
          have hs2 : (0 : ℝ) < ((s + 2 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ hs1.ne' hs2.ne', div_le_div_iff₀ (sq_pos_of_pos hs2) (mul_pos hs1 hs2)]
          push_cast; nlinarith
        linarith
    have hpos : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_upper_inv_sq_le (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0) ≤
      2 * (N : ℝ) := by
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, if i < j then (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0) ≤ 2 := fun i => by
    rw [← Finset.sum_filter]
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (N - 1 - i.1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun (j : Fin N) _ => j.1 - i.1 - 1)
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
        (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
        (fun k hk => ⟨⟨i.1 + k + 1, by have := Finset.mem_range.mp hk; have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.1 < i.1 + k + 1 by omega⟩, by dsimp; omega⟩)
        (fun j hj => by
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          congr 2; exact_mod_cast (show j.1 - i.1 = (j.1 - i.1 - 1) + 1 by omega))
    rw [hbij]; exact sum_inv_sq_range_le _
  calc (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑ _i : Fin N, (2 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
    _ = 2 * (N : ℝ) := by simp [mul_comm]

/-- Universal discrete-to-continuum logarithmic energy upper bound for every strictly decreasing `h`. -/
theorem discrete_log_le_dkLogEnergy_empDensity {N : ℕ} (hN : 2 ≤ N)
    {h : Fin N → ℤ} (hh : StrictAnti h) :
    (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) else 0) ≤
      dkLogEnergy (empDensity N h) + (Real.log (N : ℝ) + 6) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [dkLogEnergy_empDensity (by omega) h, sum_boxLogPair_split]
  have hpair_lb : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) -
          (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0) ≤
      ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · let k : ℕ := (h i - h j).toNat
      have hk_gap := strictAnti_int_gap hh hij.le
      have hk_eq : (k : ℤ) = h i - h j := Int.toNat_of_nonneg (by omega)
      have hk_ge : j.1 - i.1 ≤ k := by omega
      have hk1 : 1 ≤ k := by have : 1 ≤ j.1 - i.1 := Nat.sub_pos_of_lt hij; omega
      have hkr : ((h i - h j : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq.symm
      rw [hkr, Real.log_div (by positivity) hNpos.ne']
      have hlb := log_sub_inv_sq_le_boxLogPair hk1
      have hinv : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (by exact_mod_cast Nat.sub_pos_of_lt hij))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk_ge) 2)
      linarith
    · exact le_rfl
  have hsub_sum : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) -
          (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) else 0) -
      (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) / ((j.1 - i.1 : ℕ) : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hsub_sum] at hpair_lb
  have herr := sum_upper_inv_sq_le N
  have h1 : (2 / (N : ℝ) ^ 2) * ((∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) else 0) - 2 * (N : ℝ)) ≤
      (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
        if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (-(3 / 2 : ℝ) - Real.log (N : ℝ))) =
      -((3 / 2 + Real.log (N : ℝ)) / (N : ℝ)) := by field_simp [hNpos.ne']; ring
  have h3 : (2 / (N : ℝ) ^ 2) * (2 * (N : ℝ)) = 4 / (N : ℝ) := by field_simp [hNpos.ne']; ring
  have h4 : (3 / 2 + Real.log (N : ℝ)) / (N : ℝ) + 4 / (N : ℝ) ≤ (Real.log (N : ℝ) + 6) / (N : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  have h5 : (1 / (N : ℝ) ^ 2) * (2 * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) =
      (2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (boxLogPair ((h i - h j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0 := by ring
  rw [mul_sub, h3] at h1
  rw [mul_add, h2, h5]
  linarith

end
end EverythingIsALie.Bridge.YangMills2D
