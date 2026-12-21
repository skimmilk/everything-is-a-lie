/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4TransferKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Birkhoff Projective Contraction & Continuous Perron–Frobenius Ground State

Elementary, self-contained Birkhoff–Hopf projective contraction proof of the continuous
Perron–Frobenius ground state for any strictly positive continuous kernel `0 < m ≤ K(x, y) ≤ M` on
a compact probability space `(X, μ)`:

1. **Sharp Birkhoff Algebraic & Log-Contraction Lemmas:** Exact sum-of-squares ratio inequality
   (`birkhoff_ratio_algebra`) and calculus log-contraction
   `log ((Δ e^h + 1) / (e^h + Δ)) ≤ ((Δ - 1) / (Δ + 1)) h` (`birkhoff_log_contraction`).
2. **Complete Hilbert Projective Metric Space:** Normalized positive cone `PosCone X μ m M`
   equipped with the oscillation metric `logOsc`, proved complete via explicit bi-Lipschitz
   equivalence with the uniform norm on `C(X, ℝ)`.
3. **Birkhoff–Perron–Frobenius Fixed Point:** `ContractingWith ((M - m) / (M + m))` for the
   normalized integral map `normKernelOp`, yielding the strictly positive `L²`-normalized
   continuous ground state `pfGroundState` (`φ₀ > 0`, `∫ φ₀² dμ = 1`, `T φ₀ = pfTopEig • φ₀`,
   `m ≤ pfTopEig ≤ M`).
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Real NNReal

noncomputable section

/-! ### 1. Sharp Birkhoff Algebraic, Log-Contraction & Discriminant Lemmas -/

/-- Exact sum-of-squares algebraic core of Birkhoff's sharp projective contraction inequality. -/
theorem birkhoff_ratio_algebra {s Δ ux vx uy vy : ℝ}
    (hs : 1 ≤ s) (hΔ : 1 ≤ Δ) (hux : 0 ≤ ux) (hvx : 0 ≤ vx) (huy : 0 ≤ uy) (hvy : 0 ≤ vy)
    (hcross : ux * vy ≤ Δ ^ 2 * uy * vx) :
    (vx + s ^ 2 * ux) * (uy + vy) * (s + Δ) ^ 2 ≤ (ux + vx) * (vy + s ^ 2 * uy) * (Δ * s + 1) ^ 2 := by
  set p := Real.sqrt (vx * vy); set q := Real.sqrt (ux * uy); set t := Real.sqrt (ux * vy); set c := Real.sqrt (uy * vx)
  have hp2 : p ^ 2 = vx * vy := Real.sq_sqrt (mul_nonneg hvx hvy)
  have hq2 : q ^ 2 = ux * uy := Real.sq_sqrt (mul_nonneg hux huy)
  have ht2 : t ^ 2 = ux * vy := Real.sq_sqrt (mul_nonneg hux hvy)
  have hc2 : c ^ 2 = uy * vx := Real.sq_sqrt (mul_nonneg huy hvx)
  have hpq : p * q = t * c := by rw [← Real.sqrt_mul (mul_nonneg hvx hvy), ← Real.sqrt_mul (mul_nonneg hux hvy)]; congr 1; ring
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _; have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have htc : t ≤ Δ * c := by
    have hsq : t ^ 2 ≤ (Δ * c) ^ 2 := by rw [ht2, mul_pow, hc2]; linarith
    have hΔc : 0 ≤ Δ * c := mul_nonneg (by linarith) hc_nn; nlinarith
  have hid : (ux + vx) * (vy + s ^ 2 * uy) * (Δ * s + 1) ^ 2 - (vx + s ^ 2 * ux) * (uy + vy) * (s + Δ) ^ 2 =
      (Δ ^ 2 - 1) * (s ^ 2 - 1) * (p - s * q) ^ 2 +
        (s ^ 2 - 1) * (Δ * c - t) * ((Δ * s ^ 2 + 2 * s + Δ) * c + (s ^ 2 + 2 * Δ * s + 1) * t) := by
    linear_combination (Δ ^ 2 - 1) * (s ^ 2 - 1) * (-(hp2 + s ^ 2 * hq2) + 2 * s * hpq) -
      (s ^ 2 * (Δ * s + 1) ^ 2 - (s + Δ) ^ 2) * hc2 - ((Δ * s + 1) ^ 2 - s ^ 2 * (s + Δ) ^ 2) * ht2
  have h1 : 0 ≤ Δ ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ s ^ 2 - 1 := by nlinarith
  have h3 : 0 ≤ Δ * c - t := sub_nonneg.mpr htc
  have h5 : 0 ≤ Δ := by linarith
  have h6 : 0 ≤ s := by linarith
  have hterm1 : 0 ≤ (Δ ^ 2 - 1) * (s ^ 2 - 1) * (p - s * q) ^ 2 := by positivity
  have hterm2 : 0 ≤ (s ^ 2 - 1) * (Δ * c - t) * ((Δ * s ^ 2 + 2 * s + Δ) * c + (s ^ 2 + 2 * Δ * s + 1) * t) := by positivity
  linarith

/-- Sharp Birkhoff log-contraction inequality `log ((Δ e^h + 1) / (e^h + Δ)) ≤ ((Δ - 1)/(Δ + 1)) h`. -/
theorem birkhoff_log_contraction {Δ h : ℝ} (hΔ : 1 ≤ Δ) (hh : 0 ≤ h) :
    Real.log ((Δ * Real.exp h + 1) / (Real.exp h + Δ)) ≤ ((Δ - 1) / (Δ + 1)) * h := by
  let ψ : ℝ → ℝ := fun t => ((Δ - 1) / (Δ + 1)) * t - (Real.log (Δ * Real.exp t + 1) - Real.log (Real.exp t + Δ))
  have hpos1 : ∀ t : ℝ, 0 < Δ * Real.exp t + 1 := fun t => by positivity
  have hpos2 : ∀ t : ℝ, 0 < Real.exp t + Δ := fun t => by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (((Δ - 1) / (Δ + 1)) - (Δ * Real.exp t / (Δ * Real.exp t + 1) - Real.exp t / (Real.exp t + Δ))) t := fun t =>
    (show HasDerivAt (fun x => ((Δ - 1) / (Δ + 1)) * x) ((Δ - 1) / (Δ + 1)) t by
      simpa using (hasDerivAt_id t).const_mul ((Δ - 1) / (Δ + 1))).sub
      (((show HasDerivAt (fun x => Δ * Real.exp x + 1) (Δ * Real.exp t) t by
          simpa using ((Real.hasDerivAt_exp t).const_mul Δ).add_const 1).log (ne_of_gt (hpos1 t))).sub
        ((show HasDerivAt (fun x => Real.exp x + Δ) (Real.exp t) t by
          simpa using (Real.hasDerivAt_exp t).add_const Δ).log (ne_of_gt (hpos2 t))))
  have hmono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) (fun t _ => by
        rw [(hderiv t).deriv]
        have hne1 : Δ + 1 ≠ 0 := by linarith
        have hne2 : Δ * Real.exp t + 1 ≠ 0 := ne_of_gt (hpos1 t)
        have hne3 : Real.exp t + Δ ≠ 0 := ne_of_gt (hpos2 t)
        rw [show ((Δ - 1) / (Δ + 1)) - (Δ * Real.exp t / (Δ * Real.exp t + 1) - Real.exp t / (Real.exp t + Δ)) =
            (Δ - 1) * Δ * (Real.exp t - 1) ^ 2 / ((Δ + 1) * (Δ * Real.exp t + 1) * (Real.exp t + Δ)) by field_simp; ring]
        have h1 : 0 ≤ Δ - 1 := by linarith
        have h2 : 0 < Δ + 1 := by linarith
        have h3 : 0 < Δ * Real.exp t + 1 := hpos1 t
        have h4 : 0 < Real.exp t + Δ := hpos2 t
        positivity)
  have h0h := hmono (Set.mem_Ici.mpr le_rfl) hh hh
  rw [show ψ 0 = 0 by simp [ψ, add_comm]] at h0h
  rw [Real.log_div (ne_of_gt (hpos1 h)) (ne_of_gt (hpos2 h))]; linarith

/-- Nonnegative quadratic discriminant: `∀ t, 0 ≤ A t² - 2 B t + C` with `0 ≤ A` implies `B² ≤ A C`. -/
theorem quad_discriminant {A B C : ℝ} (hA : 0 ≤ A) (hQ : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C) : B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · by_cases hB : B = 0
    · simp [hB]
    · have h := hQ ((C + 1) / (2 * B))
      have hmul : -2 * B * ((C + 1) / (2 * B)) = -(C + 1) := by field_simp
      linarith
  · have h := hQ (B / A)
    rw [show A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A by field_simp; ring] at h
    have := mul_nonneg h hApos.le; rw [div_mul_cancel₀ _ (ne_of_gt hApos)] at this; linarith

/-! ### 2. Complete Hilbert Projective Metric Space `PosCone` -/

/-- Normalized strictly positive continuous cone `{f ∈ C(X, ℝ) | m/M ≤ f ≤ M/m, ∫ f dμ = 1}`. -/
@[ext]
structure PosCone (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (m M : ℝ) where
  val : C(X, ℝ)
  lower : ∀ x, m / M ≤ val x
  upper : ∀ x, val x ≤ M / m
  int_eq_one : ∫ x, val x ∂μ = 1

/-- Hilbert projective oscillation `sup_x log(f x / g x) - inf_x log(f x / g x)`. -/
def logOsc {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) : ℝ :=
  sSup (Set.range fun x => Real.log (f x) - Real.log (g x)) -
    sInf (Set.range fun x => Real.log (f x) - Real.log (g x))

private lemma posCone_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (f : PosCone X μ m M) (x : X) :
    0 < f.val x := lt_of_lt_of_le (div_pos hm (lt_of_lt_of_le hm hM)) (f.lower x)

section ProjectiveMetric

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

private lemma logOsc_exists_extrema {f g : C(X, ℝ)} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    ∃ xMax xMin : X,
      (∀ x, Real.log (f x) - Real.log (g x) ≤ Real.log (f xMax) - Real.log (g xMax)) ∧
      (∀ x, Real.log (f xMin) - Real.log (g xMin) ≤ Real.log (f x) - Real.log (g x)) ∧
      sSup (Set.range fun x => Real.log (f x) - Real.log (g x)) = Real.log (f xMax) - Real.log (g xMax) ∧
      sInf (Set.range fun x => Real.log (f x) - Real.log (g x)) = Real.log (f xMin) - Real.log (g xMin) := by
  let u : X → ℝ := fun x => Real.log (f x) - Real.log (g x)
  have hu : Continuous u := (f.continuous.log fun x => ne_of_gt (hf x)).sub
    (g.continuous.log fun x => ne_of_gt (hg x))
  obtain ⟨xMax, _, hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuousOn
  obtain ⟨xMin, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hu.continuousOn
  have hle : ∀ x, u x ≤ u xMax := fun x => hMax (Set.mem_univ x)
  have hge : ∀ x, u xMin ≤ u x := fun x => hMin (Set.mem_univ x)
  refine ⟨xMax, xMin, hle, hge,
    le_antisymm (csSup_le (Set.range_nonempty u) (by rintro _ ⟨x, rfl⟩; exact hle x))
      (le_csSup ⟨u xMax, by rintro _ ⟨x, rfl⟩; exact hle x⟩ ⟨xMax, rfl⟩),
    le_antisymm (csInf_le ⟨u xMin, by rintro _ ⟨x, rfl⟩; exact hge x⟩ ⟨xMin, rfl⟩)
      (le_csInf (Set.range_nonempty u) (by rintro _ ⟨x, rfl⟩; exact hge x))⟩

private lemma logOsc_nonneg {f g : C(X, ℝ)} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) : 0 ≤ logOsc f g := by
  obtain ⟨_, xMin, hle, _, hs, hi⟩ := logOsc_exists_extrema hf hg; unfold logOsc; rw [hs, hi]; linarith [hle xMin]
private lemma logOsc_comm {f g : C(X, ℝ)} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) : logOsc f g = logOsc g f := by
  obtain ⟨x1, y1, hle1, hge1, hs1, hi1⟩ := logOsc_exists_extrema hf hg
  obtain ⟨x2, y2, hle2, hge2, hs2, hi2⟩ := logOsc_exists_extrema hg hf
  unfold logOsc; rw [hs1, hi1, hs2, hi2]; linarith [hle1 y2, hge1 x2, hle2 y1, hge2 x1]
private lemma logOsc_triangle {f g h : C(X, ℝ)} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (hh : ∀ x, 0 < h x) :
    logOsc f h ≤ logOsc f g + logOsc g h := by
  obtain ⟨x1, y1, _, _, hs1, hi1⟩ := logOsc_exists_extrema hf hh
  obtain ⟨_, _, hle2, hge2, hs2, hi2⟩ := logOsc_exists_extrema hf hg
  obtain ⟨_, _, hle3, hge3, hs3, hi3⟩ := logOsc_exists_extrema hg hh
  unfold logOsc; rw [hs1, hi1, hs2, hi2, hs3, hi3]; linarith [hle2 x1, hge2 y1, hle3 x1, hge3 y1]
private lemma logOsc_smul {f g : C(X, ℝ)} {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    logOsc (c • f) (d • g) = logOsc f g := by
  obtain ⟨x1, y1, hle1, hge1, hs1, hi1⟩ := logOsc_exists_extrema (f := c • f) (g := d • g)
    (fun x => mul_pos hc (hf x)) (fun x => mul_pos hd (hg x))
  obtain ⟨x2, y2, hle2, hge2, hs2, hi2⟩ := logOsc_exists_extrema hf hg
  have hpt : ∀ x, Real.log ((c • f) x) - Real.log ((d • g) x) =
      (Real.log (f x) - Real.log (g x)) + (Real.log c - Real.log d) := fun x => by
    change Real.log (c * f x) - Real.log (d * g x) = _
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hf x)), Real.log_mul (ne_of_gt hd) (ne_of_gt (hg x))]; ring
  unfold logOsc; rw [hs1, hi1, hs2, hi2]
  have h1 := hle1 x2; have h2 := hge1 y2; have h3 := hle2 x1; have h4 := hge2 y1
  rw [hpt, hpt] at h1 h2; rw [hpt x1, hpt y1]; linarith

variable [MeasurableSpace X] [BorelSpace X]

private lemma posCone_not_strictly_lt {μ : Measure X} [IsProbabilityMeasure μ]
    {m M : ℝ} (f g : PosCone X μ m M) (hfg : ∀ x, f.val x < g.val x) : False := by
  obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (g.val - f.val).continuous.continuousOn
  have hδ : 0 < g.val x0 - f.val x0 := sub_pos.mpr (hfg x0)
  have hle' : ∫ x, (f.val x + (g.val x0 - f.val x0)) ∂μ ≤ ∫ x, g.val x ∂μ :=
    integral_mono (integrable_of_continuous_compact (f.val.continuous.add continuous_const))
      (integrable_of_continuous_compact g.val.continuous) fun x => by
        have := hx0 (Set.mem_univ x); change g.val x0 - f.val x0 ≤ g.val x - f.val x at this; linarith
  rw [integral_add (integrable_of_continuous_compact f.val.continuous) (integrable_const _),
    integral_const, g.int_eq_one, f.int_eq_one] at hle'
  simp at hle'; linarith

private lemma posCone_zero_between {μ : Measure X} [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (f g : PosCone X μ m M) :
    sInf (Set.range fun x => Real.log (f.val x) - Real.log (g.val x)) ≤ 0 ∧
    0 ≤ sSup (Set.range fun x => Real.log (f.val x) - Real.log (g.val x)) := by
  obtain ⟨xMax, xMin, hle, hge, hs, hi⟩ :=
    logOsc_exists_extrema (posCone_pos hm hM f) (posCone_pos hm hM g)
  rw [hs, hi]; constructor
  · by_contra hgt; push Not at hgt
    exact posCone_not_strictly_lt g f fun x =>
      (Real.log_lt_log_iff (posCone_pos hm hM g x) (posCone_pos hm hM f x)).mp (by linarith [hge x])
  · by_contra hlt; push Not at hlt
    exact posCone_not_strictly_lt f g fun x =>
      (Real.log_lt_log_iff (posCone_pos hm hM f x) (posCone_pos hm hM g x)).mp (by linarith [hle x])

private lemma abs_sub_le_mul_logOsc {μ : Measure X} [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (f g : PosCone X μ m M) (x : X) :
    |f.val x - g.val x| ≤ (M / m) * logOsc f.val g.val := by
  have hlog_le : |Real.log (f.val x) - Real.log (g.val x)| ≤ logOsc f.val g.val := by
    obtain ⟨xMax, xMin, hle, hge, hs, hi⟩ :=
      logOsc_exists_extrema (posCone_pos hm hM f) (posCone_pos hm hM g)
    have ⟨hinf0, hsup0⟩ := posCone_zero_between hm hM f g
    rw [hs] at hsup0; rw [hi] at hinf0
    unfold logOsc; rw [hs, hi, abs_le]; constructor <;> linarith [hle x, hge x]
  have hstep : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ M / m → b - a ≤ (M / m) * (Real.log b - Real.log a) :=
    fun a b ha hab hb => by
      have hexp : 1 + (Real.log a - Real.log b) ≤ a / b :=
        (by linarith [Real.add_one_le_exp (Real.log a - Real.log b)] : _ ≤ Real.exp _).trans_eq
          (by rw [Real.exp_sub, Real.exp_log ha, Real.exp_log (lt_of_lt_of_le ha hab)])
      have h1 : b - a ≤ b * (Real.log b - Real.log a) := by
        have := mul_le_mul_of_nonneg_left hexp (lt_of_lt_of_le ha hab).le
        rw [mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le ha hab))] at this; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.log_le_log ha hab)))
  rcases le_total (g.val x) (f.val x) with hgf | hfg
  · rw [abs_of_nonneg (sub_nonneg.mpr hgf)]
    exact (hstep (g.val x) (f.val x) (posCone_pos hm hM g x) hgf (f.upper x)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog_le) (div_pos (lt_of_lt_of_le hm hM) hm).le)
  · rw [abs_of_nonpos (sub_nonpos.mpr hfg), neg_sub]
    have h2 : Real.log (g.val x) - Real.log (f.val x) ≤ logOsc f.val g.val := by
      have := (neg_le_abs (Real.log (f.val x) - Real.log (g.val x))).trans hlog_le; linarith
    exact (hstep (f.val x) (g.val x) (posCone_pos hm hM f x) hfg (g.upper x)).trans
      (mul_le_mul_of_nonneg_left h2 (div_pos (lt_of_lt_of_le hm hM) hm).le)

omit [BorelSpace X] in
private lemma logOsc_le_mul_norm_sub {μ : Measure X} {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (f g : PosCone X μ m M) : logOsc f.val g.val ≤ 2 * (M / m) * ‖f.val - g.val‖ := by
  have hlog : ∀ x, |Real.log (f.val x) - Real.log (g.val x)| ≤ (M / m) * ‖f.val - g.val‖ := fun x => by
    have hpt : |f.val x - g.val x| ≤ ‖f.val - g.val‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f.val - g.val) x
    have hstep : ∀ a b : ℝ, m / M ≤ a → a ≤ b → Real.log b - Real.log a ≤ (M / m) * (b - a) :=
      fun a b ha hab => by
        have hapos : 0 < a := lt_of_lt_of_le (div_pos hm (lt_of_lt_of_le hm hM)) ha
        have h1 : Real.log b - Real.log a ≤ (b - a) / a := by
          rw [← Real.log_div (ne_of_gt (lt_of_lt_of_le hapos hab)) (ne_of_gt hapos)]
          have := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hapos hab) hapos)
          rwa [div_sub_one (ne_of_gt hapos)] at this
        have h2 : (b - a) / a ≤ (b - a) / (m / M) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (div_pos hm (lt_of_lt_of_le hm hM)) ha
        rw [div_div_eq_mul_div] at h2
        exact h1.trans (h2.trans_eq (by ring))
    rcases le_total (g.val x) (f.val x) with hgf | hfg
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (posCone_pos hm hM g x) hgf))]
      exact (hstep (g.val x) (f.val x) (g.lower x) hgf).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg (sub_nonneg.mpr hgf)] at hpt)
          (div_pos (lt_of_lt_of_le hm hM) hm).le)
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (posCone_pos hm hM f x) hfg)), neg_sub]
      exact (hstep (f.val x) (g.val x) (f.lower x) hfg).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonpos (sub_nonpos.mpr hfg), neg_sub] at hpt)
          (div_pos (lt_of_lt_of_le hm hM) hm).le)
  obtain ⟨xMax, xMin, _, _, hs, hi⟩ :=
    logOsc_exists_extrema (posCone_pos hm hM f) (posCone_pos hm hM g)
  unfold logOsc; rw [hs, hi]
  linarith [(abs_le.mp (hlog xMax)).2, (abs_le.mp (hlog xMin)).1]

/-- Hilbert projective `MetricSpace` on `PosCone X μ m M`. -/
@[instance_reducible]
def posConeMetricSpace (μ : Measure X) [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) : MetricSpace (PosCone X μ m M) where
  dist f g := logOsc f.val g.val
  dist_self f := by unfold logOsc; simp
  dist_comm f g := logOsc_comm (posCone_pos hm hM f) (posCone_pos hm hM g)
  dist_triangle f g h := logOsc_triangle (posCone_pos hm hM f) (posCone_pos hm hM g) (posCone_pos hm hM h)
  eq_of_dist_eq_zero {f g} h0 := by
    apply PosCone.ext; ext x
    have h := abs_sub_le_mul_logOsc hm hM f g x
    rw [h0, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Completeness of `PosCone X μ m M` under the Hilbert projective metric. -/
theorem posCone_completeSpace (μ : Measure X) [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    @CompleteSpace (PosCone X μ m M) (posConeMetricSpace μ hm hM).toUniformSpace := by
  let _ : MetricSpace (PosCone X μ m M) := posConeMetricSpace μ hm hM
  refine Metric.complete_of_cauchySeq_tendsto fun seq hseq => ?_
  have hMpos : 0 < M / m := div_pos (lt_of_lt_of_le hm hM) hm
  have hcauchy : CauchySeq (fun n => (seq n).val) := by
    rw [Metric.cauchySeq_iff] at hseq ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hseq (ε / (M / m)) (div_pos hε hMpos)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro x
    have h3 : (M / m) * logOsc (seq i).val (seq j).val < ε := by
      have := mul_lt_mul_of_pos_left (hN i hi j hj) hMpos
      rwa [mul_div_cancel₀ _ (ne_of_gt hMpos)] at this
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt (abs_sub_le_mul_logOsc hm hM (seq i) (seq j) x) h3
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpt_tendsto : ∀ x, Filter.Tendsto (fun n => (seq n).val x) Filter.atTop (nhds (f₀ x)) := fun x => by
    rw [Metric.tendsto_atTop] at hf₀ ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hf₀ ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hle : |(seq n).val x - f₀ x| ≤ ‖(seq n).val - f₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ((seq n).val - f₀) x
    have hlt : ‖(seq n).val - f₀‖ < ε := by simpa [dist_eq_norm] using hN n hn
    simpa [Real.dist_eq] using lt_of_le_of_lt hle hlt
  have hlow : ∀ x, m / M ≤ f₀ x := fun x => ge_of_tendsto (hpt_tendsto x) (Filter.Eventually.of_forall fun n => (seq n).lower x)
  have hupp : ∀ x, f₀ x ≤ M / m := fun x => le_of_tendsto (hpt_tendsto x) (Filter.Eventually.of_forall fun n => (seq n).upper x)
  have hint : ∫ x, f₀ x ∂μ = 1 := by
    have hlim : Filter.Tendsto (fun n => ∫ x, (seq n).val x ∂μ) Filter.atTop (nhds (∫ x, f₀ x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => M / m)
        (fun n => (seq n).val.continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (posCone_pos hm hM (seq n) x)]; exact (seq n).upper x)
        (Filter.Eventually.of_forall hpt_tendsto)
    rw [show (fun n => ∫ x, (seq n).val x ∂μ) = fun _ => (1 : ℝ) from funext fun n => (seq n).int_eq_one] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let p₀ : PosCone X μ m M := ⟨f₀, hlow, hupp, hint⟩
  refine ⟨p₀, ?_⟩
  rw [Metric.tendsto_atTop] at hf₀ ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hf₀ (ε / (2 * (M / m))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 : 2 * (M / m) * ‖(seq n).val - f₀‖ < ε := by
    have := mul_lt_mul_of_pos_left (show ‖(seq n).val - f₀‖ < ε / (2 * (M / m)) by simpa [dist_eq_norm] using hN n hn) (by positivity : 0 < 2 * (M / m))
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  exact lt_of_le_of_lt (logOsc_le_mul_norm_sub hm hM (seq n) p₀) h3

omit [CompactSpace X] [Nonempty X] [BorelSpace X] in
private lemma posCone_nonempty (μ : Measure X) [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) : Nonempty (PosCone X μ m M) :=
  ⟨⟨1, fun _ => (div_le_one (lt_of_lt_of_le hm hM)).mpr hM, fun _ => (one_le_div hm).mpr hM, by simp⟩⟩

/-! ### 3. Birkhoff Contraction & Continuous Perron–Frobenius Ground State -/

variable [SecondCountableTopology X]

omit [Nonempty X] in
private lemma kernelOpC_bounds_of_posCone (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    (f : PosCone X μ m M) (x : X) :
    m ≤ kernelOpC μ K hK f.val x ∧ kernelOpC μ K hK f.val x ≤ M := by
  have hKx : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
  have hiK : Integrable (fun y => K x y * f.val y) μ := integrable_of_continuous_compact (hKx.mul f.val.continuous)
  have him : Integrable (fun y => m * f.val y) μ := integrable_of_continuous_compact (continuous_const.mul f.val.continuous)
  have hiM : Integrable (fun y => M * f.val y) μ := integrable_of_continuous_compact (continuous_const.mul f.val.continuous)
  constructor
  · have h := integral_mono him hiK fun y => mul_le_mul_of_nonneg_right (hKm x y) (posCone_pos hm hM f y).le
    rw [integral_const_mul, f.int_eq_one, mul_one] at h; exact h
  · have h := integral_mono hiK hiM fun y => mul_le_mul_of_nonneg_right (hKM x y) (posCone_pos hm hM f y).le
    rw [integral_const_mul, f.int_eq_one, mul_one] at h; exact h

/-- Normalized positive-cone integral map `f ↦ T f / ∫ T f dμ`. -/
def normKernelOp (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M)
    (f : PosCone X μ m M) : PosCone X μ m M :=
  let Tf := kernelOpC μ K hK f.val
  let Z := ∫ x, Tf x ∂μ
  have hTf_lo : ∀ x, m ≤ Tf x := fun x => (kernelOpC_bounds_of_posCone μ hK hm hM hKm hKM f x).1
  have hTf_hi : ∀ x, Tf x ≤ M := fun x => (kernelOpC_bounds_of_posCone μ hK hm hM hKm hKM f x).2
  have hZ_lo : m ≤ Z := by
    have h := integral_mono (integrable_const (μ := μ) m) (integrable_of_continuous_compact (μ := μ) Tf.continuous) hTf_lo; simpa [Z] using h
  have hZ_hi : Z ≤ M := by
    have h := integral_mono (integrable_of_continuous_compact (μ := μ) Tf.continuous) (integrable_const (μ := μ) M) hTf_hi; simpa [Z] using h
  have hZpos : 0 < Z := lt_of_lt_of_le hm hZ_lo
  { val := Z⁻¹ • Tf
    lower := fun x => by
      change m / M ≤ Z⁻¹ * Tf x; rw [inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left hm.le hZpos hZ_hi).trans (div_le_div_of_nonneg_right (hTf_lo x) hZpos.le)
    upper := fun x => by
      change Z⁻¹ * Tf x ≤ M / m; rw [inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right (hTf_hi x) hZpos.le).trans (div_le_div_of_nonneg_left (lt_of_lt_of_le hm hM).le hm hZ_lo)
    int_eq_one := by change ∫ x, Z⁻¹ * Tf x ∂μ = 1; rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZpos)] }

/-- **Sharp Birkhoff Projective Contraction Theorem** on `PosCone X μ m M` with Lipschitz
constant `(M - m) / (M + m) < 1`. -/
theorem normKernelOp_contracting (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) :
    let _ : MetricSpace (PosCone X μ m M) := posConeMetricSpace μ hm hM
    ContractingWith ⟨(M - m) / (M + m), div_nonneg (sub_nonneg.mpr hM) (by linarith)⟩
      (normKernelOp μ hK hm hM hKm hKM) := by
  let _ : MetricSpace (PosCone X μ m M) := posConeMetricSpace μ hm hM
  refine ⟨by change (M - m) / (M + m) < 1; rw [div_lt_one (by linarith)]; linarith,
    LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  change logOsc (normKernelOp μ hK hm hM hKm hKM f).val (normKernelOp μ hK hm hM hKm hKM g).val ≤
    ((M - m) / (M + m)) * logOsc f.val g.val
  set Tf := kernelOpC μ K hK f.val; set Tg := kernelOpC μ K hK g.val
  have hT_lo : ∀ (p : PosCone X μ m M) (x : X), m ≤ kernelOpC μ K hK p.val x :=
    fun p x => (kernelOpC_bounds_of_posCone μ hK hm hM hKm hKM p x).1
  have hTf_pos : ∀ x, 0 < Tf x := fun x => lt_of_lt_of_le hm (hT_lo f x)
  have hTg_pos : ∀ x, 0 < Tg x := fun x => lt_of_lt_of_le hm (hT_lo g x)
  have hZf_pos : 0 < ∫ x, Tf x ∂μ := by
    have h := integral_mono (integrable_const (μ := μ) m) (integrable_of_continuous_compact (μ := μ) Tf.continuous) (hT_lo f)
    simp at h; exact lt_of_lt_of_le hm h
  have hZg_pos : 0 < ∫ x, Tg x ∂μ := by
    have h := integral_mono (integrable_const (μ := μ) m) (integrable_of_continuous_compact (μ := μ) Tg.continuous) (hT_lo g)
    simp at h; exact lt_of_lt_of_le hm h
  rw [show logOsc (normKernelOp μ hK hm hM hKm hKM f).val (normKernelOp μ hK hm hM hKm hKM g).val = logOsc Tf Tg from
    logOsc_smul (inv_pos.mpr hZf_pos) (inv_pos.mpr hZg_pos) hTf_pos hTg_pos]
  obtain ⟨xMax, xMin, hle, hge, hs, hi⟩ :=
    logOsc_exists_extrema (posCone_pos hm hM f) (posCone_pos hm hM g)
  set d := logOsc f.val g.val
  have hd_nn : 0 ≤ d := logOsc_nonneg (posCone_pos hm hM f) (posCone_pos hm hM g)
  set a := Real.exp (Real.log (f.val xMin) - Real.log (g.val xMin))
  set b := Real.exp (Real.log (f.val xMax) - Real.log (g.val xMax))
  have ha_pos : 0 < a := Real.exp_pos _
  rcases eq_or_lt_of_le (Real.exp_le_exp.mpr (hle xMin)) with heq | hlt
  · have hd0 : d = 0 := by
      have := congrArg Real.log heq; simp only [Real.log_exp] at this
      unfold d logOsc; rw [hs, hi]; linarith
    have hfg : f = g := (posConeMetricSpace μ hm hM).eq_of_dist_eq_zero hd0
    subst hfg; simp [Tf, Tg, logOsc, hd0]
  · obtain ⟨yMax, yMin, _, _, hsT, hiT⟩ := logOsc_exists_extrema hTf_pos hTg_pos
    unfold logOsc; rw [hsT, hiT]
    let u : X → ℝ := fun z => f.val z - a * g.val z
    let v : X → ℝ := fun z => b * g.val z - f.val z
    have hu_nn : ∀ z, 0 ≤ u z := fun z => by
      have hz : a ≤ f.val z / g.val z :=
        (Real.log_le_log_iff ha_pos (div_pos (posCone_pos hm hM f z) (posCone_pos hm hM g z))).mp (by
          rw [Real.log_div (ne_of_gt (posCone_pos hm hM f z)) (ne_of_gt (posCone_pos hm hM g z))]
          simp only [a, Real.log_exp]; exact hge z)
      have := (le_div_iff₀ (posCone_pos hm hM g z)).mp hz; dsimp only [u]; linarith
    have hv_nn : ∀ z, 0 ≤ v z := fun z => by
      have hz : f.val z / g.val z ≤ b :=
        (Real.log_le_log_iff (div_pos (posCone_pos hm hM f z) (posCone_pos hm hM g z)) (Real.exp_pos _)).mp (by
          rw [Real.log_div (ne_of_gt (posCone_pos hm hM f z)) (ne_of_gt (posCone_pos hm hM g z))]
          simp only [Real.log_exp]; exact hle z)
      have := (div_le_iff₀ (posCone_pos hm hM g z)).mp hz; dsimp only [v]; linarith
    have hu_cont : Continuous u := f.val.continuous.sub (continuous_const.mul g.val.continuous)
    have hv_cont : Continuous v := (continuous_const.mul g.val.continuous).sub f.val.continuous
    set ux := ∫ z, K yMax z * u z ∂μ; set vx := ∫ z, K yMax z * v z ∂μ
    set uy := ∫ z, K yMin z * u z ∂μ; set vy := ∫ z, K yMin z * v z ∂μ
    have hK_nn : ∀ x z, 0 ≤ K x z := fun x z => le_trans hm.le (hKm x z)
    set Δ := M / m
    have hΔ : 1 ≤ Δ := (one_le_div hm).mpr hM
    have hKrat : ∀ x y z, K x z ≤ Δ * K y z := fun x y z => by
      have := mul_le_mul_of_nonneg_left (hKm y z) (div_pos (lt_of_lt_of_le hm hM) hm).le
      rw [div_mul_cancel₀ _ (ne_of_gt hm)] at this; exact (hKM x z).trans this
    have hux_le : ux ≤ Δ * uy := by
      rw [← integral_const_mul]
      exact integral_mono
        (integrable_of_continuous_compact (μ := μ) ((hK.comp (continuous_const.prodMk continuous_id)).mul hu_cont))
        (integrable_of_continuous_compact (μ := μ) (continuous_const.mul ((hK.comp (continuous_const.prodMk continuous_id)).mul hu_cont)))
        fun z => by dsimp only; nlinarith [hKrat yMax yMin z, hu_nn z]
    have hvy_le : vy ≤ Δ * vx := by
      rw [← integral_const_mul]
      exact integral_mono
        (integrable_of_continuous_compact (μ := μ) ((hK.comp (continuous_const.prodMk continuous_id)).mul hv_cont))
        (integrable_of_continuous_compact (μ := μ) (continuous_const.mul ((hK.comp (continuous_const.prodMk continuous_id)).mul hv_cont)))
        fun z => by dsimp only; nlinarith [hKrat yMin yMax z, hv_nn z]
    have huy_nn : 0 ≤ uy := integral_nonneg fun z => mul_nonneg (hK_nn yMin z) (hu_nn z)
    have hvy_nn : 0 ≤ vy := integral_nonneg fun z => mul_nonneg (hK_nn yMin z) (hv_nn z)
    have hcross : ux * vy ≤ Δ ^ 2 * uy * vx :=
      (mul_le_mul hux_le hvy_le hvy_nn (mul_nonneg (by linarith) huy_nn)).trans_eq (by ring)
    have hident : ∀ x : X, (∫ z, K x z * u z ∂μ) + (∫ z, K x z * v z ∂μ) = (b - a) * Tg x ∧
        a * (∫ z, K x z * v z ∂μ) + b * (∫ z, K x z * u z ∂μ) = (b - a) * Tf x := fun x => by
      have hKx : Continuous (fun z => K x z) := hK.comp (continuous_const.prodMk continuous_id)
      have hiu : Integrable (fun z => K x z * u z) μ := integrable_of_continuous_compact (hKx.mul hu_cont)
      have hiv : Integrable (fun z => K x z * v z) μ := integrable_of_continuous_compact (hKx.mul hv_cont)
      exact ⟨by rw [← integral_add hiu hiv, kernelOpC_apply, ← integral_const_mul]
                exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only [u, v]; ring),
        by rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiv.const_mul a) (hiu.const_mul b),
              kernelOpC_apply, ← integral_const_mul]
           exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only [u, v]; ring)⟩
    set s := Real.exp (d / 2)
    have hs2 : a * s ^ 2 = b := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (d / 2) = d by push_cast; ring,
        show d = (Real.log (f.val xMax) - Real.log (g.val xMax)) -
          (Real.log (f.val xMin) - Real.log (g.val xMin)) by unfold d logOsc; rw [hs, hi],
        ← Real.exp_add]; congr 1; ring
    have hmul_a := mul_le_mul_of_nonneg_left
      (birkhoff_ratio_algebra (Real.one_le_exp (show 0 ≤ d / 2 by linarith)) hΔ
        (integral_nonneg fun z => mul_nonneg (hK_nn yMax z) (hu_nn z))
        (integral_nonneg fun z => mul_nonneg (hK_nn yMax z) (hv_nn z)) huy_nn hvy_nn hcross) ha_pos.le
    have hrewL : a * ((vx + s ^ 2 * ux) * (uy + vy) * (s + Δ) ^ 2) =
        (b - a) ^ 2 * (Tf yMax * Tg yMin) * (s + Δ) ^ 2 := by
      calc _ = (a * vx + (a * s ^ 2) * ux) * (uy + vy) * (s + Δ) ^ 2 := by ring
        _ = ((b - a) * Tf yMax) * ((b - a) * Tg yMin) * (s + Δ) ^ 2 := by rw [hs2, (hident yMax).2, (hident yMin).1]
        _ = _ := by ring
    have hrewR : a * ((ux + vx) * (vy + s ^ 2 * uy) * (Δ * s + 1) ^ 2) =
        (b - a) ^ 2 * (Tg yMax * Tf yMin) * (Δ * s + 1) ^ 2 := by
      calc _ = (ux + vx) * (a * vy + (a * s ^ 2) * uy) * (Δ * s + 1) ^ 2 := by ring
        _ = ((b - a) * Tg yMax) * ((b - a) * Tf yMin) * (Δ * s + 1) ^ 2 := by rw [hs2, (hident yMax).1, (hident yMin).2]
        _ = _ := by ring
    rw [hrewL, hrewR] at hmul_a
    have hrat : (Tf yMax * Tg yMin) / (Tg yMax * Tf yMin) ≤ ((Δ * s + 1) / (s + Δ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (mul_pos (hTg_pos yMax) (hTf_pos yMin)) (by positivity)]
      exact le_of_mul_le_mul_left (by linarith : (b - a) ^ 2 * (Tf yMax * Tg yMin * (s + Δ) ^ 2) ≤
        (b - a) ^ 2 * ((Δ * s + 1) ^ 2 * (Tg yMax * Tf yMin))) (pow_pos (sub_pos.mpr hlt) 2)
    have hlog := Real.log_le_log (div_pos (mul_pos (hTf_pos yMax) (hTg_pos yMin)) (mul_pos (hTg_pos yMax) (hTf_pos yMin))) hrat
    rw [Real.log_div (ne_of_gt (mul_pos (hTf_pos yMax) (hTg_pos yMin))) (ne_of_gt (mul_pos (hTg_pos yMax) (hTf_pos yMin))),
      Real.log_mul (ne_of_gt (hTf_pos yMax)) (ne_of_gt (hTg_pos yMin)), Real.log_mul (ne_of_gt (hTg_pos yMax)) (ne_of_gt (hTf_pos yMin)), Real.log_pow] at hlog
    have hcontr := birkhoff_log_contraction hΔ (by linarith : 0 ≤ d / 2)
    rw [show (Δ - 1) / (Δ + 1) = (M - m) / (M + m) by dsimp only [Δ]; field_simp [ne_of_gt hm]] at hcontr
    push_cast at hlog; linarith

/-- Fixed point in `PosCone X μ m M` produced by `ContractingWith.fixedPoint`. -/
def pfFixedPoint (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) : PosCone X μ m M :=
  letI : MetricSpace (PosCone X μ m M) := posConeMetricSpace μ hm hM
  haveI : CompleteSpace (PosCone X μ m M) := posCone_completeSpace μ hm hM
  haveI : Nonempty (PosCone X μ m M) := posCone_nonempty μ hm hM
  (normKernelOp_contracting μ hK hm hM hKm hKM).fixedPoint (normKernelOp μ hK hm hM hKm hKM)
/-- Top Perron–Frobenius eigenvalue `∫ (T φ) dμ ∈ [m, M]`. -/
def pfTopEig (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) : ℝ :=
  ∫ x, kernelOpC μ K hK (pfFixedPoint μ hK hm hM hKm hKM).val x ∂μ
theorem pfTopEig_bounds (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) :
    m ≤ pfTopEig μ hK hm hM hKm hKM ∧ pfTopEig μ hK hm hM hKm hKM ≤ M := by
  set p := pfFixedPoint μ hK hm hM hKm hKM
  have hlo := integral_mono (integrable_const (μ := μ) m)
    (integrable_of_continuous_compact (μ := μ) (kernelOpC μ K hK p.val).continuous)
    fun x => (kernelOpC_bounds_of_posCone μ hK hm hM hKm hKM p x).1
  have hhi := integral_mono (integrable_of_continuous_compact (μ := μ) (kernelOpC μ K hK p.val).continuous)
    (integrable_const (μ := μ) M) fun x => (kernelOpC_bounds_of_posCone μ hK hm hM hKm hKM p x).2
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hlo hhi
  exact ⟨hlo, hhi⟩
/-- `L²`-normalized strictly positive continuous Perron–Frobenius ground state `φ₀ ∈ C(X, ℝ)`. -/
def pfGroundState (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) : C(X, ℝ) :=
  (Real.sqrt (∫ x, (pfFixedPoint μ hK hm hM hKm hKM).val x ^ 2 ∂μ))⁻¹ • (pfFixedPoint μ hK hm hM hKm hKM).val
private lemma pfFixedPoint_L2_pos (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) :
    0 < ∫ x, (pfFixedPoint μ hK hm hM hKm hKM).val x ^ 2 ∂μ := by
  have h := integral_mono (integrable_const (μ := μ) ((m / M) ^ 2))
    (integrable_of_continuous_compact (μ := μ) ((pfFixedPoint μ hK hm hM hKm hKM).val.continuous.pow 2))
    fun x => pow_le_pow_left₀ (div_pos hm (lt_of_lt_of_le hm hM)).le ((pfFixedPoint μ hK hm hM hKm hKM).lower x) 2
  simp at h; exact lt_of_lt_of_le (pow_pos (div_pos hm (lt_of_lt_of_le hm hM)) 2) h
theorem pfGroundState_pos (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) (x : X) :
    0 < pfGroundState μ hK hm hM hKm hKM x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pfFixedPoint_L2_pos μ hK hm hM hKm hKM))) (posCone_pos hm hM _ x)
theorem pfGroundState_norm_sq (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) :
    ∫ x, (pfGroundState μ hK hm hM hKm hKM x) ^ 2 ∂μ = 1 := by
  set I2 := ∫ x, (pfFixedPoint μ hK hm hM hKm hKM).val x ^ 2 ∂μ
  have hI2 : 0 < I2 := pfFixedPoint_L2_pos μ hK hm hM hKm hKM
  have hpt : (fun x => (pfGroundState μ hK hm hM hKm hKM x) ^ 2) =
      fun x => (Real.sqrt I2)⁻¹ ^ 2 * (pfFixedPoint μ hK hm hM hKm hKM).val x ^ 2 := funext fun x => by
    change ((Real.sqrt I2)⁻¹ * (pfFixedPoint μ hK hm hM hKm hKM).val x) ^ 2 = _; ring
  rw [hpt, integral_const_mul, inv_pow, Real.sq_sqrt hI2.le, inv_mul_cancel₀ (ne_of_gt hI2)]
theorem pfGroundState_eig (μ : Measure X) [IsProbabilityMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hKm : ∀ x y, m ≤ K x y) (hKM : ∀ x y, K x y ≤ M) :
    kernelOpC μ K hK (pfGroundState μ hK hm hM hKm hKM) =
      pfTopEig μ hK hm hM hKm hKM • pfGroundState μ hK hm hM hKm hKM := by
  have hfix : (normKernelOp μ hK hm hM hKm hKM (pfFixedPoint μ hK hm hM hKm hKM)).val =
      (pfFixedPoint μ hK hm hM hKm hKM).val := by
    let _ : MetricSpace (PosCone X μ m M) := posConeMetricSpace μ hm hM
    have _ : CompleteSpace (PosCone X μ m M) := posCone_completeSpace μ hm hM
    have _ : Nonempty (PosCone X μ m M) := posCone_nonempty μ hm hM
    exact congrArg PosCone.val (normKernelOp_contracting μ hK hm hM hKm hKM).fixedPoint_isFixedPt
  have hlam : 0 < pfTopEig μ hK hm hM hKm hKM := lt_of_lt_of_le hm (pfTopEig_bounds μ hK hm hM hKm hKM).1
  have hpeig : kernelOpC μ K hK (pfFixedPoint μ hK hm hM hKm hKM).val =
      pfTopEig μ hK hm hM hKm hKM • (pfFixedPoint μ hK hm hM hKm hKM).val := by
    ext x; have hx := congrArg (fun f : C(X, ℝ) => f x) hfix
    change (pfTopEig μ hK hm hM hKm hKM)⁻¹ * kernelOpC μ K hK (pfFixedPoint μ hK hm hM hKm hKM).val x =
      (pfFixedPoint μ hK hm hM hKm hKM).val x at hx
    change kernelOpC μ K hK (pfFixedPoint μ hK hm hM hKm hKM).val x =
      pfTopEig μ hK hm hM hKm hKM * (pfFixedPoint μ hK hm hM hKm hKM).val x
    calc _ = pfTopEig μ hK hm hM hKm hKM * ((pfTopEig μ hK hm hM hKm hKM)⁻¹ *
            kernelOpC μ K hK (pfFixedPoint μ hK hm hM hKm hKM).val x) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul]
      _ = _ := by rw [hx]
  unfold pfGroundState; rw [map_smul, hpeig, smul_comm]

end ProjectiveMetric
end
end EverythingIsALie.LatticeGauge.SU2D4
