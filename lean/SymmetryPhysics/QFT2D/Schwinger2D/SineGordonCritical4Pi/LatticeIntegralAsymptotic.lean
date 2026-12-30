/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.CarlemanDiracBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# 2D Inverse-Laplacian Integral & Grid-Comparison Bounds

Provides the analytic comparison between discrete first-quadrant inverse-Laplacian sums
`∑_{a,b} ((2π a / L₁)² + (2π b / L₂)²)⁻¹` and the corresponding continuum 2D integral on `[1, M]²`:

1. **Exact first-quadrant square integral (`integral_inv_add_sq_zero_to_self`,
   `integral_square_inv_add_sq_bounds`):** evaluates
   `∫_r^R ∫_r^R (u² + v²)⁻¹ dv du = (π/2) log(R/r) + O(1)` via `arctan 1 = π / 4`.
2. **Anisotropic rectangular integral asymptotic (`rect_integral_asymptotic`):** rescales `[1, M]²`
   to `[1/L₁, M/L₁] × [1/L₂, M/L₂]` and sandwiches between inner and outer squares.
3. **Monotone unit-square integral comparison (`discrete_vs_rect_integral`):** bounds the discrete
   first-quadrant grid sum above and below by the continuum integral on `[1, M]²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

private lemma integral_inv_add_sq_zero_to_self {u : ℝ} (hu : 0 < u) :
    ∫ v in (0 : ℝ)..u, (u ^ 2 + v ^ 2)⁻¹ = (Real.pi / 4) * u⁻¹ := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ => u⁻¹ * Real.arctan (t / u)) (u ^ 2 + v ^ 2)⁻¹ v := fun v _ => by
    have h1 : HasDerivAt (fun t : ℝ => t / u) u⁻¹ v := by
      simpa using (hasDerivAt_id v).div_const u
    have h2 := ((Real.hasDerivAt_arctan (v / u)).comp v h1).const_mul u⁻¹
    refine h2.congr_deriv ?_
    have hden : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (v / u) ^ 2 ≠ 0 := by positivity
    field_simp [hu.ne', hden, hden2]
  have hint : IntervalIntegrable (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) volume 0 u :=
    (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_pow 2))
      fun v _ => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg v))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, div_self hu.ne', zero_div,
    Real.arctan_one, Real.arctan_zero, mul_zero, sub_zero, mul_comm]

private lemma integrableOn_inv_add_sq_rect {a b c d : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (_hc : 0 < c) (hcd : c ≤ d) :
    IntegrableOn (fun u : ℝ => ∫ v in c..d, (u ^ 2 + v ^ 2)⁻¹) (Set.Ioc a b) volume := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹) (Set.Icc a b ×ˢ Set.Icc c d) :=
    ContinuousOn.inv₀ ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)) fun p hp => by
      have : 0 < p.1 := lt_of_lt_of_le ha hp.1.1; positivity
  have hp : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : IntegrableOn (fun u : ℝ => ∫ v in Set.Icc c d, (u ^ 2 + v ^ 2)⁻¹) (Set.Icc a b) volume :=
    hp.integral_prod_left
  have hrew : (fun u : ℝ => ∫ v in Set.Icc c d, (u ^ 2 + v ^ 2)⁻¹) =
      fun u => ∫ v in c..d, (u ^ 2 + v ^ 2)⁻¹ := funext fun u => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  exact (hrew ▸ h1).mono_set Set.Ioc_subset_Icc_self

lemma integral_square_inv_add_sq_bounds {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (Real.pi / 2) * Real.log (R / r) - 2 ≤
      ∫ u in r..R, ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹ ∧
    ∫ u in r..R, ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹ ≤
      (Real.pi / 2) * Real.log (R / r) := by
  have hcont_uv : ContinuousOn (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      (Set.Icc r R ×ˢ Set.Icc r R) :=
    ContinuousOn.inv₀ ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)) fun p hp => by
      have : 0 < p.1 := lt_of_lt_of_le hr hp.1.1; positivity
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      (Set.Icc r R ×ˢ Set.Icc r R) volume :=
    hcont_uv.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi_inv : IntervalIntegrable (fun u : ℝ => (Real.pi / 4) * u⁻¹) volume r R :=
    (intervalIntegral.intervalIntegrable_inv (fun u hu => by
      rw [Set.uIcc_of_le hR] at hu; exact (lt_of_lt_of_le hr hu.1).ne') continuousOn_id).const_mul _
  have hi_sq : IntervalIntegrable (fun u : ℝ => r * (u ^ 2)⁻¹) volume r R := by
    have hc0 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc r R) :=
      ContinuousOn.inv₀ (continuousOn_pow 2) fun u hu => by
        rw [Set.uIcc_of_le hR] at hu; exact pow_ne_zero 2 (lt_of_lt_of_le hr hu.1).ne'
    exact (hc0.intervalIntegrable (μ := volume)).const_mul r
  have hpt : ∀ u ∈ Set.Icc r R,
      (Real.pi / 4) * u⁻¹ - r * (u ^ 2)⁻¹ ≤ ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹ ∧
      ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹ ≤ (Real.pi / 4) * u⁻¹ := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hr hu.1
    have hc : Continuous (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) :=
      Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun _ => by positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable (μ := volume) r u)
    rw [integral_inv_add_sq_zero_to_self hu0] at hsplit
    have h0r_nn : 0 ≤ ∫ v in (0 : ℝ)..r, (u ^ 2 + v ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hr.le fun _ _ => by positivity
    have h0r_le : ∫ v in (0 : ℝ)..r, (u ^ 2 + v ^ 2)⁻¹ ≤ r * (u ^ 2)⁻¹ := by
      calc ∫ v in (0 : ℝ)..r, (u ^ 2 + v ^ 2)⁻¹
          ≤ ∫ _v in (0 : ℝ)..r, (u ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable 0 r) intervalIntegrable_const
              fun v _ => inv_anti₀ (sq_pos_of_pos hu0) (by nlinarith [sq_nonneg v])
        _ = r * (u ^ 2)⁻¹ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    constructor <;> linarith
  have hint_tri : IntervalIntegrable (fun u : ℝ => ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹) volume r R := by
    let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have hTm : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
    have hprod' : Integrable (fun p : ℝ × ℝ => T.indicator (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹) p)
        ((volume.restrict (Set.Icc r R)).prod (volume.restrict (Set.Icc r R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod.indicator hTm
    have h1 : IntegrableOn (fun u : ℝ => ∫ v in Set.Icc r R, T.indicator (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹) (u, v))
        (Set.Icc r R) volume := hprod'.integral_prod_left
    have hmeas : AEStronglyMeasurable (fun u : ℝ => ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹)
        (volume.restrict (Set.Ioc r R)) := by
      refine (h1.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu.1.le]
      have hset : (fun v : ℝ => T.indicator (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹) (u, v)) =
          (Set.Iic u).indicator (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) := by
        ext v; by_cases h : v ≤ u <;> simp [T, Set.indicator, h]
      rw [hset, setIntegral_indicator measurableSet_Iic]
      have hinter : Set.Ioc r R ∩ Set.Iic u = Set.Ioc r u := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu.2⟩, h2⟩⟩
      rw [hinter]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    refine hi_inv.1.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hu.1.le fun _ _ => by positivity)]
    exact (hpt u ⟨hu.1.le, hu.2⟩).2
  have hsym : ∫ u in r..R, ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹ =
      2 * ∫ u in r..R, ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹ := by
    have hsplit : ∀ u ∈ Set.Icc r R,
        ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹ =
          (∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹) + (∫ v in u..R, (u ^ 2 + v ^ 2)⁻¹) := fun u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le hr hu.1
      have hc : Continuous (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) :=
        Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun _ => by positivity
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable r u) (hc.intervalIntegrable u R)).symm
    have htri_eq : ∫ u in r..R, ∫ v in u..R, (u ^ 2 + v ^ 2)⁻¹ =
        ∫ u in r..R, ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹ := by
      let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
      have hTm : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
      have h1 : ∫ u in r..R, ∫ v in u..R, (u ^ 2 + v ^ 2)⁻¹ =
          ∫ p in Set.Icc r R ×ˢ Set.Icc r R, T.indicator (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹) p := by
        rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint_prod.indicator hTm)]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hR] at hu
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu.2]
        have hset : (fun v : ℝ => T.indicator (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹) (u, v)) =
            (Set.Ici u).indicator (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) := by
          ext v; by_cases h : u ≤ v <;> simp [T, Set.indicator, h]
        rw [hset, setIntegral_indicator measurableSet_Ici]
        have hsub1 : Set.Ioc u R ⊆ Set.Ioc r R ∩ Set.Ici u := fun v hv =>
          ⟨⟨lt_of_le_of_lt hu.1 hv.1, hv.2⟩, hv.1.le⟩
        have hsub2 : Set.Ioc r R ∩ Set.Ici u ⊆ Set.Icc u R := fun v hv => ⟨hv.2, hv.1.2⟩
        have hdiff_sub : Set.Icc u R \ Set.Ioc u R ⊆ {u} := fun v hv => by
          simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff] at hv ⊢
          by_contra hne
          exact hv.2 ⟨lt_of_le_of_ne hv.1.1 (Ne.symm hne), hv.1.2⟩
        have hae : (Set.Ioc r R ∩ Set.Ici u : Set ℝ) =ᵐ[volume] Set.Ioc u R :=
          MeasureTheory.ae_eq_set.mpr
            ⟨measure_mono_null ((Set.sdiff_subset_sdiff_left hsub2).trans hdiff_sub)
              Real.volume_singleton,
             measure_mono_null (Set.sdiff_eq_empty.mpr hsub1).subset (by simp)⟩
        rw [setIntegral_congr_set hae]
      have h2 : ∫ u in r..R, ∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹ =
          ∫ p in Set.Icc r R ×ˢ Set.Icc r R, T.indicator (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹) p := by
        have hprod_ind : Integrable (fun p : ℝ × ℝ => T.indicator (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹) p)
            ((volume.restrict (Set.Icc r R)).prod (volume.restrict (Set.Icc r R))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod.indicator hTm
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hprod_ind]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hR] at hv
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hv.1]
        have hset : (fun u : ℝ => T.indicator (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2)⁻¹) (u, v)) =
            (Set.Iic v).indicator (fun u : ℝ => (u ^ 2 + v ^ 2)⁻¹) := by
          ext u; by_cases h : u ≤ v <;> simp [T, Set.indicator, h]
        rw [hset, setIntegral_indicator measurableSet_Iic]
        have hinter : Set.Ioc r R ∩ Set.Iic v = Set.Ioc r v := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hv.2⟩, h2⟩⟩
        rw [hinter]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
      rw [h1, h2]
    have htot : IntervalIntegrable (fun u : ℝ => ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹) volume r R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (integrableOn_inv_add_sq_rect hr hR hr hR)
    have hint2 : IntervalIntegrable (fun u : ℝ => ∫ v in u..R, (u ^ 2 + v ^ 2)⁻¹) volume r R :=
      (htot.sub hint_tri).congr fun u hu => by
        rw [Set.uIoc_of_le hR] at hu; linarith [hsplit u ⟨hu.1.le, hu.2⟩]
    have hcongr : ∫ u in r..R, ∫ v in r..R, (u ^ 2 + v ^ 2)⁻¹ =
        ∫ u in r..R, ((∫ v in r..u, (u ^ 2 + v ^ 2)⁻¹) + (∫ v in u..R, (u ^ 2 + v ^ 2)⁻¹)) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le hR] at hu; exact hsplit u hu
    rw [hcongr, intervalIntegral.integral_add hint_tri hint2, htri_eq]; ring
  rw [hsym]
  have hval_inv : ∫ u in r..R, (Real.pi / 4) * u⁻¹ = (Real.pi / 4) * Real.log (R / r) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr (lt_of_lt_of_le hr hR)]
  have hval_sq : ∫ u in r..R, r * (u ^ 2)⁻¹ ≤ 1 := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -t⁻¹) (f' := fun t : ℝ => (t ^ 2)⁻¹) (a := r) (b := R)
      (fun t ht => by
        rw [Set.uIcc_of_le hR] at ht
        simpa [Pi.neg_def, neg_neg] using (hasDerivAt_inv (lt_of_lt_of_le hr ht.1).ne').neg)
      ((ContinuousOn.inv₀ (continuousOn_pow 2) fun u hu => by
        rw [Set.uIcc_of_le hR] at hu; exact pow_ne_zero 2 (lt_of_lt_of_le hr hu.1).ne').intervalIntegrable)
    rw [hftc, show -R⁻¹ - -r⁻¹ = r⁻¹ - R⁻¹ by ring, mul_sub, mul_inv_cancel₀ hr.ne']
    have : 0 ≤ r * R⁻¹ := mul_nonneg hr.le (inv_nonneg.mpr (hr.le.trans hR))
    linarith
  have hlo := intervalIntegral.integral_mono_on hR (hi_inv.sub hi_sq) hint_tri fun u hu => (hpt u hu).1
  have hhi := intervalIntegral.integral_mono_on hR hint_tri hi_inv fun u hu => (hpt u hu).2
  rw [intervalIntegral.integral_sub hi_inv hi_sq, hval_inv] at hlo
  rw [hval_inv] at hhi
  constructor <;> linarith

private lemma intervalIntegrable_Ico_grid {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ)
    (hint : ∀ j ∈ Finset.Ico 1 n, IntervalIntegrable g volume (j : ℝ) ((j + 1 : ℕ) : ℝ)) :
    IntervalIntegrable g volume (1 : ℝ) (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      exact (ih hk1 fun j hj => hint j (by simp only [Finset.mem_Ico] at hj ⊢; omega)).trans
        (hint k (by simp only [Finset.mem_Ico]; omega))

private lemma integral_Ico_grid {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ)
    (hint : ∀ j ∈ Finset.Ico 1 n, IntervalIntegrable g volume (j : ℝ) ((j + 1 : ℕ) : ℝ)) :
    ∫ t in (1 : ℝ)..(n : ℝ), g t =
      ∑ j ∈ Finset.Ico 1 n, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), g t := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsub : ∀ j ∈ Finset.Ico 1 k, IntervalIntegrable g volume (j : ℝ) ((j + 1 : ℕ) : ℝ) :=
        fun j hj => hint j (by simp only [Finset.mem_Ico] at hj ⊢; omega)
      rw [Finset.sum_Ico_succ_top hk1, ← ih hk1 hsub]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Ico_grid hk1 g hsub)
        (hint k (by simp only [Finset.mem_Ico]; omega))).symm

lemma rect_integral_asymptotic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {M : ℕ}
    (hM : 2 ≤ M) :
    let f : ℝ → ℝ → ℝ := fun x y => ((2 * Real.pi * x / L₁) ^ 2 + (2 * Real.pi * y / L₂) ^ 2)⁻¹
    (L₁ * L₂ / (4 * Real.pi ^ 2)) *
        ((Real.pi / 2) * Real.log (((M : ℝ) / max L₁ L₂) / max (1 / L₁) (1 / L₂)) - 2) ≤
      ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y ∧
    ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y ≤
      (L₁ * L₂ / (4 * Real.pi ^ 2)) *
        ((Real.pi / 2) * Real.log (((M : ℝ) / min L₁ L₂) / min (1 / L₁) (1 / L₂))) := by
  intro f
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hscale : ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y =
      (L₁ * L₂ / (4 * Real.pi ^ 2)) *
        ∫ u in (1 / L₁)..((M : ℝ) / L₁), ∫ v in (1 / L₂)..((M : ℝ) / L₂), (u ^ 2 + v ^ 2)⁻¹ := by
    have hinner : ∀ x : ℝ, (0 : ℝ) < x →
        ∫ y in (1 : ℝ)..(M : ℝ), f x y =
          (L₂ / (4 * Real.pi ^ 2)) * ∫ v in (1 / L₂)..((M : ℝ) / L₂), ((x / L₁) ^ 2 + v ^ 2)⁻¹ := fun x _ => by
      have hrew : (fun y : ℝ => f x y) = fun y => (4 * Real.pi ^ 2)⁻¹ * ((x / L₁) ^ 2 + (y / L₂) ^ 2)⁻¹ :=
        funext fun y => by
          dsimp [f]; rw [← mul_inv]; congr 1; field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      have hch := intervalIntegral.integral_comp_div
        (f := fun v : ℝ => ((x / L₁) ^ 2 + v ^ 2)⁻¹) (a := (1 : ℝ)) (b := (M : ℝ)) hL₂.ne'
      rw [smul_eq_mul] at hch
      have hy := congrArg (L₂ * ·) hch
      field_simp [hL₂.ne'] at hy
      rw [show ∫ y in (1 : ℝ)..(M : ℝ), ((x / L₁) ^ 2 + (y / L₂) ^ 2)⁻¹ =
          L₂ * ∫ v in (1 / L₂)..((M : ℝ) / L₂), ((x / L₁) ^ 2 + v ^ 2)⁻¹ by linarith]
      ring
    have hcongr : ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y =
        ∫ x in (1 : ℝ)..(M : ℝ), (L₂ / (4 * Real.pi ^ 2)) *
          ∫ v in (1 / L₂)..((M : ℝ) / L₂), ((x / L₁) ^ 2 + v ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le hM1] at hx; exact hinner x (lt_of_lt_of_le zero_lt_one hx.1)
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hch := intervalIntegral.integral_comp_div
      (f := fun u : ℝ => ∫ v in (1 / L₂)..((M : ℝ) / L₂), (u ^ 2 + v ^ 2)⁻¹) (a := (1 : ℝ)) (b := (M : ℝ)) hL₁.ne'
    rw [smul_eq_mul] at hch
    have hx := congrArg (L₁ * ·) hch
    field_simp [hL₁.ne'] at hx
    rw [show ∫ x in (1 : ℝ)..(M : ℝ), ∫ v in (1 / L₂)..((M : ℝ) / L₂), ((x / L₁) ^ 2 + v ^ 2)⁻¹ =
        L₁ * ∫ u in (1 / L₁)..((M : ℝ) / L₁), ∫ v in (1 / L₂)..((M : ℝ) / L₂), (u ^ 2 + v ^ 2)⁻¹ by linarith]
    ring
  rw [hscale]
  set r_lo := min (1 / L₁) (1 / L₂)
  set r_hi := max (1 / L₁) (1 / L₂)
  set R_lo := (M : ℝ) / max L₁ L₂
  set R_hi := (M : ℝ) / min L₁ L₂
  have hr_lo : 0 < r_lo := lt_min (by positivity) (by positivity)
  have hr_hi : 0 < r_hi := lt_max_of_lt_left (by positivity)
  have hLmin : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  have hLmax : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  have hbox_mono : ∀ {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ},
      0 < a₂ → a₂ ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ b₂ → 0 < c₂ → c₂ ≤ c₁ → c₁ ≤ d₁ → d₁ ≤ d₂ →
      ∫ u in a₁..b₁, ∫ v in c₁..d₁, (u ^ 2 + v ^ 2)⁻¹ ≤
        ∫ u in a₂..b₂, ∫ v in c₂..d₂, (u ^ 2 + v ^ 2)⁻¹ := fun {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂} ha2 ha hab hb hc2 hc hcd hd => by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (ha.trans (hab.trans hb))]
    have hstep1 : ∫ u in Set.Ioc a₁ b₁, ∫ v in c₁..d₁, (u ^ 2 + v ^ 2)⁻¹ ≤
        ∫ u in Set.Ioc a₁ b₁, ∫ v in c₂..d₂, (u ^ 2 + v ^ 2)⁻¹ :=
      setIntegral_mono_on (integrableOn_inv_add_sq_rect (lt_of_lt_of_le ha2 ha) hab (lt_of_lt_of_le hc2 hc) hcd)
        (integrableOn_inv_add_sq_rect (lt_of_lt_of_le ha2 ha) hab hc2 (hc.trans (hcd.trans hd)))
        measurableSet_Ioc fun u hu => by
        have hu0 : 0 < u := lt_trans (lt_of_lt_of_le ha2 ha) hu.1
        have hcv : Continuous (fun v : ℝ => (u ^ 2 + v ^ 2)⁻¹) :=
          Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun _ => by positivity
        rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le (hc.trans (hcd.trans hd))]
        exact setIntegral_mono_set (hcv.intervalIntegrable c₂ d₂).1
          (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall fun v hv => ⟨lt_of_le_of_lt hc hv.1, hv.2.trans hd⟩)
    have hstep2 : ∫ u in Set.Ioc a₁ b₁, ∫ v in c₂..d₂, (u ^ 2 + v ^ 2)⁻¹ ≤
        ∫ u in Set.Ioc a₂ b₂, ∫ v in c₂..d₂, (u ^ 2 + v ^ 2)⁻¹ :=
      setIntegral_mono_set (integrableOn_inv_add_sq_rect ha2 (ha.trans (hab.trans hb)) hc2 (hc.trans (hcd.trans hd)))
        (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg (hc.trans (hcd.trans hd)) fun _ _ => by positivity)
        (Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt ha hu.1, hu.2.trans hb⟩)
    exact hstep1.trans hstep2
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hle : r_hi ≤ R_lo
    · exact (integral_square_inv_add_sq_bounds hr_hi hle).1.trans
        (hbox_mono (by positivity) (le_max_left _ _) hle (div_le_div_of_nonneg_left (by positivity) hL₁ (le_max_left _ _))
          (by positivity) (le_max_right _ _) hle (div_le_div_of_nonneg_left (by positivity) hL₂ (le_max_right _ _)))
    · push Not at hle
      have hlog_neg : Real.log (R_lo / r_hi) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hr_hi).mpr hle.le)
      have hnn : 0 ≤ ∫ u in (1 / L₁)..((M : ℝ) / L₁), ∫ v in (1 / L₂)..((M : ℝ) / L₂), (u ^ 2 + v ^ 2)⁻¹ :=
        intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right hM1 hL₁.le) fun _ _ =>
          intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right hM1 hL₂.le) fun _ _ => by positivity
      nlinarith [Real.pi_pos]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hR_ge : r_lo ≤ R_hi :=
      (min_le_left _ _).trans ((div_le_div_of_nonneg_right hM1 hL₁.le).trans
        (div_le_div_of_nonneg_left (by positivity) hLmin (min_le_left _ _)))
    exact (hbox_mono hr_lo (min_le_left _ _) (div_le_div_of_nonneg_right hM1 hL₁.le)
        (div_le_div_of_nonneg_left (by positivity) hLmin (min_le_left _ _))
      hr_lo (min_le_right _ _) (div_le_div_of_nonneg_right hM1 hL₂.le)
        (div_le_div_of_nonneg_left (by positivity) hLmin (min_le_right _ _))).trans
      (integral_square_inv_add_sq_bounds hr_lo hR_ge).2

lemma discrete_vs_rect_integral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {M : ℕ}
    (hM : 2 ≤ M) :
    let f : ℝ → ℝ → ℝ := fun x y => ((2 * Real.pi * x / L₁) ^ 2 + (2 * Real.pi * y / L₂) ^ 2)⁻¹
    (∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M, f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)) ≤
      ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y ∧
    ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y ≤
      ∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M, f (a : ℝ) (b : ℝ) := by
  intro f
  have hf_anti : ∀ {x₁ x₂ y₁ y₂ : ℝ}, 0 < x₁ → x₁ ≤ x₂ → 0 < y₁ → y₁ ≤ y₂ → f x₂ y₂ ≤ f x₁ y₁ :=
    fun {x₁ x₂ y₁ y₂} hx1 hx hy1 hy => by
      dsimp [f]
      refine inv_anti₀ (by positivity) ?_
      have h1 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hL₁.le) 2
      have h2 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hL₂.le) 2
      linarith
  have hM1 : 1 ≤ M := by omega
  have hcont_f : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
        (Set.Icc (a : ℝ) ((a + 1 : ℕ) : ℝ) ×ˢ Set.Icc (b : ℝ) ((b + 1 : ℕ) : ℝ)) := fun a b ha _ =>
    ContinuousOn.inv₀ ((((continuousOn_const.mul continuousOn_fst).div_const L₁).pow 2).add
      (((continuousOn_const.mul continuousOn_snd).div_const L₂).pow 2)) fun p hp => by
      have : (0 : ℝ) < p.1 := lt_of_lt_of_le (Nat.cast_pos.mpr ha) hp.1.1; positivity
  have hint_sub : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      IntervalIntegrable (fun x : ℝ => ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y) volume (a : ℝ) ((a + 1 : ℕ) : ℝ) := fun a b ha hb => by
    have hp : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
        ((volume.restrict (Set.Icc (a : ℝ) ((a + 1 : ℕ) : ℝ))).prod
          (volume.restrict (Set.Icc (b : ℝ) ((b + 1 : ℕ) : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont_f a b ha hb).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h1 : IntegrableOn (fun x : ℝ => ∫ y in Set.Icc (b : ℝ) ((b + 1 : ℕ) : ℝ), f x y)
        (Set.Icc (a : ℝ) ((a + 1 : ℕ) : ℝ)) volume := hp.integral_prod_left
    have hle_a : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle_b : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hrew : (fun x : ℝ => ∫ y in Set.Icc (b : ℝ) ((b + 1 : ℕ) : ℝ), f x y) =
        fun x => ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y := funext fun x => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_b]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_a).mpr ((hrew ▸ h1).mono_set Set.Ioc_subset_Icc_self)
  have hdecomp : ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y =
      ∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M,
        ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y := by
    have hinner : ∀ x : ℝ, 0 < x →
        ∫ y in (1 : ℝ)..(M : ℝ), f x y =
          ∑ b ∈ Finset.Ico 1 M, ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y := fun x hx =>
      integral_Ico_grid hM1 (fun y => f x y) fun b _ =>
        (Continuous.inv₀ (continuous_const.add (((continuous_const.mul continuous_id).div_const L₂).pow 2))
          fun y => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by positivity)) (sq_nonneg _))).intervalIntegrable _ _
    have hcongr : ∫ x in (1 : ℝ)..(M : ℝ), ∫ y in (1 : ℝ)..(M : ℝ), f x y =
        ∫ x in (1 : ℝ)..(M : ℝ), ∑ b ∈ Finset.Ico 1 M, ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le (by exact_mod_cast hM1)] at hx
        exact hinner x (lt_of_lt_of_le zero_lt_one hx.1)
    rw [hcongr, integral_Ico_grid hM1
      (fun x => ∑ b ∈ Finset.Ico 1 M, ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y) fun a ha => by
      have hs := IntervalIntegrable.sum (Finset.Ico 1 M) fun b hb =>
        hint_sub a b (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp hb).1
      rwa [show (∑ b ∈ Finset.Ico 1 M, fun x : ℝ => ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y) =
          fun x : ℝ => ∑ b ∈ Finset.Ico 1 M, ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y from
        funext fun x => Finset.sum_apply x _ _] at hs]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact intervalIntegral.integral_finsetSum fun b hb =>
      hint_sub a b (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp hb).1
  rw [hdecomp]
  have hcell : ∀ a ∈ Finset.Ico 1 M, ∀ b ∈ Finset.Ico 1 M,
      f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) ≤
        ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y ∧
      ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y ≤
        f (a : ℝ) (b : ℝ) := fun a ha b hb => by
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hle_a : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle_b : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlen_a : ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
    have hlen_b : ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 := by push_cast; ring
    have hinner_bd : ∀ x ∈ Set.Icc (a : ℝ) ((a + 1 : ℕ) : ℝ),
        f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) ≤ ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y ∧
        ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y ≤ f (a : ℝ) (b : ℝ) := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr ha1) hx.1
      have hcy : IntervalIntegrable (fun y : ℝ => f x y) volume (b : ℝ) ((b + 1 : ℕ) : ℝ) :=
        (Continuous.inv₀ (continuous_const.add (((continuous_const.mul continuous_id).div_const L₂).pow 2))
          fun y => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by positivity)) (sq_nonneg _))).intervalIntegrable _ _
      constructor
      · calc f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)
            = ∫ _y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, hlen_b, one_smul]
          _ ≤ ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y :=
              intervalIntegral.integral_mono_on hle_b intervalIntegrable_const hcy fun y hy =>
                hf_anti hx0 hx.2 (lt_of_lt_of_le (Nat.cast_pos.mpr hb1) hy.1) hy.2
      · calc ∫ y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f x y
            ≤ ∫ _y in (b : ℝ)..((b + 1 : ℕ) : ℝ), f (a : ℝ) (b : ℝ) :=
              intervalIntegral.integral_mono_on hle_b hcy intervalIntegrable_const fun y hy =>
                hf_anti (Nat.cast_pos.mpr ha1) hx.1 (Nat.cast_pos.mpr hb1) hy.1
          _ = f (a : ℝ) (b : ℝ) := by rw [intervalIntegral.integral_const, hlen_b, one_smul]
    constructor
    · calc f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)
          = ∫ _x in (a : ℝ)..((a + 1 : ℕ) : ℝ), f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) := by
            rw [intervalIntegral.integral_const, hlen_a, one_smul]
        _ ≤ _ := intervalIntegral.integral_mono_on hle_a intervalIntegrable_const (hint_sub a b ha1 hb1)
            fun x hx => (hinner_bd x hx).1
    · calc _ ≤ ∫ _x in (a : ℝ)..((a + 1 : ℕ) : ℝ), f (a : ℝ) (b : ℝ) :=
            intervalIntegral.integral_mono_on hle_a (hint_sub a b ha1 hb1) intervalIntegrable_const
              fun x hx => (hinner_bd x hx).2
        _ = f (a : ℝ) (b : ℝ) := by rw [intervalIntegral.integral_const, hlen_a, one_smul]
  exact ⟨Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => (hcell a ha b hb).1,
         Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => (hcell a ha b hb).2⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
