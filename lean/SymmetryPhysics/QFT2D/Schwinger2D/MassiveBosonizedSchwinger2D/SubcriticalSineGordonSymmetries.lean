/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalSineGordonMeasure

/-!
# Exact Symmetries of the Continuum Subcritical 2D Massive Sine-Gordon Measure

Proves the exact global symmetries of the UV-cutoff-removed continuum 2D massive sine-Gordon
action `sineGordonContAction` and probability measure `massiveSineGordonMeasure` on `T²`
for every `m > 0`, `β² < 4π`, `g ∈ ℝ`, and `θ ∈ ℝ`:

1. `2π`-periodicity in `θ` (`massiveSineGordonMeasure_add_two_pi`).
2. `θ ↦ θ + π` sign flip `g ↦ -g` (`massiveSineGordonMeasure_add_pi`).
3. Exact CP equivariance `φ ↦ -φ` sending `θ ↦ -θ` (`massiveSineGordonMeasure_map_neg`),
   yielding exact CP invariance at `θ = 0` (`massiveSineGordonMeasure_cp_zero`) and `θ = π`
   (`massiveSineGordonMeasure_cp_pi`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

theorem sineGordonContAction_add_two_pi {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    sineGordonContAction m hm β hβ (θ + 2 * Real.pi) = sineGordonContAction m hm β hβ θ := by
  have hheat : ∀ {δ : ℝ} (hδ : 0 < δ),
      sineGordonHeatAction m hm δ hδ β (θ + 2 * Real.pi) = sineGordonHeatAction m hm δ hδ β θ := fun {δ} hδ => by
    have hcut : ∀ N : ℕ, sineGordonHeatCutoff m δ N β (θ + 2 * Real.pi) = sineGordonHeatCutoff m δ N β θ := fun N => by
      ext ω; unfold sineGordonHeatCutoff wickCosineHeat
      refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
      rw [← add_assoc, Real.cos_add_two_pi]
    have h1 := tendsto_sineGordonHeatCutoff_toLp hm hδ β (θ + 2 * Real.pi)
    have h2 := tendsto_sineGordonHeatCutoff_toLp hm hδ β θ
    have hcon : (fun N : ℕ => (memLp_sineGordonHeatCutoff hm δ N β (θ + 2 * Real.pi)).toLp
        (sineGordonHeatCutoff m δ N β (θ + 2 * Real.pi))) =
        fun N => (memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ) :=
      funext fun N => Lp.ext (by
        filter_upwards [(memLp_sineGordonHeatCutoff hm δ N β (θ + 2 * Real.pi)).coeFn_toLp,
          (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp] with ω ha hb
        rw [ha, hb, hcut N])
    rw [hcon] at h1; exact tendsto_nhds_unique h1 h2
  have h1 := tendsto_sineGordonContAction hm hβ (θ + 2 * Real.pi)
  have h2 := tendsto_sineGordonContAction hm hβ θ
  have heq : (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β (θ + 2 * Real.pi) else 0) =
      fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0 :=
    funext fun δ => by by_cases hδ : 0 < δ <;> simp [hδ, hheat]
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

theorem massiveSineGordonMeasure_add_two_pi {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    massiveSineGordonMeasure m hm β hβ g (θ + 2 * Real.pi) =
      massiveSineGordonMeasure m hm β hβ g θ := by
  unfold massiveSineGordonMeasure massiveSineGordonZ
  rw [sineGordonContAction_add_two_pi hm hβ θ]

theorem sineGordonContAction_add_pi {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    sineGordonContAction m hm β hβ (θ + Real.pi) = -sineGordonContAction m hm β hβ θ := by
  have hheat : ∀ {δ : ℝ} (hδ : 0 < δ),
      sineGordonHeatAction m hm δ hδ β (θ + Real.pi) = -sineGordonHeatAction m hm δ hδ β θ := fun {δ} hδ => by
    have hcut : ∀ N : ℕ, sineGordonHeatCutoff m δ N β (θ + Real.pi) = -sineGordonHeatCutoff m δ N β θ := fun N => by
      ext ω; simp only [Pi.neg_apply]; unfold sineGordonHeatCutoff wickCosineHeat
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
      rw [← add_assoc, Real.cos_add_pi, mul_neg]
    have h1 := tendsto_sineGordonHeatCutoff_toLp hm hδ β (θ + Real.pi)
    have h2 := (tendsto_sineGordonHeatCutoff_toLp hm hδ β θ).neg
    have hcon : (fun N : ℕ => (memLp_sineGordonHeatCutoff hm δ N β (θ + Real.pi)).toLp
        (sineGordonHeatCutoff m δ N β (θ + Real.pi))) =
        fun N => -((memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ)) :=
      funext fun N => Lp.ext (by
        filter_upwards [(memLp_sineGordonHeatCutoff hm δ N β (θ + Real.pi)).coeFn_toLp,
          Lp.coeFn_neg ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ)),
          (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp] with ω ha hneg hb
        simp only [Pi.neg_apply] at hneg
        rw [ha, hneg, hb, hcut N, Pi.neg_apply])
    rw [hcon] at h1; exact tendsto_nhds_unique h1 h2
  have h1 := tendsto_sineGordonContAction hm hβ (θ + Real.pi)
  have h2 := (tendsto_sineGordonContAction hm hβ θ).neg
  have heq : (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β (θ + Real.pi) else 0) =
      fun δ : ℝ => -(if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0) :=
    funext fun δ => by by_cases hδ : 0 < δ <;> simp [hδ, hheat]
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

theorem massiveSineGordonMeasure_add_pi {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    massiveSineGordonMeasure m hm β hβ g (θ + Real.pi) =
      massiveSineGordonMeasure m hm β hβ (-g) θ := by
  have hae : (fun ω : GFFSample => g * sineGordonContAction m hm β hβ (θ + Real.pi) ω) =ᵐ[gffMeasure m hm]
      fun ω => (-g) * sineGordonContAction m hm β hβ θ ω := by
    rw [sineGordonContAction_add_pi hm hβ θ]
    filter_upwards [Lp.coeFn_neg (sineGordonContAction m hm β hβ θ)] with ω hneg
    simp only [Pi.neg_apply] at hneg; rw [hneg]; ring
  have hZ : massiveSineGordonZ m hm β hβ g (θ + Real.pi) = massiveSineGordonZ m hm β hβ (-g) θ :=
    integral_congr_ae (hae.mono fun ω hω => congrArg Real.exp hω)
  unfold massiveSineGordonMeasure
  rw [hZ]
  exact withDensity_congr_ae (hae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])

/-- The centered GFF probability measure on `T²` is invariant under field negation `ω ↦ -ω`. -/
theorem measurePreserving_neg_gffMeasure {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (fun ω : GFFSample => -ω) (gffMeasure m hm) (gffMeasure m hm) := by
  have hm_neg : Measurable (fun ω : GFFSample => -ω) := measurable_pi_lambda _ fun k => (measurable_pi_apply k).neg
  refine ⟨hm_neg, ?_⟩
  unfold gffMeasure
  have hfun : (fun ω : GFFSample => -ω) = fun ω k => (-1 : ℝ) * ω k := funext fun ω => funext fun k => by simp
  rw [hfun, Measure.infinitePi_map_pi (f := fun _ (x : ℝ) => (-1 : ℝ) * x)
    (μ := fun k => gaussianReal 0 (gffModeVar m hm k))
    (fun _ => measurable_const.mul measurable_id)]
  congr 1; funext k
  rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply Subtype.ext; simp

theorem sineGordonContAction_comp_neg_ae {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    (fun ω : GFFSample => sineGordonContAction m hm β hβ θ (-ω)) =ᵐ[gffMeasure m hm]
      sineGordonContAction m hm β hβ (-θ) := by
  let μ := gffMeasure m hm
  have hmp := measurePreserving_neg_gffMeasure hm
  have hcut : ∀ (δ : ℝ) (N : ℕ) (ω : GFFSample),
      sineGordonHeatCutoff m δ N β θ (-ω) = sineGordonHeatCutoff m δ N β (-θ) ω := fun δ N ω => by
    unfold sineGordonHeatCutoff wickCosineHeat heatFieldCutoff
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    have hsum : ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k / 2) * (-ω) k * fourierBasis2D k x =
        -(∑ k ∈ box2D N, Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by simp [Pi.neg_apply]
    rw [hsum, show β * -(∑ k ∈ box2D N, Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x) + θ =
      -(β * (∑ k ∈ box2D N, Real.exp (-δ * gffEig m k / 2) * ω k * fourierBasis2D k x) + (-θ)) by ring,
      Real.cos_neg]
  let T : Lp ℝ 2 μ →+ Lp ℝ 2 μ := Lp.compMeasurePreserving (fun ω : GFFSample => -ω) hmp
  have hT_cont : Continuous T := (isometry_iff_dist_eq.mpr fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Lp.norm_compMeasurePreserving]).continuous
  have hheat : ∀ {δ : ℝ} (hδ : 0 < δ),
      (fun ω : GFFSample => sineGordonHeatAction m hm δ hδ β θ (-ω)) =ᵐ[μ]
        sineGordonHeatAction m hm δ hδ β (-θ) := fun {δ} hδ => by
    have hT_lim : Tendsto (fun N : ℕ => T ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp
        (sineGordonHeatCutoff m δ N β θ))) atTop (nhds (T (sineGordonHeatAction m hm δ hδ β θ))) :=
      (hT_cont.tendsto _).comp (tendsto_sineGordonHeatCutoff_toLp hm hδ β θ)
    have hT_eq : ∀ N : ℕ, T ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ)) =
        (memLp_sineGordonHeatCutoff hm δ N β (-θ)).toLp (sineGordonHeatCutoff m δ N β (-θ)) := fun N => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp _) hmp,
        hmp.quasiMeasurePreserving.ae (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp,
        (memLp_sineGordonHeatCutoff hm δ N β (-θ)).coeFn_toLp] with ω h1 h2 h3
      rw [h1, Function.comp_apply, h2, hcut δ N ω, h3]
    simp_rw [hT_eq] at hT_lim
    have heq := tendsto_nhds_unique hT_lim (tendsto_sineGordonHeatCutoff_toLp hm hδ β (-θ))
    filter_upwards [Lp.coeFn_compMeasurePreserving (sineGordonHeatAction m hm δ hδ β θ) hmp,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 μ => (f : GFFSample → ℝ)) heq)] with ω h1 h2
    exact h1.symm.trans h2
  have hT_lim : Tendsto (fun δ : ℝ => T (if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0))
      (𝓝[>] 0) (nhds (T (sineGordonContAction m hm β hβ θ))) :=
    (hT_cont.tendsto _).comp (tendsto_sineGordonContAction hm hβ θ)
  have hT_eq : (fun δ : ℝ => T (if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0)) =
      fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β (-θ) else 0 := funext fun δ => by
    by_cases hδ : 0 < δ
    · simp only [hδ, ↓reduceDIte]
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving (sineGordonHeatAction m hm δ hδ β θ) hmp).trans (hheat hδ)
    · simp [hδ]
  rw [hT_eq] at hT_lim
  have heq := tendsto_nhds_unique hT_lim (tendsto_sineGordonContAction hm hβ (-θ))
  exact (Lp.coeFn_compMeasurePreserving (sineGordonContAction m hm β hβ θ) hmp).symm.trans
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 μ => (f : GFFSample → ℝ)) heq))

/-- **Exact CP Equivariance (`φ ↦ -φ` sends `θ ↦ -θ`):**
pushing `massiveSineGordonMeasure m hm β hβ g θ` forward along field negation `ω ↦ -ω` yields
`massiveSineGordonMeasure m hm β hβ g (-θ)`. -/
theorem massiveSineGordonMeasure_map_neg {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    (massiveSineGordonMeasure m hm β hβ g θ).map (fun ω : GFFSample => -ω) =
      massiveSineGordonMeasure m hm β hβ g (-θ) := by
  let μ := gffMeasure m hm
  have hmp := measurePreserving_neg_gffMeasure hm
  have hcp := sineGordonContAction_comp_neg_ae hm hβ θ
  have hZ : massiveSineGordonZ m hm β hβ g θ = massiveSineGordonZ m hm β hβ g (-θ) := by
    unfold massiveSineGordonZ
    rw [← hmp.integral_comp' (f := MeasurableEquiv.neg GFFSample)
      (g := fun ω => Real.exp (g * sineGordonContAction m hm β hβ θ ω))]
    exact integral_congr_ae (hcp.mono fun ω hω => by simp [hω])
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold massiveSineGordonMeasure
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs, hZ]
  let f : GFFSample → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (g * sineGordonContAction m hm β hβ θ ω) / massiveSineGordonZ m hm β hβ g (-θ))
  let g_dens : GFFSample → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (g * sineGordonContAction m hm β hβ (-θ) ω) / massiveSineGordonZ m hm β hβ g (-θ))
  change ∫⁻ ω in (fun ω : GFFSample => -ω) ⁻¹' s, f ω ∂μ = ∫⁻ ω in s, g_dens ω ∂μ
  rw [← lintegral_indicator (hmp.measurable hs), ← lintegral_indicator hs]
  have hind_eq : ((fun ω : GFFSample => -ω) ⁻¹' s).indicator f =
      fun ω => s.indicator (fun y => f (-y)) (-ω) := funext fun ω => by
    by_cases hω : -ω ∈ s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ (fun ω : GFFSample => -ω) ⁻¹' s from hω), neg_neg]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (show ω ∉ (fun ω : GFFSample => -ω) ⁻¹' s from hω)]
  rw [hind_eq, hmp.lintegral_comp_emb (MeasurableEquiv.neg GFFSample).measurableEmbedding
    (s.indicator fun y => f (-y))]
  refine lintegral_congr_ae (hcp.mono fun ω hω => ?_)
  by_cases hωs : ω ∈ s
  · simp [Set.indicator_of_mem hωs, f, g_dens, hω]
  · simp [Set.indicator_of_notMem hωs]

/-- Exact CP (`φ ↦ -φ`) invariance of the continuum 2D massive sine-Gordon measure at `θ = 0`. -/
theorem massiveSineGordonMeasure_cp_zero {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g : ℝ) :
    (massiveSineGordonMeasure m hm β hβ g 0).map (fun ω : GFFSample => -ω) =
      massiveSineGordonMeasure m hm β hβ g 0 := by
  simpa using massiveSineGordonMeasure_map_neg hm hβ g 0

/-- Exact CP (`φ ↦ -φ`) invariance of the continuum 2D massive sine-Gordon measure at `θ = π`. -/
theorem massiveSineGordonMeasure_cp_pi {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g : ℝ) :
    (massiveSineGordonMeasure m hm β hβ g Real.pi).map (fun ω : GFFSample => -ω) =
      massiveSineGordonMeasure m hm β hβ g Real.pi := by
  rw [massiveSineGordonMeasure_map_neg hm hβ g Real.pi,
    ← massiveSineGordonMeasure_add_two_pi hm hβ g (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]

/-- Non-vacuity witness for Part A (`m = 1, β = 1, g = 1, θ = π`): `β² = 1 < 4π`, the continuum
measure is a genuine CP-invariant probability measure with `0 < Z₀ < ∞`. -/
theorem massiveSineGordonMeasure_subcritical_witness :
    (1 : ℝ) ^ 2 < 4 * Real.pi ∧
    ∃ hβ : (1 : ℝ) ^ 2 < 4 * Real.pi,
      0 < massiveSineGordonZ 1 zero_lt_one 1 hβ 1 Real.pi ∧
      IsProbabilityMeasure (massiveSineGordonMeasure 1 zero_lt_one 1 hβ 1 Real.pi) ∧
      (massiveSineGordonMeasure 1 zero_lt_one 1 hβ 1 Real.pi).map (fun ω : GFFSample => -ω) =
        massiveSineGordonMeasure 1 zero_lt_one 1 hβ 1 Real.pi := by
  have hβ : (1 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.two_le_pi]
  exact ⟨hβ, hβ, massiveSineGordonZ_pos zero_lt_one hβ 1 Real.pi,
    isProbabilityMeasure_massiveSineGordonMeasure zero_lt_one hβ 1 Real.pi,
    massiveSineGordonMeasure_cp_pi zero_lt_one hβ 1⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
