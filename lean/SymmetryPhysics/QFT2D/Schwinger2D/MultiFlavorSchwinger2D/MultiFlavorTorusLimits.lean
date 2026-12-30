/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorTorusGaugeIntegral
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.QED2ClusterFactorization

/-!
# Multi-Flavor `QED₂` Torus Scaling Limits: Free Propagator, Flat-Holonomy Overlap & `K₀` Decay

Establishes the three shared infinite-volume and large-distance analytic limit lemmas used by
both the `Q = 0` single-flavor two-point correlator (`MultiFlavorTwoPtOpp.lean`) and the `N_f = 2`
separated-point `Q = +1` `'t Hooft` correlator (`TwoFlavorSeparatedThooft.lean`):

1. **Free-Fermion Propagator Limit (`tendsto_eta_sq_div_L1_sq_mul_exp_green0`):**
   proves `(η(i L₂ / L₁)² / (s L₁))² exp(4π G₀^{T²(s L₁, s L₂)}(d)) → 1 / (4π² |d|²)` as `s → ∞`
   at fixed `d ≠ 0` directly from `exp_neg_four_pi_torusMasslessGreen` and `ϑ₁'(0 | iρ) = 2π η(iρ)³`.
2. **Flat-Holonomy Overlap Ratio (`flatOverlapRatio`, `flatOverlapRatio_zero`,
   `flatOverlapRatio_scale`, `tendsto_flatOverlapRatio_of_tendsto_zero`):**
   proves `∫_{[0,1]²} (detFlat α)^{N_f - 1} detFlat(α + δ(s)) / Z_{0, N_f} → 1` whenever
   `δ(s) → (0, 0)`.
3. **Large-Distance Decay of `K₀` (`tendsto_besselK0_largeDist`):**
   proves `besselK0 (m |R v|) → 0` as `R → ∞` for every `m > 0` and `v ≠ (0, 0)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

private lemma norm_torusComplexCoord_sq {L₁ : ℝ} (hL₁ : 0 < L₁) (d : ℝ × ℝ) :
    ‖torusComplexCoord L₁ d‖ ^ 2 = euclidDist2D d ^ 2 / L₁ ^ 2 := by
  unfold torusComplexCoord euclidDist2D
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul, sub_zero,
    add_zero, zero_add]
  field_simp [hL₁.ne']

/-- **Exact `s → ∞` Massless Free-Fermion Propagator Limit on `T²(s L₁, s L₂)`:**
for EVERY aspect ratio `L₁, L₂ > 0` and fixed nonzero separation `d ≠ (0, 0)`,
`(η(i L₂ / L₁)² / (s L₁))² · exp(4π G₀^{T²(s L₁, s L₂)}(d)) → 1 / (4π² |d|²)`. -/
theorem tendsto_eta_sq_div_L1_sq_mul_exp_green0 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    Tendsto (fun s : ℝ =>
        (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) ^ 2 *
          Real.exp (4 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d))
      atTop (nhds (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2))) := by
  set ρ : ℝ := L₂ / L₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : 0 < dedekindEtaRect ρ := dedekindEtaRect_pos hρ
  set z : ℂ := torusComplexCoord L₁ d
  have hderiv : HasDerivAt (jacobiTheta1Rect ρ) (2 * Real.pi * (dedekindEtaRect ρ : ℂ) ^ 3) 0 :=
    hasDerivAt_jacobiTheta1Rect_zero hρ
  have htheta0 : jacobiTheta1Rect ρ 0 = 0 :=
    (jacobiTheta1Rect_eq_zero_iff hρ 0).mpr ⟨0, 0, by simp⟩
  have hslope : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * jacobiTheta1Rect ρ ((t : ℂ) * z))
      (𝓝[≠] (0 : ℝ)) (nhds ((2 * Real.pi * (dedekindEtaRect ρ : ℂ) ^ 3) * z)) := by
    have hcomp : HasDerivAt (fun t : ℝ => jacobiTheta1Rect ρ ((t : ℂ) * z))
        ((2 * Real.pi * (dedekindEtaRect ρ : ℂ) ^ 3) * z) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z
      have hs := HasDerivAt.scomp (0 : ℝ) (by simpa [zero_mul] using hderiv) hlin
      have heq : z • (2 * (Real.pi : ℂ) * (dedekindEtaRect ρ : ℂ) ^ 3) =
          2 * (Real.pi : ℂ) * (dedekindEtaRect ρ : ℂ) ^ 3 * z := by rw [smul_eq_mul]; ring
      rw [heq] at hs
      exact hs
    refine hcomp.tendsto_slope_zero.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
    simp only [zero_add, Complex.ofReal_zero, zero_mul, htheta0, sub_zero, Complex.real_smul,
      Complex.ofReal_inv]
  have hinv_tend : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono fun s hs => inv_ne_zero hs.ne'⟩
  have htheta_lim : Tendsto (fun s : ℝ => (s : ℂ) * jacobiTheta1Rect ρ (((s⁻¹ : ℝ) : ℂ) * z))
      atTop (nhds ((2 * Real.pi * (dedekindEtaRect ρ : ℂ) ^ 3) * z)) :=
    (hslope.comp hinv_tend).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s _ => by
      simp only [Function.comp_apply, Complex.ofReal_inv, inv_inv])
  have hnorm_lim : Tendsto (fun s : ℝ => ‖(s : ℂ) * jacobiTheta1Rect ρ (((s⁻¹ : ℝ) : ℂ) * z)‖ ^ 2)
      atTop (nhds (4 * Real.pi ^ 2 * dedekindEtaRect ρ ^ 6 * (euclidDist2D d ^ 2 / L₁ ^ 2))) := by
    have h1 := (htheta_lim.norm).pow 2
    have hval : ‖(2 * Real.pi * (dedekindEtaRect ρ : ℂ) ^ 3) * z‖ ^ 2 =
        4 * Real.pi ^ 2 * dedekindEtaRect ρ ^ 6 * (euclidDist2D d ^ 2 / L₁ ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hη.le,
        mul_pow, mul_pow, mul_pow, ← pow_mul, norm_torusComplexCoord_sq hL₁ d]; ring
    rwa [hval] at h1
  have hexp_lim : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * ρ * (d.2 / (s * L₂)) ^ 2))
      atTop (nhds 1) := by
    have hd2 : Tendsto (fun s : ℝ => d.2 / (s * L₂)) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (d.2 / L₂)).congr fun s => by ring
    have harg : Tendsto (fun s : ℝ => -2 * Real.pi * ρ * (d.2 / (s * L₂)) ^ 2) atTop (nhds 0) := by
      simpa using (hd2.pow 2).const_mul (-2 * Real.pi * ρ)
    simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp harg
  have hden_lim : Tendsto (fun s : ℝ =>
      Real.exp (-2 * Real.pi * ρ * (d.2 / (s * L₂)) ^ 2) *
        (L₁ ^ 2 / dedekindEtaRect ρ ^ 6) *
        ‖(s : ℂ) * jacobiTheta1Rect ρ (((s⁻¹ : ℝ) : ℂ) * z)‖ ^ 2)
      atTop (nhds (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) := by
    have h1 := (hexp_lim.mul_const (L₁ ^ 2 / dedekindEtaRect ρ ^ 6)).mul hnorm_lim
    have hval : 1 * (L₁ ^ 2 / dedekindEtaRect ρ ^ 6) *
        (4 * Real.pi ^ 2 * dedekindEtaRect ρ ^ 6 * (euclidDist2D d ^ 2 / L₁ ^ 2)) =
        4 * Real.pi ^ 2 * euclidDist2D d ^ 2 := by field_simp [hL₁.ne', hη.ne']
    rwa [hval] at h1
  have hpos_lim : 4 * Real.pi ^ 2 * euclidDist2D d ^ 2 ≠ 0 :=
    (mul_pos (by positivity) (sq_pos_of_pos (euclidDist2D_pos hd))).ne'
  have hinv_all := hden_lim.inv₀ hpos_lim
  rw [← one_div] at hinv_all
  refine hinv_all.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * (|d.1| + |d.2|) / min L₁ L₂))] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hlarge : 2 * (|d.1| + |d.2|) < s * min L₁ L₂ :=
    (div_lt_iff₀ (lt_min hL₁ hL₂)).mp (lt_of_le_of_lt (le_max_right _ _) hs)
  have hnot := notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd hlarge
  have hG_inv : Real.exp (4 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d) =
      (detFlat (s * L₁) (s * L₂) (0, 0) (d.2 / (s * L₂), d.1 / (s * L₁)))⁻¹ := by
    rw [← exp_neg_four_pi_torusMasslessGreen (mul_pos hs0 hL₁) (mul_pos hs0 hL₂) hnot,
      ← Real.exp_neg]; congr 1; ring
  have hratio : (s * L₂) / (s * L₁) = ρ := by dsimp [ρ]; field_simp [hs0.ne', hL₁.ne']
  have harg_z : (((0 + d.1 / (s * L₁) : ℝ) : ℂ) +
      Complex.I * (ρ : ℂ) * ((0 + d.2 / (s * L₂) : ℝ) : ℂ)) = ((s⁻¹ : ℝ) : ℂ) * z := by
    dsimp [ρ, z, torusComplexCoord]; push_cast; field_simp [hs0.ne', hL₁.ne', hL₂.ne']; ring
  have hdet_eq : detFlat (s * L₁) (s * L₂) (0, 0) (d.2 / (s * L₂), d.1 / (s * L₁)) =
      Real.exp (-2 * Real.pi * ρ * (d.2 / (s * L₂)) ^ 2) *
        (‖(s : ℂ) * jacobiTheta1Rect ρ (((s⁻¹ : ℝ) : ℂ) * z)‖ ^ 2 / (s ^ 2 * dedekindEtaRect ρ ^ 2)) := by
    change Real.exp (-2 * Real.pi * ((s * L₂) / (s * L₁)) * (0 + d.2 / (s * L₂)) ^ 2) *
        ‖jacobiTheta1Rect ((s * L₂) / (s * L₁))
          (((0 + d.1 / (s * L₁) : ℝ) : ℂ) +
            Complex.I * (((s * L₂) / (s * L₁) : ℝ) : ℂ) * ((0 + d.2 / (s * L₂) : ℝ) : ℂ)) /
          (dedekindEtaRect ((s * L₂) / (s * L₁)) : ℂ)‖ ^ 2 = _
    rw [hratio, harg_z]
    simp only [zero_add, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le,
      norm_mul, Real.norm_of_nonneg hs0.le, mul_pow, div_pow]
    field_simp [hs0.ne', hη.ne']
  rw [hG_inv, hdet_eq]
  have hth_ne : ‖(s : ℂ) * jacobiTheta1Rect ρ (((s⁻¹ : ℝ) : ℂ) * z)‖ ^ 2 ≠ 0 := by
    have hlat : NotInComplexLattice ρ (((s⁻¹ : ℝ) : ℂ) * z) := by
      rw [← harg_z]
      have h1 := (notInTorusLattice_iff_complex (mul_pos hs0 hL₁) (mul_pos hs0 hL₂) d).mp hnot
      rw [hratio, torusComplexCoord_eq_rect (mul_pos hs0 hL₁) (mul_pos hs0 hL₂) d, hratio] at h1
      simpa [zero_add] using h1
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')
      ((jacobiTheta1Rect_ne_zero_iff hρ _).mpr hlat)))
  field_simp [hs0.ne', hL₁.ne', hη.ne', Real.exp_ne_zero _, hth_ne]

/-- Normalized flat-holonomy overlap ratio on `T²(L₁, L₂)` at holonomy shift `δ ∈ ℝ²`:
`R_{N_f}(L₁, L₂; δ) = (∫_{[0,1]²} (detFlat α)^{N_f - 1} detFlat(α + δ)) / Z_{0, N_f}(L₁, L₂)`. -/
def flatOverlapRatio (L₁ L₂ : ℝ) (Nf : ℕ) (δ : ℝ × ℝ) : ℝ :=
  (∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
      detFlat L₁ L₂ (0, 0) (α.1 + δ.1, α.2 + δ.2)) /
    multiFlavorFlatPartitionRect L₁ L₂ Nf

theorem flatOverlapRatio_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    flatOverlapRatio L₁ L₂ Nf (0, 0) = 1 := by
  unfold flatOverlapRatio multiFlavorFlatPartitionRect
  have hpow : ∀ α : ℝ × ℝ, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) * detFlat L₁ L₂ (0, 0) (α.1 + 0, α.2 + 0) =
      (detFlat L₁ L₂ (0, 0) α) ^ Nf := fun α => by
    simp only [add_zero]; rw [← pow_succ, Nat.sub_add_cancel hNf]
  simp_rw [hpow]
  exact div_self (multiFlavorFlatPartitionRect_pos hL₁ hL₂ Nf).ne'

theorem flatOverlapRatio_scale {L₁ L₂ s : ℝ} (hs : 0 < s) (Nf : ℕ) (δ : ℝ × ℝ) :
    flatOverlapRatio (s * L₁) (s * L₂) Nf δ = flatOverlapRatio L₁ L₂ Nf δ := by
  have hdet : ∀ α : ℝ × ℝ, detFlat (s * L₁) (s * L₂) (0, 0) α = detFlat L₁ L₂ (0, 0) α := fun α => by
    unfold detFlat
    have hrat : (s * L₂) / (s * L₁) = L₂ / L₁ := by field_simp [hs.ne']
    simp only [hrat]
  unfold flatOverlapRatio multiFlavorFlatPartitionRect
  simp_rw [hdet]

/-- **Exact `δ → (0, 0)` Limit of the Flat-Holonomy Overlap Ratio:**
for EVERY `L₁, L₂ > 0`, `Nf ≥ 1`, and any `δ(s) → (0, 0)`, `flatOverlapRatio L₁ L₂ Nf (δ s) → 1`. -/
theorem tendsto_flatOverlapRatio_of_tendsto_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {Nf : ℕ} (hNf : 1 ≤ Nf) {δ : ℝ → ℝ × ℝ} (hδ : Tendsto δ atTop (nhds (0, 0))) :
    Tendsto (fun s : ℝ => flatOverlapRatio L₁ L₂ Nf (δ s)) atTop (nhds 1) := by
  have hcont_f : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (detFlat L₁ L₂ (0, 0) p.2) ^ (Nf - 1) *
        detFlat L₁ L₂ (0, 0) (p.2.1 + p.1.1, p.2.2 + p.1.2)) :=
    (((continuous_detFlat hL₁ hL₂ (0, 0)).comp continuous_snd).pow (Nf - 1)).mul
      ((continuous_detFlat hL₁ hL₂ (0, 0)).comp
        ((continuous_snd.fst.add continuous_fst.fst).prodMk (continuous_snd.snd.add continuous_fst.snd)))
  set K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ unitSquare
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont_f.continuousOn
  have hdom : Tendsto (fun s : ℝ => ∫ α in unitSquare,
        (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
          detFlat L₁ L₂ (0, 0) (α.1 + (δ s).1, α.2 + (δ s).2))
      atTop (nhds (∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
        detFlat L₁ L₂ (0, 0) (α.1 + 0, α.2 + 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |M|)
      (Eventually.of_forall fun s =>
        (hcont_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_ ?_ ?_
    · have hev_ball : ∀ᶠ s in atTop, δ s ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
        hδ.eventually (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
          (Icc_mem_nhds (by norm_num) (by norm_num)))
      refine hev_ball.mono fun s hs => ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with α hα
      exact (hM (δ s, α) ⟨hs, hα⟩).trans (le_abs_self M)
    · exact integrableOn_const (by
        rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · refine ae_of_all _ fun α => ?_
      have hc : Continuous (fun d : ℝ × ℝ =>
          (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
            detFlat L₁ L₂ (0, 0) (α.1 + d.1, α.2 + d.2)) :=
        continuous_const.mul ((continuous_detFlat hL₁ hL₂ (0, 0)).comp
          ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)))
      simpa [Function.comp_def] using (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto.comp hδ
  have hlim_div := hdom.div_const (multiFlavorFlatPartitionRect L₁ L₂ Nf)
  have h0_eq : (∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
        detFlat L₁ L₂ (0, 0) (α.1 + 0, α.2 + 0)) / multiFlavorFlatPartitionRect L₁ L₂ Nf = 1 := by
    have hpow : ∀ α : ℝ × ℝ, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) * detFlat L₁ L₂ (0, 0) (α.1 + 0, α.2 + 0) =
        (detFlat L₁ L₂ (0, 0) α) ^ Nf := fun α => by
      simp only [add_zero]; rw [← pow_succ, Nat.sub_add_cancel hNf]
    simp_rw [hpow]
    exact div_self (multiFlavorFlatPartitionRect_pos hL₁ hL₂ Nf).ne'
  rw [h0_eq] at hlim_div
  exact hlim_div.congr fun _ => rfl

/-- Large-distance decay `besselK0 (m * |R v|) → 0` as `R → ∞` for every `m > 0` and `v ≠ 0`. -/
lemma tendsto_besselK0_largeDist {m : ℝ} (hm : 0 < m) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun R : ℝ => QED2ClusteringAndTorusBosonization.besselK0 (m * euclidDist2D (R * v.1, R * v.2)))
      atTop (nhds 0) := by
  have hv_pos : 0 < euclidDist2D v := euclidDist2D_pos hv
  have htop : Tendsto (fun R : ℝ =>
      (Real.sqrt (2 * Real.pi / m) / 2) *
        (Real.exp (-m * (R * euclidDist2D v)) / Real.sqrt (R * euclidDist2D v))) atTop (nhds 0) := by
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(m * euclidDist2D v) * R)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by nlinarith : -(m * euclidDist2D v) < 0) tendsto_id)
    have hsqrt_inv : Tendsto (fun R : ℝ => (Real.sqrt (R * euclidDist2D v))⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.sqrt (R * euclidDist2D v)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hv_pos tendsto_id)
      exact tendsto_inv_atTop_zero.comp h1
    have h0 := (hexp.mul hsqrt_inv).const_mul (Real.sqrt (2 * Real.pi / m) / 2)
    rw [mul_zero, mul_zero] at h0
    refine h0.congr fun R => by rw [div_eq_mul_inv]; congr 2; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRv : (R * v.1, R * v.2) ≠ (0, 0) := fun h => hv (Prod.ext
      ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hR.ne')
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hR.ne'))
    have h2 := four_pi_yukawaGreen2D_eq_two_besselK0 hm hRv
    have hpos := yukawaGreen2D_pos hm hRv
    nlinarith [Real.pi_pos]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRv : (R * v.1, R * v.2) ≠ (0, 0) := fun h => hv (Prod.ext
      ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hR.ne')
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hR.ne'))
    have hdist : euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := by
      unfold euclidDist2D
      rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    have h2 := four_pi_yukawaGreen2D_eq_two_besselK0 hm hRv
    have hbd := four_pi_yukawaGreen2D_le_exp_div_sqrt hm hRv
    rw [h2, hdist] at hbd
    rw [hdist]
    linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
