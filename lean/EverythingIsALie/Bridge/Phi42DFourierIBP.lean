/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusSymmetries

/-!
# Fourier-Mode Integration by Parts and `L²` Pairing Identity on `T²_L`

Proves the Fourier-mode integration-by-parts identity for the massive Laplacian `-Δ + m²` and the
exact `L²` inner product rescaling on `T²_L` (`2 * R + 2 ≤ L`) for test functions `f, g : TestFnR2`
supported in `[-R, R)²`:
1. `fourierCoeff2D_torusEmbed_massiveLap`:
   `L² * fourierCoeff2D (torusEmbed L (f.massiveLap m)) j = gffEig (torusMass L m) j * fourierCoeff2D (torusEmbed L f) j`.
2. `integral_torusEmbed_mul_eq_l2Inner`:
   `L² * ∫_{[0,1]²} (torusEmbed L f)(y) (torusEmbed L g)(y) dy = ⟨f, g⟩_{L²(ℝ²)}`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem fourierBasis2D_fractPt (j : ℤ × ℤ) (y : ℝ × ℝ) :
    fourierBasis2D j (fractPt y) = fourierBasis2D j y := by
  have hphase : ∀ (k : ℤ × ℤ),
      2 * Real.pi * ((k.1 : ℝ) * Int.fract y.1 + (k.2 : ℝ) * Int.fract y.2) =
      2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2) +
        ((-(k.1 * ⌊y.1⌋ + k.2 * ⌊y.2⌋) : ℤ) : ℝ) * (2 * Real.pi) := fun k => by
    rw [Int.fract, Int.fract]; push_cast; ring
  unfold fourierBasis2D fractPt; split_ifs
  · rw [hphase j, Real.cos_add_int_mul_two_pi]
  · rw [hphase (-j), Real.sin_add_int_mul_two_pi]
  · rfl

private lemma openUnitSquare_ae_lt :
    ∀ᵐ y : ℝ × ℝ ∂(volume.restrict unitSquare), y.1 < 1 ∧ y.2 < 1 := by
  have hz1 : volume {y : ℝ × ℝ | y.1 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.1 = 1} = {(1 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h1 h2
  exact ⟨lt_of_le_of_ne hy.1.2 h1, lt_of_le_of_ne hy.2.2 h2⟩

theorem fourierCoeff2D_torusEmbed_shiftHalf (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (f : TestFnR2) (hf : f.SupportedIn R) (j : ℤ × ℤ) :
    fourierCoeff2D (torusEmbed L f.toFun) j =
      ∫ y in unitSquare, f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) *
        fourierBasis2D j (y.1 + 1 / 2, y.2 + 1 / 2) := by
  unfold fourierCoeff2D
  have hint : IntegrableOn (fun y => torusEmbed L f.toFun y * fourierBasis2D j y) unitSquare volume :=
    (integrableOn_const (C := f.supNorm * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((measurable_torusEmbed L f.measurable).mul (continuous_fourierBasis2D j).measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_fourierBasis2D_le j y)
          (abs_nonneg _) f.supNorm_nonneg)
  rw [← integral_unitSquare_fractAdd (1 / 2, 1 / 2) hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare, openUnitSquare_ae_lt] with y hy hy_lt
  rw [torusEmbed_shiftHalf_eq L R hL f hf y hy hy_lt.1 hy_lt.2, fourierBasis2D_fractPt]

private lemma intervalIntegral_ibp_twice {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu'0 : deriv u 0 = 0) (hu'1 : deriv u 1 = 0) :
    ∫ t in (0 : ℝ)..1, deriv (deriv u) t * v t = ∫ t in (0 : ℝ)..1, u t * deriv (deriv v) t := by
  have hu1_cd : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1_cd : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hu'_cd : ContDiff ℝ 1 (deriv u) := by
    have : ContDiff ℝ (1 + 1) u := by norm_num; exact hu
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have hv'_cd : ContDiff ℝ 1 (deriv v) := by
    have : ContDiff ℝ (1 + 1) v := by norm_num; exact hv
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have hstep1 : ∫ t in (0 : ℝ)..1, deriv (deriv u) t * v t = -(∫ t in (0 : ℝ)..1, deriv u t * deriv v t) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := v) (u' := deriv v) (v := deriv u) (v' := deriv (deriv u))
      (fun t _ => (hv1_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ => (hu'_cd.differentiable (by norm_num) t).hasDerivAt)
      (hv'_cd.continuous.intervalIntegrable 0 1)
      ((hu'_cd.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    rw [hu'0, hu'1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    simpa only [mul_comm] using hibp
  have hstep2 : ∫ t in (0 : ℝ)..1, deriv u t * deriv v t = -(∫ t in (0 : ℝ)..1, u t * deriv (deriv v) t) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := u) (u' := deriv u) (v := deriv v) (v' := deriv (deriv v))
      (fun t _ => (hu1_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ => (hv'_cd.differentiable (by norm_num) t).hasDerivAt)
      (hu'_cd.continuous.intervalIntegrable 0 1)
      ((hv'_cd.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    rw [hu0, hu1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    linarith
  rw [hstep1, hstep2, neg_neg]

private lemma contDiff_fourierBasis2D_fst (j : ℤ × ℤ) (y₂ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => fourierBasis2D j (t, y₂)) := by
  unfold fourierBasis2D; split_ifs <;> fun_prop

private lemma contDiff_fourierBasis2D_snd (j : ℤ × ℤ) (y₁ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => fourierBasis2D j (y₁, t)) := by
  unfold fourierBasis2D; split_ifs <;> fun_prop

private lemma deriv2_fourierBasis2D_fst (j : ℤ × ℤ) (x : ℝ × ℝ) :
    deriv (fun u => deriv (fun t => fourierBasis2D j (t, x.2)) u) x.1 =
      -((2 * Real.pi * (j.1 : ℝ)) ^ 2) * fourierBasis2D j x := by
  unfold fourierBasis2D; rcases isPosMode2D_trichotomy j with ⟨rfl, ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    have hx : (fun t => Real.sqrt 2 * Real.cos (2 * Real.pi * ((j.1 : ℝ) * t + (j.2 : ℝ) * x.2))) =
        fun t => Real.sqrt 2 * Real.cos ((2 * Real.pi * (j.1 : ℝ)) * t + 2 * Real.pi * (j.2 : ℝ) * x.2) :=
      funext fun t => by congr 2; ring
    simp_rw [hx]
    have hd1 : ∀ u, deriv (fun t => Real.sqrt 2 * Real.cos ((2 * Real.pi * (j.1 : ℝ)) * t + 2 * Real.pi * (j.2 : ℝ) * x.2)) u =
        -(Real.sqrt 2 * (2 * Real.pi * (j.1 : ℝ))) * Real.sin ((2 * Real.pi * (j.1 : ℝ)) * u + 2 * Real.pi * (j.2 : ℝ) * x.2) := fun u => by
      have h := ((((hasDerivAt_id u).const_mul (2 * Real.pi * (j.1 : ℝ))).add_const (2 * Real.pi * (j.2 : ℝ) * x.2)).cos.const_mul (Real.sqrt 2)).deriv
      dsimp only [id_eq] at h; rw [h]; ring
    simp_rw [hd1]
    have h := ((((hasDerivAt_id x.1).const_mul (2 * Real.pi * (j.1 : ℝ))).add_const (2 * Real.pi * (j.2 : ℝ) * x.2)).sin.const_mul (-(Real.sqrt 2 * (2 * Real.pi * (j.1 : ℝ))))).deriv
    dsimp only [id_eq] at h; rw [h]
    have ha' : 2 * Real.pi * (j.1 : ℝ) * x.1 + 2 * Real.pi * (j.2 : ℝ) * x.2 = 2 * Real.pi * ((j.1 : ℝ) * x.1 + (j.2 : ℝ) * x.2) := by ring
    rw [ha']; ring
  · simp only [ha, hb, ↓reduceIte]
    have hx : (fun t => Real.sqrt 2 * Real.sin (2 * Real.pi * (((-j).1 : ℝ) * t + ((-j).2 : ℝ) * x.2))) =
        fun t => Real.sqrt 2 * Real.sin ((2 * Real.pi * ((-j).1 : ℝ)) * t + 2 * Real.pi * ((-j).2 : ℝ) * x.2) :=
      funext fun t => by congr 2; ring
    simp_rw [hx]
    have hd1 : ∀ u, deriv (fun t => Real.sqrt 2 * Real.sin ((2 * Real.pi * ((-j).1 : ℝ)) * t + 2 * Real.pi * ((-j).2 : ℝ) * x.2)) u =
        (Real.sqrt 2 * (2 * Real.pi * ((-j).1 : ℝ))) * Real.cos ((2 * Real.pi * ((-j).1 : ℝ)) * u + 2 * Real.pi * ((-j).2 : ℝ) * x.2) := fun u => by
      have h := ((((hasDerivAt_id u).const_mul (2 * Real.pi * ((-j).1 : ℝ))).add_const (2 * Real.pi * ((-j).2 : ℝ) * x.2)).sin.const_mul (Real.sqrt 2)).deriv
      dsimp only [id_eq] at h; rw [h]; ring
    simp_rw [hd1]
    have h := ((((hasDerivAt_id x.1).const_mul (2 * Real.pi * ((-j).1 : ℝ))).add_const (2 * Real.pi * ((-j).2 : ℝ) * x.2)).cos.const_mul (Real.sqrt 2 * (2 * Real.pi * ((-j).1 : ℝ)))).deriv
    dsimp only [id_eq] at h; rw [h]
    have ha' : 2 * Real.pi * ((-j).1 : ℝ) * x.1 + 2 * Real.pi * ((-j).2 : ℝ) * x.2 = 2 * Real.pi * (((-j).1 : ℝ) * x.1 + ((-j).2 : ℝ) * x.2) := by ring
    rw [ha']; simp only [Prod.fst_neg, Int.cast_neg]; ring

private lemma deriv2_fourierBasis2D_snd (j : ℤ × ℤ) (x : ℝ × ℝ) :
    deriv (fun v => deriv (fun s => fourierBasis2D j (x.1, s)) v) x.2 =
      -((2 * Real.pi * (j.2 : ℝ)) ^ 2) * fourierBasis2D j x := by
  have heig := fourierBasis2D_eigenfunction 0 j x
  rw [deriv2_fourierBasis2D_fst j x] at heig
  unfold gffEig at heig; linarith

/-- Exact Fourier-mode integration by parts of the massive Laplacian `(-Δ + m²)` on `T²_L`. -/
theorem fourierCoeff2D_torusEmbed_massiveLap (L R : ℕ) (hL : 2 * R + 2 ≤ L) (m : ℝ)
    (f : TestFnR2) (hf : f.SupportedIn R) (j : ℤ × ℤ) :
    (L : ℝ) ^ 2 * fourierCoeff2D (torusEmbed L (f.massiveLap m).toFun) j =
      gffEig (torusMass L m) j * fourierCoeff2D (torusEmbed L f.toFun) j := by
  have hL2 : (R : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hLf_supp : (f.massiveLap m).SupportedIn R := TestFnR2.massiveLap_supportedIn m hf
  have hfp1_supp : f.partial1.SupportedIn R := TestFnR2.dirDeriv_supportedIn (1, 0) hf
  have hfp2_supp : f.partial2.SupportedIn R := TestFnR2.dirDeriv_supportedIn (0, 1) hf
  rw [fourierCoeff2D_torusEmbed_shiftHalf L R hL (f.massiveLap m) hLf_supp j,
    fourierCoeff2D_torusEmbed_shiftHalf L R hL f hf j]
  let F : ℝ × ℝ → ℝ := fun y => f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
  let F11 : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * f.partial1.partial1.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
  let F22 : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * f.partial2.partial2.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
  let φ : ℝ × ℝ → ℝ := fun y => fourierBasis2D j (y.1 + 1 / 2, y.2 + 1 / 2)
  have hF_d1 : ∀ y : ℝ × ℝ, deriv (fun t => F (t, y.2)) y.1 =
      (L : ℝ) * f.partial1.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) := fun y => by
    have h1 := f.hasDerivAt_fst ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => (L : ℝ) * (t - 1 / 2)) (L : ℝ) y.1 := by
      simpa using ((hasDerivAt_id y.1).sub_const (1 / 2 : ℝ)).const_mul (L : ℝ)
    have h3 := (h1.comp y.1 h2).deriv
    change deriv (fun t => f.toFun ((L : ℝ) * (t - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))) y.1 = _ at h3 ⊢
    linarith
  have hF_d11 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => F (t, y.2))) y.1 = F11 y := fun y => by
    have hfun : deriv (fun t => F (t, y.2)) = fun t => (L : ℝ) * f.partial1.toFun ((L : ℝ) * (t - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) :=
      funext fun t => hF_d1 (t, y.2)
    rw [hfun]
    have h1 := f.partial1.hasDerivAt_fst ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => (L : ℝ) * (t - 1 / 2)) (L : ℝ) y.1 := by
      simpa using ((hasDerivAt_id y.1).sub_const (1 / 2 : ℝ)).const_mul (L : ℝ)
    have h3 := ((h1.comp y.1 h2).const_mul (L : ℝ)).deriv
    change deriv (fun t => (L : ℝ) * f.partial1.toFun ((L : ℝ) * (t - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))) y.1 = _ at h3
    dsimp only [F11]; linarith
  have hF_d2 : ∀ y : ℝ × ℝ, deriv (fun t => F (y.1, t)) y.2 =
      (L : ℝ) * f.partial2.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) := fun y => by
    have h1 := f.hasDerivAt_snd ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => (L : ℝ) * (t - 1 / 2)) (L : ℝ) y.2 := by
      simpa using ((hasDerivAt_id y.2).sub_const (1 / 2 : ℝ)).const_mul (L : ℝ)
    have h3 := (h1.comp y.2 h2).deriv
    change deriv (fun t => f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (t - 1 / 2))) y.2 = _ at h3 ⊢
    linarith
  have hF_d22 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => F (y.1, t))) y.2 = F22 y := fun y => by
    have hfun : deriv (fun t => F (y.1, t)) = fun t => (L : ℝ) * f.partial2.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (t - 1 / 2)) :=
      funext fun t => hF_d2 (y.1, t)
    rw [hfun]
    have h1 := f.partial2.hasDerivAt_snd ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => (L : ℝ) * (t - 1 / 2)) (L : ℝ) y.2 := by
      simpa using ((hasDerivAt_id y.2).sub_const (1 / 2 : ℝ)).const_mul (L : ℝ)
    have h3 := ((h1.comp y.2 h2).const_mul (L : ℝ)).deriv
    change deriv (fun t => (L : ℝ) * f.partial2.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (t - 1 / 2))) y.2 = _ at h3
    dsimp only [F22]; linarith
  have hφ_cd1 : ∀ y₂ : ℝ, ContDiff ℝ 2 (fun t => φ (t, y₂)) := fun y₂ =>
    (contDiff_fourierBasis2D_fst j (y₂ + 1 / 2)).comp (contDiff_id.add contDiff_const)
  have hφ_cd2 : ∀ y₁ : ℝ, ContDiff ℝ 2 (fun t => φ (y₁, t)) := fun y₁ =>
    (contDiff_fourierBasis2D_snd j (y₁ + 1 / 2)).comp (contDiff_id.add contDiff_const)
  have hφ_d11 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => φ (t, y.2))) y.1 = -((2 * Real.pi * (j.1 : ℝ)) ^ 2) * φ y := fun y => by
    have hcd1 : ContDiff ℝ (1 + 1) (fun s => fourierBasis2D j (s, y.2 + 1 / 2)) := by norm_num; exact contDiff_fourierBasis2D_fst j (y.2 + 1 / 2)
    have h1 : deriv (fun t => φ (t, y.2)) = fun t => deriv (fun s => fourierBasis2D j (s, y.2 + 1 / 2)) (t + 1 / 2) :=
      funext fun t => by
        have hd := ((contDiff_fourierBasis2D_fst j (y.2 + 1 / 2)).differentiable (by norm_num) (t + 1 / 2)).hasDerivAt.comp_add_const t (1 / 2)
        simpa [φ] using hd.deriv
    rw [h1]
    have h2 : ContDiff ℝ 1 (deriv fun s => fourierBasis2D j (s, y.2 + 1 / 2)) := (contDiff_succ_iff_deriv.mp hcd1).2.2
    have h3 := ((h2.differentiable (by norm_num) (y.1 + 1 / 2)).hasDerivAt.comp_add_const y.1 (1 / 2)).deriv
    change deriv (fun t => deriv (fun s => fourierBasis2D j (s, y.2 + 1 / 2)) (t + 1 / 2)) y.1 = _ at h3
    rw [h3]; exact deriv2_fourierBasis2D_fst j (y.1 + 1 / 2, y.2 + 1 / 2)
  have hφ_d22 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => φ (y.1, t))) y.2 = -((2 * Real.pi * (j.2 : ℝ)) ^ 2) * φ y := fun y => by
    have hcd2 : ContDiff ℝ (1 + 1) (fun s => fourierBasis2D j (y.1 + 1 / 2, s)) := by norm_num; exact contDiff_fourierBasis2D_snd j (y.1 + 1 / 2)
    have h1 : deriv (fun t => φ (y.1, t)) = fun t => deriv (fun s => fourierBasis2D j (y.1 + 1 / 2, s)) (t + 1 / 2) :=
      funext fun t => by
        have hd := ((contDiff_fourierBasis2D_snd j (y.1 + 1 / 2)).differentiable (by norm_num) (t + 1 / 2)).hasDerivAt.comp_add_const t (1 / 2)
        simpa [φ] using hd.deriv
    rw [h1]
    have h2 : ContDiff ℝ 1 (deriv fun s => fourierBasis2D j (y.1 + 1 / 2, s)) := (contDiff_succ_iff_deriv.mp hcd2).2.2
    have h3 := ((h2.differentiable (by norm_num) (y.2 + 1 / 2)).hasDerivAt.comp_add_const y.2 (1 / 2)).deriv
    change deriv (fun t => deriv (fun s => fourierBasis2D j (y.1 + 1 / 2, s)) (t + 1 / 2)) y.2 = _ at h3
    rw [h3]; exact deriv2_fourierBasis2D_snd j (y.1 + 1 / 2, y.2 + 1 / 2)
  have hF_cd1 : ∀ y₂ : ℝ, ContDiff ℝ 2 (fun t => F (t, y₂)) := fun y₂ =>
    (f.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)
  have hF_cd2 : ∀ y₁ : ℝ, ContDiff ℝ 2 (fun t => F (y₁, t)) := fun y₁ =>
    (f.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)
  have hiFφ : IntegrableOn (fun y => F y * φ y) unitSquare volume :=
    ((f.continuous.comp (by fun_prop)).mul ((continuous_fourierBasis2D j).comp (by fun_prop))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hiF11 : IntegrableOn (fun y => F11 y * φ y) unitSquare volume :=
    ((continuous_const.mul (f.partial1.partial1.continuous.comp (by fun_prop))).mul
      ((continuous_fourierBasis2D j).comp (by fun_prop))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hiF22 : IntegrableOn (fun y => F22 y * φ y) unitSquare volume :=
    ((continuous_const.mul (f.partial2.partial2.continuous.comp (by fun_prop))).mul
      ((continuous_fourierBasis2D j).comp (by fun_prop))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hibp1 : ∫ y in unitSquare, F11 y * φ y = -((2 * Real.pi * (j.1 : ℝ)) ^ 2) * ∫ y in unitSquare, F y * φ y := by
    have hswap_eq : ∀ g : ℝ × ℝ → ℝ, IntegrableOn g unitSquare volume →
        ∫ y in unitSquare, g y = ∫ y₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, g (y₁, y₂) := fun g hg => by
      have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict unitSquare) (volume.restrict unitSquare) := by
        rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.measurePreserving_swap
      rw [← hmp.integral_comp' (f := MeasurableEquiv.prodComm) g]
      exact integral_unitSquare_eq ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hg)
    rw [← integral_const_mul, hswap_eq _ hiF11, hswap_eq _ (hiFφ.const_mul _)]
    refine intervalIntegral.integral_congr fun y₂ _ => ?_
    have h1 := intervalIntegral_ibp_twice (hF_cd1 y₂) (hφ_cd1 y₂)
      (hf _ (Or.inl (by dsimp; linarith))) (hf _ (Or.inr (Or.inl (by dsimp; linarith))))
      (by rw [hF_d1 (0, y₂), hfp1_supp _ (Or.inl (by dsimp; linarith)), mul_zero])
      (by rw [hF_d1 (1, y₂), hfp1_supp _ (Or.inr (Or.inl (by dsimp; linarith))), mul_zero])
    calc ∫ y₁ in (0 : ℝ)..1, F11 (y₁, y₂) * φ (y₁, y₂)
        = ∫ y₁ in (0 : ℝ)..1, deriv (deriv (fun t => F (t, y₂))) y₁ * φ (y₁, y₂) :=
          intervalIntegral.integral_congr fun y₁ _ => by rw [hF_d11 (y₁, y₂)]
      _ = ∫ y₁ in (0 : ℝ)..1, F (y₁, y₂) * deriv (deriv (fun t => φ (t, y₂))) y₁ := h1
      _ = ∫ y₁ in (0 : ℝ)..1, -((2 * Real.pi * (j.1 : ℝ)) ^ 2) * (F (y₁, y₂) * φ (y₁, y₂)) :=
          intervalIntegral.integral_congr fun y₁ _ => by rw [hφ_d11 (y₁, y₂)]; ring
  have hibp2 : ∫ y in unitSquare, F22 y * φ y = -((2 * Real.pi * (j.2 : ℝ)) ^ 2) * ∫ y in unitSquare, F y * φ y := by
    rw [← integral_const_mul, integral_unitSquare_eq hiF22, integral_unitSquare_eq (hiFφ.const_mul _)]
    refine intervalIntegral.integral_congr fun y₁ _ => ?_
    have h1 := intervalIntegral_ibp_twice (hF_cd2 y₁) (hφ_cd2 y₁)
      (hf _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith))))) (hf _ (Or.inr (Or.inr (Or.inr (by dsimp; linarith)))))
      (by rw [hF_d2 (y₁, 0), hfp2_supp _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith)))), mul_zero])
      (by rw [hF_d2 (y₁, 1), hfp2_supp _ (Or.inr (Or.inr (Or.inr (by dsimp; linarith)))), mul_zero])
    calc ∫ y₂ in (0 : ℝ)..1, F22 (y₁, y₂) * φ (y₁, y₂)
        = ∫ y₂ in (0 : ℝ)..1, deriv (deriv (fun t => F (y₁, t))) y₂ * φ (y₁, y₂) :=
          intervalIntegral.integral_congr fun y₂ _ => by rw [hF_d22 (y₁, y₂)]
      _ = ∫ y₂ in (0 : ℝ)..1, F (y₁, y₂) * deriv (deriv (fun t => φ (y₁, t))) y₂ := h1
      _ = ∫ y₂ in (0 : ℝ)..1, -((2 * Real.pi * (j.2 : ℝ)) ^ 2) * (F (y₁, y₂) * φ (y₁, y₂)) :=
          intervalIntegral.integral_congr fun y₂ _ => by rw [hφ_d22 (y₁, y₂)]; ring
  have hlhs_eq : (L : ℝ) ^ 2 * ∫ y in unitSquare, (f.massiveLap m).toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) * φ y =
      -((∫ y in unitSquare, F11 y * φ y) + (∫ y in unitSquare, F22 y * φ y)) +
      (torusMass L m) ^ 2 * ∫ y in unitSquare, F y * φ y := by
    have hi12 : IntegrableOn (fun y => -(F11 y * φ y + F22 y * φ y)) unitSquare volume := (hiF11.add hiF22).neg
    rw [← integral_const_mul, ← integral_add hiF11 hiF22, ← integral_neg, ← integral_const_mul,
      ← integral_add hi12 (hiFφ.const_mul _)]
    refine setIntegral_congr_fun measurableSet_unitSquare fun y _ => ?_
    dsimp only [TestFnR2.massiveLap, TestFnR2.add_toFun, TestFnR2.neg_toFun, TestFnR2.smul_toFun, F, F11, F22, torusMass]
    ring
  rw [hlhs_eq, hibp1, hibp2]; unfold gffEig; ring

/-- Exact `L²` inner product identity `L² ∫_{[0,1]²} (torusEmbed L f)(y) (torusEmbed L g)(y) dy = ⟨f, g⟩_{L²(ℝ²)}`. -/
theorem integral_torusEmbed_mul_eq_l2Inner (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    (L : ℝ) ^ 2 * ∫ y in unitSquare, torusEmbed L f.toFun y * torusEmbed L g.toFun y =
      TestFnR2.l2Inner f g := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (R : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (R : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hint_fg : IntegrableOn (fun y => torusEmbed L f.toFun y * torusEmbed L g.toFun y) unitSquare volume :=
    (integrableOn_const (C := f.supNorm * g.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((measurable_torusEmbed L f.measurable).mul (measurable_torusEmbed L g.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_torusEmbed_le L g.abs_le_supNorm y)
          (abs_nonneg _) f.supNorm_nonneg)
  rw [← integral_unitSquare_fractAdd (1 / 2, 1 / 2) hint_fg]
  have heq1 : ∫ y in unitSquare, torusEmbed L f.toFun (fractPt (y.1 + 1 / 2, y.2 + 1 / 2)) *
      torusEmbed L g.toFun (fractPt (y.1 + 1 / 2, y.2 + 1 / 2)) =
      ∫ y in unitSquare, f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) *
        g.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare, openUnitSquare_ae_lt] with y hy hy_lt
    rw [torusEmbed_shiftHalf_eq L R hL f hf y hy hy_lt.1 hy_lt.2,
      torusEmbed_shiftHalf_eq L R hL g hg y hy hy_lt.1 hy_lt.2]
  rw [heq1]
  have hint_sq : IntegrableOn (fun y : ℝ × ℝ => f.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2)) *
      g.toFun ((L : ℝ) * (y.1 - 1 / 2), (L : ℝ) * (y.2 - 1 / 2))) unitSquare volume :=
    ((f.continuous.comp (by fun_prop)).mul (g.continuous.comp (by fun_prop))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint_sq]
  have hchange1 : ∀ y₁ : ℝ, (L : ℝ) * ∫ y₂ in (0 : ℝ)..1,
      f.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) =
      ∫ x₂ : ℝ, f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) := fun y₁ => by
    have hcomp := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) (c := (L : ℝ)) (d := (L : ℝ) / 2)
      (fun x₂ => f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂))
    have harg : ∀ y₂ : ℝ, (L : ℝ) * y₂ - (L : ℝ) / 2 = (L : ℝ) * (y₂ - 1 / 2) := fun y₂ => by ring
    simp_rw [harg] at hcomp
    have hmul : (L : ℝ) * ∫ y₂ in (0 : ℝ)..1, f.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) *
        g.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) =
        ∫ x₂ in -((L : ℝ) / 2)..(L : ℝ) / 2, f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) := by
      rw [hcomp hLpos.ne', show (L : ℝ) * (0 - 1 / 2) = -((L : ℝ) / 2) by ring,
        show (L : ℝ) * (1 - 1 / 2) = (L : ℝ) / 2 by ring, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    rw [hmul, intervalIntegral.integral_of_le (by linarith : -((L : ℝ) / 2) ≤ (L : ℝ) / 2)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x₂ hx₂ => ?_
    have hout : x₂ < -(R : ℝ) ∨ (R : ℝ) ≤ x₂ := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx₂
      rcases hx₂ with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
    rw [hf _ (Or.inr (Or.inr hout)), zero_mul]
  have hchange2 : (L : ℝ) * ∫ y₁ in (0 : ℝ)..1,
      ∫ x₂ : ℝ, f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) =
      ∫ x₁ : ℝ, ∫ x₂ : ℝ, f.toFun (x₁, x₂) * g.toFun (x₁, x₂) := by
    have hcomp := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) (c := (L : ℝ)) (d := (L : ℝ) / 2)
      (fun x₁ => ∫ x₂ : ℝ, f.toFun (x₁, x₂) * g.toFun (x₁, x₂))
    have harg : ∀ y₁ : ℝ, (L : ℝ) * y₁ - (L : ℝ) / 2 = (L : ℝ) * (y₁ - 1 / 2) := fun y₁ => by ring
    simp_rw [harg] at hcomp
    have hmul : (L : ℝ) * ∫ y₁ in (0 : ℝ)..1, ∫ x₂ : ℝ, f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) *
        g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) =
        ∫ x₁ in -((L : ℝ) / 2)..(L : ℝ) / 2, ∫ x₂ : ℝ, f.toFun (x₁, x₂) * g.toFun (x₁, x₂) := by
      rw [hcomp hLpos.ne', show (L : ℝ) * (0 - 1 / 2) = -((L : ℝ) / 2) by ring,
        show (L : ℝ) * (1 - 1 / 2) = (L : ℝ) / 2 by ring, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    rw [hmul, intervalIntegral.integral_of_le (by linarith : -((L : ℝ) / 2) ≤ (L : ℝ) / 2)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x₁ hx₁ => ?_
    have hout : x₁ < -(R : ℝ) ∨ (R : ℝ) ≤ x₁ := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx₁
      rcases hx₁ with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
    have h0 : ∀ x₂ : ℝ, f.toFun (x₁, x₂) = 0 := fun x₂ => by
      rcases hout with h | h
      · exact hf (x₁, x₂) (Or.inl h)
      · exact hf (x₁, x₂) (Or.inr (Or.inl h))
    simp_rw [h0, zero_mul, integral_zero]
  calc (L : ℝ) ^ 2 * ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        f.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2))
      = (L : ℝ) * ∫ y₁ in (0 : ℝ)..1, (L : ℝ) * ∫ y₂ in (0 : ℝ)..1,
          f.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), (L : ℝ) * (y₂ - 1 / 2)) := by
        rw [sq, mul_assoc, ← intervalIntegral.integral_const_mul]
    _ = (L : ℝ) * ∫ y₁ in (0 : ℝ)..1, ∫ x₂ : ℝ, f.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) * g.toFun ((L : ℝ) * (y₁ - 1 / 2), x₂) := by
        simp_rw [hchange1]
    _ = ∫ x₁ : ℝ, ∫ x₂ : ℝ, f.toFun (x₁, x₂) * g.toFun (x₁, x₂) := hchange2
    _ = TestFnR2.l2Inner f g := by
        unfold TestFnR2.l2Inner; rw [Measure.volume_eq_prod]
        exact (integral_prod (fun x => f.toFun x * g.toFun x) (by rw [← Measure.volume_eq_prod]; exact TestFnR2.integrable_mul f g)).symm

end

end EverythingIsALie.Bridge.Phi42D
